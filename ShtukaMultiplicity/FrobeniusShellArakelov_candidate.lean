import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.SumTwoSquares
import ShtukaMultiplicity.AssembledShtukaMultiplicity_candidate

/-!
# Unconditional Frobenius-Class CM Shell Extraction, Vacuity Sandwich, & Arakelov Local-Detector Gram Bounds

> **STATUS: ACTIVE FRONTIER (Unconditional Input 1 Discharge, Vacuity Sandwich, & Native Arakelov Local-Detector Covolume Reducers)**

This active-frontier module closes **Input 1 (Scale-Shell Extraction)** unconditionally in Lean 4.27
on the lemniscatic CM curve `v^2 = u^3 - u` (`ℤ[i]`), audits and eliminates every class-mixing and
fixed-scale vacuity hazard, and pairs the resulting asymptotic split-prime CM shell family with
both the carry-tower functional reducer and a pure `k × k` Gaussian-integer Arakelov Gram-covolume
local-detector reducer:

1. **Section 1 — Second-Stage Vacuity Audit & Arbitrarily Large Split Gaussian CM Primes**
   (`allOddScaleCalibratedWindow_inhabited`, `not_universal_allOddScaleCalibrated_carryTower`,
   `exists_split_gaussianPrime_ge`):
   - Proves unconditionally in ZFC that `AllOddScaleCalibratedCMShtukaWindow` is **inhabited** at
     `α = 2 + i` (`q = 5`), `scaleX = 6`, `primes = {7, 11, 13, 17, 19, 23, 29}`: combining both
     Frobenius classes (`h = id` split primes `p ≡ 1 mod 4` and `h = conj` inert primes `p ≡ 3 mod 4`)
     inside one shell doubles the Chebotarev density from `1 / [ℚ(i) : ℚ] = 1 / 2` to `1`, exceeding
     the single-class CM benchmark `(log q) / 2`. Consequently,
     `¬∀ W : AllOddScaleCalibratedCMShtukaWindow, Nonempty (CMShtukaCarryTowerRealization W)`.
   - Proves via `q = Nat.minFac ((2 * (max q₀ 2)!)^2 + 1)` and Fermat's two-squares theorem that for
     every `q₀ : ℕ`, there exists a split Gaussian prime `α ∈ ℤ[i]` whose norm `q = N(α)` is a
     rational prime `q ≡ 1 (mod 4)` with `q₀ ≤ q`.

2. **Section 2 — Landau's Non-Negative Mellin Real-Axis Analytic Propagation Theorem**
   (`landau_mellin_nonneg_differentiableOn`):
   - For any measurable `g : ℝ → ℝ` satisfying `0 ≤ g(t) ≤ C₀ · t` on `(1, ∞)`, if a function
     `Φ : ℂ → ℂ` agrees with `∫_{t > 1} g(t) t^(-(w + 1)) dt` on `{Re w > 1}` and is `AnalyticAt ℂ`
     at every real point `(x : ℂ)` with `u₀ < x` (`u₀ < 0`), then Taylor expansion around
     `σ_c = σ₀ + R₁ / 3` evaluated at `σ' = σ₀ - R₁ / 12` together with Tonelli's theorem
     (`MeasureTheory.lintegral_tsum`) propagates integrability of `g(t) t^(-(x + 1))` down to
     **every** real `x > u₀`, making `w ↦ ∫_{t > 1} g(t) t^(-(w + 1)) dt` holomorphic on the
     entire half-plane `{w : ℂ | u₀ < w.re}`.

3. **Section 3 — Unconditional `(q^w - 1)` Mellin Pole-Cancellation, Input 1 Discharge, & GRH Non-Vacuity Sandwich**
   (`offLineZero_forces_positive_harmonic_qShell_excess`,
   `offLineZero_forces_positive_splitPrime_qShell_excess`, `AsymptoticSplitCMShellFamily`,
   `offLineZero_forces_asymptotic_splitPrime_cmShell_family`,
   `not_RH_forces_asymptotic_splitPrime_cmShell_family`,
   `not_betaGRH_forces_asymptotic_splitPrime_cmShell_family`,
   `not_zetaRH_forces_asymptotic_splitPrime_cmShell_family`,
   `splitPrime_subhalf_cancellation_refutes_asymptotic_cmShell_family`):
   - Cancels the double pole at `w = 0` (`s = 1 + w = 1`) of
     `∫_{t > 1} (S_hm(q t) - S_hm(t) - log q) t^(-(w + 1)) dt` via `dslope (dslope (q^·) 0) 0`
     and our unconditional no-Siegel-zero theorem `intrinsicGaussianDedekindZeta_real_neg_on_Ioo`,
     proving **one-sided positive** Dwork-weighted split-prime shell excess
     `∑_{N < p ≤ q N, p ≡ 1 (4)} d_p log p > (log q) / 2 + C · N^(σ₁ - 1)` for arbitrarily large `N`.
   - Defines `AsymptoticSplitCMShellFamily` (single Frobenius class `p % 4 = 1`, uniform sub-`√X`
     exponent slack `0 < ε < 1 / 2`, `1 ≤ u`, `q₀ ≤ W.q`, `(W.q ^ u : ℝ) ≤ W.scaleX ^ (1 / 2 - ε)`,
     and arbitrarily large multiplicity-amplified surplus `R₀ ≤ (W.q ^ u : ℝ) * W.margin`), proving
     **both**:
     1. **Unconditional Input 1 Discharge**: `¬(RiemannHypothesis ∧ IntrinsicBetaCompletedRH)`,
        standalone `¬IntrinsicBetaCompletedRH`, and standalone `¬RiemannHypothesis` each force
        `AsymptoticSplitCMShellFamily` unconditionally; and
     2. **Formal Non-Vacuity / GRH-Compatibility Certificate**: split-prime cancellation
        `|Θ_split(N) - N| ≤ C_σ N^σ` (`∀ σ ∈ (1 / 2, 1)`) provably **refutes**
        `AsymptoticSplitCMShellFamily` (`¬AsymptoticSplitCMShellFamily`).

4. **Section 4 — Native Arakelov Local-Detector Gram-Covolume Slope Bound & Single-Hypothesis RH / `β`-GRH Reducers**
   (`arakelov_localDetector_gram_slope_bound`, `ArakelovLocalDetectorWindowWitness`,
   `arakelov_localDetector_window_contradiction`,
   `single_hypothesis_cm_carryTower_implies_RH_and_betaGRH`,
   `single_hypothesis_cm_carryTower_implies_standalone_betaGRH`,
   `single_hypothesis_cm_carryTower_implies_standalone_zetaRH`,
   `single_hypothesis_arakelov_localDetector_implies_RH_and_betaGRH`):
   - Proves that for any fixed global Gaussian-integer matrix `M : Matrix (Fin k) (Fin k) GaussianInt`
     (`M.det ≠ 0`) and coprime-to-`p` local Gaussian-integer detector matrices `(L_p, R_p)` exposing
     row divisibilities `(p : GaussianInt) ^ (e p i) ∣ (L_p * M * R_p) i j`,
     `∑_{p ∈ S} (∑_i e(p, i)) log p ≤ log ‖(M.det : ℂ)‖ = (1 / 2) log (det(M_ℂᴴ M_ℂ)).re`.
   - Eliminates `h_shell_extract` completely, yielding **single-hypothesis, vacuity-immune**
     reducers for coupled `RiemannHypothesis ∧ IntrinsicBetaCompletedRH`, standalone
     `IntrinsicBetaCompletedRH` (`β`-GRH), and standalone `RiemannHypothesis` (`ζ`-RH).
-/

namespace F1.ThetaLinkModel

noncomputable section

open Complex Filter Topology MeasureTheory Set Finset Matrix

/-! ## Section 1. Second-Stage Vacuity Audit & Arbitrarily Large Split Gaussian CM Primes -/

/-- **Class-Mixing Inhabitation Audit for `AllOddScaleCalibratedCMShtukaWindow`**:
Combining both Frobenius classes (`h = id` split primes `p ≡ 1 mod 4` and `h = conj` inert primes
`p ≡ 3 mod 4`) inside a single shell sum doubles the Chebotarev density from `1 / 2` to `1` and
therefore exceeds `(log q) / 2` unconditionally in ZFC (exhibited at `α = 2 + i`, `q = 5`,
`scaleX = 6`, `primes = {7, 11, 13, 17, 19, 23, 29}`). -/
theorem allOddScaleCalibratedWindow_inhabited :
    Nonempty AllOddScaleCalibratedCMShtukaWindow := by
  let S : Finset ℕ := {7, 11, 13, 17, 19, 23, 29}
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog5_lt : Real.log (5 : ℝ) < (7 / 3 : ℝ) * Real.log (2 : ℝ) := by
    have h125 : Real.log ((5 : ℝ) ^ (3 : ℕ)) < Real.log ((2 : ℝ) ^ (7 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h125
    norm_num at h125
    linarith
  have hpow_lt : ∀ {k p : ℕ}, 2 ^ k < p → (k : ℝ) * Real.log (2 : ℝ) < Real.log (p : ℝ) := by
    intro k p hkp
    have h1 : Real.log ((2 : ℝ) ^ k) < Real.log (p : ℝ) :=
      Real.log_lt_log (pow_pos two_pos k) (by exact_mod_cast hkp)
    rwa [Real.log_pow] at h1
  have hl7 : (2 : ℝ) * Real.log 2 < Real.log (7 : ℝ) := hpow_lt (k := 2) (by decide)
  have hl11 : (3 : ℝ) * Real.log 2 < Real.log (11 : ℝ) := hpow_lt (k := 3) (by decide)
  have hl13 : (3 : ℝ) * Real.log 2 < Real.log (13 : ℝ) := hpow_lt (k := 3) (by decide)
  have hl17 : (4 : ℝ) * Real.log 2 < Real.log (17 : ℝ) := hpow_lt (k := 4) (by decide)
  have hl19 : (4 : ℝ) * Real.log 2 < Real.log (19 : ℝ) := hpow_lt (k := 4) (by decide)
  have hl23 : (4 : ℝ) * Real.log 2 < Real.log (23 : ℝ) := hpow_lt (k := 4) (by decide)
  have hl29 : (4 : ℝ) * Real.log 2 < Real.log (29 : ℝ) := hpow_lt (k := 4) (by decide)
  have hsum_expand :
      ∑ p ∈ S, dworkSecondGhostSlope p * Real.log (p : ℝ) =
        (6 / 49 : ℝ) * Real.log (7 : ℝ) + (10 / 121 : ℝ) * Real.log (11 : ℝ) +
          (12 / 169 : ℝ) * Real.log (13 : ℝ) + (16 / 289 : ℝ) * Real.log (17 : ℝ) +
          (18 / 361 : ℝ) * Real.log (19 : ℝ) + (22 / 529 : ℝ) * Real.log (23 : ℝ) +
          (28 / 841 : ℝ) * Real.log (29 : ℝ) := by
    dsimp [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    unfold dworkSecondGhostSlope
    norm_num
    ring
  refine ⟨{
    cmEndo := ⟨2, 1⟩
    q := 5
    q_prime := by decide
    q_mod_four := by decide
    cmEndo_norm := by decide
    primes := S
    primes_odd_gt := by decide
    scaleX := 6
    scaleX_ge_one := by norm_num
    primes_in_shell := by
      intro p hp
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    margin := (1 / 10 : ℝ) * Real.log (2 : ℝ)
    margin_pos := by positivity
    dworkWeightedSum_ge := by
      rw [hsum_expand]
      linarith
  }⟩

/-- Universal quantification over all class-mixed `AllOddScaleCalibratedCMShtukaWindow` instances is
refuted in ZFC; carry-tower hypotheses must fix one single Frobenius conjugacy class per shell and
require growing multiplicity-amplified surplus `m · margin`. -/
theorem not_universal_allOddScaleCalibrated_carryTower :
    ¬(∀ W : AllOddScaleCalibratedCMShtukaWindow, Nonempty (CMShtukaCarryTowerRealization W)) := by
  intro hall
  obtain ⟨W⟩ := allOddScaleCalibratedWindow_inhabited
  obtain ⟨R⟩ := hall W
  exact assembled_cm_shtuka_functional_contradiction W R

/-- **Infinitude of Split Gaussian CM Endomorphisms `α ∈ ℤ[i]` of Prime Norm `q ≡ 1 (mod 4)`**:
For every lower bound `q₀ : ℕ`, there exist `α ∈ ℤ[i]` and a rational prime `q ≥ q₀` with
`q % 4 = 1` and `Zsqrtd.norm α = (q : ℤ)`. -/
theorem exists_split_gaussianPrime_ge (q₀ : ℕ) :
    ∃ (α : GaussianInt) (q : ℕ),
      q₀ ≤ q ∧ Nat.Prime q ∧ q % 4 = 1 ∧ Zsqrtd.norm α = (q : ℤ) := by
  let K : ℕ := max q₀ 2
  let M : ℕ := 2 * K.factorial
  let N : ℕ := M ^ 2 + 1
  have hK_fac : 1 ≤ K.factorial := Nat.factorial_pos K
  have hN_ne1 : N ≠ 1 := by
    dsimp [N, M]
    nlinarith
  let q : ℕ := Nat.minFac N
  have hq_prime : Nat.Prime q := Nat.minFac_prime hN_ne1
  have hq_dvd : q ∣ N := Nat.minFac_dvd N
  have hq_gt_K : K < q := by
    by_contra hle
    push_neg at hle
    have hdvd_fac : q ∣ K.factorial := Nat.dvd_factorial hq_prime.pos hle
    have hdvd_M2 : q ∣ M ^ 2 := by
      dsimp [M]
      rw [sq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd_fac 2) _
    have hdvd1 : q ∣ 1 := by
      have hsub : N - M ^ 2 = 1 := by dsimp [N]; omega
      rw [← hsub]
      exact Nat.dvd_sub hq_dvd hdvd_M2
    exact hq_prime.not_dvd_one hdvd1
  have hq0_le : q₀ ≤ q := (le_max_left q₀ 2).trans hq_gt_K.le
  have hq_gt2 : 2 < q := (le_max_right q₀ 2).trans_lt hq_gt_K
  haveI : Fact (Nat.Prime q) := ⟨hq_prime⟩
  have hsq_neg1 : IsSquare (-1 : ZMod q) := by
    refine ⟨(M : ZMod q), ?_⟩
    have hcast0 : ((N : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff N q).mpr hq_dvd
    dsimp [N] at hcast0
    push_cast at hcast0
    linear_combination -hcast0
  have hq_ne3 : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hsq_neg1
  have hq_odd : q % 2 = 1 :=
    Nat.odd_iff.mp (hq_prime.eq_two_or_odd'.resolve_left (by omega))
  have hq_mod4 : q % 4 = 1 := by omega
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := q) hq_ne3
  refine ⟨⟨(a : ℤ), (b : ℤ)⟩, q, hq0_le, hq_prime, hq_mod4, ?_⟩
  simp only [Zsqrtd.norm]
  have habZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (q : ℤ) := by exact_mod_cast hab
  linarith

/-! ## Section 2. Landau's Non-Negative Mellin Real-Axis Analytic Propagation Theorem -/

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

private lemma eventuallyEq_iteratedDeriv_local {f g : ℂ → ℂ} {c : ℂ} (h : f =ᶠ[𝓝 c] g) :
    ∀ n : ℕ, iteratedDeriv n f =ᶠ[𝓝 c] iteratedDeriv n g := by
  intro n
  induction n with
  | zero => simpa [iteratedDeriv_zero] using h
  | succ n ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      exact ih.deriv

/-- Log-power stability of Mellin integrability on `(1, ∞)`: if `g(t) t^(-(x + 1))` is integrable
for every `x > α`, then `g(t) (log t)^k t^(-(x + 1))` is also integrable for every `x > α` and
every `k : ℕ`. -/
private lemma integrableOn_mul_log_pow_of_gt {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ t : ℝ, 1 < t → 0 ≤ g t) {α : ℝ}
    (hint : ∀ x : ℝ, α < x → IntegrableOn (fun t : ℝ => g t * t ^ (-(x + 1))) (Set.Ioi (1 : ℝ)))
    (k : ℕ) {x : ℝ} (hx : α < x) :
    IntegrableOn (fun t : ℝ => g t * (Real.log t) ^ k * t ^ (-(x + 1))) (Set.Ioi (1 : ℝ)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using hint x hx
  · let ε : ℝ := (x - α) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let δ : ℝ := ε / (k : ℝ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hδ : 0 < δ := div_pos hε hk_pos
    let x' : ℝ := x - ε
    have hx' : α < x' := by dsimp [x', ε]; linarith
    have hdom : IntegrableOn
        (fun t : ℝ => (1 / δ) ^ k * (g t * t ^ (-(x' + 1)))) (Set.Ioi (1 : ℝ)) :=
      (hint x' hx').const_mul ((1 / δ) ^ k)
    have hmeas : Measurable (fun t : ℝ => g t * (Real.log t) ^ k * t ^ (-(x + 1))) :=
      (hg_meas.mul (Real.measurable_log.pow_const k)).mul (measurable_id.pow_const _)
    refine hdom.mono' hmeas.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hgn : 0 ≤ g t := hg_nonneg t ht
    have hlogn : 0 ≤ Real.log t := Real.log_nonneg ht.le
    have hlog_le : Real.log t ≤ (1 / δ) * t ^ δ := by
      have h1 := Real.log_le_rpow_div ht0.le hδ
      linarith [show t ^ δ / δ = (1 / δ) * t ^ δ by ring]
    have hlog_pow : (Real.log t) ^ k ≤ (1 / δ) ^ k * t ^ ε := by
      calc (Real.log t) ^ k
          ≤ ((1 / δ) * t ^ δ) ^ k := pow_le_pow_left₀ hlogn hlog_le k
        _ = (1 / δ) ^ k * (t ^ δ) ^ k := mul_pow _ _ _
        _ = (1 / δ) ^ k * t ^ (δ * (k : ℝ)) := by
            rw [← Real.rpow_natCast (t ^ δ) k, ← Real.rpow_mul ht0.le]
        _ = (1 / δ) ^ k * t ^ ε := by
            congr 1; dsimp [δ]; rw [div_mul_cancel₀ _ hk_pos.ne']
    have hval_nonneg : 0 ≤ g t * (Real.log t) ^ k * t ^ (-(x + 1)) :=
      mul_nonneg (mul_nonneg hgn (pow_nonneg hlogn k)) (Real.rpow_nonneg ht0.le _)
    rw [Real.norm_of_nonneg hval_nonneg]
    calc g t * (Real.log t) ^ k * t ^ (-(x + 1))
        ≤ g t * ((1 / δ) ^ k * t ^ ε) * t ^ (-(x + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)
          exact mul_le_mul_of_nonneg_left hlog_pow hgn
      _ = (1 / δ) ^ k * (g t * (t ^ ε * t ^ (-(x + 1)))) := by ring
      _ = (1 / δ) ^ k * (g t * t ^ (-(x' + 1))) := by
          congr 2
          rw [← Real.rpow_add ht0]
          congr 1; dsimp [x']; ring

/-- Parametric differentiation of the `k`-th log-weighted non-negative Mellin integral on
`{w : ℂ | α < w.re}` whenever `g(t) t^(-(x + 1))` is integrable for all `x > α`. -/
private lemma hasDerivAt_mellin_log_pow_of_integrableOn {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ t : ℝ, 1 < t → 0 ≤ g t) {α : ℝ}
    (hint : ∀ x : ℝ, α < x → IntegrableOn (fun t : ℝ => g t * t ^ (-(x + 1))) (Set.Ioi (1 : ℝ))) :
    let M : ℕ → ℂ → ℂ := fun k w =>
      ∫ t in Set.Ioi (1 : ℝ),
        (-1 : ℂ) ^ k * ((g t * (Real.log t) ^ k : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))
    (∀ (k : ℕ) {w₀ : ℂ}, α < w₀.re → HasDerivAt (M k) (M (k + 1) w₀) w₀) ∧
      (∀ (n : ℕ) {w₀ : ℂ}, α < w₀.re → iteratedDeriv n (M 0) w₀ = M n w₀) := by
  intro M
  have hstep : ∀ (k : ℕ) {w₀ : ℂ}, α < w₀.re → HasDerivAt (M k) (M (k + 1) w₀) w₀ := by
    intro k w₀ hw₀
    let μ : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
    let ε : ℝ := (w₀.re - α) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let F : ℂ → ℝ → ℂ := fun w t =>
      (-1 : ℂ) ^ k * ((g t * (Real.log t) ^ k : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))
    let F' : ℂ → ℝ → ℂ := fun w t =>
      (-1 : ℂ) ^ (k + 1) * ((g t * (Real.log t) ^ (k + 1) : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))
    let B : ℝ → ℝ := fun t => g t * (Real.log t) ^ (k + 1) * t ^ (-((α + ε) + 1))
    have hae : ∀ᵐ t ∂μ, 1 < t := ae_restrict_mem measurableSet_Ioi
    have hS_meas : ∀ m : ℕ, Measurable (fun t : ℝ => (-1 : ℂ) ^ m * ((g t * (Real.log t) ^ m : ℝ) : ℂ)) :=
      fun m => measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (hg_meas.mul (Real.measurable_log.pow_const m)))
    have hF_meas : ∀ w : ℂ, AEStronglyMeasurable (F w) μ := fun w =>
      (hS_meas k).aestronglyMeasurable.mul
        (aestronglyMeasurable_ofReal_cpow_on (Set.Ioi 1) measurableSet_Ioi
          (fun _ ht => zero_lt_one.trans ht) (-(w + 1)))
    have hF'_meas : AEStronglyMeasurable (F' w₀) μ :=
      (hS_meas (k + 1)).aestronglyMeasurable.mul
        (aestronglyMeasurable_ofReal_cpow_on (Set.Ioi 1) measurableSet_Ioi
          (fun _ ht => zero_lt_one.trans ht) (-(w₀ + 1)))
    have hF_int : Integrable (F w₀) μ := by
      have hdom : Integrable (fun t : ℝ => g t * (Real.log t) ^ k * t ^ (-(w₀.re + 1))) μ :=
        integrableOn_mul_log_pow_of_gt hg_meas hg_nonneg hint k hw₀
      refine hdom.mono' (hF_meas w₀) (hae.mono fun t ht => ?_)
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hgn : 0 ≤ g t * (Real.log t) ^ k :=
        mul_nonneg (hg_nonneg t ht) (pow_nonneg (Real.log_nonneg ht.le) k)
      dsimp [F]
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hgn, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : (-(w₀ + 1)).re = -(w₀.re + 1) := by simp
      rw [hre]
    have hB_int : Integrable B μ :=
      integrableOn_mul_log_pow_of_gt hg_meas hg_nonneg hint (k + 1) (by dsimp [ε]; linarith)
    have h_bound : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball w₀ ε, ‖F' w t‖ ≤ B t := by
      refine hae.mono fun t ht w hw => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hw_dist : |w.re - w₀.re| < ε := by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        exact (Complex.abs_re_le_norm (w - w₀)).trans_lt (by simpa [Complex.sub_re] using hw)
      have hw_re : α + ε ≤ w.re := by
        have h1 := (abs_lt.mp hw_dist).1
        dsimp [ε] at h1 ⊢; linarith
      have hgn : 0 ≤ g t * (Real.log t) ^ (k + 1) :=
        mul_nonneg (hg_nonneg t ht) (pow_nonneg (Real.log_nonneg ht.le) (k + 1))
      dsimp [F', B]
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hgn, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : (-(w + 1)).re = -(w.re + 1) := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) hgn
    have h_diff : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball w₀ ε, HasDerivAt (F · t) (F' w t) w := by
      refine hae.mono fun t ht w _ => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have hg1 : HasDerivAt (fun z : ℂ => -(z + 1)) (-1 : ℂ) w :=
        ((hasDerivAt_id w).add_const (1 : ℂ)).neg
      have hh1 : HasDerivAt (fun y : ℂ => (t : ℂ) ^ y)
          ((t : ℂ) ^ (-(w + 1)) * Complex.log (t : ℂ)) (-(w + 1)) :=
        (Complex.hasStrictDerivAt_const_cpow (Or.inl ht_ne)).hasDerivAt
      rw [(Complex.ofReal_log ht0.le).symm] at hh1
      have hcomp := (hh1.comp w hg1).const_mul
        ((-1 : ℂ) ^ k * ((g t * (Real.log t) ^ k : ℝ) : ℂ))
      convert hcomp using 1
      dsimp [F']
      rw [pow_succ, pow_succ]
      push_cast
      ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds w₀ hε) (Eventually.of_forall hF_meas) hF_int hF'_meas
      h_bound hB_int h_diff).2
  refine ⟨hstep, ?_⟩
  intro n
  induction n with
  | zero =>
      intro w₀ _
      simp [iteratedDeriv_zero]
  | succ n ih =>
      intro w₀ hw₀
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv n (M 0) =ᶠ[𝓝 w₀] M n := by
        filter_upwards [(isOpen_re_gt_local α).mem_nhds hw₀] with w hw
        exact ih hw
      rw [hev.deriv.self_of_nhds]
      exact (hstep n hw₀).deriv

/-- **Landau's Non-Negative Mellin Real-Axis Analytic Propagation Theorem**:
Let `g : ℝ → ℝ` be measurable with `0 ≤ g(t) ≤ C₀ * t` for all `t > 1`, and let `u₀ < 0`. Suppose
`Φ : ℂ → ℂ` satisfies:
1. `Φ w = ∫_{t > 1} (g t : ℂ) * (t : ℂ) ^ (-(w + 1)) dt` for all `1 < w.re`; and
2. `AnalyticAt ℂ Φ (x : ℂ)` for every real `x > u₀`.
Then `t ↦ g(t) * t ^ (-(x + 1))` is integrable on `(1, ∞)` for **every** real `x > u₀`, and the
Mellin integral `w ↦ ∫_{t > 1} (g t : ℂ) * (t : ℂ) ^ (-(w + 1)) dt` is complex-differentiable on
the entire half-plane `{w : ℂ | u₀ < w.re}`. -/
theorem landau_mellin_nonneg_differentiableOn
    {g : ℝ → ℝ} (hg_meas : Measurable g) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hg_nonneg : ∀ t : ℝ, 1 < t → 0 ≤ g t)
    (hg_le : ∀ t : ℝ, 1 < t → g t ≤ C₀ * t)
    {u₀ : ℝ} (hu₀ : u₀ < 0) {Φ : ℂ → ℂ}
    (hΦ_eq : ∀ w : ℂ, 1 < w.re →
      Φ w = ∫ t in Set.Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-(w + 1)))
    (hΦ_real_anal : ∀ x : ℝ, u₀ < x → AnalyticAt ℂ Φ (x : ℂ)) :
    (∀ x : ℝ, u₀ < x → IntegrableOn (fun t : ℝ => g t * t ^ (-(x + 1))) (Set.Ioi (1 : ℝ))) ∧
      DifferentiableOn ℂ
        (fun w : ℂ => ∫ t in Set.Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-(w + 1)))
        {w : ℂ | u₀ < w.re} := by
  have _ := hC₀
  have hint_gt1 : ∀ x : ℝ, 1 < x →
      IntegrableOn (fun t : ℝ => g t * t ^ (-(x + 1))) (Set.Ioi (1 : ℝ)) := by
    intro x hx
    have hdom : IntegrableOn (fun t : ℝ => C₀ * t ^ (-x)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -x < -1) zero_lt_one).const_mul C₀
    have hm : Measurable (fun t : ℝ => g t * t ^ (-(x + 1))) :=
      hg_meas.mul (measurable_id.pow_const _)
    refine hdom.mono' hm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (hg_nonneg t ht) (Real.rpow_nonneg ht0.le _))]
    calc g t * t ^ (-(x + 1))
        ≤ (C₀ * t) * t ^ (-(x + 1)) :=
          mul_le_mul_of_nonneg_right (hg_le t ht) (Real.rpow_nonneg ht0.le _)
      _ = C₀ * (t ^ (1 : ℝ) * t ^ (-(x + 1))) := by rw [Real.rpow_one]; ring
      _ = C₀ * t ^ (-x) := by
          congr 1; rw [← Real.rpow_add ht0]; congr 1; ring
  let A : Set ℝ :=
    {x : ℝ | u₀ < x ∧ IntegrableOn (fun t : ℝ => g t * t ^ (-(x + 1))) (Set.Ioi (1 : ℝ))}
  have hA_ne : A.Nonempty := ⟨2, by linarith, hint_gt1 2 one_lt_two⟩
  have hA_bdd : BddBelow A := ⟨u₀, fun x hx => hx.1.le⟩
  have hA_up : ∀ {x y : ℝ}, x ∈ A → x ≤ y → y ∈ A := by
    intro x y hx hxy
    refine ⟨hx.1.trans_le hxy, ?_⟩
    have hm : Measurable (fun t : ℝ => g t * t ^ (-(y + 1))) :=
      hg_meas.mul (measurable_id.pow_const _)
    refine hx.2.mono' hm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (hg_nonneg t ht) (Real.rpow_nonneg ht0.le _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) (hg_nonneg t ht)
  let σ₀ : ℝ := sInf A
  have hu₀_le_σ₀ : u₀ ≤ σ₀ := le_csInf hA_ne (fun x hx => hx.1.le)
  have hσ₀_le_one : σ₀ ≤ 1 := by
    by_contra hgt1
    push_neg at hgt1
    have hmem : (1 + σ₀) / 2 ∈ A := ⟨by linarith, hint_gt1 ((1 + σ₀) / 2) (by linarith)⟩
    have hle := csInf_le hA_bdd hmem
    linarith
  have hint_gt_σ₀ : ∀ x : ℝ, σ₀ < x →
      IntegrableOn (fun t : ℝ => g t * t ^ (-(x + 1))) (Set.Ioi (1 : ℝ)) := by
    intro x hx
    obtain ⟨a, haA, hax⟩ := exists_lt_of_csInf_lt hA_ne hx
    exact (hA_up haA hax.le).2
  have hσ₀_eq : σ₀ = u₀ := by
    by_contra hne
    have hu₀_lt_σ₀ : u₀ < σ₀ := lt_of_le_of_ne hu₀_le_σ₀ (Ne.symm hne)
    let M : ℕ → ℂ → ℂ := fun k w =>
      ∫ t in Set.Ioi (1 : ℝ),
        (-1 : ℂ) ^ k * ((g t * (Real.log t) ^ k : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))
    have hM_deriv := hasDerivAt_mellin_log_pow_of_integrableOn hg_meas hg_nonneg hint_gt_σ₀
    have hM0_anal : AnalyticOnNhd ℂ (M 0) {w : ℂ | σ₀ < w.re} := by
      have hdiff : DifferentiableOn ℂ (M 0) {w : ℂ | σ₀ < w.re} :=
        fun w hw => (hM_deriv.1 0 hw).differentiableAt.differentiableWithinAt
      exact hdiff.analyticOnNhd (isOpen_re_gt_local σ₀)
    -- Build a preconnected open neighborhood `W ⊆ {w | σ₀ < w.re}` around `(σ₀, ∞)` where `Φ` is analytic
    have hrad : ∀ x : ℝ, σ₀ < x →
        ∃ r : ℝ, 0 < r ∧ r ≤ x - σ₀ ∧ AnalyticOnNhd ℂ Φ (Metric.ball (x : ℂ) r) := by
      intro x hx
      obtain ⟨r', hr'_pos, hr'_anal⟩ :=
        Metric.eventually_nhds_iff_ball.mp (hΦ_real_anal x (hu₀_lt_σ₀.trans hx)).eventually_analyticAt
      refine ⟨min r' (x - σ₀), lt_min hr'_pos (by linarith), min_le_right _ _, ?_⟩
      intro z hz
      exact hr'_anal z (Metric.ball_subset_ball (min_le_left _ _) hz)
    let rad : ℝ → ℝ := fun x => if hx : σ₀ < x then Classical.choose (hrad x hx) else 0
    have hrad_spec : ∀ {x : ℝ} (hx : σ₀ < x),
        0 < rad x ∧ rad x ≤ x - σ₀ ∧ AnalyticOnNhd ℂ Φ (Metric.ball (x : ℂ) (rad x)) := by
      intro x hx
      have h := Classical.choose_spec (hrad x hx)
      simpa [rad, dif_pos hx] using h
    let W : Set ℂ := ⋃ x ∈ Set.Ioi σ₀, Metric.ball (x : ℂ) (rad x)
    have hW_sub : W ⊆ {w : ℂ | σ₀ < w.re} := by
      intro w hw
      simp only [W, Set.mem_iUnion, Set.mem_Ioi] at hw
      rcases hw with ⟨x, hx, hw_ball⟩
      rcases hrad_spec hx with ⟨_, hle, _⟩
      rw [Metric.mem_ball, dist_eq_norm] at hw_ball
      have hre : |w.re - x| < rad x :=
        (Complex.abs_re_le_norm (w - (x : ℂ))).trans_lt (by simpa [Complex.sub_re] using hw_ball)
      have h1 := (abs_lt.mp hre).1
      show σ₀ < w.re
      linarith
    have hW_anal_Φ : AnalyticOnNhd ℂ Φ W := by
      intro w hw
      simp only [W, Set.mem_iUnion, Set.mem_Ioi] at hw
      rcases hw with ⟨x, hx, hw_ball⟩
      exact (hrad_spec hx).2.2 w hw_ball
    have hW_anal_M0 : AnalyticOnNhd ℂ (M 0) W := hM0_anal.mono hW_sub
    have hW_preconn : IsPreconnected W := by
      let I : Set ℂ := Complex.ofReal '' Set.Ioi σ₀
      have hI_pre : IsPreconnected I :=
        isPreconnected_Ioi.image _ Complex.continuous_ofReal.continuousOn
      have hI_sub : I ⊆ W := by
        rintro _ ⟨x, hx, rfl⟩
        exact Set.mem_biUnion hx (Metric.mem_ball_self (hrad_spec hx).1)
      intro U V hU hV hW_UV hWU hWV
      by_cases hIU : (I ∩ U).Nonempty
      · by_cases hIV : (I ∩ V).Nonempty
        · obtain ⟨z, hzI, hzUV⟩ := hI_pre U V hU hV (hI_sub.trans hW_UV) hIU hIV
          exact ⟨z, hI_sub hzI, hzUV⟩
        · obtain ⟨z, hzW, hzV⟩ := hWV
          simp only [W, Set.mem_iUnion] at hzW
          rcases hzW with ⟨x, hx, hzB⟩
          have hxI : (x : ℂ) ∈ I := ⟨x, hx, rfl⟩
          have hxnotV : (x : ℂ) ∉ V := fun h => hIV ⟨(x : ℂ), hxI, h⟩
          have hxU : (x : ℂ) ∈ U := (hW_UV (hI_sub hxI)).resolve_right hxnotV
          have hB_pre : IsPreconnected (Metric.ball (x : ℂ) (rad x)) :=
            (convex_ball (x : ℂ) (rad x)).isPreconnected
          have hB_sub : Metric.ball (x : ℂ) (rad x) ⊆ W :=
            fun y hy => Set.mem_iUnion₂.mpr ⟨x, hx, hy⟩
          obtain ⟨w, hwB, hwUV⟩ := hB_pre U V hU hV (hB_sub.trans hW_UV)
            ⟨(x : ℂ), Metric.mem_ball_self (hrad_spec hx).1, hxU⟩ ⟨z, hzB, hzV⟩
          exact ⟨w, hB_sub hwB, hwUV⟩
      · obtain ⟨z, hzW, hzU⟩ := hWU
        simp only [W, Set.mem_iUnion] at hzW
        rcases hzW with ⟨x, hx, hzB⟩
        have hxI : (x : ℂ) ∈ I := ⟨x, hx, rfl⟩
        have hxnotU : (x : ℂ) ∉ U := fun h => hIU ⟨(x : ℂ), hxI, h⟩
        have hxV : (x : ℂ) ∈ V := (hW_UV (hI_sub hxI)).resolve_left hxnotU
        have hB_pre : IsPreconnected (Metric.ball (x : ℂ) (rad x)) :=
          (convex_ball (x : ℂ) (rad x)).isPreconnected
        have hB_sub : Metric.ball (x : ℂ) (rad x) ⊆ W :=
          fun y hy => Set.mem_iUnion₂.mpr ⟨x, hx, hy⟩
        obtain ⟨w, hwB, hwUV⟩ := hB_pre U V hU hV (hB_sub.trans hW_UV)
          ⟨z, hzB, hzU⟩ ⟨(x : ℂ), Metric.mem_ball_self (hrad_spec hx).1, hxV⟩
        exact ⟨w, hB_sub hwB, hwUV⟩
    have h2_gt_σ₀ : σ₀ < (2 : ℝ) := lt_of_le_of_lt hσ₀_le_one one_lt_two
    have h2_mem_W : (2 : ℂ) ∈ W := by
      have hmem : ((2 : ℝ) : ℂ) ∈ Metric.ball ((2 : ℝ) : ℂ) (rad 2) :=
        Metric.mem_ball_self (hrad_spec h2_gt_σ₀).1
      have hmemW : ((2 : ℝ) : ℂ) ∈ W := Set.mem_iUnion₂.mpr ⟨(2 : ℝ), h2_gt_σ₀, hmem⟩
      rwa [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at hmemW
    have hev2 : Φ =ᶠ[𝓝 (2 : ℂ)] M 0 := by
      filter_upwards [(isOpen_re_gt_local 1).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
      rw [hΦ_eq w hw]
      dsimp [M]
      simp
    have hΦ_eq_M0 : Set.EqOn Φ (M 0) W :=
      hW_anal_Φ.eqOn_of_preconnected_of_eventuallyEq hW_anal_M0 hW_preconn h2_mem_W hev2
    -- Taylor expansion of `Φ` around `σ_c = σ₀ + R₁ / 3` evaluated at `σ' = σ₀ - R₁ / 12 < σ₀`
    obtain ⟨R₀, hR₀_pos, hR₀_anal⟩ :=
      Metric.eventually_nhds_iff_ball.mp (hΦ_real_anal σ₀ hu₀_lt_σ₀).eventually_analyticAt
    let R₁ : ℝ := min R₀ (2 * (σ₀ - u₀))
    have hR₁_pos : 0 < R₁ := lt_min hR₀_pos (by linarith)
    let σ_c : ℝ := σ₀ + R₁ / 3
    let σ' : ℝ := σ₀ - R₁ / 12
    let Δ : ℝ := σ_c - σ'
    have hσ_c_gt : σ₀ < σ_c := by dsimp [σ_c]; linarith
    have hσ'_lt : σ' < σ₀ := by dsimp [σ']; linarith
    have hu₀_lt_σ' : u₀ < σ' := by
      have hle : R₁ ≤ 2 * (σ₀ - u₀) := min_le_right _ _
      dsimp [σ']; linarith
    have hΔ_pos : 0 < Δ := by dsimp [Δ, σ_c, σ']; linarith
    have hball_sub : Metric.ball (σ_c : ℂ) (R₁ / 2) ⊆ Metric.ball (σ₀ : ℂ) R₀ := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have hle : R₁ ≤ R₀ := min_le_left _ _
      have hshift : ‖(σ_c : ℂ) - (σ₀ : ℂ)‖ = R₁ / 3 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        dsimp [σ_c]
        rw [show σ₀ + R₁ / 3 - σ₀ = R₁ / 3 by ring, abs_of_pos (by linarith)]
      calc ‖z - (σ₀ : ℂ)‖
          = ‖(z - (σ_c : ℂ)) + ((σ_c : ℂ) - (σ₀ : ℂ))‖ := by congr 1; ring
        _ ≤ ‖z - (σ_c : ℂ)‖ + ‖(σ_c : ℂ) - (σ₀ : ℂ)‖ := norm_add_le _ _
        _ < R₁ / 2 + R₁ / 3 := by rw [hshift]; linarith
        _ < R₀ := by linarith
    have hΦ_diff_ball : DifferentiableOn ℂ Φ (Metric.ball (σ_c : ℂ) (R₁ / 2)) :=
      fun z hz => (hR₀_anal z (hball_sub hz)).differentiableAt.differentiableWithinAt
    have hσ'_in_ball : (σ' : ℂ) ∈ Metric.ball (σ_c : ℂ) (R₁ / 2) := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hdiff_eq : σ' - σ_c = -(5 * R₁ / 12) := by dsimp [σ', σ_c]; ring
      rw [hdiff_eq, abs_neg, abs_of_pos (by linarith)]
      linarith
    have hhasSum_C := Complex.hasSum_taylorSeries_on_ball hΦ_diff_ball hσ'_in_ball
    -- Identify `iteratedDeriv n Φ (σ_c : ℂ)` with `M n (σ_c : ℂ)`
    have hev_σc : Φ =ᶠ[𝓝 (σ_c : ℂ)] M 0 := by
      have hB_nhds : Metric.ball (σ_c : ℂ) (rad σ_c) ∈ 𝓝 (σ_c : ℂ) :=
        Metric.ball_mem_nhds (σ_c : ℂ) (hrad_spec hσ_c_gt).1
      filter_upwards [hB_nhds] with z hz
      exact hΦ_eq_M0 (Set.mem_iUnion₂.mpr ⟨σ_c, hσ_c_gt, hz⟩)
    let a : ℕ → ℝ := fun n =>
      (Δ ^ n / (n.factorial : ℝ)) *
        ∫ t in Set.Ioi (1 : ℝ), g t * (Real.log t) ^ n * t ^ (-(σ_c + 1))
    have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := by
      intro n
      dsimp [a]
      refine mul_nonneg (by positivity) ?_
      refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      exact mul_nonneg (mul_nonneg (hg_nonneg t ht) (pow_nonneg (Real.log_nonneg ht.le) n))
        (Real.rpow_nonneg ht0.le _)
    have hterm_eq : ∀ n : ℕ,
        ((n.factorial : ℂ))⁻¹ • ((σ' : ℂ) - (σ_c : ℂ)) ^ n •
          iteratedDeriv n Φ (σ_c : ℂ) = (a n : ℂ) := by
      intro n
      have hiter : iteratedDeriv n Φ (σ_c : ℂ) = M n (σ_c : ℂ) := by
        rw [(eventuallyEq_iteratedDeriv_local hev_σc n).self_of_nhds]
        exact hM_deriv.2 n (by simpa using hσ_c_gt)
      have hMn_real : M n (σ_c : ℂ) =
          (-1 : ℂ) ^ n *
            ((∫ t in Set.Ioi (1 : ℝ), g t * (Real.log t) ^ n * t ^ (-(σ_c + 1)) : ℝ) : ℂ) := by
        dsimp [M]
        have hpull :
            ∫ t in Set.Ioi (1 : ℝ),
              (-1 : ℂ) ^ n * ((g t * (Real.log t) ^ n : ℝ) : ℂ) * (t : ℂ) ^ (-((σ_c : ℂ) + 1)) =
            (-1 : ℂ) ^ n * ∫ t in Set.Ioi (1 : ℝ),
              ((g t * (Real.log t) ^ n : ℝ) : ℂ) * (t : ℂ) ^ (-((σ_c : ℂ) + 1)) := by
          simp_rw [mul_assoc]
          exact integral_const_mul _ _
        rw [hpull]
        congr 1
        have hcongr :
            ∫ t in Set.Ioi (1 : ℝ),
              ((g t * (Real.log t) ^ n : ℝ) : ℂ) * (t : ℂ) ^ (-((σ_c : ℂ) + 1)) =
            ∫ t in Set.Ioi (1 : ℝ),
              ((g t * (Real.log t) ^ n * t ^ (-(σ_c + 1)) : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 ≤ t := (zero_lt_one.trans ht).le
          have hexp : -((σ_c : ℂ) + 1) = ((-(σ_c + 1) : ℝ) : ℂ) := by push_cast; ring
          rw [hexp, ← Complex.ofReal_cpow ht0, ← Complex.ofReal_mul]
        rw [hcongr]
        exact integral_ofReal
      have hsub_eq : ((σ' : ℂ) - (σ_c : ℂ)) ^ n = (-1 : ℂ) ^ n * ((Δ ^ n : ℝ) : ℂ) := by
        have h1 : (σ' : ℂ) - (σ_c : ℂ) = (-1 : ℂ) * (Δ : ℂ) := by
          dsimp [Δ]; push_cast; ring
        rw [h1, mul_pow]
        push_cast; rfl
      have hsign_cancel : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← mul_pow]; norm_num
      rw [hiter, hMn_real, smul_eq_mul, smul_eq_mul, hsub_eq]
      dsimp [a]
      push_cast
      calc ((n.factorial : ℂ))⁻¹ *
            ((-1 : ℂ) ^ n * (Δ : ℂ) ^ n *
              ((-1 : ℂ) ^ n *
                ((∫ t in Set.Ioi (1 : ℝ), g t * (Real.log t) ^ n * t ^ (-(σ_c + 1)) : ℝ) : ℂ)))
          = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
              (((Δ : ℂ) ^ n / (n.factorial : ℂ)) *
                ((∫ t in Set.Ioi (1 : ℝ), g t * (Real.log t) ^ n * t ^ (-(σ_c + 1)) : ℝ) : ℂ)) := by
              ring
        _ = ((Δ : ℂ) ^ n / (n.factorial : ℂ)) *
              ((∫ t in Set.Ioi (1 : ℝ), g t * (Real.log t) ^ n * t ^ (-(σ_c + 1)) : ℝ) : ℂ) := by
              rw [hsign_cancel, one_mul]
    have hhasSum_aC : HasSum (fun n : ℕ => (a n : ℂ)) (Φ (σ' : ℂ)) := by
      simpa only [hterm_eq] using hhasSum_C
    have hhasSum_a : HasSum a (Φ (σ' : ℂ)).re := by
      simpa using hhasSum_aC.map Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous
    have hsum_a : Summable a := hhasSum_a.summable
    -- Apply Tonelli's theorem (`lintegral_tsum`) to propagate integrability to `σ' < σ₀`
    let μ : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
    let f : ℕ → ℝ → ℝ := fun n t =>
      (Δ ^ n / (n.factorial : ℝ)) * (g t * (Real.log t) ^ n * t ^ (-(σ_c + 1)))
    have hf_int : ∀ n : ℕ, Integrable (f n) μ := fun n =>
      (integrableOn_mul_log_pow_of_gt hg_meas hg_nonneg hint_gt_σ₀ n hσ_c_gt).const_mul _
    have hf_ae_nn : ∀ n : ℕ, 0 ≤ᵐ[μ] f n := fun n =>
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        have ht0 : 0 < t := zero_lt_one.trans ht
        dsimp [f]
        exact mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (hg_nonneg t ht) (pow_nonneg (Real.log_nonneg ht.le) n))
            (Real.rpow_nonneg ht0.le _))
    have hlint_fn : ∀ n : ℕ, ∫⁻ t, ENNReal.ofReal (f n t) ∂μ = ENNReal.ofReal (a n) := by
      intro n
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hf_int n) (hf_ae_nn n)]
      dsimp [f, a]
      rw [integral_const_mul]
    have hf_aemeas : ∀ n : ℕ, AEMeasurable (fun t : ℝ => ENNReal.ofReal (f n t)) μ := fun n =>
      ENNReal.measurable_ofReal.comp_aemeasurable (hf_int n).aestronglyMeasurable.aemeasurable
    have hlint_tsum :
        ∫⁻ t, (∑' n : ℕ, ENNReal.ofReal (f n t)) ∂μ = ENNReal.ofReal (∑' n : ℕ, a n) := by
      rw [MeasureTheory.lintegral_tsum hf_aemeas]
      simp_rw [hlint_fn]
      exact (ENNReal.ofReal_tsum_of_nonneg ha_nonneg hsum_a).symm
    have hpointwise_eq : ∀ᵐ t ∂μ,
        ENNReal.ofReal (g t * t ^ (-(σ' + 1))) = ∑' n : ℕ, ENNReal.ofReal (f n t) := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hgn : 0 ≤ g t := hg_nonneg t ht
      have hlogn : 0 ≤ Real.log t := Real.log_nonneg ht.le
      have hexp_tsum : Real.exp (Δ * Real.log t) =
          ∑' n : ℕ, (Δ * Real.log t) ^ n / (n.factorial : ℝ) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      have hexp_sum : Summable (fun n : ℕ => (Δ * Real.log t) ^ n / (n.factorial : ℝ)) :=
        Real.summable_pow_div_factorial (Δ * Real.log t)
      have hf_sum_t : Summable (fun n : ℕ => f n t) := by
        have hmul := hexp_sum.mul_left (g t * t ^ (-(σ_c + 1)))
        refine hmul.congr fun n => ?_
        dsimp [f]; rw [mul_pow]; ring
      have hf_nn_t : ∀ n : ℕ, 0 ≤ f n t := fun n => by
        dsimp [f]
        exact mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg hgn (pow_nonneg hlogn n)) (Real.rpow_nonneg ht0.le _))
      rw [← ENNReal.ofReal_tsum_of_nonneg hf_nn_t hf_sum_t]
      congr 1
      have htsum_val : (∑' n : ℕ, f n t) =
          (g t * t ^ (-(σ_c + 1))) * Real.exp (Δ * Real.log t) := by
        rw [hexp_tsum, ← tsum_mul_left]
        refine tsum_congr fun n => ?_
        dsimp [f]; rw [mul_pow]; ring
      rw [htsum_val]
      have hexp_rpow : Real.exp (Δ * Real.log t) = t ^ Δ := by
        rw [Real.rpow_def_of_pos ht0, mul_comm]
      rw [hexp_rpow]
      calc g t * t ^ (-(σ' + 1))
          = g t * (t ^ (-(σ_c + 1)) * t ^ Δ) := by
              congr 1; rw [← Real.rpow_add ht0]; congr 1; dsimp [Δ]; ring
        _ = g t * t ^ (-(σ_c + 1)) * t ^ Δ := by ring
    have hlint_lt_top : ∫⁻ t, ENNReal.ofReal (g t * t ^ (-(σ' + 1))) ∂μ < ⊤ := by
      rw [lintegral_congr_ae hpointwise_eq, hlint_tsum]
      exact ENNReal.ofReal_lt_top
    have hσ'_ae_nn : 0 ≤ᵐ[μ] fun t : ℝ => g t * t ^ (-(σ' + 1)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        mul_nonneg (hg_nonneg t ht) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
    have hσ'_hfi : HasFiniteIntegral (fun t : ℝ => g t * t ^ (-(σ' + 1))) μ :=
      (MeasureTheory.hasFiniteIntegral_iff_ofReal hσ'_ae_nn).mpr hlint_lt_top
    have hσ'_meas : Measurable (fun t : ℝ => g t * t ^ (-(σ' + 1))) :=
      hg_meas.mul (measurable_id.pow_const _)
    have hσ'_in_A : σ' ∈ A := ⟨hu₀_lt_σ', ⟨hσ'_meas.aestronglyMeasurable, hσ'_hfi⟩⟩
    exact not_le_of_gt hσ'_lt (csInf_le hA_bdd hσ'_in_A)
  have hall_int : ∀ x : ℝ, u₀ < x →
      IntegrableOn (fun t : ℝ => g t * t ^ (-(x + 1))) (Set.Ioi (1 : ℝ)) := by
    rw [← hσ₀_eq]
    exact hint_gt_σ₀
  refine ⟨hall_int, ?_⟩
  have hM_deriv := hasDerivAt_mellin_log_pow_of_integrableOn hg_meas hg_nonneg hall_int
  have hM0_eq :
      (fun w : ℂ => ∫ t in Set.Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-(w + 1))) =
      fun w : ℂ =>
        ∫ t in Set.Ioi (1 : ℝ),
          (-1 : ℂ) ^ (0 : ℕ) * ((g t * (Real.log t) ^ (0 : ℕ) : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)) := by
    ext w
    simp
  rw [hM0_eq]
  intro w hw
  exact (hM_deriv.1 0 hw).differentiableAt.differentiableWithinAt

/-! ## Section 3. Unconditional `(q^w - 1)` Mellin Pole-Cancellation, Input 1 Discharge, & GRH Non-Vacuity Sandwich -/

/-- Harmonic Gaussian von Mangoldt coefficient `Λ_ℚ(i)(n) / n` (`0` at `n = 0`). -/
def harmonicGaussianVonMangoldt (n : ℕ) : ℝ :=
  if n = 0 then 0 else gaussianVonMangoldt n / (n : ℝ)

/-- Partial sum `S_hm(N) = ∑_{1 ≤ n ≤ N} Λ_ℚ(i)(n) / n`. -/
def harmonicGaussianPsi (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, harmonicGaussianVonMangoldt n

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

/-- **Unconditional One-Sided Harmonic `q`-Shell Excess from an Off-Line Zero of `ζ_ℚ(i)`**:
If `ρ₀ ∈ ℂ` satisfies `1 / 2 < Re ρ₀ < 1` and `intrinsicGaussianDedekindZeta ρ₀ = 0`, then for
every integer `q ≥ 2`, every `σ₁ ∈ (1 / 2, Re ρ₀)`, every `C ≥ 0`, and every `N₀ ∈ ℕ`, there
exists `N ≥ N₀` (`N ≥ 1`) with
`Real.log (q : ℝ) + C * (N : ℝ) ^ (σ₁ - 1) < harmonicGaussianPsi (q * N) - harmonicGaussianPsi N`. -/
theorem offLineZero_forces_positive_harmonic_qShell_excess
    {ρ₀ : ℂ} (hone : ρ₀.re < 1) (hzero : intrinsicGaussianDedekindZeta ρ₀ = 0)
    {q : ℕ} (hq : 2 ≤ q) {σ₁ : ℝ} (hσ₁_low : 1 / 2 < σ₁) (hσ₁_high : σ₁ < ρ₀.re)
    (C : ℝ) (hC : 0 ≤ C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧
      Real.log (q : ℝ) + C * (N : ℝ) ^ (σ₁ - 1) <
        harmonicGaussianPsi (q * N) - harmonicGaussianPsi N := by
  by_contra hnot
  push_neg at hnot
  have hq_pos_nat : 0 < q := lt_of_lt_of_le zero_lt_two hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hq)
  have hq_ne0_C : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  have hσ₁_lt1 : σ₁ < 1 := hσ₁_high.trans hone
  let u₀ : ℝ := σ₁ - 1
  have hu₀_neg : u₀ < 0 := by dsimp [u₀]; linarith
  have hu₀_gt_neg1 : -1 < u₀ := by dsimp [u₀]; linarith
  -- Step 1: Uniform global one-sided bound `D_q(t) - log q ≤ B * t^(σ₁ - 1)` for all `t > 1`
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
  let T_cut : ℝ := ((max N₀ 2 : ℕ) : ℝ) + 1
  let B : ℝ := 2 * (C + 4 * (q : ℝ) + 2 * (q : ℝ) * T_cut ^ (2 : ℝ) + 1)
  have hB_pos : 0 < B := by
    have : 0 < T_cut := by dsimp [T_cut]; positivity
    dsimp [B]; positivity
  have hD_upper : ∀ t : ℝ, 1 < t → D t - Real.log (q : ℝ) ≤ B * t ^ u₀ := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_gt1.le
    by_cases ht_big : T_cut ≤ t
    · let N : ℕ := ⌊t⌋₊
      have hN_ge : max N₀ 2 ≤ N := by
        have h1 : ((max N₀ 2 : ℕ) : ℝ) ≤ t := by dsimp [T_cut] at ht_big; linarith
        exact Nat.le_floor h1
      have hNN₀ : N₀ ≤ N := (le_max_left N₀ 2).trans hN_ge
      have hN2 : 2 ≤ N := (le_max_right N₀ 2).trans hN_ge
      have hN1 : 1 ≤ N := by omega
      have hdisc := hnot N hNN₀ hN1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hqN_le : q * N ≤ ⌊(q : ℝ) * t⌋₊ := by
        refine Nat.le_floor ?_
        push_cast
        exact mul_le_mul_of_nonneg_left (Nat.floor_le ht0.le) hq_pos.le
      have hfl_lt_qN : ⌊(q : ℝ) * t⌋₊ < q * (N + 1) := by
        have h1 : (⌊(q : ℝ) * t⌋₊ : ℝ) < (q : ℝ) * ((N : ℝ) + 1) :=
          (Nat.floor_le (by positivity)).trans_lt
            (mul_lt_mul_of_pos_left (Nat.lt_floor_add_one t) hq_pos)
        exact_mod_cast h1
      have hsub_qN : Finset.Icc 1 (q * N) ⊆ Finset.Icc 1 ⌊(q : ℝ) * t⌋₊ :=
        fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hqN_le⟩
      have hextra : harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ - harmonicGaussianPsi (q * N) ≤
          4 * (q : ℝ) * (N : ℝ) ^ u₀ := by
        unfold harmonicGaussianPsi
        rw [← Finset.sum_sdiff hsub_qN, add_sub_cancel_right]
        let E_set := Finset.Icc 1 ⌊(q : ℝ) * t⌋₊ \ Finset.Icc 1 (q * N)
        have hcard_E : E_set.card ≤ q := by
          dsimp [E_set]
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_qN, Nat.card_Icc, Nat.card_Icc,
            Nat.add_sub_cancel, Nat.add_sub_cancel]
          rw [Nat.mul_add, mul_one] at hfl_lt_qN
          omega
        have hterm : ∀ k ∈ E_set, harmonicGaussianVonMangoldt k ≤ 4 * (N : ℝ) ^ u₀ := by
          intro k hk
          simp only [E_set, Finset.mem_sdiff, Finset.mem_Icc] at hk
          have hk_gt : q * N < k := by omega
          have hk_ge_N : N ≤ k := by nlinarith
          have hk0 : k ≠ 0 := by omega
          unfold harmonicGaussianVonMangoldt
          rw [if_neg hk0]
          have hgv := (gaussianVonMangoldt_nonneg_and_le k).2
          have hΛ : ArithmeticFunction.vonMangoldt k ≤ Real.log (k : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
          have hσ₁_pos : 0 < σ₁ := by linarith
          have hlog_le : Real.log (k : ℝ) ≤ 2 * (k : ℝ) ^ σ₁ := by
            have h1 := Real.log_le_rpow_div hk_pos.le hσ₁_pos
            have h2 : 1 / σ₁ ≤ 2 := by
              rw [div_le_iff₀ hσ₁_pos]; linarith
            calc Real.log (k : ℝ)
                ≤ (1 / σ₁) * (k : ℝ) ^ σ₁ := by linarith [show (k : ℝ) ^ σ₁ / σ₁ = (1 / σ₁) * (k : ℝ) ^ σ₁ by ring]
              _ ≤ 2 * (k : ℝ) ^ σ₁ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hk_pos.le _)
          have hdiv_le : gaussianVonMangoldt k / (k : ℝ) ≤ 4 * (k : ℝ) ^ u₀ := by
            rw [div_le_iff₀ hk_pos]
            calc gaussianVonMangoldt k
                ≤ 2 * (2 * (k : ℝ) ^ σ₁) := by linarith
              _ = 4 * ((k : ℝ) ^ u₀ * (k : ℝ) ^ (1 : ℝ)) := by
                  rw [← Real.rpow_add hk_pos]; dsimp [u₀]; ring_nf
              _ = 4 * (k : ℝ) ^ u₀ * (k : ℝ) := by rw [Real.rpow_one]; ring
          have hk_pow_le : (k : ℝ) ^ u₀ ≤ (N : ℝ) ^ u₀ :=
            Real.rpow_le_rpow_of_nonpos hN_pos (by exact_mod_cast hk_ge_N) hu₀_neg.le
          exact hdiv_le.trans (mul_le_mul_of_nonneg_left hk_pow_le (by norm_num))
        calc ∑ k ∈ E_set, harmonicGaussianVonMangoldt k
            ≤ ∑ _k ∈ E_set, 4 * (N : ℝ) ^ u₀ := Finset.sum_le_sum hterm
          _ = (E_set.card : ℝ) * (4 * (N : ℝ) ^ u₀) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (q : ℝ) * (4 * (N : ℝ) ^ u₀) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_E) (by positivity)
          _ = 4 * (q : ℝ) * (N : ℝ) ^ u₀ := by ring
      have ht_le_2N : t ≤ 2 * (N : ℝ) := by
        have hlt1 := Nat.lt_floor_add_one t
        have hN2_R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        dsimp [N] at *; linarith
      have hNu_le_2tu : (N : ℝ) ^ u₀ ≤ 2 * t ^ u₀ := by
        have hhalf_t : t / 2 ≤ (N : ℝ) := by linarith
        have h1 : (N : ℝ) ^ u₀ ≤ (t / 2) ^ u₀ :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hhalf_t hu₀_neg.le
        have h2 : (t / 2) ^ u₀ = (2 : ℝ) ^ (-u₀) * t ^ u₀ := by
          rw [div_eq_mul_inv, Real.mul_rpow ht0.le (by norm_num),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), mul_comm]
        have h3 : (2 : ℝ) ^ (-u₀) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [Real.rpow_one] at h3
        calc (N : ℝ) ^ u₀
            ≤ (2 : ℝ) ^ (-u₀) * t ^ u₀ := h1.trans_eq h2
          _ ≤ 2 * t ^ u₀ := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ht0.le _)
      have hcombN : D t - Real.log (q : ℝ) ≤ (C + 4 * (q : ℝ)) * (N : ℝ) ^ u₀ := by
        dsimp [D, N] at hextra ⊢
        linarith
      calc D t - Real.log (q : ℝ)
          ≤ (C + 4 * (q : ℝ)) * (N : ℝ) ^ u₀ := hcombN
        _ ≤ (C + 4 * (q : ℝ)) * (2 * t ^ u₀) :=
            mul_le_mul_of_nonneg_left hNu_le_2tu (by positivity)
        _ ≤ B * t ^ u₀ := by
            have hT_nn : 0 ≤ 2 * (q : ℝ) * T_cut ^ (2 : ℝ) := by dsimp [T_cut]; positivity
            have hB_ge : 2 * (C + 4 * (q : ℝ)) ≤ B := by dsimp [B]; linarith
            calc (C + 4 * (q : ℝ)) * (2 * t ^ u₀)
                = (2 * (C + 4 * (q : ℝ))) * t ^ u₀ := by ring
              _ ≤ B * t ^ u₀ := mul_le_mul_of_nonneg_right hB_ge (Real.rpow_nonneg ht0.le _)
    · push_neg at ht_big
      have hT_gt1 : 1 < T_cut := by
        have : (0 : ℝ) < ((max N₀ 2 : ℕ) : ℝ) := by positivity
        dsimp [T_cut]; linarith
      have hDt_le : D t - Real.log (q : ℝ) ≤ 2 * (q : ℝ) * T_cut := by
        have h1 := (hD_bounds t ht).2
        have h2 : 2 * (q : ℝ) * t ≤ 2 * (q : ℝ) * T_cut := by nlinarith
        linarith
      have hpow_low : T_cut ^ (-1 : ℝ) ≤ t ^ u₀ := by
        calc T_cut ^ (-1 : ℝ)
            ≤ T_cut ^ u₀ := Real.rpow_le_rpow_of_exponent_le hT_gt1.le hu₀_gt_neg1.le
          _ ≤ t ^ u₀ := Real.rpow_le_rpow_of_nonpos ht0 ht_big.le hu₀_neg.le
      have hT_eq : 2 * (q : ℝ) * T_cut = (2 * (q : ℝ) * T_cut ^ (2 : ℝ)) * T_cut ^ (-1 : ℝ) := by
        have hadd : T_cut ^ (2 : ℝ) * T_cut ^ (-1 : ℝ) = T_cut := by
          rw [← Real.rpow_add (zero_lt_one.trans hT_gt1)]
          norm_num
        calc 2 * (q : ℝ) * T_cut
            = 2 * (q : ℝ) * (T_cut ^ (2 : ℝ) * T_cut ^ (-1 : ℝ)) := by rw [hadd]
          _ = (2 * (q : ℝ) * T_cut ^ (2 : ℝ)) * T_cut ^ (-1 : ℝ) := by ring
      calc D t - Real.log (q : ℝ)
          ≤ (2 * (q : ℝ) * T_cut ^ (2 : ℝ)) * T_cut ^ (-1 : ℝ) := hDt_le.trans_eq hT_eq
        _ ≤ (2 * (q : ℝ) * T_cut ^ (2 : ℝ)) * t ^ u₀ :=
            mul_le_mul_of_nonneg_left hpow_low (by positivity)
        _ ≤ B * t ^ u₀ := by
            have hB_ge : 2 * (q : ℝ) * T_cut ^ (2 : ℝ) ≤ B := by dsimp [B]; linarith
            exact mul_le_mul_of_nonneg_right hB_ge (Real.rpow_nonneg ht0.le _)
  -- Step 2: Construct non-negative `g(t) = B t^u₀ - (D_q(t) - log q) ≥ 0` and its pole-cancelled Mellin `Φ`
  let g : ℝ → ℝ := fun t => B * t ^ u₀ - (D t - Real.log (q : ℝ))
  have hg_meas : Measurable g := by
    have hD_meas : Measurable D :=
      (((measurable_of_countable harmonicGaussianPsi).comp
          (measurable_const.mul measurable_id).nat_floor).sub
        ((measurable_of_countable harmonicGaussianPsi).comp measurable_id.nat_floor))
    exact (measurable_const.mul (measurable_id.pow_const u₀)).sub (hD_meas.sub measurable_const)
  have hg_nonneg : ∀ t : ℝ, 1 < t → 0 ≤ g t := fun t ht => sub_nonneg.mpr (hD_upper t ht)
  have hg_le : ∀ t : ℝ, 1 < t → g t ≤ (B + Real.log (q : ℝ)) * t := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hpow_le1 : t ^ u₀ ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le ht.le hu₀_neg.le
    have hD_nn : 0 ≤ D t := (hD_bounds t ht).1
    have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_gt1.le
    dsimp [g]
    have hconst : B * t ^ u₀ - (D t - Real.log (q : ℝ)) ≤ B + Real.log (q : ℝ) := by
      have : B * t ^ u₀ ≤ B * 1 := mul_le_mul_of_nonneg_left hpow_le1 hB_pos.le
      linarith
    calc B * t ^ u₀ - (D t - Real.log (q : ℝ))
        ≤ (B + Real.log (q : ℝ)) * 1 := by linarith
      _ ≤ (B + Real.log (q : ℝ)) * t := mul_le_mul_of_nonneg_left ht.le (by positivity)
  let qPow : ℂ → ℂ := fun z => ((q : ℝ) : ℂ) ^ z
  let Q₁ : ℂ → ℂ := dslope qPow 0
  let Q₂ : ℂ → ℂ := dslope Q₁ 0
  let H₁ : ℂ → ℂ := fun w => entireGaussianDedekindZeta (1 + w)
  let E_rem : ℂ → ℂ := fun w =>
    ∫ u in Set.Ioc (1 : ℝ) (q : ℝ), (harmonicGaussianPsi ⌊u⌋₊ : ℂ) * (u : ℂ) ^ (-(w + 1))
  let Ψ_q : ℂ → ℂ := fun w => Q₂ w - Q₁ w * (deriv H₁ w / H₁ w) - qPow w * E_rem w
  let Φ : ℂ → ℂ := fun w => (B : ℂ) / (w - (u₀ : ℂ)) - Ψ_q w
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
  -- Step 3: Verify `Φ w = ∫_{t > 1} g(t) t^(-(w + 1)) dt` for all `1 < w.re`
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
    have hint_D : IntegrableOn
        (fun t : ℝ => ((D t - Real.log (q : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) (Set.Ioi (1 : ℝ)) := by
      have hsub := (hint_Sq.sub hint_S1).sub hint_logq
      refine IntegrableOn.congr_fun hsub (fun t _ => ?_) measurableSet_Ioi
      simp only [Pi.sub_apply]
      dsimp [D]; push_cast; ring
    have hsplit_g :
        ∫ t in Set.Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-(w + 1)) =
        (∫ t in Set.Ioi (1 : ℝ), ((B * t ^ u₀ : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) -
          ((∫ t in Set.Ioi (1 : ℝ), (harmonicGaussianPsi ⌊(q : ℝ) * t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1))) -
            (∫ t in Set.Ioi (1 : ℝ), (harmonicGaussianPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1))) -
            (∫ t in Set.Ioi (1 : ℝ), (Real.log (q : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)))) := by
      have h1 :
          ∫ t in Set.Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-(w + 1)) =
          (∫ t in Set.Ioi (1 : ℝ), ((B * t ^ u₀ : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) -
            ∫ t in Set.Ioi (1 : ℝ), ((D t - Real.log (q : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)) := by
        rw [← integral_sub hint_Bu hint_D]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        dsimp [g]; push_cast; ring
      have h2 :
          ∫ t in Set.Ioi (1 : ℝ), ((D t - Real.log (q : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)) =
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
        dsimp [D]; push_cast; ring
      rw [h1, h2]
    rw [hsplit_g, hval_Bu, hval_Sq, hval_S1, hval_logq]
    have hQ₁_w : Q₁ w = (qPow w - 1) / w := by
      dsimp [Q₁]
      rw [dslope_of_ne _ hw_ne0, slope_def_field]
      simp [qPow]
    have hQ₂_w : Q₂ w = ((qPow w - 1) / w - (Real.log (q : ℝ) : ℂ)) / w := by
      dsimp [Q₂]
      rw [dslope_of_ne _ hw_ne0, slope_def_field, hQ₁_w, hQ₁_zero, sub_zero]
    dsimp [Φ, Ψ_q]
    rw [hQ₂_w, hQ₁_w]
    field_simp [hw_ne0]
    ring
  -- Step 4: Nonvanishing of `H₁(x)` for every real `x > -1` (hence every `x > u₀`)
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
    exact hdiv1.sub ((hQ₂_anal.sub (hQ₁_anal.mul hdiv2)).sub (hqPow_anal.mul hErem_anal))
  -- Step 5: Apply Landau's analytic propagation theorem down to `{w : ℂ | u₀ < w.re}`
  have hM_diff : DifferentiableOn ℂ
      (fun w : ℂ => ∫ t in Set.Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-(w + 1)))
      {w : ℂ | u₀ < w.re} :=
    (landau_mellin_nonneg_differentiableOn hg_meas (by positivity) hg_nonneg hg_le hu₀_neg
      hΦ_eq_gt1 hΦ_real_anal).2
  let M_g : ℂ → ℂ := fun w => ∫ t in Set.Ioi (1 : ℝ), (g t : ℂ) * (t : ℂ) ^ (-(w + 1))
  let LHS : ℂ → ℂ := fun w =>
    H₁ w * ((B : ℂ) / (w - (u₀ : ℂ)) - M_g w - Q₂ w + qPow w * E_rem w)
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
    exact ((hdiv_diff.sub hM_diff).sub hQ₂_diff.differentiableOn).add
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
    field_simp [hH_ne]
    ring
  have heq_U := hLHS_anal.eqOn_of_preconnected_of_eventuallyEq hRHS_anal
    (isPreconnected_re_gt_local u₀)
    (by simp; linarith : (2 : ℂ) ∈ {w : ℂ | u₀ < w.re}) hev_LHS_RHS
  -- Step 6: Isolate zero order at `w₀ = ρ₀ - 1 ∈ {w | u₀ < w.re}` (`Q₁ w₀ ≠ 0`)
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
  let K : ℂ → ℂ := fun w => (B : ℂ) / (w - (u₀ : ℂ)) - M_g w - Q₂ w + qPow w * E_rem w
  have hK_cont : ContinuousAt K w₀ := by
    have hsub_ne : w₀ - (u₀ : ℂ) ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; simp at hre
      rw [Set.mem_setOf_eq] at hw₀_mem; linarith
    have hMg_cont : ContinuousAt M_g w₀ :=
      (hM_diff.analyticOnNhd hU_open w₀ hw₀_mem).continuousAt
    exact (((continuousAt_const.div (continuousAt_id.sub continuousAt_const) hsub_ne).sub hMg_cont).sub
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

/-- **Unconditional One-Sided Dwork-Weighted Split-Prime `q`-Shell Excess Theorem**:
If `ρ₀ ∈ ℂ` satisfies `1 / 2 < Re ρ₀ < 1` and `intrinsicGaussianDedekindZeta ρ₀ = 0`, then for
**every** integer `q ≥ 2`, **every** `σ₁ ∈ (1 / 2, Re ρ₀)`, **every** `C ≥ 0`, and **every**
`N₀ ∈ ℕ`, there exists `N ≥ N₀` (`N ≥ 2`) such that the pure first-power split-prime (`p % 4 = 1`)
Dwork-weighted shell sum over `N < p ≤ q * N` satisfies:
`Real.log (q : ℝ) / 2 + C * (N : ℝ) ^ (σ₁ - 1) < ∑_{N < p ≤ q N, p prime, p ≡ 1 (4)} dworkSecondGhostSlope p * Real.log p`. -/
theorem offLineZero_forces_positive_splitPrime_qShell_excess
    {ρ₀ : ℂ} (hone : ρ₀.re < 1) (hzero : intrinsicGaussianDedekindZeta ρ₀ = 0)
    {q : ℕ} (hq : 2 ≤ q) {σ₁ : ℝ} (hσ₁_low : 1 / 2 < σ₁) (hσ₁_high : σ₁ < ρ₀.re)
    (C : ℝ) (hC : 0 ≤ C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ 2 ≤ N ∧
      Real.log (q : ℝ) / 2 + C * (N : ℝ) ^ (σ₁ - 1) <
        ∑ p ∈ (Finset.Ioc N (q * N)).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
          dworkSecondGhostSlope p * Real.log (p : ℝ) := by
  let δ : ℝ := (σ₁ - 1 / 2) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hq)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hq)
  let C_err : ℝ := 1 + 4 * (q : ℝ) ^ (2 : ℝ) / δ ^ 2 + 4 * (q : ℝ)
  let C_big : ℝ := 2 * C + C_err + 1
  have hC_big : 0 ≤ C_big := by
    have : 0 ≤ C_err := by dsimp [C_err]; positivity
    dsimp [C_big]; linarith
  obtain ⟨N, hN_max, _, hhm⟩ := offLineZero_forces_positive_harmonic_qShell_excess
    hone hzero hq hσ₁_low hσ₁_high C_big hC_big (max N₀ 2)
  have hNN₀ : N₀ ≤ N := (le_max_left N₀ 2).trans hN_max
  have hN2 : 2 ≤ N := (le_max_right N₀ 2).trans hN_max
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hqN_ge1 : 1 ≤ q * N := Nat.mul_pos (lt_of_lt_of_le zero_lt_two hq) (by omega)
  refine ⟨N, hNN₀, hN2, ?_⟩
  -- Decompose `harmonicGaussianPsi (q * N) - harmonicGaussianPsi N` over `I_shell = Finset.Ioc N (q * N)`
  let I_shell := Finset.Ioc N (q * N)
  let P_split := I_shell.filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  have hN_le_qN : N ≤ q * N := Nat.le_mul_of_pos_left N (lt_of_lt_of_le zero_lt_two hq)
  have hsub_Icc : Finset.Icc 1 N ⊆ Finset.Icc 1 (q * N) :=
    fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hN_le_qN⟩
  have hsdiff_eq : Finset.Icc 1 (q * N) \ Finset.Icc 1 N = I_shell := by
    ext k
    simp only [I_shell, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hshell_eq : harmonicGaussianPsi (q * N) - harmonicGaussianPsi N =
      ∑ n ∈ I_shell, harmonicGaussianVonMangoldt n := by
    unfold harmonicGaussianPsi
    rw [← Finset.sum_sdiff hsub_Icc, hsdiff_eq]
    ring
  -- Split `I_shell` into primes and non-primes; inert primes `> 2` vanish
  have hsplit_prime_np :
      ∑ n ∈ I_shell, harmonicGaussianVonMangoldt n =
        (∑ p ∈ P_split, 2 * Real.log (p : ℝ) / (p : ℝ)) +
          ∑ n ∈ I_shell.filter (fun n => ¬Nat.Prime n), harmonicGaussianVonMangoldt n := by
    rw [← Finset.sum_filter_add_sum_filter_not I_shell Nat.Prime harmonicGaussianVonMangoldt]
    congr 1
    have hsub_ps : P_split ⊆ I_shell.filter Nat.Prime := fun p hp => by
      simp only [P_split, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩
    rw [← Finset.sum_sdiff hsub_ps]
    have hvan : ∑ p ∈ (I_shell.filter Nat.Prime) \ P_split, harmonicGaussianVonMangoldt p = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [P_split, I_shell, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc] at hp
      have hp_prime : Nat.Prime p := hp.1.2
      have hp_gt2 : 2 < p := lt_of_le_of_lt hN2 hp.1.1.1
      have hp_odd : p % 2 = 1 :=
        Nat.odd_iff.mp (hp_prime.eq_two_or_odd'.resolve_left (by omega))
      have hp_ne1 : p % 4 ≠ 1 := fun h1 => hp.2 ⟨hp.1.1, hp_prime, h1⟩
      have hp_mod3 : p % 4 = 3 := by omega
      unfold harmonicGaussianVonMangoldt
      rw [if_neg hp_prime.ne_zero, gaussianVonMangoldt_prime_dichotomy.2.1 p hp_prime hp_mod3,
        zero_div]
    rw [hvan, zero_add]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [P_split, Finset.mem_filter] at hp
    unfold harmonicGaussianVonMangoldt
    rw [if_neg hp.2.1.ne_zero, gaussianVonMangoldt_prime_dichotomy.1 p hp.2.1 hp.2.2]
  -- Bound non-prime terms in `I_shell` via `gaussianChebyshevPsi_sub_splitPrimeTheta_bounds` at `q * N`
  have hnp_bound :
      (∑ n ∈ I_shell.filter (fun n => ¬Nat.Prime n), harmonicGaussianVonMangoldt n) ≤
        (1 + 4 * (q : ℝ) ^ (2 : ℝ) / δ ^ 2) * (N : ℝ) ^ (σ₁ - 1) := by
    have hterm_le : ∀ n ∈ I_shell.filter (fun n => ¬Nat.Prime n),
        harmonicGaussianVonMangoldt n ≤ gaussianVonMangoldt n / (N : ℝ) := by
      intro n hn
      simp only [I_shell, Finset.mem_filter, Finset.mem_Ioc] at hn
      have hn0 : n ≠ 0 := by omega
      have hn_ge : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.1.le
      unfold harmonicGaussianVonMangoldt
      rw [if_neg hn0]
      exact div_le_div_of_nonneg_left (gaussianVonMangoldt_nonneg_and_le n).1 hN_pos hn_ge
    have hsub_all_np : I_shell.filter (fun n => ¬Nat.Prime n) ⊆
        (Finset.Icc 1 (q * N)).filter (fun n => ¬Nat.Prime n) := by
      intro n hn
      simp only [I_shell, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
    have hnp_le_diff :
        (∑ n ∈ (Finset.Icc 1 (q * N)).filter (fun n => ¬Nat.Prime n), gaussianVonMangoldt n) ≤
          gaussianChebyshevPsi (q * N) - splitPrimeTheta (q * N) := by
      have h1 : splitPrimeTheta (q * N) ≤
          ∑ p ∈ (Finset.Icc 1 (q * N)).filter Nat.Prime, gaussianVonMangoldt p := by
        unfold splitPrimeTheta
        have hsub1 : (Finset.Icc 1 (q * N)).filter (fun p => Nat.Prime p ∧ p % 4 = 1) ⊆
            (Finset.Icc 1 (q * N)).filter Nat.Prime := fun p hp => by
          simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
        have heq1 :
            (∑ p ∈ (Finset.Icc 1 (q * N)).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
              2 * Real.log (p : ℝ)) =
            ∑ p ∈ (Finset.Icc 1 (q * N)).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
              gaussianVonMangoldt p :=
          Finset.sum_congr rfl fun p hp => by
            simp only [Finset.mem_filter] at hp
            exact (gaussianVonMangoldt_prime_dichotomy.1 p hp.2.1 hp.2.2).symm
        rw [heq1]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub1
          fun p _ _ => (gaussianVonMangoldt_nonneg_and_le p).1
      have h2 : gaussianChebyshevPsi (q * N) =
          (∑ p ∈ (Finset.Icc 1 (q * N)).filter Nat.Prime, gaussianVonMangoldt p) +
            ∑ n ∈ (Finset.Icc 1 (q * N)).filter (fun n => ¬Nat.Prime n), gaussianVonMangoldt n := by
        unfold gaussianChebyshevPsi
        exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (q * N)) Nat.Prime
          gaussianVonMangoldt).symm
      linarith
    have hrem := (gaussianChebyshevPsi_sub_splitPrimeTheta_bounds hqN_ge1).2
    have hsum_div :
        (∑ n ∈ I_shell.filter (fun n => ¬Nat.Prime n), harmonicGaussianVonMangoldt n) ≤
          (Real.log 2 + 4 * Real.sqrt ((q * N : ℕ) : ℝ) * (Real.log ((q * N : ℕ) : ℝ)) ^ 2) /
            (N : ℝ) := by
      calc ∑ n ∈ I_shell.filter (fun n => ¬Nat.Prime n), harmonicGaussianVonMangoldt n
          ≤ ∑ n ∈ I_shell.filter (fun n => ¬Nat.Prime n), gaussianVonMangoldt n / (N : ℝ) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ n ∈ I_shell.filter (fun n => ¬Nat.Prime n), gaussianVonMangoldt n) / (N : ℝ) :=
            (Finset.sum_div _ _ _).symm
        _ ≤ (∑ n ∈ (Finset.Icc 1 (q * N)).filter (fun n => ¬Nat.Prime n), gaussianVonMangoldt n) /
              (N : ℝ) :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_all_np
                fun n _ _ => (gaussianVonMangoldt_nonneg_and_le n).1) hN_pos.le
        _ ≤ (Real.log 2 + 4 * Real.sqrt ((q * N : ℕ) : ℝ) * (Real.log ((q * N : ℕ) : ℝ)) ^ 2) /
              (N : ℝ) :=
            div_le_div_of_nonneg_right (hnp_le_diff.trans hrem) hN_pos.le
    have hlog2_part : Real.log 2 / (N : ℝ) ≤ (N : ℝ) ^ (σ₁ - 1) := by
      have hl2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
      calc Real.log 2 / (N : ℝ)
          ≤ 1 / (N : ℝ) := div_le_div_of_nonneg_right hl2 hN_pos.le
        _ = (N : ℝ) ^ (-1 : ℝ) := by rw [one_div, ← Real.rpow_neg_one]
        _ ≤ (N : ℝ) ^ (σ₁ - 1) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hqN_pos : (0 : ℝ) < ((q * N : ℕ) : ℝ) := by exact_mod_cast hqN_ge1
    have hqN_ge1_R : (1 : ℝ) ≤ ((q * N : ℕ) : ℝ) := by exact_mod_cast hqN_ge1
    have hlog_qN_nn : 0 ≤ Real.log ((q * N : ℕ) : ℝ) := Real.log_nonneg hqN_ge1_R
    have hlog_qN : Real.log ((q * N : ℕ) : ℝ) ≤ ((q * N : ℕ) : ℝ) ^ δ / δ :=
      Real.log_le_rpow_div hqN_pos.le hδ
    have hlog_sq : (Real.log ((q * N : ℕ) : ℝ)) ^ 2 ≤ (((q * N : ℕ) : ℝ) ^ δ) ^ 2 / δ ^ 2 := by
      have hm := mul_le_mul hlog_qN hlog_qN hlog_qN_nn (by positivity)
      calc (Real.log ((q * N : ℕ) : ℝ)) ^ 2
          = Real.log ((q * N : ℕ) : ℝ) * Real.log ((q * N : ℕ) : ℝ) := sq _
        _ ≤ (((q * N : ℕ) : ℝ) ^ δ / δ) * (((q * N : ℕ) : ℝ) ^ δ / δ) := hm
        _ = (((q * N : ℕ) : ℝ) ^ δ) ^ 2 / δ ^ 2 := by ring
    have hδ_le : 1 / 2 + 2 * δ ≤ 2 := by
      have : σ₁ < 1 := hσ₁_high.trans hone
      dsimp [δ]; linarith
    have hsqrt_part :
        4 * Real.sqrt ((q * N : ℕ) : ℝ) * (Real.log ((q * N : ℕ) : ℝ)) ^ 2 / (N : ℝ) ≤
          (4 * (q : ℝ) ^ (2 : ℝ) / δ ^ 2) * (N : ℝ) ^ (σ₁ - 1) := by
      have hcomb_qN : Real.sqrt ((q * N : ℕ) : ℝ) * (((q * N : ℕ) : ℝ) ^ δ) ^ 2 =
          (q : ℝ) ^ (1 / 2 + 2 * δ) * (N : ℝ) ^ (1 / 2 + 2 * δ) := by
        rw [Real.sqrt_eq_rpow, sq, ← mul_assoc, ← Real.rpow_add hqN_pos, ← Real.rpow_add hqN_pos]
        have hcast_mul : ((q * N : ℕ) : ℝ) = (q : ℝ) * (N : ℝ) := Nat.cast_mul q N
        rw [hcast_mul, Real.mul_rpow hq_pos.le hN_pos.le]
        congr 2 <;> ring
      have hq_exp : (q : ℝ) ^ (1 / 2 + 2 * δ) ≤ (q : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hq_ge1 hδ_le
      have hN_div : (N : ℝ) ^ (1 / 2 + 2 * δ) / (N : ℝ) ≤ (N : ℝ) ^ (σ₁ - 1) := by
        have h1 : (N : ℝ) ^ (1 / 2 + 2 * δ) / (N : ℝ) = (N : ℝ) ^ (-1 / 2 + 2 * δ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]
          congr 1; ring
        rw [h1]
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp [δ]; linarith)
      calc 4 * Real.sqrt ((q * N : ℕ) : ℝ) * (Real.log ((q * N : ℕ) : ℝ)) ^ 2 / (N : ℝ)
          ≤ 4 * Real.sqrt ((q * N : ℕ) : ℝ) * ((((q * N : ℕ) : ℝ) ^ δ) ^ 2 / δ ^ 2) / (N : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hN_pos.le
            exact mul_le_mul_of_nonneg_left hlog_sq (by positivity)
        _ = (4 / δ ^ 2) * (Real.sqrt ((q * N : ℕ) : ℝ) * (((q * N : ℕ) : ℝ) ^ δ) ^ 2) / (N : ℝ) := by ring
        _ = (4 * (q : ℝ) ^ (1 / 2 + 2 * δ) / δ ^ 2) * ((N : ℝ) ^ (1 / 2 + 2 * δ) / (N : ℝ)) := by
            rw [hcomb_qN]; ring
        _ ≤ (4 * (q : ℝ) ^ (2 : ℝ) / δ ^ 2) * (N : ℝ) ^ (σ₁ - 1) := by
            refine mul_le_mul ?_ hN_div (by positivity) (by positivity)
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hq_exp (by norm_num)) (by positivity)
    calc ∑ n ∈ I_shell.filter (fun n => ¬Nat.Prime n), harmonicGaussianVonMangoldt n
        ≤ Real.log 2 / (N : ℝ) +
            4 * Real.sqrt ((q * N : ℕ) : ℝ) * (Real.log ((q * N : ℕ) : ℝ)) ^ 2 / (N : ℝ) := by
          simpa [add_div] using hsum_div
      _ ≤ (N : ℝ) ^ (σ₁ - 1) + (4 * (q : ℝ) ^ (2 : ℝ) / δ ^ 2) * (N : ℝ) ^ (σ₁ - 1) :=
          add_le_add hlog2_part hsqrt_part
      _ = (1 + 4 * (q : ℝ) ^ (2 : ℝ) / δ ^ 2) * (N : ℝ) ^ (σ₁ - 1) := by ring
  -- Bound `∑_{p ∈ P_split} (2 / p - 2 * dworkSecondGhostSlope p) * log p = ∑_{p ∈ P_split} 2 log p / p^2`
  have hdwork_diff :
      (∑ p ∈ P_split, 2 * Real.log (p : ℝ) / (p : ℝ)) -
          2 * (∑ p ∈ P_split, dworkSecondGhostSlope p * Real.log (p : ℝ)) ≤
        4 * (q : ℝ) * (N : ℝ) ^ (σ₁ - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hcard_P : P_split.card ≤ q * N := by
      have h1 : P_split.card ≤ I_shell.card := Finset.card_filter_le _ _
      dsimp [I_shell] at h1
      rw [Nat.card_Ioc] at h1
      omega
    have hterm : ∀ p ∈ P_split,
        2 * Real.log (p : ℝ) / (p : ℝ) - 2 * (dworkSecondGhostSlope p * Real.log (p : ℝ)) ≤
          (4 / (N : ℝ)) * (N : ℝ) ^ (σ₁ - 1) := by
      intro p hp
      simp only [P_split, I_shell, Finset.mem_filter, Finset.mem_Ioc] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.1.pos
      have hp_ge_N : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1.le
      have halg : 2 * Real.log (p : ℝ) / (p : ℝ) -
          2 * (dworkSecondGhostSlope p * Real.log (p : ℝ)) =
          2 * Real.log (p : ℝ) / (p : ℝ) ^ 2 := by
        unfold dworkSecondGhostSlope
        field_simp [hp_pos.ne']
        ring
      rw [halg]
      have hσ₁_pos : 0 < σ₁ := by linarith
      have hlog_p : Real.log (p : ℝ) ≤ 2 * (p : ℝ) ^ σ₁ := by
        have h1 := Real.log_le_rpow_div hp_pos.le hσ₁_pos
        have h2 : 1 / σ₁ ≤ 2 := by rw [div_le_iff₀ hσ₁_pos]; linarith
        calc Real.log (p : ℝ)
            ≤ (1 / σ₁) * (p : ℝ) ^ σ₁ := by
              linarith [show (p : ℝ) ^ σ₁ / σ₁ = (1 / σ₁) * (p : ℝ) ^ σ₁ by ring]
          _ ≤ 2 * (p : ℝ) ^ σ₁ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hp_pos.le _)
      have hdiv_p : 2 * Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ (σ₁ - 2) := by
        have hpow_eq : (p : ℝ) ^ σ₁ = (p : ℝ) ^ (σ₁ - 2) * (p : ℝ) ^ (2 : ℝ) := by
          rw [← Real.rpow_add hp_pos]; congr 1; ring
        rw [div_le_iff₀ (pow_pos hp_pos 2)]
        calc 2 * Real.log (p : ℝ)
            ≤ 2 * (2 * (p : ℝ) ^ σ₁) := mul_le_mul_of_nonneg_left hlog_p zero_le_two
          _ = 4 * ((p : ℝ) ^ (σ₁ - 2) * (p : ℝ) ^ (2 : ℝ)) := by rw [hpow_eq]; ring
          _ = 4 * (p : ℝ) ^ (σ₁ - 2) * (p : ℝ) ^ 2 := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have hp_mono : (p : ℝ) ^ (σ₁ - 2) ≤ (N : ℝ) ^ (σ₁ - 2) :=
        Real.rpow_le_rpow_of_nonpos hN_pos hp_ge_N (by linarith [hσ₁_high.trans hone])
      have hN_split : 4 * (N : ℝ) ^ (σ₁ - 2) = (4 / (N : ℝ)) * (N : ℝ) ^ (σ₁ - 1) := by
        have h1 : (N : ℝ) ^ (σ₁ - 2) = (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (σ₁ - 1) := by
          rw [← Real.rpow_add hN_pos]; congr 1; ring
        rw [h1, Real.rpow_neg_one]; ring
      exact (hdiv_p.trans (mul_le_mul_of_nonneg_left hp_mono (by norm_num))).trans_eq hN_split
    calc ∑ p ∈ P_split,
          (2 * Real.log (p : ℝ) / (p : ℝ) - 2 * (dworkSecondGhostSlope p * Real.log (p : ℝ)))
        ≤ ∑ _p ∈ P_split, (4 / (N : ℝ)) * (N : ℝ) ^ (σ₁ - 1) := Finset.sum_le_sum hterm
      _ = (P_split.card : ℝ) * ((4 / (N : ℝ)) * (N : ℝ) ^ (σ₁ - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((q * N : ℕ) : ℝ) * ((4 / (N : ℝ)) * (N : ℝ) ^ (σ₁ - 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_P) (by positivity)
      _ = 4 * (q : ℝ) * (N : ℝ) ^ (σ₁ - 1) := by
          push_cast; field_simp [hN_pos.ne']
  rw [hshell_eq, hsplit_prime_np] at hhm
  have hpow_pos : 0 < (N : ℝ) ^ (σ₁ - 1) := Real.rpow_pos_of_pos hN_pos _
  have hC_expand : C_big * (N : ℝ) ^ (σ₁ - 1) =
      2 * C * (N : ℝ) ^ (σ₁ - 1) +
        (1 + 4 * (q : ℝ) ^ (2 : ℝ) / δ ^ 2) * (N : ℝ) ^ (σ₁ - 1) +
        4 * (q : ℝ) * (N : ℝ) ^ (σ₁ - 1) +
        (N : ℝ) ^ (σ₁ - 1) := by
    dsimp [C_big, C_err]; ring
  linarith

/-- **Vacuity-Immune Asymptotic Split-Prime CM-Shtuka Shell Family**:
Encapsulates the exact arithmetic output of an off-line zero of `ζ_ℚ(i)(s) = ζ(s) β(s)`:
there exists a uniform sub-`√X` exponent slack `ε ∈ (0, 1 / 2)` such that for **every** CM prime
norm threshold `q₀ : ℕ` and **every** target amplified surplus `R₀ : ℝ`, there exist a pure
split-prime (`p % 4 = 1`) calibrated CM shell `W : ScaleCalibratedCMShtukaWindow` and a CM power
level `u ≥ 1` (`m = W.q ^ u`) satisfying:
1. `q₀ ≤ W.q` (arbitrarily large split CM prime norm `q = N(α)`);
2. `((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε)` (sub-`√X` multiplicity scale, forcing
   `W.scaleX ≥ q₀^2 → ∞`, `(W.q ^ u)^2 ≤ W.scaleX < p` for all `p ∈ W.primes`, and vanishing
   amplified surplus `q^u · margin → 0` under GRH);
3. `∀ p ∈ W.primes, W.q ^ u < p`;
4. `R₀ ≤ ((W.q ^ u : ℕ) : ℝ) * W.margin` (arbitrarily large multiplicity-amplified prime surplus). -/
def AsymptoticSplitCMShellFamily : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
    ∀ (q₀ : ℕ) (R₀ : ℝ),
      ∃ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
        1 ≤ u ∧
        q₀ ≤ W.q ∧
        ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) ∧
        (∀ p ∈ W.primes, W.q ^ u < p) ∧
        R₀ ≤ ((W.q ^ u : ℕ) : ℝ) * W.margin

/-- **Unconditional Off-Line Zero `⟹` `AsymptoticSplitCMShellFamily` Theorem**:
Any right-half-strip zero `ρ₀` (`1 / 2 < Re ρ₀ < 1`) of `intrinsicGaussianDedekindZeta` forces
`AsymptoticSplitCMShellFamily`. -/
theorem offLineZero_forces_asymptotic_splitPrime_cmShell_family
    {ρ₀ : ℂ} (hhalf : 1 / 2 < ρ₀.re) (hone : ρ₀.re < 1)
    (hzero : intrinsicGaussianDedekindZeta ρ₀ = 0) :
    AsymptoticSplitCMShellFamily := by
  let σ₁ : ℝ := (1 / 2 + ρ₀.re) / 2
  have hσ₁_low : 1 / 2 < σ₁ := by dsimp [σ₁]; linarith
  have hσ₁_high : σ₁ < ρ₀.re := by dsimp [σ₁]; linarith
  let ε : ℝ := (σ₁ - 1 / 2) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_lt_quarter : ε < 1 / 4 := by dsimp [ε, σ₁]; linarith
  refine ⟨ε, hε_pos, by linarith, ?_⟩
  intro q₀ R₀
  obtain ⟨α, q, hq_max, hq_prime, hq_mod4, hα_norm⟩ :=
    exists_split_gaussianPrime_ge (max q₀ 5)
  have hq₀_le : q₀ ≤ q := (le_max_left q₀ 5).trans hq_max
  have hq_ge5 : 5 ≤ q := (le_max_right q₀ 5).trans hq_max
  have hq_ge2 : 2 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
  let R_pos : ℝ := max R₀ 1
  have hR_pos : 0 < R_pos := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  let C_req : ℝ := 2 * (q : ℝ) * R_pos
  obtain ⟨N, hN_q8, hN2, hexcess⟩ := offLineZero_forces_positive_splitPrime_qShell_excess
    hone hzero hq_ge2 hσ₁_low hσ₁_high C_req (by dsimp [C_req]; positivity) (q ^ 8)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  -- Choose `M = ⌊N^(1/2 - ε)⌋₊` and `u = Nat.log q M`
  have hpow_ge_q2 : ((q ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 2 - ε) := by
    have hq8_le_N : ((q : ℝ) ^ (8 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN_q8
    have h14 : ((q : ℝ) ^ (2 : ℕ)) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hpow4 : ((q : ℝ) ^ (2 : ℕ)) = (((q : ℝ) ^ (8 : ℕ))) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
        norm_num
      rw [hpow4]
      exact Real.rpow_le_rpow (by positivity) hq8_le_N (by norm_num)
    have hexp_ge : (1 / 4 : ℝ) ≤ 1 / 2 - ε := by linarith
    have hcast_q2 : ((q ^ 2 : ℕ) : ℝ) = (q : ℝ) ^ (2 : ℕ) := Nat.cast_pow q 2
    rw [hcast_q2]
    exact h14.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp_ge)
  let M : ℕ := ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊
  have hq2_le_M : q ^ 2 ≤ M := Nat.le_floor hpow_ge_q2
  have hq_le_M : q ≤ M := by
    have : q * 1 ≤ q * q := Nat.mul_le_mul_left q (by omega)
    rw [sq] at hq2_le_M; omega
  have hM_ne0 : M ≠ 0 := by omega
  let u : ℕ := Nat.log q M
  have hu_ge1 : 1 ≤ u :=
    Nat.le_log_of_pow_le hq_prime.one_lt (by simpa only [pow_one] using hq_le_M)
  have hqu_le_M : q ^ u ≤ M := Nat.pow_log_le_self q hM_ne0
  have hqu_le_rpow : ((q ^ u : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 2 - ε) :=
    (by exact_mod_cast hqu_le_M : ((q ^ u : ℕ) : ℝ) ≤ (M : ℝ)).trans
      (Nat.floor_le (Real.rpow_nonneg hN_pos.le _))
  have hqu_le_N : q ^ u ≤ N := by
    have hr : ((q ^ u : ℕ) : ℝ) ≤ (N : ℝ) := by
      calc ((q ^ u : ℕ) : ℝ)
          ≤ (N : ℝ) ^ (1 / 2 - ε) := hqu_le_rpow
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast hr
  have hqu_lower : (N : ℝ) ^ (1 / 2 - ε) / (2 * (q : ℝ)) ≤ ((q ^ u : ℕ) : ℝ) := by
    have hlt_M1 : (N : ℝ) ^ (1 / 2 - ε) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hM_lt_qu1 : M < q ^ (u + 1) := Nat.lt_pow_succ_log_self hq_prime.one_lt M
    have hM_le_q_qu : (M : ℝ) ≤ (q : ℝ) * ((q ^ u : ℕ) : ℝ) := by
      have h1 : (M : ℝ) ≤ ((q ^ (u + 1) : ℕ) : ℝ) := by exact_mod_cast hM_lt_qu1.le
      rwa [pow_succ', Nat.cast_mul] at h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  let P_shell : Finset ℕ := (Finset.Ioc N (q * N)).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  let marg : ℝ :=
    (∑ p ∈ P_shell, dworkSecondGhostSlope p * Real.log (p : ℝ)) - Real.log (q : ℝ) / 2
  have hmarg_gt : C_req * (N : ℝ) ^ (σ₁ - 1) < marg := by
    dsimp [marg, P_shell]; linarith
  have hmarg_pos : 0 < marg :=
    lt_of_le_of_lt (mul_nonneg (by dsimp [C_req]; positivity) (Real.rpow_nonneg hN_pos.le _)) hmarg_gt
  have hq_le_N : q ≤ N := by
    have hq1_le : q ^ 1 ≤ q ^ 8 := Nat.pow_le_pow_right hq_prime.pos (by decide)
    simpa using hq1_le.trans hN_q8
  let W : ScaleCalibratedCMShtukaWindow := {
    cmEndo := α
    q := q
    q_prime := hq_prime
    q_mod_four := hq_mod4
    cmEndo_norm := hα_norm
    primes := P_shell
    primes_split_gt := by
      intro p hp
      simp only [P_shell, Finset.mem_filter, Finset.mem_Ioc] at hp
      exact ⟨hp.2.1, hp.2.2, lt_of_le_of_lt hq_le_N hp.1.1⟩
    margin := marg
    margin_pos := hmarg_pos
    dworkWeightedSum_ge := by dsimp [marg]; linarith
    scaleX := (N : ℝ)
    scaleX_ge_one := hN_ge1
    primes_in_shell := by
      intro p hp
      simp only [P_shell, Finset.mem_filter, Finset.mem_Ioc] at hp
      exact ⟨by exact_mod_cast hp.1.1, by rw [← Nat.cast_mul]; exact_mod_cast hp.1.2⟩
  }
  refine ⟨W, u, hu_ge1, hq₀_le, hqu_le_rpow, ?_, ?_⟩
  · intro p hp
    simp only [W, P_shell, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact lt_of_le_of_lt hqu_le_N hp.1.1
  · have hexp_sum : (1 / 2 - ε) + (σ₁ - 1) = ε := by dsimp [ε]; ring
    have hNε_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN_ge1 hε_pos.le
    calc R₀
        ≤ R_pos := le_max_left R₀ 1
      _ = ((1 / (2 * (q : ℝ))) * C_req) * 1 := by
          dsimp [C_req]; field_simp [hq_pos.ne']
      _ ≤ ((1 / (2 * (q : ℝ))) * C_req) * (N : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left hNε_ge1 (by dsimp [C_req]; positivity)
      _ = ((N : ℝ) ^ (1 / 2 - ε) / (2 * (q : ℝ))) * (C_req * (N : ℝ) ^ (σ₁ - 1)) := by
          have hrpow : (N : ℝ) ^ ε = (N : ℝ) ^ (1 / 2 - ε) * (N : ℝ) ^ (σ₁ - 1) := by
            rw [← Real.rpow_add hN_pos, hexp_sum]
          rw [hrpow]; ring
      _ ≤ ((q ^ u : ℕ) : ℝ) * marg :=
          mul_le_mul hqu_lower hmarg_gt.le (by dsimp [C_req]; positivity) (Nat.cast_nonneg _)

/-- **Unconditional Discharge of Input 1 for Coupled Dedekind `ζ_ℚ(i)` (`ζ`-RH ∧ `β`-GRH)**:
`¬(RiemannHypothesis ∧ IntrinsicBetaCompletedRH)` unconditionally forces
`AsymptoticSplitCMShellFamily` (with zero smoothing, zero contour-shifting, and zero probability). -/
theorem not_RH_forces_asymptotic_splitPrime_cmShell_family
    (hnot : ¬(RiemannHypothesis ∧ IntrinsicBetaCompletedRH)) :
    AsymptoticSplitCMShellFamily := by
  have hnot_free : ¬IntrinsicGaussianDedekindRightStripFree :=
    mt intrinsicGaussianDedekindRightStripFree_iff.mp hnot
  unfold IntrinsicGaussianDedekindRightStripFree at hnot_free
  push_neg at hnot_free
  rcases hnot_free with ⟨ρ₀, hhalf, hone, hzero⟩
  exact offLineZero_forces_asymptotic_splitPrime_cmShell_family hhalf hone hzero

/-- **Unconditional Discharge of Input 1 for Standalone `IntrinsicBetaCompletedRH` (`β`-GRH Alone)**:
Because `riemannZeta` has no pole on `1 / 2 < Re s < 1`, any hypothetical off-line zero of `β(s)`
alone is automatically a strip zero of `ζ_ℚ(i)(s) = ζ(s) β(s)` and therefore unconditionally forces
the **pure split-prime (`p % 4 = 1`)** `AsymptoticSplitCMShellFamily` without class mixing. -/
theorem not_betaGRH_forces_asymptotic_splitPrime_cmShell_family
    (hnot : ¬IntrinsicBetaCompletedRH) :
    AsymptoticSplitCMShellFamily := by
  rw [intrinsicBetaCompletedRH_iff_rightStripFree] at hnot
  push_neg at hnot
  rcases hnot with ⟨ρ₀, hhalf, hone, hβ0⟩
  have hded0 : intrinsicGaussianDedekindZeta ρ₀ = 0 := by
    unfold intrinsicGaussianDedekindZeta
    rw [hβ0, mul_zero]
  exact offLineZero_forces_asymptotic_splitPrime_cmShell_family hhalf hone hded0

/-- **Unconditional Discharge of Input 1 for Standalone `RiemannHypothesis` (`ζ`-RH Alone)**:
Because `intrinsicBetaL` is entire, any hypothetical off-line zero of `ζ(s)` alone is automatically
a strip zero of `ζ_ℚ(i)(s) = ζ(s) β(s)` and therefore unconditionally forces
`AsymptoticSplitCMShellFamily`. -/
theorem not_zetaRH_forces_asymptotic_splitPrime_cmShell_family
    (hnot : ¬RiemannHypothesis) :
    AsymptoticSplitCMShellFamily := by
  rw [riemannHypothesis_iff_rightStripFree] at hnot
  push_neg at hnot
  rcases hnot with ⟨ρ₀, hhalf, hone, hζ0⟩
  have hded0 : intrinsicGaussianDedekindZeta ρ₀ = 0 := by
    unfold intrinsicGaussianDedekindZeta
    rw [hζ0, zero_mul]
  exact offLineZero_forces_asymptotic_splitPrime_cmShell_family hhalf hone hded0

/-- Discrete Abel summation helper for `Θ_split`: for `1 ≤ A ≤ B`,
`∑_{A < p ≤ B, p prime, p ≡ 1 (4)} (2 log p) / p = ∑_{k = A + 1}^B (Θ_split(k) - Θ_split(k - 1)) / k`. -/
private lemma splitPrime_harmonic_shell_eq_theta_diff {A B : ℕ} (hA : 1 ≤ A) :
    (∑ p ∈ (Finset.Ioc A B).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
      2 * Real.log (p : ℝ) / (p : ℝ)) =
    ∑ k ∈ Finset.Ioc A B, (splitPrimeTheta k - splitPrimeTheta (k - 1)) / (k : ℝ) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := lt_of_le_of_lt hA (Finset.mem_Ioc.mp hk).1 |>.le
  have hsplit_Icc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot_mem : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
  have hstep : splitPrimeTheta k - splitPrimeTheta (k - 1) =
      if Nat.Prime k ∧ k % 4 = 1 then 2 * Real.log (k : ℝ) else 0 := by
    unfold splitPrimeTheta
    rw [hsplit_Icc, Finset.filter_insert]
    split_ifs with hkp
    · rw [Finset.sum_insert (fun hm => hnot_mem (Finset.mem_filter.mp hm).1)]
      ring
    · ring
  rw [hstep]
  split_ifs <;> simp

/-- **Formal Non-Vacuity / GRH-Compatibility Certificate for `AsymptoticSplitCMShellFamily`**:
Unlike `LogPrimeWindowExcess`, `AllOddScaleCalibratedCMShtukaWindow`, or a single fixed-`X`
`ScaleCalibratedCMShtukaWindow`, if split primes satisfy GRH-level square-root cancellation
`|splitPrimeTheta N - N| ≤ C_σ · N^σ` for every `σ ∈ (1 / 2, 1)`, then
`AsymptoticSplitCMShellFamily` is **provably false** (`¬AsymptoticSplitCMShellFamily`). -/
theorem splitPrime_subhalf_cancellation_refutes_asymptotic_cmShell_family
    (h_cancel : ∀ σ : ℝ, 1 / 2 < σ → σ < 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |splitPrimeTheta N - (N : ℝ)| ≤ C * (N : ℝ) ^ σ) :
    ¬AsymptoticSplitCMShellFamily := by
  -- Note: `unconditional_splitPrime_chebyshev_implies_RH h_cancel` already proves `RH ∧ β-GRH`,
  -- and we verify directly via Abel summation that every `(W, u)` with `1 ≤ u` and
  -- `q^u ≤ X^(1/2 - ε)` has `q^u * W.margin → 0 < 1` at large `q₀`!
  rintro ⟨ε, hε_pos, hε_lt_half, hfam⟩
  let σ : ℝ := 1 / 2 + ε / 2
  have hσ_low : 1 / 2 < σ := by dsimp [σ]; linarith
  have hσ_high : σ < 1 := by dsimp [σ]; linarith
  obtain ⟨C, hC_nn, N₀, hN₀_bound⟩ := h_cancel σ hσ_low hσ_high
  let η : ℝ := 1 - σ
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let K_const : ℝ := 2 * (1 + C + 2 * C / η)
  have hK_pos : 0 < K_const := by dsimp [K_const]; positivity
  -- Choose `q₀` large enough that `q₀ ≥ N₀ + 2` and `K_const * (q₀ : ℝ) ^ (-ε / 2) < 1`
  let q_bound_real : ℝ := max ((N₀ + 2 : ℕ) : ℝ) ((K_const + 1) ^ (2 / ε))
  let q₀ : ℕ := ⌊q_bound_real⌋₊ + 1
  obtain ⟨W, u, hu_ge1, hq₀_le, hqu_le, _, hR_le⟩ := hfam q₀ (1 : ℝ)
  have hq_gt_bound : q_bound_real < (W.q : ℝ) :=
    (Nat.lt_floor_add_one q_bound_real).trans_le (by exact_mod_cast hq₀_le)
  have hX_ge1 : 1 ≤ W.scaleX := W.scaleX_ge_one
  have hX_pos : 0 < W.scaleX := zero_lt_one.trans_le hX_ge1
  have hq_le_qu : (W.q : ℝ) ≤ ((W.q ^ u : ℕ) : ℝ) := by
    have hpow_nat : W.q ≤ W.q ^ u := by
      simpa only [pow_one] using Nat.pow_le_pow_right W.q_prime.pos hu_ge1
    exact_mod_cast hpow_nat
  have hq_le_X : (W.q : ℝ) ≤ W.scaleX := by
    calc (W.q : ℝ)
        ≤ ((W.q ^ u : ℕ) : ℝ) := hq_le_qu
      _ ≤ W.scaleX ^ (1 / 2 - ε) := hqu_le
      _ ≤ W.scaleX ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
      _ = W.scaleX := Real.rpow_one _
  have hN₀2_lt_X : ((N₀ + 2 : ℕ) : ℝ) < W.scaleX :=
    (le_max_left _ _).trans_lt (hq_gt_bound.trans_le hq_le_X)
  let A : ℕ := ⌊W.scaleX⌋₊
  let B : ℕ := ⌊(W.q : ℝ) * W.scaleX⌋₊
  have hA_ge_N₀2 : N₀ + 2 ≤ A := Nat.le_floor hN₀2_lt_X.le
  have hA_ge_N₀ : N₀ ≤ A := by omega
  have hA_ge2 : 2 ≤ A := by omega
  have hA_ge1 : 1 ≤ A := by omega
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_ge1
  have hq_pos : (0 : ℝ) < (W.q : ℝ) := by exact_mod_cast W.q_prime.pos
  have hA_le_B : A ≤ B := by
    have hq1_R : (1 : ℝ) ≤ (W.q : ℝ) := by exact_mod_cast W.q_prime.one_lt.le
    exact Nat.floor_mono (by nlinarith)
  -- Upper bound `W.primes` Dwork sum by `(1 / 2) * ∑_{A < p ≤ B, p ≡ 1 (4)} (2 log p) / p`
  have hprimes_sub : W.primes ⊆ (Finset.Ioc A B).filter (fun p => Nat.Prime p ∧ p % 4 = 1) := by
    intro p hp
    rcases W.primes_split_gt p hp with ⟨hp_pr, hp_m4, _⟩
    rcases W.primes_in_shell p hp with ⟨hgtX, hle_qX⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp_pr, hp_m4⟩
    · have h1 : (A : ℝ) < (p : ℝ) := (Nat.floor_le hX_pos.le).trans_lt hgtX
      exact_mod_cast h1
    · exact Nat.le_floor hle_qX
  have hdwork_le_harmonic :
      ∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ) ≤
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Ioc A B,
          (splitPrimeTheta k - splitPrimeTheta (k - 1)) / (k : ℝ) := by
    rw [← splitPrime_harmonic_shell_eq_theta_diff hA_ge1, Finset.mul_sum]
    refine (Finset.sum_le_sum fun p hp => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hprimes_sub fun p _ _ => by positivity)
    rcases W.primes_split_gt p hp with ⟨hp_pr, _, _⟩
    have hd_lt := (dwork_artinHasse_second_ghost_slope hp_pr.two_le).1.2
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_pr.one_lt)
    have h1 : dworkSecondGhostSlope p * Real.log (p : ℝ) ≤ (1 / (p : ℝ)) * Real.log (p : ℝ) :=
      mul_le_mul_of_nonneg_right hd_lt.le hlog_pos.le
    linarith [show (1 / (p : ℝ)) * Real.log (p : ℝ) =
      (1 / 2 : ℝ) * (2 * Real.log (p : ℝ) / (p : ℝ)) by ring]
  -- Discrete Abel summation of `∑_{k ∈ Ioc A B} (1 + E(k) - E(k - 1)) / k` where `E(k) = Θ_split(k) - k`
  let E : ℕ → ℝ := fun k => splitPrimeTheta k - (k : ℝ)
  have habel_bound :
      (∑ k ∈ Finset.Ioc A B, (splitPrimeTheta k - splitPrimeTheta (k - 1)) / (k : ℝ)) ≤
        Real.log (W.q : ℝ) + (1 + 2 * C + 4 * C / η) * (A : ℝ) ^ (-η) := by
    rcases eq_or_lt_of_le hA_le_B with hAB | hA_lt_B
    · rw [hAB]
      simp only [Finset.Ioc_self, Finset.sum_empty]
      have hlogq_nn : 0 ≤ Real.log (W.q : ℝ) :=
        Real.log_nonneg (by exact_mod_cast W.q_prime.one_lt.le)
      have herr_nn : 0 ≤ (1 + 2 * C + 4 * C / η) * (B : ℝ) ^ (-η) := by positivity
      linarith only [hlogq_nn, herr_nn]
    · -- Split `(Θ_split(k) - Θ_split(k - 1)) / k = 1 / k + (E(k) - E(k - 1)) / k`
      have hrewrite :
          (∑ k ∈ Finset.Ioc A B, (splitPrimeTheta k - splitPrimeTheta (k - 1)) / (k : ℝ)) =
          (∑ k ∈ Finset.Ioc A B, 1 / (k : ℝ)) +
            ∑ k ∈ Finset.Ioc A B, (E k - E (k - 1)) / (k : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
        have hsub1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
        dsimp [E]; rw [hsub1]; ring
      -- Bound `∑_{k ∈ Ioc A B} 1 / k ≤ log (W.q) + A^(-η)`
      have hharm_le : (∑ k ∈ Finset.Ioc A B, 1 / (k : ℝ)) ≤ Real.log (W.q : ℝ) + (A : ℝ) ^ (-η) := by
        have hterm_log : ∀ k ∈ Finset.Ioc A B,
            1 / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
          intro k hk
          have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
          have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
          have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < k - 1)
          have hlog_ratio := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
          rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog_ratio
          have hcast_sub : ((k - 1 : ℕ) : ℝ) / (k : ℝ) - 1 = -(1 / (k : ℝ)) := by
            rw [Nat.cast_sub (by omega : 1 ≤ k)]; field_simp [hk_pos.ne']; ring
          linarith
        have htele_log :
            (∑ k ∈ Finset.Ioc A B, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ))) =
            Real.log (B : ℝ) - Real.log (A : ℝ) := by
          have hIco : Finset.Ioc A B = (Finset.Ico A B).image (· + 1) := by
            ext m
            simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_Ico]
            constructor
            · intro hm; refine ⟨m - 1, ⟨by omega, by omega⟩, by omega⟩
            · rintro ⟨j, hj, rfl⟩; omega
          rw [hIco, Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
          simp only [Nat.add_sub_cancel]
          exact Finset.sum_Ico_sub (fun j : ℕ => Real.log (j : ℝ)) hA_lt_B.le
        have hB_le_qX : (B : ℝ) ≤ (W.q : ℝ) * W.scaleX :=
          Nat.floor_le (by positivity)
        have hB_pos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le hA_pos (by exact_mod_cast hA_lt_B.le)
        have hlog_BA : Real.log (B : ℝ) - Real.log (A : ℝ) ≤ Real.log (W.q : ℝ) + 1 / (A : ℝ) := by
          have h1 : Real.log (B : ℝ) ≤ Real.log ((W.q : ℝ) * W.scaleX) :=
            Real.log_le_log hB_pos hB_le_qX
          rw [Real.log_mul hq_pos.ne' hX_pos.ne'] at h1
          have h2 : Real.log W.scaleX - Real.log (A : ℝ) ≤ 1 / (A : ℝ) := by
            rw [← Real.log_div hX_pos.ne' hA_pos.ne']
            have h3 := Real.log_le_sub_one_of_pos (div_pos hX_pos hA_pos)
            have hX_lt : W.scaleX ≤ (A : ℝ) + 1 := (Nat.lt_floor_add_one W.scaleX).le
            have h4 : W.scaleX / (A : ℝ) - 1 ≤ 1 / (A : ℝ) := by
              rw [div_sub_one hA_pos.ne', div_le_div_iff_of_pos_right hA_pos]; linarith
            exact h3.trans h4
          linarith
        have hinv_le_eta : 1 / (A : ℝ) ≤ (A : ℝ) ^ (-η) := by
          rw [one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hA_ge1) (by dsimp [η]; linarith)
        calc ∑ k ∈ Finset.Ioc A B, 1 / (k : ℝ)
            ≤ ∑ k ∈ Finset.Ioc A B, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) :=
              Finset.sum_le_sum hterm_log
          _ = Real.log (B : ℝ) - Real.log (A : ℝ) := htele_log
          _ ≤ Real.log (W.q : ℝ) + 1 / (A : ℝ) := hlog_BA
          _ ≤ Real.log (W.q : ℝ) + (A : ℝ) ^ (-η) := by linarith
      -- Summation by parts on `∑_{k ∈ Ioc A B} (E k - E (k - 1)) / k`
      have hparts_id :
          (∑ k ∈ Finset.Ioc A B, (E k - E (k - 1)) / (k : ℝ)) =
          E B / (B : ℝ) - E A / ((A + 1 : ℕ) : ℝ) +
            ∑ k ∈ Finset.Ico (A + 1) B, E k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
        have hIoc_eq : Finset.Ioc A B = Finset.Ico (A + 1) (B + 1) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
        rw [hIoc_eq]
        have hsplit1 :
            (∑ k ∈ Finset.Ico (A + 1) (B + 1), (E k - E (k - 1)) / (k : ℝ)) =
            (∑ k ∈ Finset.Ico (A + 1) (B + 1), E k / (k : ℝ)) -
              ∑ k ∈ Finset.Ico (A + 1) (B + 1), E (k - 1) / (k : ℝ) := by
          simp_rw [sub_div]; exact Finset.sum_sub_distrib _ _
        have hshift2 :
            (∑ k ∈ Finset.Ico (A + 1) (B + 1), E (k - 1) / (k : ℝ)) =
            ∑ j ∈ Finset.Ico A B, E j / ((j + 1 : ℕ) : ℝ) := by
          have himg : Finset.Ico (A + 1) (B + 1) = (Finset.Ico A B).image (· + 1) := by
            ext m
            simp only [Finset.mem_Ico, Finset.mem_image]
            constructor
            · intro hm; refine ⟨m - 1, ⟨by omega, by omega⟩, by omega⟩
            · rintro ⟨j, hj, rfl⟩; omega
          rw [himg, Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
          simp only [Nat.add_sub_cancel]
        rw [hsplit1, hshift2, Finset.sum_Ico_succ_top (by omega : A + 1 ≤ B),
          Finset.sum_eq_sum_Ico_succ_bot hA_lt_B]
        have hcomb :
            (∑ k ∈ Finset.Ico (A + 1) B, E k / (k : ℝ)) -
              (∑ k ∈ Finset.Ico (A + 1) B, E k / ((k + 1 : ℕ) : ℝ)) =
            ∑ k ∈ Finset.Ico (A + 1) B, E k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        linarith
      -- Bound the three parts independently of `W.q` and `B`
      have hEB : |E B / (B : ℝ)| ≤ C * (A : ℝ) ^ (-η) := by
        have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (hA_ge1.trans hA_lt_B.le)
        have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
        rw [abs_div, abs_of_pos hB_pos]
        calc |E B| / (B : ℝ)
            ≤ (C * (B : ℝ) ^ σ) / (B : ℝ) :=
              div_le_div_of_nonneg_right (hN₀_bound B (hA_ge_N₀.trans hA_lt_B.le)) hB_pos.le
          _ = C * ((B : ℝ) ^ σ * (B : ℝ) ^ (-1 : ℝ)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one]; ring
          _ = C * (B : ℝ) ^ (-η) := by
              rw [← Real.rpow_add hB_pos]; congr 2; dsimp [η]; ring
          _ ≤ C * (A : ℝ) ^ (-η) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hA_pos (by exact_mod_cast hA_lt_B.le)
                  (by linarith)) hC_nn
      have hEA : |E A / ((A + 1 : ℕ) : ℝ)| ≤ C * (A : ℝ) ^ (-η) := by
        have hA1_pos : (0 : ℝ) < ((A + 1 : ℕ) : ℝ) := by positivity
        rw [abs_div, abs_of_pos hA1_pos]
        calc |E A| / ((A + 1 : ℕ) : ℝ)
            ≤ |E A| / (A : ℝ) :=
              div_le_div_of_nonneg_left (abs_nonneg _) hA_pos (by exact_mod_cast Nat.le_succ A)
          _ ≤ (C * (A : ℝ) ^ σ) / (A : ℝ) :=
              div_le_div_of_nonneg_right (hN₀_bound A hA_ge_N₀) hA_pos.le
          _ = C * (A : ℝ) ^ (-η) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hA_pos]
              congr 2; dsimp [η]; ring
      have hsum_mid :
          |∑ k ∈ Finset.Ico (A + 1) B, E k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| ≤
            (4 * C / η) * (A : ℝ) ^ (-η) := by
        have hterm_mvt : ∀ k ∈ Finset.Ico (A + 1) B,
            |E k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| ≤
              (4 * C / η) * ((k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η)) := by
          intro k hk
          have hk_ge_A1 : A + 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hk_ge1 : 1 ≤ k := by omega
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hdiff_pos : 0 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le hk_pos (by exact_mod_cast Nat.le_succ k))
          have hdiff_eq : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
              1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
            rw [Nat.cast_add, Nat.cast_one]
            field_simp [hk_pos.ne', (show (k : ℝ) + 1 ≠ 0 by positivity)]
            ring
          -- Mean Value Theorem on `x ↦ x ^ (-η)` over `[k, k + 1]`
          have hk_lt_k1 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
          have hcont_mvt : ContinuousOn (fun x : ℝ => x ^ (-η))
              (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
            intro x hx
            exact (Real.continuousAt_rpow_const x (-η)
              (Or.inl (lt_of_lt_of_le hk_pos hx.1).ne')).continuousWithinAt
          have hderiv_mvt : ∀ x ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
              HasDerivAt (fun y : ℝ => y ^ (-η)) ((-η) * x ^ (-η - 1)) x := by
            intro x hx
            exact Real.hasDerivAt_rpow_const (Or.inl (hk_pos.trans hx.1).ne')
          obtain ⟨c, hc_mem, hc_eq⟩ :=
            exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ (-η))
              (fun x : ℝ => (-η) * x ^ (-η - 1)) hk_lt_k1 hcont_mvt hderiv_mvt
          have hsub_k1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
          rw [hsub_k1, div_one] at hc_eq
          have hmvt_low : η * ((k + 1 : ℕ) : ℝ) ^ (-η - 1) ≤
              (k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η) := by
            have hc_pos : 0 < c := hk_pos.trans hc_mem.1
            have hc_mono : ((k + 1 : ℕ) : ℝ) ^ (-η - 1) ≤ c ^ (-η - 1) :=
              Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le (by linarith)
            have hmul := mul_le_mul_of_nonneg_left hc_mono hη_pos.le
            linarith
          have hk1_le_2k : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
            have hk_ge1_R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
            push_cast; linarith
          have hstep_dom : (k : ℝ) ^ σ / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤
              (4 / η) * ((k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η)) := by
            have h1 : (k : ℝ) ^ σ / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) =
                (k : ℝ) ^ (-η) / ((k + 1 : ℕ) : ℝ) := by
              have hsplit : (k : ℝ) ^ σ = (k : ℝ) ^ (-η) * (k : ℝ) ^ (1 : ℝ) := by
                rw [← Real.rpow_add hk_pos]; congr 1; dsimp [η]; ring
              rw [hsplit, Real.rpow_one]; field_simp [hk_pos.ne', hk1_pos.ne']
            have h2 : (k : ℝ) ^ (-η) ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ (-η) := by
              have hb : (2 * (k : ℝ)) ^ (-η) ≤ ((k + 1 : ℕ) : ℝ) ^ (-η) :=
                Real.rpow_le_rpow_of_nonpos hk1_pos hk1_le_2k (by linarith)
              rw [Real.mul_rpow zero_le_two hk_pos.le] at hb
              have h2pow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-η) := by
                have hmono : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-η) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [η, σ]; linarith)
                rw [Real.rpow_neg_one] at hmono
                norm_num at hmono
                exact hmono
              have hk_pow_nn : 0 ≤ (k : ℝ) ^ (-η) := Real.rpow_nonneg hk_pos.le (-η)
              have hmul2 : (1 / 2 : ℝ) * (k : ℝ) ^ (-η) ≤ (2 : ℝ) ^ (-η) * (k : ℝ) ^ (-η) :=
                mul_le_mul_of_nonneg_right h2pow hk_pow_nn
              linarith only [hb, hmul2, hk_pow_nn]
            have h3 : 4 * ((k + 1 : ℕ) : ℝ) ^ (-η) / ((k + 1 : ℕ) : ℝ) =
                4 * ((k + 1 : ℕ) : ℝ) ^ (-η - 1) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hk1_pos,
                ← sub_eq_add_neg]
            have h4 : 4 * ((k + 1 : ℕ) : ℝ) ^ (-η - 1) ≤
                (4 / η) * ((k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η)) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hη_pos]
              linarith only [hmvt_low]
            calc (k : ℝ) ^ σ / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))
                = (k : ℝ) ^ (-η) / ((k + 1 : ℕ) : ℝ) := h1
              _ ≤ (4 * ((k + 1 : ℕ) : ℝ) ^ (-η)) / ((k + 1 : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_right h2 hk1_pos.le
              _ = 4 * ((k + 1 : ℕ) : ℝ) ^ (-η - 1) := h3
              _ ≤ (4 / η) * ((k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η)) := h4
          rw [abs_mul, abs_of_nonneg hdiff_pos, hdiff_eq]
          calc |E k| * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)))
              ≤ (C * (k : ℝ) ^ σ) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_right (hN₀_bound k (by omega)) (by positivity)
            _ = C * ((k : ℝ) ^ σ / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) := by ring
            _ ≤ C * ((4 / η) * ((k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η))) :=
                mul_le_mul_of_nonneg_left hstep_dom hC_nn
            _ = (4 * C / η) * ((k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η)) := by ring
        have htele_eta :
            (∑ k ∈ Finset.Ico (A + 1) B, ((k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η))) =
            ((A + 1 : ℕ) : ℝ) ^ (-η) - (B : ℝ) ^ (-η) := by
          have hneg := Finset.sum_Ico_sub (fun k : ℕ => -((k : ℝ) ^ (-η))) (by omega : A + 1 ≤ B)
          linarith [show (∑ k ∈ Finset.Ico (A + 1) B, (-(((k + 1 : ℕ) : ℝ) ^ (-η)) - -((k : ℝ) ^ (-η)))) =
            ∑ k ∈ Finset.Ico (A + 1) B, ((k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η)) from
              Finset.sum_congr rfl fun _ _ => by ring]
        calc |∑ k ∈ Finset.Ico (A + 1) B, E k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))|
            ≤ ∑ k ∈ Finset.Ico (A + 1) B, |E k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Ico (A + 1) B,
                (4 * C / η) * ((k : ℝ) ^ (-η) - ((k + 1 : ℕ) : ℝ) ^ (-η)) :=
              Finset.sum_le_sum hterm_mvt
          _ = (4 * C / η) * (((A + 1 : ℕ) : ℝ) ^ (-η) - (B : ℝ) ^ (-η)) := by
              rw [← Finset.mul_sum, htele_eta]
          _ ≤ (4 * C / η) * (A : ℝ) ^ (-η) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hB_nn : 0 ≤ (B : ℝ) ^ (-η) := Real.rpow_nonneg (Nat.cast_nonneg B) _
              have hA1_le : ((A + 1 : ℕ) : ℝ) ^ (-η) ≤ (A : ℝ) ^ (-η) :=
                Real.rpow_le_rpow_of_nonpos hA_pos (by exact_mod_cast Nat.le_succ A) (by linarith)
              linarith
      rw [hrewrite, hparts_id]
      have h1 := le_abs_self (E B / (B : ℝ))
      have h2 := neg_le_abs (E A / ((A + 1 : ℕ) : ℝ))
      have h3 := le_abs_self (∑ k ∈ Finset.Ico (A + 1) B, E k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)))
      have hcomb_err :
          C * (A : ℝ) ^ (-η) + C * (A : ℝ) ^ (-η) + (4 * C / η) * (A : ℝ) ^ (-η) =
            (2 * C + 4 * C / η) * (A : ℝ) ^ (-η) := by ring
      linarith only [hharm_le, hEB, hEA, hsum_mid, h1, h2, h3, hcomb_err]
  -- Deduce `W.margin ≤ K_const * W.scaleX ^ (-η)` and contradict `1 ≤ q^u * W.margin`
  have hA_eta_le : (A : ℝ) ^ (-η) ≤ 2 * W.scaleX ^ (-η) := by
    have hhalf_X : W.scaleX / 2 ≤ (A : ℝ) := by
      have hlt := Nat.lt_floor_add_one W.scaleX
      have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge2
      dsimp [A] at *; linarith only [hlt, hA2]
    have h2_eta_le : (2 : ℝ) ^ η ≤ 2 := by
      have hle1 : (2 : ℝ) ^ η ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [η, σ]; linarith)
      rwa [Real.rpow_one] at hle1
    calc (A : ℝ) ^ (-η)
        ≤ (W.scaleX / 2) ^ (-η) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hhalf_X (by linarith only [hη_pos])
      _ = (2 : ℝ) ^ η * W.scaleX ^ (-η) := by
          rw [div_eq_mul_inv, Real.mul_rpow hX_pos.le (by norm_num),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
      _ ≤ 2 * W.scaleX ^ (-η) :=
          mul_le_mul_of_nonneg_right h2_eta_le (Real.rpow_nonneg hX_pos.le _)
  have hmargin_le : W.margin ≤ K_const * W.scaleX ^ (-η) := by
    have hW := W.dworkWeightedSum_ge
    have hhalf_abel : (1 / 2 : ℝ) *
        (∑ k ∈ Finset.Ioc A B, (splitPrimeTheta k - splitPrimeTheta (k - 1)) / (k : ℝ)) ≤
        Real.log (W.q : ℝ) / 2 + (1 / 2 : ℝ) * (1 + 2 * C + 4 * C / η) * (A : ℝ) ^ (-η) := by
      linarith only [habel_bound]
    have h1 : W.margin ≤ (1 / 2 : ℝ) * (1 + 2 * C + 4 * C / η) * (A : ℝ) ^ (-η) := by
      linarith only [hW, hdwork_le_harmonic, hhalf_abel]
    calc W.margin
        ≤ (1 / 2 : ℝ) * (1 + 2 * C + 4 * C / η) * (2 * W.scaleX ^ (-η)) :=
          h1.trans (mul_le_mul_of_nonneg_left hA_eta_le (by positivity))
      _ = ((1 / 2 : ℝ) * (1 + 2 * C + 4 * C / η) * 2) * W.scaleX ^ (-η) := by ring
      _ ≤ K_const * W.scaleX ^ (-η) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX_pos.le _)
          have hring : (1 / 2 : ℝ) * (1 + 2 * C + 4 * C / η) * 2 = K_const - 1 := by
            dsimp [K_const]; ring
          linarith only [hring]
  have hprod_le : ((W.q ^ u : ℕ) : ℝ) * W.margin ≤ K_const * W.scaleX ^ (-(ε / 2)) := by
    calc ((W.q ^ u : ℕ) : ℝ) * W.margin
        ≤ W.scaleX ^ (1 / 2 - ε) * (K_const * W.scaleX ^ (-η)) :=
          mul_le_mul hqu_le hmargin_le W.margin_pos.le (Real.rpow_nonneg hX_pos.le _)
      _ = K_const * (W.scaleX ^ (1 / 2 - ε) * W.scaleX ^ (-η)) := by ring
      _ = K_const * W.scaleX ^ (-(ε / 2)) := by
          rw [← Real.rpow_add hX_pos]; congr 2; dsimp [η, σ]; ring
  have hK1_lt_Xpow : K_const + 1 < W.scaleX ^ (ε / 2) := by
    have h1 : (K_const + 1) ^ (2 / ε) < W.scaleX :=
      (le_max_right _ _).trans_lt (hq_gt_bound.trans_le hq_le_X)
    have hpow := Real.rpow_lt_rpow (by positivity) h1 (by positivity : 0 < ε / 2)
    rw [← Real.rpow_mul (by positivity)] at hpow
    have hcancel : (2 / ε) * (ε / 2) = 1 := by field_simp [hε_pos.ne']
    rwa [hcancel, Real.rpow_one] at hpow
  have hprod_lt_one : K_const * W.scaleX ^ (-(ε / 2)) < 1 := by
    rw [Real.rpow_neg hX_pos.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hX_pos _)]
    linarith only [hK1_lt_Xpow]
  linarith only [hR_le, hprod_le, hprod_lt_one]

/-! ## Section 4. Native Arakelov Local-Detector Gram-Covolume Slope Bound & Single-Hypothesis Reducers -/

private lemma norm_natAbs_gaussianInt_natCast_pow (p n : ℕ) :
    (Zsqrtd.norm ((p : GaussianInt) ^ n)).natAbs = p ^ (2 * n) := by
  induction n with
  | zero => simp [Zsqrtd.norm]
  | succ n ih =>
      rw [pow_succ, Zsqrtd.norm_mul, Int.natAbs_mul, ih]
      have hp : (Zsqrtd.norm (p : GaussianInt)).natAbs = p ^ 2 := by
        have h1 : Zsqrtd.norm (p : GaussianInt) = ((p ^ 2 : ℕ) : ℤ) := by
          change ((p : ℤ) : GaussianInt).re * ((p : ℤ) : GaussianInt).re -
            (-1) * ((p : ℤ) : GaussianInt).im * ((p : ℤ) : GaussianInt).im = ((p ^ 2 : ℕ) : ℤ)
          have hre : ((p : ℤ) : GaussianInt).re = (p : ℤ) := rfl
          have him : ((p : ℤ) : GaussianInt).im = 0 := rfl
          rw [hre, him]; push_cast; ring
        rw [h1, Int.natAbs_natCast]
      rw [hp, Nat.mul_add, mul_one, pow_add]

/-- **Native Arakelov Local-Detector Gram-Covolume Slope Inequality on `ℤ[i]^k`**:
Fix one global nonsingular Gaussian-integer evaluation matrix
`M : Matrix (Fin k) (Fin k) GaussianInt` (`M.det ≠ 0`) and let `M_ℂ = M.map GaussianInt.toComplex`.
1. *Archimedean Hermitian Gram covolume*:
   `((M_ℂ.conjTranspose * M_ℂ).det).re = ‖(M.det : ℂ)‖ ^ 2 > 0` and
   `(1 / 2) * Real.log ((M_ℂ.conjTranspose * M_ℂ).det).re = Real.log ‖(M.det : ℂ)‖`.
2. *Local `p`-adic detector slope sum*: For any finite set `S` of primes, if at each `p ∈ S` local
   Gaussian-integer basis-change detector matrices `L p, R p : Matrix (Fin k) (Fin k) GaussianInt`
   satisfy `Nat.Coprime p (L p).det.norm.natAbs`, `Nat.Coprime p (R p).det.norm.natAbs`, and
   `∀ i j : Fin k, (p : GaussianInt) ^ (e p i) ∣ ((L p) * M * (R p)) i j`, then:
   `∑ p ∈ S, (∑ i : Fin k, (e p i : ℝ)) * Real.log (p : ℝ) ≤ Real.log ‖(M.det : ℂ)‖`. -/
theorem arakelov_localDetector_gram_slope_bound {k : ℕ}
    (M : Matrix (Fin k) (Fin k) GaussianInt) (hM : M.det ≠ 0)
    (S : Finset ℕ) (hprimes : ∀ p ∈ S, Nat.Prime p)
    (L R : ℕ → Matrix (Fin k) (Fin k) GaussianInt)
    (e : ℕ → Fin k → ℕ)
    (hcopL : ∀ p ∈ S, Nat.Coprime p (Zsqrtd.norm (L p).det).natAbs)
    (hcopR : ∀ p ∈ S, Nat.Coprime p (Zsqrtd.norm (R p).det).natAbs)
    (hdetect : ∀ p ∈ S, ∀ i j : Fin k, (p : GaussianInt) ^ (e p i) ∣ ((L p) * M * (R p)) i j) :
    let M_C : Matrix (Fin k) (Fin k) ℂ := M.map GaussianInt.toComplex
    ((M_C.conjTranspose * M_C).det).re = ‖(M.det : ℂ)‖ ^ 2 ∧
      0 < ((M_C.conjTranspose * M_C).det).re ∧
      (1 / 2 : ℝ) * Real.log ((M_C.conjTranspose * M_C).det).re = Real.log ‖(M.det : ℂ)‖ ∧
      ∑ p ∈ S, (∑ i : Fin k, (e p i : ℝ)) * Real.log (p : ℝ) ≤ Real.log ‖(M.det : ℂ)‖ := by
  intro M_C
  have hM_det_C : M_C.det = (M.det : ℂ) :=
    (RingHom.map_det GaussianInt.toComplex M).symm
  have hgram_det : (M_C.conjTranspose * M_C).det = ((‖(M.det : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, hM_det_C]
    change (starRingEnd ℂ) (M.det : ℂ) * (M.det : ℂ) = _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm_Z_pos : 0 < Zsqrtd.norm M.det := by
    have hneq : Zsqrtd.norm M.det = M.det.re ^ 2 + M.det.im ^ 2 := by
      simp only [Zsqrtd.norm]; ring
    rw [hneq]
    by_contra hle
    have hre0 : M.det.re ^ 2 = 0 := by nlinarith [sq_nonneg M.det.re, sq_nonneg M.det.im]
    have him0 : M.det.im ^ 2 = 0 := by nlinarith [sq_nonneg M.det.re, sq_nonneg M.det.im]
    apply hM
    ext
    · exact eq_zero_of_pow_eq_zero hre0
    · exact eq_zero_of_pow_eq_zero him0
  have hnorm_C_sq : ‖(M.det : ℂ)‖ ^ 2 = (Zsqrtd.norm M.det : ℝ) := by
    have hneq : Zsqrtd.norm M.det = M.det.re ^ 2 + M.det.im ^ 2 := by
      simp only [Zsqrtd.norm]; ring
    rw [hneq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
    push_cast; ring
  have hgram_re : ((M_C.conjTranspose * M_C).det).re = ‖(M.det : ℂ)‖ ^ 2 := by
    rw [hgram_det, Complex.ofReal_re]
  have hgram_pos : 0 < ((M_C.conjTranspose * M_C).det).re := by
    rw [hgram_re, hnorm_C_sq]
    exact_mod_cast hnorm_Z_pos
  have hlog_gram :
      (1 / 2 : ℝ) * Real.log ((M_C.conjTranspose * M_C).det).re = Real.log ‖(M.det : ℂ)‖ := by
    rw [hgram_re, Real.log_pow]
    ring
  have hnatAbs_ne0 : (Zsqrtd.norm M.det).natAbs ≠ 0 :=
    (Int.natAbs_pos.mpr hnorm_Z_pos.ne').ne'
  -- At each `p ∈ S`, `2 * ∑_i e(p, i) ≤ padicValNat p (Zsqrtd.norm M.det).natAbs`
  have hval_ge : ∀ p ∈ S,
      2 * (∑ i : Fin k, e p i) ≤ padicValNat p (Zsqrtd.norm M.det).natAbs := by
    intro p hp
    have hp_prime : Nat.Prime p := hprimes p hp
    haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
    let Q : Matrix (Fin k) (Fin k) GaussianInt :=
      Matrix.of fun i j => Classical.choose (hdetect p hp i j)
    have hfac_mat : (L p) * M * (R p) =
        Matrix.diagonal (fun i : Fin k => (p : GaussianInt) ^ (e p i)) * Q := by
      apply Matrix.ext
      intro i j
      rw [Matrix.diagonal_mul]
      exact Classical.choose_spec (hdetect p hp i j)
    have hdet_fac := congrArg Matrix.det hfac_mat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_pow_eq_pow_sum] at hdet_fac
    have hnorm_fac := congrArg (fun z : GaussianInt => (Zsqrtd.norm z).natAbs) hdet_fac
    simp only [Zsqrtd.norm_mul, Int.natAbs_mul, norm_natAbs_gaussianInt_natCast_pow] at hnorm_fac
    have hdvd_prod : p ^ (2 * ∑ i : Fin k, e p i) ∣
        ((Zsqrtd.norm (L p).det).natAbs * (Zsqrtd.norm (R p).det).natAbs) *
          (Zsqrtd.norm M.det).natAbs := by
      refine ⟨(Zsqrtd.norm Q.det).natAbs, ?_⟩
      calc ((Zsqrtd.norm (L p).det).natAbs * (Zsqrtd.norm (R p).det).natAbs) *
              (Zsqrtd.norm M.det).natAbs
          = (Zsqrtd.norm (L p).det).natAbs * (Zsqrtd.norm M.det).natAbs *
              (Zsqrtd.norm (R p).det).natAbs := by ring
        _ = p ^ (2 * ∑ i : Fin k, e p i) * (Zsqrtd.norm Q.det).natAbs := hnorm_fac
    have hcop_pow : Nat.Coprime (p ^ (2 * ∑ i : Fin k, e p i))
        ((Zsqrtd.norm (L p).det).natAbs * (Zsqrtd.norm (R p).det).natAbs) :=
      ((hcopL p hp).mul_right (hcopR p hp)).pow_left _
    have hdvd_M : p ^ (2 * ∑ i : Fin k, e p i) ∣ (Zsqrtd.norm M.det).natAbs :=
      hcop_pow.dvd_of_dvd_mul_left hdvd_prod
    exact (padicValNat_dvd_iff_le hnatAbs_ne0).mp hdvd_M
  have hadelic := intrinsic_gaussianInt_valuation_sum_le_two_log_norm S hM hprimes
  have hsum_two :
      2 * (∑ p ∈ S, (∑ i : Fin k, (e p i : ℝ)) * Real.log (p : ℝ)) ≤
        ∑ p ∈ S, (padicValNat p (Zsqrtd.norm M.det).natAbs : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (hprimes p hp).one_lt.le)
    have hv : 2 * (∑ i : Fin k, (e p i : ℝ)) ≤ (padicValNat p (Zsqrtd.norm M.det).natAbs : ℝ) := by
      exact_mod_cast hval_ge p hp
    calc 2 * ((∑ i : Fin k, (e p i : ℝ)) * Real.log (p : ℝ))
        = (2 * ∑ i : Fin k, (e p i : ℝ)) * Real.log (p : ℝ) := by ring
      _ ≤ (padicValNat p (Zsqrtd.norm M.det).natAbs : ℝ) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hv hlog_nn
  refine ⟨hgram_re, hgram_pos, hlog_gram, ?_⟩
  linarith

/-- **Pure Matrix-Level Arakelov Local-Detector Witness on a Calibrated CM Shell `(W, m)`**:
Packages a global `k × k` nonsingular Gaussian-integer evaluation matrix `M` (`1 ≤ k`) together
with coprime-to-`p` local Gaussian-integer basis-change detectors `(L_p, R_p)` achieving average
row `p`-divisibility `≥ m * dworkSecondGhostSlope p` at every `p ∈ W.primes` and normalized
Gram log-covolume `≤ m * (log W.q) / 2 + overhead`. -/
structure ArakelovLocalDetectorWindowWitness (W : ScaleCalibratedCMShtukaWindow) (m : ℕ) where
  dim : ℕ
  dim_pos : 1 ≤ dim
  globalMatrix : Matrix (Fin dim) (Fin dim) GaussianInt
  det_ne_zero : globalMatrix.det ≠ 0
  leftDetector : ℕ → Matrix (Fin dim) (Fin dim) GaussianInt
  rightDetector : ℕ → Matrix (Fin dim) (Fin dim) GaussianInt
  rowExponent : ℕ → Fin dim → ℕ
  overhead : ℝ
  left_coprime : ∀ p ∈ W.primes, Nat.Coprime p (Zsqrtd.norm (leftDetector p).det).natAbs
  right_coprime : ∀ p ∈ W.primes, Nat.Coprime p (Zsqrtd.norm (rightDetector p).det).natAbs
  row_divisibility :
    ∀ p ∈ W.primes, ∀ i j : Fin dim,
      (p : GaussianInt) ^ (rowExponent p i) ∣
        ((leftDetector p) * globalMatrix * (rightDetector p)) i j
  slope_gain :
    ∀ p ∈ W.primes,
      (dim : ℝ) * (m : ℝ) * dworkSecondGhostSlope p ≤
        ∑ i : Fin dim, (rowExponent p i : ℝ)
  covolume_bound :
    Real.log ‖(globalMatrix.det : ℂ)‖ ≤
      (dim : ℝ) * ((m : ℝ) * (Real.log (W.q : ℝ) / 2) + overhead)

/-- **Arakelov Local-Detector Gram-Covolume Contradiction**:
Whenever `1 ≤ m` and `D : ArakelovLocalDetectorWindowWitness W m` satisfies
`D.overhead < (m : ℝ) * W.margin`, the product formula on `ℤ[i]^D.dim` yields `False`. -/
theorem arakelov_localDetector_window_contradiction
    (W : ScaleCalibratedCMShtukaWindow) {m : ℕ}
    (D : ArakelovLocalDetectorWindowWitness W m)
    (hover : D.overhead < (m : ℝ) * W.margin) : False := by
  have hprimes : ∀ p ∈ W.primes, Nat.Prime p := fun p hp => (W.primes_split_gt p hp).1
  have hgram := (arakelov_localDetector_gram_slope_bound D.globalMatrix D.det_ne_zero
    W.primes hprimes D.leftDetector D.rightDetector D.rowExponent
    D.left_coprime D.right_coprime D.row_divisibility).2.2.2
  have hk_pos : (0 : ℝ) < (D.dim : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one D.dim_pos)
  have hgain_sum :
      ((D.dim : ℝ) * (m : ℝ)) * (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) ≤
        ∑ p ∈ W.primes, (∑ i : Fin D.dim, (D.rowExponent p i : ℝ)) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (hprimes p hp).one_lt.le)
    have hm := mul_le_mul_of_nonneg_right (D.slope_gain p hp) hlog_nn
    simpa [mul_assoc] using hm
  have hexcess :
      ((D.dim : ℝ) * (m : ℝ)) * (Real.log (W.q : ℝ) / 2 + W.margin) ≤
        ((D.dim : ℝ) * (m : ℝ)) * (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) :=
    mul_le_mul_of_nonneg_left W.dworkWeightedSum_ge (by positivity)
  have hcov := D.covolume_bound
  have hdim_ineq : (D.dim : ℝ) * ((m : ℝ) * W.margin) ≤ (D.dim : ℝ) * D.overhead := by
    nlinarith
  have hle : (m : ℝ) * W.margin ≤ D.overhead := le_of_mul_le_mul_left hdim_ineq hk_pos
  linarith

/-- **Single-Hypothesis, Vacuity-Immune CM Carry-Tower Reducer for Coupled `ζ`-RH ∧ `β`-GRH**:
With **Input 1 (`not_RH_forces_asymptotic_splitPrime_cmShell_family`) unconditionally discharged**,
closing **both** `RiemannHypothesis` and `IntrinsicBetaCompletedRH` reduces to ONE pure
split-prime (`p % 4 = 1`) carry-tower hypothesis at large CM prime norm `q ≥ q₀` and large
multiplicity-amplified surplus `(q^u : ℝ) * W.margin ≥ R₀`. -/
theorem single_hypothesis_cm_carryTower_implies_RH_and_betaGRH
    (h_asymptotic_tower :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ : ℕ) (R₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            R₀ ≤ ((W.q ^ u : ℕ) : ℝ) * W.margin →
            Nonempty (CMShtukaCarryTowerRealization W.toAllOdd)) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH := by
  by_contra hnot
  rcases not_RH_forces_asymptotic_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_asymptotic_tower hε_pos hε_lt with ⟨q₀, R₀, htower⟩
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, hscale, hlt_p, hsurplus⟩
  rcases htower W u hu hq hscale hlt_p hsurplus with ⟨R⟩
  exact assembled_cm_shtuka_functional_contradiction W.toAllOdd R

/-- **Single-Hypothesis, Vacuity-Immune CM Carry-Tower Reducer for Standalone `IntrinsicBetaCompletedRH` (`β`-GRH)**:
Closes standalone `IntrinsicBetaCompletedRH` from the **exact same** pure split-prime (`p % 4 = 1`)
asymptotic carry-tower realization—with zero class mixing and zero `h_beta_shell_extract` hypothesis. -/
theorem single_hypothesis_cm_carryTower_implies_standalone_betaGRH
    (h_asymptotic_tower :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ : ℕ) (R₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            R₀ ≤ ((W.q ^ u : ℕ) : ℝ) * W.margin →
            Nonempty (CMShtukaCarryTowerRealization W.toAllOdd)) :
    IntrinsicBetaCompletedRH := by
  by_contra hnot
  rcases not_betaGRH_forces_asymptotic_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_asymptotic_tower hε_pos hε_lt with ⟨q₀, R₀, htower⟩
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, hscale, hlt_p, hsurplus⟩
  rcases htower W u hu hq hscale hlt_p hsurplus with ⟨R⟩
  exact assembled_cm_shtuka_functional_contradiction W.toAllOdd R

/-- **Single-Hypothesis, Vacuity-Immune CM Carry-Tower Reducer for Standalone `RiemannHypothesis` (`ζ`-RH)**:
Closes standalone `RiemannHypothesis` from the exact same pure split-prime (`p % 4 = 1`)
asymptotic carry-tower realization. -/
theorem single_hypothesis_cm_carryTower_implies_standalone_zetaRH
    (h_asymptotic_tower :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ : ℕ) (R₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            R₀ ≤ ((W.q ^ u : ℕ) : ℝ) * W.margin →
            Nonempty (CMShtukaCarryTowerRealization W.toAllOdd)) :
    RiemannHypothesis := by
  by_contra hnot
  rcases not_zetaRH_forces_asymptotic_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_asymptotic_tower hε_pos hε_lt with ⟨q₀, R₀, htower⟩
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, hscale, hlt_p, hsurplus⟩
  rcases htower W u hu hq hscale hlt_p hsurplus with ⟨R⟩
  exact assembled_cm_shtuka_functional_contradiction W.toAllOdd R

/-- **Pure Matrix-Level Single-Hypothesis Arakelov Local-Detector Reducer for `ζ`-RH ∧ `β`-GRH**:
Requires **zero** submodular `(H, J)` functionals and **zero** `h_shell_extract` hypotheses: if for
large split CM prime norm `q ≥ q₀` and sub-`√X` multiplicity `m = q^u ≤ X^(1/2 - ε)` one constructs
an `ArakelovLocalDetectorWindowWitness W (W.q ^ u)` with per-dimension overhead bounded by ANY
fixed constant `B₀ : ℝ` (independent of `W.margin`), then `m * W.margin ≥ max B₀ 0 + 1 > B₀`
violates the Arakelov Gram-covolume bound and proves `RiemannHypothesis ∧ IntrinsicBetaCompletedRH`. -/
theorem single_hypothesis_arakelov_localDetector_implies_RH_and_betaGRH
    (h_detector :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ : ℕ) (B₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ D : ArakelovLocalDetectorWindowWitness W (W.q ^ u), D.overhead ≤ B₀) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH := by
  by_contra hnot
  rcases not_RH_forces_asymptotic_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_detector hε_pos hε_lt with ⟨q₀, B₀, hdet⟩
  let R₀ : ℝ := max B₀ 0 + 1
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, hscale, hlt_p, hsurplus⟩
  rcases hdet W u hu hq hscale hlt_p with ⟨D, hD_le⟩
  have hover : D.overhead < ((W.q ^ u : ℕ) : ℝ) * W.margin := by
    have hB_lt : B₀ < R₀ := lt_of_le_of_lt (le_max_left B₀ 0) (by dsimp [R₀]; linarith)
    exact (hD_le.trans_lt hB_lt).trans_le hsurplus
  exact arakelov_localDetector_window_contradiction W D hover

end
end F1.ThetaLinkModel
