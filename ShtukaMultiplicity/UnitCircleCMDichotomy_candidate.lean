import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import ShtukaMultiplicity.CayleyTreeTwoLegShtuka_candidate

/-!
# Unit-circle CM dichotomy (`-1` vs `e^(i π / 3)`), `Γ(1/4)` & `Γ(1/3)` periods, and joint good reduction

> **STATUS: ACTIVE FRONTIER (Intrinsic Shtuka & CM Geometry — Zero Tensor / Radix Vocabulary)**

This module formalizes the relationship between the two complex-multiplication elliptic curves
that arise on the unit-modulus locus `|g(z)| = 1` of the shtuka comparison `g(z) = e^z / z`:
the **lemniscatic curve** (`θ = π`, branch at `-1`, `j = 1728`, CM by `ℤ[i]`) and the
**equianharmonic curve** (`θ = ±π / 3`, branch at `e^(±i π / 3)`, `j = 0`, CM by `ℤ[ω]`):

1. **Exact `j`-invariant dichotomy on the unit circle `|λ| = 1`**:
   For the Legendre family `E_λ : v^2 = u (u - 1) (u - λ)` (`λ ∉ {0, 1}`) with
   `legendreJInvariant λ = 256 * (λ^2 - λ + 1)^3 / (λ^2 * (λ - 1)^2)`:
   - On `‖λ‖ = 1` (`λ ≠ 1`), `legendreJInvariant λ = 1728 ↔ λ = -1` (uniquely selecting `θ = π`).
   - On `ℂ \ {0, 1}`, `legendreJInvariant λ = 0 ↔ (λ = e^(i π / 3) ∨ λ = e^(-i π / 3))`, both
     lying on `‖λ‖ = 1` as primitive `6`-th roots of unity (`λ^2 - λ + 1 = 0`).

2. **Why `λ = -1` is uniquely preferred over `e^(±i π / 3)` in the shtuka coordinate `u = g(z)`**:
   - For every real `u > 1` (in particular every prime abscissa `u_p = g(a_p) > e > 1`) and
     every `λ` on `‖λ‖ = 1 \ {1}`, `u (u - 1) (u - λ)` is real (and admits a real ordinate
     `v ∈ ℝ` with `v^2 = u (u - 1) (u - λ)`) **if and only if `λ = -1`**.
   - At `λ = e^(±i π / 3)`, `Im(u (u - 1) (u - λ)) = ∓(√3 / 2) u (u - 1) ≠ 0`, so no real point
     lies over `u_p`; moreover, descending `j = 0` to any rational depressed cubic `v^2 = u^3 + c`
     (`c ≠ 0`, such as `u^3 ± 1`) necessarily evicts the shtuka's zero leg `u = 0` from the
     finite branch points.

3. **Chowla–Selberg Beta / Gamma period identities (`Γ(1 / 4)` and `Γ(1 / 3)`)**:
   - Lemniscatic period-square side `2 ϖ`:
     `Complex.betaIntegral (1 / 4) (1 / 2) = Γ(1 / 4)^2 / √(2 π)`.
   - Equianharmonic hexagonal periods:
     `Complex.betaIntegral (1 / 3) (1 / 3) = √3 * Γ(1 / 3)^3 / (2 π)` and
     `Complex.betaIntegral (1 / 6) (1 / 2) = 3 * 2^(2 / 3) * Γ(1 / 3)^3 / (4 π)`.

4. **Equianharmonic inert point count (including `p = 2`) and coprime all-primes good reduction**:
   - Explicit polynomial bijection `equianharmonicPoints p ≃ ZMod p` proving
     `#{(u, v) ∈ 𝔽_p^2 | v^2 = u^3 + 1} = p` for **every** prime `p ≡ 2 (mod 3)` (including `p = 2`).
   - Minimal `j = 0` Weierstrass curve `v^2 + v = u^3` has discriminant `Δ = -27`, coprime to the
     lemniscatic discriminant `Δ = -64`, giving smooth supersingular reduction at `p = 2` so that
     every prime `p ≥ 2` has good reduction on at least one of the two CM curves.
-/

namespace F1.ThetaLinkModel
noncomputable section

open scoped Real

/-!
## 1. Unit-circle Legendre `j`-invariant dichotomy (`-1` vs `e^(±i π / 3)`)
-/

/-- The `j`-invariant `256 (λ^2 - λ + 1)^3 / (λ^2 (λ - 1)^2)` of the Legendre curve
`v^2 = u (u - 1) (u - λ)`. -/
def legendreJInvariant (lam : ℂ) : ℂ :=
  256 * (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (lam - 1) ^ 2)

/-- The upper Eisenstein unit-circle phase `e^(i π / 3) = 1 / 2 + (√3 / 2) i`. -/
def eisensteinPhasePlus : ℂ :=
  (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

/-- The lower Eisenstein unit-circle phase `e^(-i π / 3) = 1 / 2 - (√3 / 2) i`. -/
def eisensteinPhaseMinus : ℂ :=
  (1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

theorem exp_pi_div_three_eq_eisensteinPhasePlus :
    Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) = eisensteinPhasePlus := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  unfold eisensteinPhasePlus
  push_cast
  ring

theorem exp_neg_pi_div_three_eq_eisensteinPhaseMinus :
    Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I) = eisensteinPhaseMinus := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
  unfold eisensteinPhaseMinus
  push_cast
  ring

theorem norm_eisensteinPhasePlus : ‖eisensteinPhasePlus‖ = 1 := by
  rw [← exp_pi_div_three_eq_eisensteinPhasePlus]
  exact Complex.norm_exp_ofReal_mul_I (Real.pi / 3)

theorem norm_eisensteinPhaseMinus : ‖eisensteinPhaseMinus‖ = 1 := by
  rw [← exp_neg_pi_div_three_eq_eisensteinPhaseMinus]
  exact Complex.norm_exp_ofReal_mul_I (-(Real.pi / 3))

theorem eisensteinPhasePlus_quad :
    eisensteinPhasePlus ^ 2 - eisensteinPhasePlus + 1 = 0 ∧
      eisensteinPhasePlus ^ 6 = 1 := by
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hquad : eisensteinPhasePlus ^ 2 - eisensteinPhasePlus + 1 = 0 := by
    unfold eisensteinPhasePlus
    calc ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2 -
          ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) + 1
        = 3 / 4 + ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 / 4 := by
              push_cast; ring
      _ = 0 := by rw [Complex.I_sq, hsq3]; ring
  refine ⟨hquad, ?_⟩
  have hcube : eisensteinPhasePlus ^ 3 = -1 := by
    linear_combination (eisensteinPhasePlus + 1) * hquad
  calc eisensteinPhasePlus ^ 6 = (eisensteinPhasePlus ^ 3) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [hcube]
    _ = 1 := by norm_num

theorem eisensteinPhaseMinus_quad :
    eisensteinPhaseMinus ^ 2 - eisensteinPhaseMinus + 1 = 0 ∧
      eisensteinPhaseMinus ^ 6 = 1 := by
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hquad : eisensteinPhaseMinus ^ 2 - eisensteinPhaseMinus + 1 = 0 := by
    unfold eisensteinPhaseMinus
    calc ((1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2 -
          ((1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) + 1
        = 3 / 4 + ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 / 4 := by
              push_cast; ring
      _ = 0 := by rw [Complex.I_sq, hsq3]; ring
  refine ⟨hquad, ?_⟩
  have hcube : eisensteinPhaseMinus ^ 3 = -1 := by
    linear_combination (eisensteinPhaseMinus + 1) * hquad
  calc eisensteinPhaseMinus ^ 6 = (eisensteinPhaseMinus ^ 3) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [hcube]
    _ = 1 := by norm_num

/-- **Unit-Circle `j = 1728` Selection Theorem**:
Among all unit-circle branch values `‖λ‖ = 1` with `λ ≠ 1`, `legendreJInvariant λ = 1728`
holds **if and only if** `λ = -1` (`θ = π`, the lemniscatic curve `v^2 = u^3 - u`). -/
theorem unitCircle_legendreJInvariant_eq_1728_iff {lam : ℂ}
    (hnorm : ‖lam‖ = 1) (hne1 : lam ≠ 1) :
    legendreJInvariant lam = 1728 ↔ lam = -1 := by
  have hne0 : lam ≠ 0 := by
    rintro rfl
    simp at hnorm
  have hden : lam ^ 2 * (lam - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hne0) (pow_ne_zero 2 (sub_ne_zero.mpr hne1))
  constructor
  · intro hj
    unfold legendreJInvariant at hj
    rw [div_eq_iff hden] at hj
    have hfac : (64 : ℂ) * (lam + 1) ^ 2 * (2 * lam - 1) ^ 2 * (lam - 2) ^ 2 = 0 := by
      linear_combination hj
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · rcases mul_eq_zero.mp h1 with h64 | hplus
        · norm_num at h64
        · exact eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hplus)
      · exfalso
        have hhalf : lam = 1 / 2 := by
          have := eq_zero_of_pow_eq_zero h2
          linear_combination this / 2
        rw [hhalf] at hnorm
        norm_num at hnorm
    · exfalso
      have htwo : lam = 2 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h3)
      rw [htwo] at hnorm
      norm_num at hnorm
  · rintro rfl
    unfold legendreJInvariant
    norm_num

/-- **Equianharmonic `j = 0` Selection Theorem**:
For every `λ ∈ ℂ \ {0, 1}`, `legendreJInvariant λ = 0` holds **if and only if**
`λ = e^(i π / 3)` or `λ = e^(-i π / 3)`. -/
theorem legendreJInvariant_eq_zero_iff {lam : ℂ} (hne0 : lam ≠ 0) (hne1 : lam ≠ 1) :
    legendreJInvariant lam = 0 ↔
      (lam = eisensteinPhasePlus ∨ lam = eisensteinPhaseMinus) := by
  have hden : lam ^ 2 * (lam - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hne0) (pow_ne_zero 2 (sub_ne_zero.mpr hne1))
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hpoly : lam ^ 2 - lam + 1 =
      (lam - eisensteinPhasePlus) * (lam - eisensteinPhaseMinus) := by
    unfold eisensteinPhasePlus eisensteinPhaseMinus
    calc lam ^ 2 - lam + 1
        = (lam - (1 / 2 : ℂ)) ^ 2 + 3 / 4 := by ring
      _ = (lam - (1 / 2 : ℂ)) ^ 2 -
            ((((Real.sqrt 3 : ℝ) : ℂ) / 2) * Complex.I) ^ 2 := by
              rw [mul_pow, Complex.I_sq, div_pow, hsq3]; ring
      _ = (lam - ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)) *
            (lam - ((1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)) := by
              push_cast; ring
  unfold legendreJInvariant
  rw [div_eq_zero_iff]
  constructor
  · rintro (hnum | hbad)
    · have h256 : (256 : ℂ) ≠ 0 := by norm_num
      have hcube := (mul_eq_zero.mp hnum).resolve_left h256
      have hquad := eq_zero_of_pow_eq_zero hcube
      rw [hpoly, mul_eq_zero] at hquad
      rcases hquad with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h2)
    · exact absurd hbad hden
  · intro hor
    left
    have hquad : lam ^ 2 - lam + 1 = 0 := by
      rw [hpoly]
      rcases hor with rfl | rfl <;> simp
    rw [hquad]
    norm_num

/-!
## 2. Why `λ = -1` is uniquely preferred over `e^(±i π / 3)` for the archimedean prime point
-/

/-- **Real Prime-Point Selection Theorem (`-1` vs `e^(i π / 3)`)**:
For every real `u > 1` (hence every prime abscissa `u_p = primeEdgeU p > e > 1`) and every
unit-circle branch value `‖λ‖ = 1` with `λ ≠ 1`:
1. `(u (u - 1) (u - λ)).im = 0 ↔ λ = -1`;
2. A real point `v ∈ ℝ` satisfies `v^2 = u (u - 1) (u - λ)` in `ℂ` **if and only if** `λ = -1`;
3. At `λ = e^(i π / 3)`, `(u (u - 1) (u - e^(i π / 3))).im = -(√3 / 2) u (u - 1) < 0`. -/
theorem unitCircle_real_fiber_over_real_iff_neg_one {u : ℝ} (hu : 1 < u)
    {lam : ℂ} (hnorm : ‖lam‖ = 1) (hne1 : lam ≠ 1) :
    ((((u : ℂ) * ((u : ℂ) - 1) * ((u : ℂ) - lam)).im = 0 ↔ lam = -1) ∧
      ((∃ v : ℝ, (v : ℂ) ^ 2 = (u : ℂ) * ((u : ℂ) - 1) * ((u : ℂ) - lam)) ↔ lam = -1) ∧
      ((u : ℂ) * ((u : ℂ) - 1) * ((u : ℂ) - eisensteinPhasePlus)).im =
        -(Real.sqrt 3 / 2) * (u * (u - 1))) := by
  have hu_pos : 0 < u * (u - 1) := mul_pos (by linarith) (by linarith)
  have him_formula : ∀ z : ℂ,
      ((u : ℂ) * ((u : ℂ) - 1) * ((u : ℂ) - z)).im = -(u * (u - 1)) * z.im := by
    intro z
    have hprod : (u : ℂ) * ((u : ℂ) - 1) = ((u * (u - 1) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_im, Complex.ofReal_im]
    ring
  have him0_iff : ((u : ℂ) * ((u : ℂ) - 1) * ((u : ℂ) - lam)).im = 0 ↔ lam = -1 := by
    rw [him_formula]
    constructor
    · intro h0
      have hlam_im : lam.im = 0 := by
        rcases mul_eq_zero.mp h0 with hbad | him
        · exfalso; linarith
        · exact him
      have hsq : lam.re ^ 2 + lam.im ^ 2 = 1 := by
        have h1 : Complex.normSq lam = 1 := by
          rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
        rwa [Complex.normSq_apply, ← sq, ← sq] at h1
      rw [hlam_im] at hsq
      have hre_sq : lam.re ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hre_sq with hre1 | hrem1
      · exfalso
        apply hne1
        apply Complex.ext <;> simp [hre1, hlam_im]
      · apply Complex.ext <;> simp [hrem1, hlam_im]
    · rintro rfl
      simp
  refine ⟨him0_iff, ?_, ?_⟩
  · constructor
    · rintro ⟨v, hv⟩
      apply him0_iff.mp
      rw [← hv]
      have hv_real : (v : ℂ) ^ 2 = ((v ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hv_real, Complex.ofReal_im]
    · rintro rfl
      refine ⟨Real.sqrt (u ^ 3 - u), ?_⟩
      have hpos : 0 ≤ u ^ 3 - u := by
        have : u ^ 3 - u = u * (u - 1) * (u + 1) := by ring
        rw [this]
        exact mul_nonneg (le_of_lt hu_pos) (by linarith)
      have hcast : (Real.sqrt (u ^ 3 - u) : ℂ) ^ 2 = ((Real.sqrt (u ^ 3 - u) ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Real.sq_sqrt hpos]
      push_cast
      ring
  · rw [him_formula]
    have him_eis : eisensteinPhasePlus.im = Real.sqrt 3 / 2 := by
      unfold eisensteinPhasePlus
      simp
    rw [him_eis]
    ring

/-- **Zero-Leg Eviction for Depressed `j = 0` Rational Cubics**:
Every depressed `j = 0` Weierstrass cubic `v^2 = u^3 + c` (`c ≠ 0`, such as `u^3 - 1` or `u^3 + 1`)
is nonzero at `u = 0`, so descending `j = 0` to `v^2 = u^3 ± 1` evicts the shtuka's zero leg
`g = 0` from the finite `2`-torsion branch points. -/
theorem depressed_jZero_cubic_evicts_zero_leg {K : Type*} [Ring K] {c : K} (hc : c ≠ 0) :
    (0 : K) ^ 3 + c ≠ 0 := by
  simpa using hc

/-!
## 3. Chowla–Selberg Beta / Gamma period formulas (`Γ(1 / 4)` and `Γ(1 / 3)`)
-/

private theorem real_gamma_one_half_eq_sqrt_pi :
    Real.Gamma (1 / 2) = Real.sqrt Real.pi := by
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 2)
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have harg : Real.pi * (1 / 2) = Real.pi / 2 := by ring
  rw [hsub, harg, Real.sin_pi_div_two, div_one, ← sq] at hrefl
  have hpos : 0 ≤ Real.Gamma (1 / 2) := le_of_lt (Real.Gamma_pos_of_pos (by norm_num))
  rw [← Real.sqrt_sq hpos, hrefl]

/-- **Lemniscatic Period-Square Beta–Gamma Formula (`2 ϖ = B(1/4, 1/2) = Γ(1/4)^2 / √(2 π)`)**:
Connects the lemniscatic period-square side `2 ϖ` directly to `Γ(1 / 4)`. -/
theorem lemniscate_periodSquare_beta_eq_gamma_quarter :
    Complex.betaIntegral (1 / 4) (1 / 2) =
      ((Real.Gamma (1 / 4) ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
  have hu : (0 : ℝ) < ((1 / 4 : ℂ)).re := by norm_num
  have hv : (0 : ℝ) < ((1 / 2 : ℂ)).re := by norm_num
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hv]
  have hquarter : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hsum : (1 / 4 : ℂ) + (1 / 2 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by norm_num
  rw [hsum, hquarter, hhalf, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  have hsub : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  have harg : Real.pi * (1 / 4) = Real.pi / 4 := by ring
  rw [hsub, harg, Real.sin_pi_div_four] at hrefl
  have hg14_ne : Real.Gamma (1 / 4) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hg34_ne : Real.Gamma (3 / 4) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hsqrt_mul : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  have hsq_pi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt (le_of_lt Real.pi_pos)
  rw [real_gamma_one_half_eq_sqrt_pi, hsqrt_mul]
  rw [div_eq_div_iff hg34_ne (mul_ne_zero hsqrt2_ne hsqrt_pi_ne)]
  have hrefl' : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.sqrt 2 * Real.pi := by
    rw [hrefl]
    field_simp [hsqrt2_ne]
    rw [Real.sq_sqrt (by norm_num)]
  calc Real.Gamma (1 / 4) * Real.sqrt Real.pi * (Real.sqrt 2 * Real.sqrt Real.pi)
      = Real.Gamma (1 / 4) * (Real.sqrt 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi)) := by ring
    _ = Real.Gamma (1 / 4) * (Real.sqrt 2 * Real.pi) := by rw [hsq_pi]
    _ = Real.Gamma (1 / 4) * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) := by rw [← hrefl']
    _ = Real.Gamma (1 / 4) ^ 2 * Real.Gamma (3 / 4) := by ring

/-- **Equianharmonic Period Beta–Gamma Formula (`B(1/3, 1/3) = √3 Γ(1/3)^3 / (2 π)`)**:
Connects the equianharmonic CM period directly to `Γ(1 / 3)`. -/
theorem equianharmonic_beta_third_eq_gamma_third :
    Complex.betaIntegral (1 / 3) (1 / 3) =
      ((Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi) : ℝ) : ℂ) := by
  have hu : (0 : ℝ) < ((1 / 3 : ℂ)).re := by norm_num
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hu]
  have hthird : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by norm_num
  have hsum : (1 / 3 : ℂ) + (1 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) := by norm_num
  rw [hsum, hthird, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  have hsub : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  have harg : Real.pi * (1 / 3) = Real.pi / 3 := by ring
  rw [hsub, harg, Real.sin_pi_div_three] at hrefl
  have hg23_ne : Real.Gamma (2 / 3) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have h2pi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt Real.pi_pos)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hrefl' : Real.sqrt 3 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) = 2 * Real.pi := by
    rw [hrefl]
    field_simp [hsqrt3_ne]
  rw [div_eq_div_iff hg23_ne h2pi_ne]
  calc Real.Gamma (1 / 3) * Real.Gamma (1 / 3) * (2 * Real.pi)
      = Real.Gamma (1 / 3) * Real.Gamma (1 / 3) *
          (Real.sqrt 3 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3))) := by rw [← hrefl']
    _ = Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 * Real.Gamma (2 / 3) := by ring

/-- **Equianharmonic Weierstrass Period Formula (`B(1/6, 1/2) = 3 * 2^(2/3) Γ(1/3)^3 / (4 π)`)**:
Expresses the real Weierstrass integral `3 ∫_1^∞ du / √(u^3 - 1) = B(1/6, 1/2)` via `Γ(1 / 3)^3`. -/
theorem equianharmonic_beta_sixth_half_eq_gamma_third :
    Complex.betaIntegral (1 / 6) (1 / 2) =
      ((3 * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) ^ 3 / (4 * Real.pi) : ℝ) : ℂ) := by
  have hu : (0 : ℝ) < ((1 / 6 : ℂ)).re := by norm_num
  have hv : (0 : ℝ) < ((1 / 2 : ℂ)).re := by norm_num
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hv]
  have hsixth : (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) := by norm_num
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hsum : (1 / 6 : ℂ) + (1 / 2 : ℂ) = ((2 / 3 : ℝ) : ℂ) := by norm_num
  rw [hsum, hsixth, hhalf, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  have hsub : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  have harg : Real.pi * (1 / 3) = Real.pi / 3 := by ring
  rw [hsub, harg, Real.sin_pi_div_three] at hrefl
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 6)
  have h16_add : (1 / 6 : ℝ) + 1 / 2 = 2 / 3 := by norm_num
  have h2_mul : (2 : ℝ) * (1 / 6) = 1 / 3 := by norm_num
  rw [h16_add, h2_mul, hsub] at hdup
  have hg23_ne : Real.Gamma (2 / 3) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have h4pi_ne : 4 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt Real.pi_pos)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq_pi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt (le_of_lt Real.pi_pos)
  have hrefl_sq : (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) ^ 2 * 3 = 4 * Real.pi ^ 2 := by
    have h1 : Real.sqrt 3 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) = 2 * Real.pi := by
      rw [hrefl]
      field_simp [hsqrt3_ne]
    calc (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) ^ 2 * 3
        = (Real.sqrt 3 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3))) ^ 2 -
            (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) ^ 2 * (Real.sqrt 3 * Real.sqrt 3 - 3) := by
              ring
      _ = (2 * Real.pi) ^ 2 - 0 := by rw [h1, hsq3]; ring
      _ = 4 * Real.pi ^ 2 := by ring
  rw [real_gamma_one_half_eq_sqrt_pi, div_eq_div_iff hg23_ne h4pi_ne]
  apply mul_left_cancel₀ hg23_ne
  calc Real.Gamma (2 / 3) * (Real.Gamma (1 / 6) * Real.sqrt Real.pi * (4 * Real.pi))
      = (Real.Gamma (1 / 6) * Real.Gamma (2 / 3)) * Real.sqrt Real.pi * (4 * Real.pi) := by ring
    _ = (Real.Gamma (1 / 3) * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt Real.pi) *
          Real.sqrt Real.pi * (4 * Real.pi) := by rw [hdup]
    _ = (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) *
          (Real.sqrt Real.pi * Real.sqrt Real.pi) * (4 * Real.pi) := by ring
    _ = (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) * (4 * Real.pi ^ 2) := by rw [hsq_pi]; ring
    _ = (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) *
          ((Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) ^ 2 * 3) := by rw [← hrefl_sq]
    _ = Real.Gamma (2 / 3) *
          (3 * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (1 / 3) ^ 3 * Real.Gamma (2 / 3)) := by ring

/-!
## 4. Equianharmonic inert point count (including `p = 2`) and coprime good reduction
-/

/-- The affine rational point set `{(u, v) ∈ (ZMod p)^2 | v^2 = u^3 + 1}` of the equianharmonic
curve `v^2 = u^3 + 1` over `𝔽_p`. -/
def equianharmonicPoints (p : ℕ) : Type :=
  { q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 3 + 1 }

instance (p : ℕ) [NeZero p] : Fintype (equianharmonicPoints p) := by
  unfold equianharmonicPoints
  infer_instance

private theorem zmod_pow_two_mul_pred_add_one {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    x ^ (2 * (p - 1) + 1) = x := by
  by_cases hx : x = 0
  · subst hx
    exact zero_pow (by omega)
  · rw [pow_add, pow_one, mul_comm 2 (p - 1), pow_mul,
      ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]

/-- **Equianharmonic Inert-Prime Bijection (`equianharmonicPoints p ≃ ZMod p`)**:
For **every** prime `p ≡ 2 (mod 3)` (**including `p = 2`**!), `u ↦ u^3` has polynomial inverse
`w ↦ w^((2p - 1) / 3)` on `ZMod p`, giving an explicit bijection
`v ↦ ((v^2 - 1)^((2p - 1) / 3), v)`. -/
def equianharmonicPointsInertEquiv (p : ℕ) [hp : Fact p.Prime] (hp2mod3 : p % 3 = 2) :
    equianharmonicPoints p ≃ ZMod p where
  toFun q := q.1.2
  invFun v :=
    ⟨((v ^ 2 - 1) ^ ((2 * p - 1) / 3), v), by
      have h3 : ((2 * p - 1) / 3) * 3 = 2 * (p - 1) + 1 := by
        have := hp.out.two_le
        omega
      change v ^ 2 = ((v ^ 2 - 1) ^ ((2 * p - 1) / 3)) ^ 3 + 1
      rw [← pow_mul, h3, zmod_pow_two_mul_pred_add_one]
      ring⟩
  left_inv := by
    rintro ⟨⟨u, v⟩, huv⟩
    change v ^ 2 = u ^ 3 + 1 at huv
    apply Subtype.ext
    change ((v ^ 2 - 1) ^ ((2 * p - 1) / 3), v) = (u, v)
    have hu3 : v ^ 2 - 1 = u ^ 3 := by linear_combination huv
    have h3 : 3 * ((2 * p - 1) / 3) = 2 * (p - 1) + 1 := by
      have := hp.out.two_le
      omega
    have hpow : (u ^ 3) ^ ((2 * p - 1) / 3) = u := by
      rw [← pow_mul, h3, zmod_pow_two_mul_pred_add_one]
    rw [hu3, hpow]
  right_inv v := rfl

/-- For **every** prime `p ≡ 2 (mod 3)` (including `p = 2`), `#equianharmonicPoints p = p`
(projective count `#E(𝔽_p) = p + 1`, Frobenius trace `a_p = 0`). -/
theorem card_equianharmonicPoints_inert_prime (p : ℕ) [Fact p.Prime] (hp2mod3 : p % 3 = 2) :
    Fintype.card (equianharmonicPoints p) = p := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [Fintype.card_congr (equianharmonicPointsInertEquiv p hp2mod3), ZMod.card]

/-- Minimal integer Weierstrass model `E_0 : v^2 + v = u^3` of the equianharmonic CM curve
(`j = 0`, discriminant `Δ = -27`). -/
def minimalEquianharmonicCurve (R : Type*) [CommRing R] : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 1
  a₄ := 0
  a₆ := 0

theorem minimalEquianharmonicCurve_discriminant (R : Type*) [CommRing R] :
    (minimalEquianharmonicCurve R).Δ = -27 := by
  simp [minimalEquianharmonicCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- **All-Primes Complementary Good Reduction (`gcd(64, 27) = 1`)**:
The lemniscatic curve `v^2 = u^3 - u` (`Δ = -64`) and the minimal equianharmonic curve
`v^2 + v = u^3` (`Δ = -27`) have coprime discriminants: at `p = 2` (where the lemniscate is
singular), `minimalEquianharmonicCurve (ZMod 2)` is smooth, and **every** prime `p ≥ 2` has
good CM reduction on at least one of the two curves. -/
theorem lemniscate_and_equianharmonic_cover_all_primes :
    Nat.Coprime 64 27 ∧
      (minimalEquianharmonicCurve (ZMod 2)).Δ ≠ 0 ∧
      ∀ p : ℕ, Nat.Prime p →
        (lemniscaticCurve (ZMod p)).Δ ≠ 0 ∨ (minimalEquianharmonicCurve (ZMod p)).Δ ≠ 0 := by
  have hcop : Nat.Coprime 64 27 := by decide
  have h2 : (minimalEquianharmonicCurve (ZMod 2)).Δ ≠ 0 := by
    rw [minimalEquianharmonicCurve_discriminant]
    decide
  refine ⟨hcop, h2, fun p hp => ?_⟩
  rcases eq_or_ne p 2 with rfl | hp2
  · exact Or.inr h2
  · left
    rw [lemniscaticCurve_discriminant]
    intro h0
    have hdvd : p ∣ 64 := by
      have hcast : ((64 : ℕ) : ZMod p) = 0 := by
        have : -((64 : ℕ) : ZMod p) = 0 := by simpa using h0
        exact neg_eq_zero.mp this
      exact (ZMod.natCast_eq_zero_iff 64 p).mp hcast
    have hdvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 6 by simpa using hdvd)
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd2 |>.resolve_left hp.ne_one)

end
end F1.ThetaLinkModel
