import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import ShtukaMultiplicity.DynamicDworkTensor_candidate
import ShtukaMultiplicity.GaussianDworkMultiplicity_candidate
import ShtukaMultiplicity.QuadraticCharDwork_candidate
import ShtukaMultiplicity.LemniscatePrimePlacement_candidate

/-!
# Self-contained Dedekind–Hurwitz RH comparator and shtuka supply bundle

> **STATUS: PARTIALLY NON-FRONTIER (Archived Pre-Pivot Comparator Interface — 2026-12-14)**
> Sections 1–2 (pure-Mathlib Hurwitz zeta decompositions of `gaussianDedekindLFunction`
> `ζ_ℚ(i) = ζ · β` and `quadraticDedekindLFunction`, symmetric functional equations, and
> right-half-strip RH equivalences) are pure analytic number theory. Section 3's
> `AdmissiblePlacedTensorSchedule` / auxiliary-radix-`q` / `lanes` interface is **NON-FRONTIER**
> and retired in favor of an intrinsic Arakelov / Bost product-formula slope comparator free
> of arithmetic-tensor vocabulary and external radices.

This module is completely independent of `BetaMinPath` and builds directly on `F1`,
`F1.ThetaLinkModel`, and Mathlib's `HurwitzZeta` / `DirichletCharacter.LFunction` /
`riemannZeta` infrastructure:

1. **Global Dedekind–Hurwitz factorization on `ℂ` (pure Mathlib)**:
   - Defines the conductor-`4` quadratic character `chi4Char = ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)`,
     its continued Dirichlet beta function `dirichletBetaLFunction = DirichletCharacter.LFunction chi4Char`,
     and `gaussianDedekindLFunction s = riemannZeta s * dirichletBetaLFunction s`.
   - Proves the global Hurwitz zeta decomposition on all of `ℂ`:
     `gaussianDedekindLFunction s = ζ(0, s) * 4^(-s) * (ζ(1/4, s) - ζ(3/4, s))`,
     agreement on `1 < s.re` with the nonnegative Dirichlet convolution `L(1 * χ_4, s)`,
     the symmetric functional equation `completedGaussianDedekind (1 - s) = completedGaussianDedekind s`,
     and the general character Hurwitz expansion `quadraticDedekindLFunction_eq_hurwitz_sum`.

2. **Exact equivalence between right-half-strip Dedekind nonvanishing and `RiemannHypothesis ∧ BetaCompletedRH`**:
   Eliminating zeros of `gaussianDedekindLFunction` in the single open right half-strip
   `1 / 2 < s.re ∧ s.re < 1` (`GaussianDedekindRightStripFree`) is proved logically equivalent
   to `RiemannHypothesis ∧ BetaCompletedRH` (and `BetaCompletedRH` is proved equivalent to
   critical-line location of all strip zeros `0 < s.re < 1` of `dirichletBetaLFunction`).

3. **Two-bound excess-per-lane comparator (`excess_per_lane_asymptotic_contradiction`)**:
   Packages the three global analytic/tensor-geometric producer interfaces—
   `DedekindPrimeExcessProducer`, `ArithmeticUpperBoundConsumer`, and `GeometricDigitConstructor`—
   around `excessPerLane J H Blow lanes = (J - H - Blow) / lanes` and proves that inhabiting
   them eliminates all right-half-strip zeros of `gaussianDedekindLFunction` (and of
   `quadraticDedekindLFunction χ` for arbitrary characters `χ`).

4. **Certified shtuka / lemniscate / Dwork local supply (`certifiedLocalShtukaDworkSupply`)**:
   Packages the unconditional geometric and algebraic theorems from `LemniscatePrimePlacement`,
   `DynamicDworkTensor`, `GaussianDworkMultiplicity`, and `QuadraticCharDwork`.
-/

namespace F1.ThetaLinkModel
noncomputable section

open scoped BigOperators ComplexOrder LSeries.notation ZMod
open Complex F1.ExponentialCoverFlow

/-!
## 1. Pure-Mathlib conductor-`4` character, Hurwitz decomposition, and functional equation
-/

/-- The conductor-`4` quadratic Dirichlet character `χ_4 : (ℤ / 4 ℤ) → ℂ`. -/
def chi4Char : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- Meromorphically continued Dirichlet beta function `L(s, χ_4)` on `ℂ`. -/
def dirichletBetaLFunction (s : ℂ) : ℂ :=
  DirichletCharacter.LFunction chi4Char s

/-- Symmetric completed Dirichlet beta function `2^(s + 1) Λ(s, χ_4)`. -/
def completedBetaLFunction (s : ℂ) : ℂ :=
  (2 : ℂ) ^ (s + 1) * DirichletCharacter.completedLFunction chi4Char s

/-- Meromorphic Gaussian Dedekind zeta model `ζ(s) L(s, χ_4)`. -/
def gaussianDedekindLFunction (s : ℂ) : ℂ :=
  riemannZeta s * dirichletBetaLFunction s

/-- Symmetric completed Gaussian Dedekind function `(1 / 4) Λ_ℚ(s) Λ_β(s)`. -/
def completedGaussianDedekind (s : ℂ) : ℂ :=
  (1 / 4 : ℂ) * (completedRiemannZeta s * completedBetaLFunction s)

/-- General meromorphic Dedekind model `ζ(s) L(s, χ)` for any modulus `N` and character `χ`. -/
def quadraticDedekindLFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  riemannZeta s * DirichletCharacter.LFunction χ s

private lemma chi4Char_zero : chi4Char (0 : ZMod 4) = 0 := by
  change ((ZMod.χ₄ (0 : ZMod 4) : ℤ) : ℂ) = 0
  have h : ZMod.χ₄ (0 : ZMod 4) = 0 := by decide
  simp [h]

private lemma chi4Char_one : chi4Char (1 : ZMod 4) = 1 := by
  change ((ZMod.χ₄ (1 : ZMod 4) : ℤ) : ℂ) = 1
  have h : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
  simp [h]

private lemma chi4Char_two : chi4Char (2 : ZMod 4) = 0 := by
  change ((ZMod.χ₄ (2 : ZMod 4) : ℤ) : ℂ) = 0
  have h : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
  simp [h]

private lemma chi4Char_three : chi4Char (3 : ZMod 4) = -1 := by
  change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = -1
  have h : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  simp [h]

theorem chi4Char_odd : chi4Char.Odd := by
  change chi4Char (-1 : ZMod 4) = -1
  have h : (-1 : ZMod 4) = (3 : ZMod 4) := by decide
  rw [h, chi4Char_three]

theorem chi4Char_ne_one : chi4Char ≠ 1 := by
  intro h
  have hodd := chi4Char_odd
  rw [h] at hodd
  change (1 : DirichletCharacter ℂ 4) (-1) = -1 at hodd
  rw [MulChar.one_apply isUnit_neg_one] at hodd
  norm_num at hodd

theorem chi4Char_isQuadratic : chi4Char.IsQuadratic :=
  ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)

/-- Exact Hurwitz pair decomposition of `dirichletBetaLFunction` on all of `ℂ`. -/
theorem dirichletBetaLFunction_eq_hurwitz_pair (s : ℂ) :
    dirichletBetaLFunction s =
      (4 : ℂ) ^ (-s) *
        (HurwitzZeta.hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) s -
         HurwitzZeta.hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) s) := by
  unfold dirichletBetaLFunction DirichletCharacter.LFunction ZMod.LFunction
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv]
  simp only [
    Finset.sum_insert (by decide : (0 : ZMod 4) ∉ ({1, 2, 3} : Finset (ZMod 4))),
    Finset.sum_insert (by decide : (1 : ZMod 4) ∉ ({2, 3} : Finset (ZMod 4))),
    Finset.sum_insert (by decide : (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4))),
    Finset.sum_singleton, chi4Char_zero, chi4Char_one, chi4Char_two, chi4Char_three,
    zero_mul, one_mul, neg_one_mul, zero_add]
  have hq1 : ZMod.toAddCircle (1 : ZMod 4) = ((1 / 4 : ℝ) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_apply]
    change (((((1 : ZMod 4).val : ℕ) : ℝ) / 4 : ℝ) : UnitAddCircle) = _
    rw [show (1 : ZMod 4).val = 1 from rfl]
    norm_num
  have hq3 : ZMod.toAddCircle (3 : ZMod 4) = ((3 / 4 : ℝ) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_apply]
    change (((((3 : ZMod 4).val : ℕ) : ℝ) / 4 : ℝ) : UnitAddCircle) = _
    rw [show (3 : ZMod 4).val = 3 from rfl]
    norm_num
  rw [hq1, hq3, ← sub_eq_add_neg]
  rfl

/-- Global Hurwitz decomposition of `gaussianDedekindLFunction` on all of `ℂ`. -/
theorem gaussianDedekindLFunction_eq_hurwitz_zero_mul_pair (s : ℂ) :
    gaussianDedekindLFunction s =
      HurwitzZeta.hurwitzZeta 0 s * ((4 : ℂ) ^ (-s) *
        (HurwitzZeta.hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) s -
         HurwitzZeta.hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) s)) := by
  unfold gaussianDedekindLFunction
  rw [HurwitzZeta.hurwitzZeta_zero, dirichletBetaLFunction_eq_hurwitz_pair]

/-- General Hurwitz zeta expansion of `quadraticDedekindLFunction χ s` for any modulus `N`. -/
theorem quadraticDedekindLFunction_eq_hurwitz_sum {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) :
    quadraticDedekindLFunction χ s =
      HurwitzZeta.hurwitzZeta 0 s *
        ((N : ℂ) ^ (-s) * ∑ j : ZMod N,
          χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s) := by
  unfold quadraticDedekindLFunction DirichletCharacter.LFunction ZMod.LFunction
  rw [HurwitzZeta.hurwitzZeta_zero]

/-- On `1 < s.re`, `gaussianDedekindLFunction` agrees with the nonnegative Dirichlet
convolution `L(1 * χ_4, s)`. -/
theorem gaussianDedekindLFunction_eq_zetaMul_of_one_lt_re
    {s : ℂ} (hs : 1 < s.re) :
    gaussianDedekindLFunction s = L ↗chi4Char.zetaMul s ∧
      ∀ n : ℕ, 0 ≤ chi4Char.zetaMul n := by
  refine ⟨?_, fun n => DirichletCharacter.zetaMul_nonneg chi4Char_isQuadratic.sq_eq_one n⟩
  unfold gaussianDedekindLFunction dirichletBetaLFunction
  rw [DirichletCharacter.zetaMul, ← ArithmeticFunction.coe_mul, LSeries_convolution']
  · congr 1
    · simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs,
        ← ArithmeticFunction.natCoe_apply]
    · rw [DirichletCharacter.LFunction_eq_LSeries chi4Char hs]
      exact LSeries_congr chi4Char.apply_eq_toArithmeticFunction_apply s
  · exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  · exact (LSeriesSummable_congr _ fun h =>
      (chi4Char.apply_eq_toArithmeticFunction_apply h).symm).mpr
      (ZMod.LSeriesSummable_of_one_lt_re chi4Char hs)

private lemma stdAddChar_four_one : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
  simp only [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have hval : (1 : ZMod 4).val = 1 := rfl
  simp only [hval]
  norm_cast
  have harg : (↑(2 * Real.pi) : ℂ) * Complex.I * 1 / 4 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma stdAddChar_four_three : ZMod.stdAddChar (3 : ZMod 4) = -Complex.I := by
  simp only [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have hval : (3 : ZMod 4).val = 3 := rfl
  simp only [hval]
  norm_cast
  have harg : (↑(2 * Real.pi) : ℂ) * Complex.I * 3 / 4 =
      ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show (3 : ℝ) * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show (3 : ℝ) * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  simp

private lemma dft_chi4Char :
    𝓕 (chi4Char : ZMod 4 → ℂ) = (-2 * Complex.I) • (chi4Char : ZMod 4 → ℂ) := by
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, ZMod.dft_apply]
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv]
  simp only [
    Finset.sum_insert (by decide : (0 : ZMod 4) ∉ ({1, 2, 3} : Finset (ZMod 4))),
    Finset.sum_insert (by decide : (1 : ZMod 4) ∉ ({2, 3} : Finset (ZMod 4))),
    Finset.sum_insert (by decide : (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4))),
    Finset.sum_singleton, chi4Char_zero, chi4Char_one, chi4Char_two, chi4Char_three,
    mul_zero, mul_one, zero_add]
  have f0 : (⟨0, by omega⟩ : Fin 4) = (0 : ZMod 4) := rfl
  have f1 : (⟨1, by omega⟩ : Fin 4) = (1 : ZMod 4) := rfl
  have f2 : (⟨2, by omega⟩ : Fin 4) = (2 : ZMod 4) := rfl
  have f3 : (⟨3, by omega⟩ : Fin 4) = (3 : ZMod 4) := rfl
  fin_cases k <;> simp only [f0, f1, f2, f3]
  · simp [chi4Char_zero]
  · have h1 : -((1 : ZMod 4) * 1) = (3 : ZMod 4) := by decide
    have h3 : -((3 : ZMod 4) * 1) = (1 : ZMod 4) := by decide
    rw [h1, h3, stdAddChar_four_three, stdAddChar_four_one, chi4Char_one]
    ring
  · have h1 : -((1 : ZMod 4) * 2) = (2 : ZMod 4) := by decide
    have h3 : -((3 : ZMod 4) * 2) = (2 : ZMod 4) := by decide
    rw [h1, h3, chi4Char_two]
    ring
  · have h1 : -((1 : ZMod 4) * 3) = (1 : ZMod 4) := by decide
    have h3 : -((3 : ZMod 4) * 3) = (3 : ZMod 4) := by decide
    rw [h1, h3, stdAddChar_four_one, stdAddChar_four_three, chi4Char_three]
    ring

/-- Symmetric functional equation `completedBetaLFunction (1 - s) = completedBetaLFunction s`. -/
theorem completedBetaLFunction_one_sub (s : ℂ) :
    completedBetaLFunction (1 - s) = completedBetaLFunction s := by
  unfold completedBetaLFunction DirichletCharacter.completedLFunction
  rw [ZMod.completedLFunction_one_sub_odd chi4Char_odd.to_fun s, dft_chi4Char]
  have hfun : ((-2 * Complex.I) • (chi4Char : ZMod 4 → ℂ)) =
      fun j => (-2 * Complex.I) * chi4Char j := by
    ext j; simp [smul_eq_mul]
  rw [hfun, ZMod.completedLFunction_const_mul]
  have hI : Complex.I * (-2 * Complex.I) = 2 := by
    calc Complex.I * (-2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
      _ = 2 := by rw [Complex.I_mul_I]; ring
  have h4 : (4 : ℂ) ^ (s - 1) = (2 : ℂ) ^ (s - 1) * (2 : ℂ) ^ (s - 1) := by
    convert Complex.natCast_mul_natCast_cpow 2 2 (s - 1) using 1; norm_num
  have hpow : (2 : ℂ) ^ (1 - s + 1) * ((2 : ℂ) ^ (s - 1) * (2 : ℂ) ^ (s - 1)) * 2 =
      (2 : ℂ) ^ (s + 1) := by
    have hadd1 := (Complex.cpow_add (x := (2 : ℂ)) (y := 1 - s + 1) (z := s - 1)
      (by norm_num : (2 : ℂ) ≠ 0)).symm
    have hsimp1 : (1 - s + 1) + (s - 1) = (1 : ℂ) := by ring
    rw [hsimp1, Complex.cpow_one] at hadd1
    have hadd2 := (Complex.cpow_add (x := (2 : ℂ)) (y := s - 1) (z := (2 : ℂ))
      (by norm_num : (2 : ℂ) ≠ 0)).symm
    have hsimp2 : (s - 1) + 2 = s + 1 := by ring
    have h2sq : (2 : ℂ) ^ (2 : ℂ) = 4 := by
      have := Complex.cpow_natCast (2 : ℂ) 2
      norm_num at this ⊢
    rw [hsimp2, h2sq] at hadd2
    calc (2 : ℂ) ^ (1 - s + 1) * ((2 : ℂ) ^ (s - 1) * (2 : ℂ) ^ (s - 1)) * 2
        = ((2 : ℂ) ^ (1 - s + 1) * (2 : ℂ) ^ (s - 1)) * (2 : ℂ) ^ (s - 1) * 2 := by ring
      _ = 2 * (2 : ℂ) ^ (s - 1) * 2 := by rw [hadd1]
      _ = (2 : ℂ) ^ (s - 1) * 4 := by ring
      _ = (2 : ℂ) ^ (s + 1) := hadd2
  calc (2 : ℂ) ^ (1 - s + 1) *
        ((4 : ℂ) ^ (s - 1) * Complex.I * ((-2 * Complex.I) * ZMod.completedLFunction chi4Char s))
      = (2 : ℂ) ^ (1 - s + 1) * (4 : ℂ) ^ (s - 1) *
          (Complex.I * (-2 * Complex.I)) * ZMod.completedLFunction chi4Char s := by ring
    _ = ((2 : ℂ) ^ (1 - s + 1) * ((2 : ℂ) ^ (s - 1) * (2 : ℂ) ^ (s - 1)) * 2) *
          ZMod.completedLFunction chi4Char s := by rw [hI, h4]
    _ = (2 : ℂ) ^ (s + 1) * ZMod.completedLFunction chi4Char s := by rw [hpow]

/-- Global functional equation `s ↔ 1 - s` of `completedGaussianDedekind` on all of `ℂ`. -/
theorem completedGaussianDedekind_one_sub (s : ℂ) :
    completedGaussianDedekind (1 - s) = completedGaussianDedekind s := by
  unfold completedGaussianDedekind
  rw [completedRiemannZeta_one_sub, completedBetaLFunction_one_sub]

/-!
## 2. Equivalence between right-half-strip Dedekind nonvanishing and `RiemannHypothesis ∧ BetaCompletedRH`
-/

/-- Riemann hypothesis for the symmetric completed Dirichlet beta function `completedBetaLFunction`. -/
def BetaCompletedRH : Prop :=
  ∀ s : ℂ, completedBetaLFunction s = 0 → s.re = 1 / 2

/-- Critical-line predicate for strip zeros (`0 < s.re < 1`) of `dirichletBetaLFunction`. -/
def BetaStripRH : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → dirichletBetaLFunction s = 0 → s.re = 1 / 2

/-- The single open right-half-strip nonvanishing target (`1 / 2 < Re s < 1`) for the
Hurwitz-decomposed Gaussian Dedekind zeta function. -/
def GaussianDedekindRightStripFree : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → gaussianDedekindLFunction s ≠ 0

/-- Right-half-strip nonvanishing target for a general `quadraticDedekindLFunction χ`. -/
def QuadraticDedekindRightStripFree {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → quadraticDedekindLFunction χ s ≠ 0

/-- On `-1 < s.re`, zeros of `dirichletBetaLFunction` and `completedBetaLFunction` coincide. -/
theorem dirichletBetaLFunction_eq_zero_iff_completedBetaLFunction
    {s : ℂ} (hs : -1 < s.re) :
    dirichletBetaLFunction s = 0 ↔ completedBetaLFunction s = 0 := by
  have hgamma : Complex.Gammaℝ (s + 1) ≠ 0 := by
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hrel := DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi4Char s
    (Or.inr (by norm_num : (4 : ℕ) ≠ 1))
  rw [chi4Char_odd.gammaFactor_def] at hrel
  change dirichletBetaLFunction s =
    DirichletCharacter.completedLFunction chi4Char s / Complex.Gammaℝ (s + 1) at hrel
  have htwo : (2 : ℂ) ^ (s + 1) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num : (2 : ℂ) ≠ 0))
  rw [hrel, div_eq_zero_iff, completedBetaLFunction]
  constructor
  · rintro (hraw | hg)
    · simp [hraw]
    · exact absurd hg hgamma
  · intro hcomp
    exact Or.inl ((mul_eq_zero.mp hcomp).resolve_left htwo)

theorem completedBetaLFunction_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    completedBetaLFunction s ≠ 0 := by
  intro hz
  have hL : dirichletBetaLFunction s = 0 :=
    (dirichletBetaLFunction_eq_zero_iff_completedBetaLFunction (by linarith)).mpr hz
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4Char
    (.inl chi4Char_ne_one) hs hL

theorem completedBetaLFunction_ne_zero_of_re_le_zero {s : ℂ} (hs : s.re ≤ 0) :
    completedBetaLFunction s ≠ 0 := by
  rw [← completedBetaLFunction_one_sub s]
  apply completedBetaLFunction_ne_zero_of_one_le_re
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- `BetaCompletedRH`, `BetaStripRH`, and right-half-strip nonvanishing of
`dirichletBetaLFunction` are all logically equivalent. -/
theorem betaCompletedRH_iff_right_strip_free :
    BetaCompletedRH ↔
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → dirichletBetaLFunction s ≠ 0 := by
  constructor
  · intro hRH s hhalf hone hzero
    have hcomp : completedBetaLFunction s = 0 :=
      (dirichletBetaLFunction_eq_zero_iff_completedBetaLFunction (by linarith)).mp hzero
    have hre := hRH s hcomp
    linarith
  · intro hfree s hcomp
    have hlt1 : s.re < 1 := by
      by_contra hge1
      exact completedBetaLFunction_ne_zero_of_one_le_re (le_of_not_gt hge1) hcomp
    have hgt0 : 0 < s.re := by
      by_contra hle0
      exact completedBetaLFunction_ne_zero_of_re_le_zero (le_of_not_gt hle0) hcomp
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 1 / 2 < (1 - s).re := by
        simp only [Complex.sub_re, Complex.one_re]; linarith
      have h2 : (1 - s).re < 1 := by
        simp only [Complex.sub_re, Complex.one_re]; linarith
      have hcomp' : completedBetaLFunction (1 - s) = 0 := by
        rwa [completedBetaLFunction_one_sub]
      have hL' : dirichletBetaLFunction (1 - s) = 0 :=
        (dirichletBetaLFunction_eq_zero_iff_completedBetaLFunction (by linarith)).mpr hcomp'
      exact hfree (1 - s) h1 h2 hL'
    · have hL : dirichletBetaLFunction s = 0 :=
        (dirichletBetaLFunction_eq_zero_iff_completedBetaLFunction (by linarith)).mpr hcomp
      exact hfree s hgt hlt1 hL

theorem betaCompletedRH_iff_betaStripRH :
    BetaCompletedRH ↔ BetaStripRH := by
  constructor
  · intro hRH s h0 _h1 hzero
    exact hRH s ((dirichletBetaLFunction_eq_zero_iff_completedBetaLFunction (by linarith)).mp hzero)
  · intro hstrip
    rw [betaCompletedRH_iff_right_strip_free]
    intro s hhalf hone hzero
    have hre := hstrip s (by linarith) hone hzero
    linarith

/-- Mathlib's `RiemannHypothesis` is equivalent to nonvanishing of `riemannZeta` on the
open right half-strip `1 / 2 < s.re ∧ s.re < 1`. -/
theorem riemannHypothesis_iff_riemannZeta_right_strip_free :
    RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  constructor
  · intro hRH s hhalf hone hzero
    have hnot_neg_even : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hs1 : s ≠ 1 := by
      rintro rfl
      norm_num at hone
    have hre := hRH s hzero hnot_neg_even hs1
    linarith
  · intro hfree s hzero hnot_neg_even _hs1
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [riemannZeta_zero] at hzero
      norm_num at hzero
    have hgamma : Complex.Gammaℝ s ≠ 0 := by
      intro hg
      rw [Complex.Gammaℝ_eq_zero_iff] at hg
      rcases hg with ⟨m, hm⟩
      rcases m with _ | n
      · simp at hm
        exact hs0 hm
      · apply hnot_neg_even
        refine ⟨n, ?_⟩
        rw [hm]
        push_cast
        ring
    have hcomp : completedRiemannZeta s = 0 := by
      have hdef := riemannZeta_def_of_ne_zero hs0
      rw [hzero] at hdef
      exact (div_eq_zero_iff.mp hdef.symm).resolve_right hgamma
    have hlt1 : s.re < 1 := by
      by_contra hge1
      exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hge1) hzero
    have hgt0 : 0 < s.re := by
      by_contra hle0
      have hge1' : 1 ≤ (1 - s).re := by
        simp only [Complex.sub_re, Complex.one_re]
        linarith [le_of_not_gt hle0]
      have hs'_ne0 : 1 - s ≠ 0 := by
        intro h0
        rw [h0] at hge1'
        norm_num at hge1'
      have hzeta' : riemannZeta (1 - s) = 0 := by
        rw [riemannZeta_def_of_ne_zero hs'_ne0, completedRiemannZeta_one_sub, hcomp, zero_div]
      exact riemannZeta_ne_zero_of_one_le_re hge1' hzeta'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 1 / 2 < (1 - s).re := by
        simp only [Complex.sub_re, Complex.one_re]; linarith
      have h2 : (1 - s).re < 1 := by
        simp only [Complex.sub_re, Complex.one_re]; linarith
      have hs'_ne0 : 1 - s ≠ 0 := by
        intro h0
        rw [h0] at h1
        norm_num at h1
      have hzeta' : riemannZeta (1 - s) = 0 := by
        rw [riemannZeta_def_of_ne_zero hs'_ne0, completedRiemannZeta_one_sub, hcomp, zero_div]
      exact hfree (1 - s) h1 h2 hzeta'
    · exact hfree s hgt hlt1 hzero

/-- **Master Dedekind–Hurwitz Equivalence Theorem**:
Nonvanishing of `gaussianDedekindLFunction` (`ζ(0, s) * 4^(-s) (ζ(1/4, s) - ζ(3/4, s))`)
on the open right half-strip `1 / 2 < s.re ∧ s.re < 1` is logically equivalent to
`RiemannHypothesis ∧ BetaCompletedRH`. -/
theorem gaussianDedekindRightStripFree_iff_riemannHypothesis_and_betaCompletedRH :
    GaussianDedekindRightStripFree ↔ (RiemannHypothesis ∧ BetaCompletedRH) := by
  rw [riemannHypothesis_iff_riemannZeta_right_strip_free, betaCompletedRH_iff_right_strip_free]
  unfold GaussianDedekindRightStripFree gaussianDedekindLFunction
  constructor
  · intro hfree
    refine ⟨fun s h1 h2 hz => hfree s h1 h2 (by simp [hz]),
      fun s h1 h2 hb => hfree s h1 h2 (by simp [hb])⟩
  · rintro ⟨hzeta, hbeta⟩ s h1 h2 hprod
    rcases mul_eq_zero.mp hprod with hz | hb
    · exact hzeta s h1 h2 hz
    · exact hbeta s h1 h2 hb

/-- General character reduction: eliminating zeros of `quadraticDedekindLFunction χ` on
`1 / 2 < s.re ∧ s.re < 1` implies `RiemannHypothesis` and eliminates all right-half-strip
zeros of `DirichletCharacter.LFunction χ`. -/
theorem quadraticDedekindRightStripFree_implies_riemannHypothesis_and_LFunction_right_strip
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hfree : QuadraticDedekindRightStripFree χ) :
    RiemannHypothesis ∧
      (∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s ≠ 0) := by
  rw [riemannHypothesis_iff_riemannZeta_right_strip_free]
  refine ⟨fun s h1 h2 hz => hfree s h1 h2 ?_, fun s h1 h2 hL => hfree s h1 h2 ?_⟩
  · unfold quadraticDedekindLFunction; simp [hz]
  · unfold quadraticDedekindLFunction; simp [hL]

/-!
## 3. Typed two-bound excess-per-lane comparator / challenge architecture
-/

/-- Excess per lane `e(T) = (J(T^+) - H(T) - B_low) / n` of an admissible placed tensor. -/
def excessPerLane (J H Blow : ℝ) (lanes : ℕ) : ℝ :=
  (J - H - Blow) / (lanes : ℝ)

/-- The two Galois conjugacy classes of an imaginary quadratic extension `K / ℚ`:
`split` (`h = 1`, untwisted Frobenius) and `inert` (`h = conj`, conjugation-twisted Frobenius). -/
inductive QuadraticGaloisClass
  | split
  | inert
  deriving DecidableEq, Repr

/-- Class indicator `(1 ± χ) / 2` selecting primes whose Frobenius matches the chosen class. -/
def QuadraticGaloisClass.indicator (cls : QuadraticGaloisClass) (chiVal : ℝ) : ℝ :=
  match cls with
  | .split => splitClassProjector chiVal
  | .inert => inertClassProjector chiVal

theorem QuadraticGaloisClass.indicator_sum (chiVal : ℝ) :
    QuadraticGaloisClass.indicator .split chiVal +
      QuadraticGaloisClass.indicator .inert chiVal = 1 :=
  (galois_class_projector_decomposition chiVal).1

/-- A prime-excess window at scale `m` and auxiliary prime `q`: a finite set of unramified
primes belonging to a chosen Galois conjugacy class `cls` whose Dwork/ERH prime-slope sum
`∑ d_p log p` exceeds `(log q) / 2 + excessMargin` with `0 < excessMargin`. -/
structure PrimeExcessWindow (q : ℕ) where
  scale : ℕ
  cls : QuadraticGaloisClass
  primes : Finset ℕ
  scale_ge_two : 2 ≤ scale
  excessMargin : ℝ
  excessMargin_pos : 0 < excessMargin
  primeSlopeSum_ge :
    Real.log (q : ℝ) / 2 + excessMargin ≤
      ∑ p ∈ primes, (erhPrimeSlope p : ℝ) * Real.log (p : ℝ)

/-- **Producer Interface 1 (`DedekindPrimeExcessProducer`)**:
From any hypothetical right-half-strip zero `ρ` (`1 / 2 < ρ.re < 1`) of a Dedekind L-function
`Lfn`, produces an auxiliary prime `q ≥ 2`, an unbounded digit schedule `digits k → ∞`,
and a sequence of prime-excess windows. -/
structure DedekindPrimeExcessProducer (Lfn : ℂ → ℂ) where
  produce :
    ∀ ρ : ℂ, 1 / 2 < ρ.re → ρ.re < 1 → Lfn ρ = 0 →
      ∃ (q : ℕ) (_ : 2 ≤ q) (digits : ℕ → ℕ) (_ : ℕ → PrimeExcessWindow q),
        ∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → M ≤ digits k

/-- Sequence of admissible placed tensors evaluated along a scale schedule, recording
the char-`0` geometric functional `H`, char-`q` residue functional `J`, low-frequency
boundary budget `Blow`, and lane count `lanes > 0`. -/
structure AdmissiblePlacedTensorSchedule (q : ℕ) (digits : ℕ → ℕ) where
  J : ℕ → ℝ
  H : ℕ → ℝ
  Blow : ℕ → ℝ
  lanes : ℕ → ℕ
  lanes_pos : ∀ k : ℕ, 0 < lanes k

/-- Excess per lane along an `AdmissiblePlacedTensorSchedule`. -/
def AdmissiblePlacedTensorSchedule.laneExcess {q : ℕ} {digits : ℕ → ℕ}
    (T : AdmissiblePlacedTensorSchedule q digits) (k : ℕ) : ℝ :=
  excessPerLane (T.J k) (T.H k) (T.Blow k) (T.lanes k)

/-- **Consumer Interface 2 (`ArithmeticUpperBoundConsumer`)**:
Given a schedule of prime-excess windows at auxiliary prime `q`, every admissible placed
tensor schedule satisfies `e(T_k) ≤ eps k` with `eps k → 0` as `k → ∞`. -/
structure ArithmeticUpperBoundConsumer where
  upperBound :
    ∀ (q : ℕ) (_ : 2 ≤ q) (digits : ℕ → ℕ) (_ : ℕ → PrimeExcessWindow q)
      (T : AdmissiblePlacedTensorSchedule q digits),
      ∃ eps : ℕ → ℝ,
        (∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → eps k < η) ∧
        (∀ k : ℕ, T.laneExcess k ≤ eps k)

/-- **Constructor Interface 3 (`GeometricDigitConstructor`)**:
For any auxiliary prime `q ≥ 2` and digit count schedule `digits`, constructs an admissible
placed tensor schedule `T` whose excess per lane grows linearly in `digits k`:
`c0 * digits k - rem k ≤ e(T_k)` with `c0 > 0` and `rem k = o(digits k)`. -/
structure GeometricDigitConstructor where
  construct :
    ∀ (q : ℕ) (_ : 2 ≤ q) (digits : ℕ → ℕ),
      ∃ (T : AdmissiblePlacedTensorSchedule q digits) (c0 : ℝ) (rem : ℕ → ℝ),
        0 < c0 ∧
        (∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → rem k ≤ η * (digits k : ℝ)) ∧
        (∀ k : ℕ, c0 * (digits k : ℝ) - rem k ≤ T.laneExcess k)

/-- **Asymptotic Excess-Per-Lane Contradiction Engine**:
No sequence `e : ℕ → ℝ` can simultaneously satisfy `e k ≤ eps k → 0` and
`c0 * digits k - rem k ≤ e k` (`c0 > 0`, `rem k = o(digits k)`) along `digits k → ∞`. -/
theorem excess_per_lane_asymptotic_contradiction
    (e eps rem : ℕ → ℝ) (digits : ℕ → ℕ) (c0 : ℝ)
    (hc0 : 0 < c0)
    (hdigits : ∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → M ≤ digits k)
    (heps : ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → eps k < η)
    (hrem : ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → rem k ≤ η * (digits k : ℝ))
    (hupper : ∀ k : ℕ, e k ≤ eps k)
    (hlower : ∀ k : ℕ, c0 * (digits k : ℝ) - rem k ≤ e k) :
    False := by
  obtain ⟨K1, hK1⟩ := heps 1 zero_lt_one
  obtain ⟨K2, hK2⟩ := hrem (c0 / 2) (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / c0)
  obtain ⟨K3, hK3⟩ := hdigits M
  let k : ℕ := max K1 (max K2 K3)
  have hk1 : K1 ≤ k := le_max_left _ _
  have hk2 : K2 ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hk3 : K3 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have he_lt_one : e k < 1 := (hupper k).trans_lt (hK1 k hk1)
  have hrem_le : rem k ≤ (c0 / 2) * (digits k : ℝ) := hK2 k hk2
  have hdig_ge : (M : ℝ) ≤ (digits k : ℝ) := Nat.cast_le.mpr (hK3 k hk3)
  have hM_mul : 1 < (c0 / 2) * (M : ℝ) := by
    have hc0_ne : c0 ≠ 0 := ne_of_gt hc0
    have hprod : (c0 / 2) * (2 / c0) = 1 := by
      field_simp [hc0_ne]
    calc (1 : ℝ) = (c0 / 2) * (2 / c0) := hprod.symm
      _ < (c0 / 2) * (M : ℝ) := mul_lt_mul_of_pos_left hM (by linarith)
  have he_gt_one : 1 < e k := by
    have hhalf : (c0 / 2) * (M : ℝ) ≤ (c0 / 2) * (digits k : ℝ) :=
      mul_le_mul_of_nonneg_left hdig_ge (by linarith)
    linarith [hlower k, hrem_le, hhalf, hM_mul]
  linarith

/-- **Comparator Zero-Elimination Theorem**:
Any L-function `Lfn : ℂ → ℂ` equipped with a `DedekindPrimeExcessProducer` and paired with
`ArithmeticUpperBoundConsumer` and `GeometricDigitConstructor` has no zeros in the open
right half-strip `1 / 2 < s.re ∧ s.re < 1`. -/
theorem comparator_eliminates_right_strip_zeros
    {Lfn : ℂ → ℂ}
    (producer : DedekindPrimeExcessProducer Lfn)
    (consumer : ArithmeticUpperBoundConsumer)
    (constructor : GeometricDigitConstructor) :
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → Lfn s ≠ 0 := by
  intro ρ hhalf hone hzero
  obtain ⟨q, hq, digits, window, hdigits⟩ := producer.produce ρ hhalf hone hzero
  obtain ⟨T, c0, rem, hc0, hrem, hlower⟩ := constructor.construct q hq digits
  obtain ⟨eps, heps, hupper⟩ := consumer.upperBound q hq digits window T
  exact excess_per_lane_asymptotic_contradiction
    T.laneExcess eps rem digits c0 hc0 hdigits heps hrem hupper hlower

/-- **Dedekind–Hurwitz Challenge Master Theorem (`ζ_ℚ(i) = ζ · β`)**:
Supplying the three producer/consumer/constructor interfaces for `gaussianDedekindLFunction`
discharges `GaussianDedekindRightStripFree`, and therefore proves **both**
Mathlib's `RiemannHypothesis` and `BetaCompletedRH` (hence `BetaStripRH`). -/
theorem challenge_comparator_implies_riemannHypothesis_and_betaCompletedRH
    (producer : DedekindPrimeExcessProducer gaussianDedekindLFunction)
    (consumer : ArithmeticUpperBoundConsumer)
    (constructor : GeometricDigitConstructor) :
    RiemannHypothesis ∧ BetaCompletedRH := by
  rw [← gaussianDedekindRightStripFree_iff_riemannHypothesis_and_betaCompletedRH]
  exact comparator_eliminates_right_strip_zeros producer consumer constructor

/-- **General Quadratic `ℚ(√-d)` Dedekind–Hurwitz Challenge Theorem**:
Supplying the three producer/consumer/constructor interfaces for `quadraticDedekindLFunction χ`
proves `RiemannHypothesis` and eliminates all right-half-strip zeros of
`DirichletCharacter.LFunction χ`. -/
theorem challenge_comparator_implies_quadratic_LFunction_right_strip
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (producer : DedekindPrimeExcessProducer (quadraticDedekindLFunction χ))
    (consumer : ArithmeticUpperBoundConsumer)
    (constructor : GeometricDigitConstructor) :
    RiemannHypothesis ∧
      (∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s ≠ 0) := by
  apply quadraticDedekindRightStripFree_implies_riemannHypothesis_and_LFunction_right_strip χ
  exact comparator_eliminates_right_strip_zeros producer consumer constructor

/-!
## 4. Certified shtuka / lemniscate / Dwork local supply bundle
-/

/-- Strict positivity of `erhPrimeSlope p = (p - 1) / p^2` at every prime `p`. -/
theorem erhPrimeSlope_pos {p : ℕ} (hp : Nat.Prime p) :
    (0 : ℚ) < erhPrimeSlope p := by
  unfold erhPrimeSlope
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  exact div_pos (by linarith) (sq_pos_of_pos (by linarith))

/-- Record of the unconditional shtuka geometry, lemniscate `[p]` vs. `τ_p` placement,
local `√-d` Dwork congruences, and algebraic multiplicity primitives certified across
`ShtukaMultiplicity`. -/
structure CertifiedLocalShtukaDworkSupply where
  primeEdge_separates_scales :
    ∀ (m n : ℕ), 2 ≤ m → m < n → primeEdgeU m < primeEdgeU n
  cm_torus_split_iff :
    ∀ (p : ℕ) [Fact p.Prime],
      (∃ π : GaussianInt,
        (p : GaussianInt) = π * star π ∧ ¬ IsUnit π ∧ ¬ Associated π (star π)) ↔
      p % 4 = 1
  doubling_moves_primeEdge_inward :
    ∀ (n : ℕ), 2 ≤ n →
      1 < lemniscateDoubleU (primeEdgeU n) ∧ lemniscateDoubleU (primeEdgeU n) < primeEdgeU n
  dedekind_inert_heightTwo_cancellation :
    ∀ (p : ℕ), 2 ≤ p →
      primeWeight p - weightTwo (p : ℝ) / 2 =
        2 * Real.log (p : ℝ) / ((p : ℝ) ^ 2 - 1)
  erh_slope_pos :
    ∀ p : ℕ, Nat.Prime p → (0 : ℚ) < erhPrimeSlope p
  artinHasse_dominates_erh_slope :
    ∀ (p j : ℕ), 2 ≤ p → 2 ≤ j → ∀ (r : ℕ),
      (r : ℚ) * (p : ℚ) ^ j * erhPrimeSlope p ≤
        (r : ℚ) * (((p : ℚ) ^ j - 1) / ((p : ℚ) - 1) - (j : ℚ))
  all_primes_quadratic_split_and_inert :
    ∀ (p : ℕ) [Fact p.Prime],
      (p = 2 ∧
        (∀ z : HalfQuadInt 2,
          (2 : HalfQuadInt 2) ∣ z ^ 2 + ((2 - 1).factorial : HalfQuadInt 2) * z) ∧
        (∀ z : HalfQuadInt 1,
          (2 : HalfQuadInt 1) ∣
            (HalfQuadInt.conj z) ^ 2 + ((2 - 1).factorial : HalfQuadInt 1) * z)) ∨
      (p ≠ 2 ∧
        (∃ d : ℕ, 0 < d ∧ legendreSym p (-(d : ℤ)) = 1 ∧
          ∀ z : Zsqrtd (-(d : ℤ)),
            (p : Zsqrtd (-(d : ℤ))) ∣ z ^ p + ((p - 1).factorial : Zsqrtd (-(d : ℤ))) * z) ∧
        (∃ d : ℕ, 0 < d ∧ legendreSym p (-(d : ℤ)) = -1 ∧
          ∀ z : Zsqrtd (-(d : ℤ)),
            (p : Zsqrtd (-(d : ℤ))) ∣
              (star z) ^ p + ((p - 1).factorial : Zsqrtd (-(d : ℤ))) * z))
  auxiliary_digit_mask_card :
    ∀ (q m : ℕ) [NeZero q],
      Fintype.card (Fin (q ^ m) × ZMod q × ZMod q) = q ^ (m + 2)
  slope_tag_full_multiplicity :
    ∀ (m : ℕ), 2 ≤ m → ∀ (β : ℝ),
      1 / (m : ℝ) ≤ β → β < 1 / ((m : ℝ) - 1) →
      ∀ (s : Fin m → ℝ), ∑ i : Fin m, s i = 1 → (∀ i : Fin m, s i ≤ β) →
        ∀ i : Fin m, 1 - ((m - 1 : ℕ) : ℝ) * β ≤ s i ∧ s i ≤ β ∧ 0 < s i
  bit_filter_hasse_vanishing :
    ∀ (A : Type) [CommRing A] (k : ℕ), 1 ≤ k → ∀ (M : A), M * M = M →
      let shifted : Polynomial A :=
        (bitFilterPoly (Polynomial A) k).eval (Polynomial.C M + Polynomial.X)
      shifted.coeff 0 = M ∧ ∀ i : ℕ, 1 ≤ i → i < k → shifted.coeff i = 0

/-- Unconditional witness inhabiting `CertifiedLocalShtukaDworkSupply`. -/
def certifiedLocalShtukaDworkSupply : CertifiedLocalShtukaDworkSupply where
  primeEdge_separates_scales := fun _ _ hm hmn => primeEdgeU_strictMono hm hmn
  cm_torus_split_iff := fun p _ => cm_endomorphism_splits_distinct_conjugates_iff p
  doubling_moves_primeEdge_inward := fun _ hn => one_lt_lemniscateDoubleU_lt_self hn
  dedekind_inert_heightTwo_cancellation := fun _ hp => (primeWeight_vs_lemniscate_weightTwo hp).1
  erh_slope_pos := fun _ hp => erhPrimeSlope_pos hp
  artinHasse_dominates_erh_slope := fun _ _ hp hj r =>
    dwork_artinHasse_slope_ge_erhPrimeSlope hp hj r
  all_primes_quadratic_split_and_inert := fun p _ =>
    every_prime_has_split_and_inert_quadratic_dwork p
  auxiliary_digit_mask_card := fun _ _ _ => card_erhDigitMaskSpace
  slope_tag_full_multiplicity := fun _ hm _ hlo hhi s hsum hspec =>
    slope_tag_full_multiplicity_at_one hm hlo hhi s hsum hspec
  bit_filter_hasse_vanishing := fun _ _ _ hk _ hM =>
    bitFilterPoly_idempotent_hasse_vanishing hk hM

end
end F1.ThetaLinkModel
