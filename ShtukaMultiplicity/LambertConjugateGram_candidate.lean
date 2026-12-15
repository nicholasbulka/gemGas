import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import F1.ThetaLinkModel.TreeFunction_candidate
import F1.ThetaLinkModel.GaussianTwistedLink_candidate

/-!
# Lambert two-branch decoding and conjugate-pair Gram compression

This module formalizes two foundational pieces connecting the exponential-cover
comparison function `g(z) = exp z / z` and the forward Tree map `F(z) = z exp(-z)`
to the `m = 2` multiplicity test:

1. **Reciprocal organizing identity and real two-branch Lambert decoding**:
   On the punctured complex plane `comparison t * treeForward t = 1`. On the real
   line `realTreeForward x = x * exp(-x)` is strictly increasing on `(-∞, 1]` and
   strictly decreasing on `[1, ∞)`. For every integer `n ≥ 2`, the prime weight
   `w_n = log n / (n - 1)` and its dilated partner `n * w_n` satisfy
   `0 < w_n < 1 < n * w_n` and `realTreeForward w_n = realTreeForward (n * w_n)`.
   Thus `(w_n, n * w_n)` is the unique pair of real solutions on opposite sides
   of the critical point `1`, and their separation `n * w_n - w_n` recovers `log n`.

2. **Conjugate-pair `2 × 2` evaluation and strict Hadamard compression**:
   At any complex fixed point `exp α = α`, conjugation symmetry (`x`-axis reflection)
   gives `exp (conj α) = conj α`, `α.im ≠ 0`, and `‖α‖^2 = exp (2 * α.re)`.
   Evaluating `{g, g'}` at `(α, conj α)` cancels the real part in the determinant,
   giving a strictly positive Gram volume `4 * α.im ^ 2 / exp (4 * α.re)` that is
   strictly smaller than the Hadamard column-norm product at every fixed point.
-/

namespace F1.ThetaLinkModel
noncomputable section

open F1.ExponentialCoverFlow

/-- The organizing reciprocal identity `g(t) * F(t) = 1` away from zero. -/
theorem comparison_mul_treeForward {t : ℂ} (ht : t ≠ 0) :
    comparison t * treeForward t = 1 := by
  unfold comparison treeForward
  have hexp : Complex.exp t * Complex.exp (-t) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc (Complex.exp t / t) * (t * Complex.exp (-t))
      = (t / t) * (Complex.exp t * Complex.exp (-t)) := by ring
    _ = 1 * 1 := by rw [div_self ht, hexp]
    _ = 1 := mul_one 1

/-- The forward Tree map is the reciprocal of the comparison function away from zero. -/
theorem treeForward_eq_inv_comparison {t : ℂ} (ht : t ≠ 0) :
    treeForward t = (comparison t)⁻¹ := by
  have h := comparison_mul_treeForward ht
  rw [mul_comm] at h
  exact eq_inv_of_mul_eq_one_left h

/-- The real forward Tree map `x * exp(-x)`. -/
def realTreeForward (x : ℝ) : ℝ := x * Real.exp (-x)

/-- Compatibility of the real and complex forward Tree maps. -/
theorem ofReal_realTreeForward (x : ℝ) :
    ((realTreeForward x : ℝ) : ℂ) = treeForward (x : ℂ) := by
  simp [realTreeForward, treeForward, Complex.ofReal_exp]

/-- Derivative of the real forward Tree map. -/
theorem hasDerivAt_realTreeForward (x : ℝ) :
    HasDerivAt realTreeForward ((1 - x) * Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  convert h1.mul h2 using 1
  ring

/-- `realTreeForward` is continuous everywhere. -/
theorem continuous_realTreeForward : Continuous realTreeForward :=
  continuous_id.mul (Real.continuous_exp.comp continuous_neg)

/-- On the principal real branch `(-∞, 1]`, `realTreeForward` is strictly increasing. -/
theorem strictMonoOn_realTreeForward_Iic :
    StrictMonoOn realTreeForward (Set.Iic 1) := by
  intro a ha b hb hab
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope realTreeForward
    (fun y => (1 - y) * Real.exp (-y)) hab
    continuous_realTreeForward.continuousOn
    (fun y _ => hasDerivAt_realTreeForward y)
  have hc1 : c < 1 := lt_of_lt_of_le hc.2 hb
  have hpos_deriv : 0 < (1 - c) * Real.exp (-c) :=
    mul_pos (by linarith) (Real.exp_pos (-c))
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [hslope, lt_div_iff₀ hba, zero_mul] at hpos_deriv
  linarith

/-- On the secondary real branch `[1, ∞)`, `realTreeForward` is strictly decreasing. -/
theorem strictAntiOn_realTreeForward_Ici :
    StrictAntiOn realTreeForward (Set.Ici 1) := by
  intro a ha b hb hab
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope realTreeForward
    (fun y => (1 - y) * Real.exp (-y)) hab
    continuous_realTreeForward.continuousOn
    (fun y _ => hasDerivAt_realTreeForward y)
  have hc1 : 1 < c := lt_of_le_of_lt ha hc.1
  have hneg_deriv : (1 - c) * Real.exp (-c) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos (-c))
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [hslope, div_lt_iff₀ hba, zero_mul] at hneg_deriv
  linarith

/-- For `n ≥ 2`, the prime weight `log n / (n - 1)` is strictly positive. -/
theorem primeWeight_pos {n : ℕ} (hn : 2 ≤ n) : 0 < primeWeight n := by
  unfold primeWeight
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  exact div_pos (Real.log_pos hn1) (by linarith)

/-- For `n ≥ 2`, the prime weight lies strictly below the critical point `1`
(corresponding to the principal Lambert branch). -/
theorem primeWeight_lt_one {n : ℕ} (hn : 2 ≤ n) : primeWeight n < 1 := by
  unfold primeWeight
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hexp : (n : ℝ) < Real.exp ((n : ℝ) - 1) := by
    have h := Real.add_one_lt_exp (ne_of_gt hpos)
    linarith
  have hlog : Real.log n < (n : ℝ) - 1 :=
    (Real.log_lt_iff_lt_exp (by linarith)).mpr hexp
  exact (div_lt_one hpos).mpr hlog

/-- For `n ≥ 2`, the dilated weight `n * primeWeight n` equals `primeWeight n + log n`. -/
theorem mul_primeWeight_eq_add_log {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * primeWeight n = primeWeight n + Real.log n := by
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold primeWeight
  field_simp
  ring

/-- For `n ≥ 2`, the dilated weight `n * primeWeight n` lies strictly above the
critical point `1` (corresponding to the secondary real Lambert branch). -/
theorem one_lt_mul_primeWeight {n : ℕ} (hn : 2 ≤ n) :
    1 < (n : ℝ) * primeWeight n := by
  unfold primeWeight
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hy_ne : (1 : ℝ) / n - 1 ≠ 0 := by
    have : (1 : ℝ) / n < 1 := (div_lt_one hnpos).mpr (by linarith)
    linarith
  have hexp_inv : (1 : ℝ) / n < Real.exp ((1 : ℝ) / n - 1) := by
    have h := Real.add_one_lt_exp hy_ne
    linarith
  have hexp : Real.exp (1 - (1 : ℝ) / n) < n := by
    have hprod : Real.exp ((1 : ℝ) / n - 1) * Real.exp (1 - (1 : ℝ) / n) = 1 := by
      rw [← Real.exp_add]
      have h0 : ((1 : ℝ) / n - 1) + (1 - (1 : ℝ) / n) = 0 := by ring
      rw [h0, Real.exp_zero]
    have hmul1 := mul_lt_mul_of_pos_right hexp_inv (Real.exp_pos (1 - (1 : ℝ) / n))
    rw [hprod] at hmul1
    have hmul2 := mul_lt_mul_of_pos_left hmul1 hnpos
    have hcancel : (n : ℝ) * ((1 : ℝ) / n * Real.exp (1 - (1 : ℝ) / n)) =
        Real.exp (1 - (1 : ℝ) / n) := by
      field_simp
    linarith
  have hlog : 1 - (1 : ℝ) / n < Real.log n := by
    rw [← Real.log_exp (1 - (1 : ℝ) / n)]
    exact Real.log_lt_log (Real.exp_pos _) hexp
  rw [← mul_div_assoc, one_lt_div hn1]
  have hmul := mul_lt_mul_of_pos_left hlog hnpos
  have hsimp : (n : ℝ) * (1 - (1 : ℝ) / n) = (n : ℝ) - 1 := by
    field_simp
  linarith

/-- `realTreeForward` takes the exact same value on `primeWeight n` and `n * primeWeight n`. -/
theorem realTreeForward_mul_primeWeight {n : ℕ} (hn : 2 ≤ n) :
    realTreeForward ((n : ℝ) * primeWeight n) = realTreeForward (primeWeight n) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold realTreeForward
  rw [mul_primeWeight_eq_add_log hn]
  have hexp : Real.exp (-(primeWeight n + Real.log n)) =
      Real.exp (-primeWeight n) * (n : ℝ)⁻¹ := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hnpos]
  rw [hexp, ← mul_primeWeight_eq_add_log hn]
  field_simp

/-- Two-branch Lambert decoding theorem: `(primeWeight n, n * primeWeight n)` is the
unique pair `(u, v)` with `u ≤ 1 ≤ v` attaining the prime-weight Tree value, and their
difference `v - u` decodes `log n`. -/
theorem lambert_two_branch_decode {n : ℕ} (hn : 2 ≤ n) {u v : ℝ}
    (hu : u ≤ 1) (hv : 1 ≤ v)
    (hfu : realTreeForward u = realTreeForward (primeWeight n))
    (hfv : realTreeForward v = realTreeForward (primeWeight n)) :
    u = primeWeight n ∧ v = (n : ℝ) * primeWeight n ∧ v - u = Real.log n := by
  have hw_le : primeWeight n ≤ 1 := (primeWeight_lt_one hn).le
  have hnw_ge : 1 ≤ (n : ℝ) * primeWeight n := (one_lt_mul_primeWeight hn).le
  have hu_eq : u = primeWeight n :=
    strictMonoOn_realTreeForward_Iic.injOn hu hw_le hfu
  have hv_eq : v = (n : ℝ) * primeWeight n := by
    apply strictAntiOn_realTreeForward_Ici.injOn hv hnw_ge
    rw [hfv, ← realTreeForward_mul_primeWeight hn]
  refine ⟨hu_eq, hv_eq, ?_⟩
  rw [hu_eq, hv_eq, mul_primeWeight_eq_add_log hn]
  ring

/-!
## Conjugate fixed-point pair and `2 × 2` Gram compression
-/

/-- Every complex fixed point `exp α = α` is nonzero. -/
theorem exp_fixed_ne_zero {α : ℂ} (hα : Complex.exp α = α) : α ≠ 0 := by
  rw [← hα]
  exact Complex.exp_ne_zero α

/-- Complex conjugation (`x`-axis reflection) preserves fixed points of `exp`. -/
theorem exp_fixed_conj {α : ℂ} (hα : Complex.exp α = α) :
    Complex.exp ((starRingEnd ℂ) α) = (starRingEnd ℂ) α := by
  rw [Complex.exp_conj, hα]

/-- No fixed point of `exp` lies on the real axis. -/
theorem exp_fixed_im_ne_zero {α : ℂ} (hα : Complex.exp α = α) : α.im ≠ 0 := by
  intro him
  have hre_eq : (α.re : ℂ) = α := by
    apply Complex.ext <;> simp [him]
  have hexp_real : Real.exp α.re = α.re := by
    have h1 : Complex.exp (α.re : ℂ) = (α.re : ℂ) := by rwa [hre_eq]
    rw [← Complex.ofReal_exp] at h1
    exact Complex.ofReal_injective h1
  have hbound := Real.add_one_le_exp α.re
  linarith

/-- At a fixed point `exp α = α`, `‖α‖^2 = exp(2 * α.re)`. -/
theorem normSq_of_exp_fixed {α : ℂ} (hα : Complex.exp α = α) :
    Complex.normSq α = Real.exp (2 * α.re) := by
  have hnorm : ‖α‖ = Real.exp α.re := by
    calc ‖α‖ = ‖Complex.exp α‖ := by rw [hα]
      _ = Real.exp α.re := Complex.norm_exp α
  rw [Complex.normSq_eq_norm_sq, hnorm, sq, ← Real.exp_add]
  congr 1
  ring

/-- Derivative of `comparison z = exp z / z` away from zero. -/
theorem hasDerivAt_comparison {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt comparison (Complex.exp z * (z - 1) / z ^ 2) z := by
  unfold comparison
  convert (Complex.hasDerivAt_exp z).div (hasDerivAt_id z) hz using 1
  dsimp only [id]
  ring

/-- At a fixed point `exp α = α`, `comparison α = 1`. -/
theorem comparison_of_exp_fixed {α : ℂ} (hα : Complex.exp α = α) :
    comparison α = 1 := by
  unfold comparison
  rw [hα]
  exact div_self (exp_fixed_ne_zero hα)

/-- At a fixed point `exp α = α`, `comparison` has derivative `1 - α⁻¹`. -/
theorem hasDerivAt_comparison_of_exp_fixed {α : ℂ} (hα : Complex.exp α = α) :
    HasDerivAt comparison (1 - α⁻¹) α := by
  have hz := exp_fixed_ne_zero hα
  convert hasDerivAt_comparison hz using 1
  rw [hα]
  field_simp

/-- The `2 × 2` evaluation matrix of `{g, g'}` at a conjugate fixed-point pair `(α, conj α)`. -/
def conjugateEvalMatrix (α : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 1;
     1 - α⁻¹, 1 - ((starRingEnd ℂ) α)⁻¹]

/-- Determinant of the `2 × 2` conjugate evaluation matrix. -/
theorem det_conjugateEvalMatrix (α : ℂ) :
    (conjugateEvalMatrix α).det = α⁻¹ - ((starRingEnd ℂ) α)⁻¹ := by
  simp [conjugateEvalMatrix, Matrix.det_fin_two]

/-- Real-part cancellation in `det E_2(α)`: the determinant is purely imaginary,
equal to `(-2 * α.im / normSq α) * I`. -/
theorem det_conjugateEvalMatrix_eq_im (α : ℂ) :
    (conjugateEvalMatrix α).det =
      ((-2 * α.im / Complex.normSq α : ℝ) : ℂ) * Complex.I := by
  rw [det_conjugateEvalMatrix]
  by_cases hα : α = 0
  · subst hα
    simp
  · apply Complex.ext
    · simp [Complex.inv_re, Complex.normSq_conj]
    · simp [Complex.inv_im, Complex.normSq_conj]
      ring

/-- At a fixed point `exp α = α`, `det E_2(α) = (-2 * α.im / exp(2 * α.re)) * I`. -/
theorem det_conjugateEvalMatrix_of_exp_fixed {α : ℂ} (hα : Complex.exp α = α) :
    (conjugateEvalMatrix α).det =
      ((-2 * α.im / Real.exp (2 * α.re) : ℝ) : ℂ) * Complex.I := by
  rw [det_conjugateEvalMatrix_eq_im, normSq_of_exp_fixed hα]

/-- Real part of `det E_2(α)` vanishes identically. -/
theorem re_det_conjugateEvalMatrix (α : ℂ) :
    (conjugateEvalMatrix α).det.re = 0 := by
  rw [det_conjugateEvalMatrix_eq_im]
  simp

/-- Gram volume `|det E_2(α)|^2` of the conjugate evaluation matrix. -/
def conjugateGramVolume (α : ℂ) : ℝ :=
  Complex.normSq (conjugateEvalMatrix α).det

/-- At a fixed point `exp α = α`, the Gram volume is `4 * α.im ^ 2 / exp(4 * α.re)`. -/
theorem conjugateGramVolume_of_exp_fixed {α : ℂ} (hα : Complex.exp α = α) :
    conjugateGramVolume α = 4 * α.im ^ 2 / Real.exp (4 * α.re) := by
  unfold conjugateGramVolume
  rw [det_conjugateEvalMatrix_of_exp_fixed hα, map_mul, Complex.normSq_ofReal,
    Complex.normSq_I, mul_one]
  have hexp : Real.exp (2 * α.re) * Real.exp (2 * α.re) = Real.exp (4 * α.re) := by
    rw [← Real.exp_add]
    ring_nf
  calc (-2 * α.im / Real.exp (2 * α.re)) * (-2 * α.im / Real.exp (2 * α.re))
      = 4 * α.im ^ 2 / (Real.exp (2 * α.re) * Real.exp (2 * α.re)) := by ring
    _ = 4 * α.im ^ 2 / Real.exp (4 * α.re) := by rw [hexp]

/-- At every fixed point `exp α = α`, the Gram volume is strictly positive. -/
theorem conjugateGramVolume_pos_of_exp_fixed {α : ℂ} (hα : Complex.exp α = α) :
    0 < conjugateGramVolume α := by
  rw [conjugateGramVolume_of_exp_fixed hα]
  have him : 0 < α.im ^ 2 := sq_pos_of_ne_zero (exp_fixed_im_ne_zero hα)
  exact div_pos (by linarith) (Real.exp_pos _)

/-- Squared Euclidean norm of column `j` of a `2 × 2` complex matrix. -/
def colNormSq2 (M : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) : ℝ :=
  Complex.normSq (M 0 j) + Complex.normSq (M 1 j)

/-- Hadamard upper bound (product of squared column norms) for a `2 × 2` complex matrix. -/
def hadamardBound2 (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  colNormSq2 M 0 * colNormSq2 M 1

/-- Exact `2 × 2` Cauchy-Binet / Lagrange Gram defect identity:
the Hadamard bound minus `|det M|^2` equals `|⟨col_0, col_1⟩|^2`. -/
theorem hadamardBound2_sub_normSq_det (M : Matrix (Fin 2) (Fin 2) ℂ) :
    hadamardBound2 M - Complex.normSq M.det =
      Complex.normSq ((starRingEnd ℂ) (M 0 0) * M 0 1 + (starRingEnd ℂ) (M 1 0) * M 1 1) := by
  unfold hadamardBound2 colNormSq2
  rw [Matrix.det_fin_two]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- By `x`-axis symmetry, both columns of `conjugateEvalMatrix α` have equal squared norm. -/
theorem colNormSq2_conjugateEvalMatrix_symm (α : ℂ) :
    colNormSq2 (conjugateEvalMatrix α) 0 = colNormSq2 (conjugateEvalMatrix α) 1 := by
  unfold colNormSq2 conjugateEvalMatrix
  have h : (1 : ℂ) - ((starRingEnd ℂ) α)⁻¹ = (starRingEnd ℂ) (1 - α⁻¹) := by
    simp
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h, Complex.normSq_conj]

/-- Explicit column squared norm `2 + (1 - 2 * α.re) / exp(2 * α.re)` at `exp α = α`. -/
theorem colNormSq2_conjugateEvalMatrix_of_exp_fixed {α : ℂ} (hα : Complex.exp α = α) :
    colNormSq2 (conjugateEvalMatrix α) 0 =
      2 + (1 - 2 * α.re) / Real.exp (2 * α.re) := by
  have hz := exp_fixed_ne_zero hα
  have hns_pos : 0 < Complex.normSq α := Complex.normSq_pos.mpr hz
  have hns_ne : (Complex.normSq α : ℝ) ≠ 0 := hns_pos.ne'
  unfold colNormSq2 conjugateEvalMatrix
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.normSq_one]
  have h1 : Complex.normSq (1 - α⁻¹) =
      1 + (1 - 2 * α.re) / Complex.normSq α := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.inv_re, Complex.inv_im]
    have hsq : α.re * α.re + α.im * α.im = Complex.normSq α := by
      rw [Complex.normSq_apply]
    field_simp
    nlinarith [hsq]
  rw [h1, normSq_of_exp_fixed hα]
  ring

/-- Strict archimedean Hadamard compression: at every fixed point `exp α = α`,
the Gram volume is strictly smaller than the Hadamard column-norm bound. -/
theorem conjugateGramVolume_lt_hadamardBound2_of_exp_fixed {α : ℂ}
    (hα : Complex.exp α = α) :
    conjugateGramVolume α < hadamardBound2 (conjugateEvalMatrix α) := by
  have hgap := hadamardBound2_sub_normSq_det (conjugateEvalMatrix α)
  unfold conjugateGramVolume
  suffices hne :
      (starRingEnd ℂ) (conjugateEvalMatrix α 0 0) * conjugateEvalMatrix α 0 1 +
        (starRingEnd ℂ) (conjugateEvalMatrix α 1 0) * conjugateEvalMatrix α 1 1 ≠ 0 by
    have hpos : 0 < Complex.normSq
        ((starRingEnd ℂ) (conjugateEvalMatrix α 0 0) * conjugateEvalMatrix α 0 1 +
          (starRingEnd ℂ) (conjugateEvalMatrix α 1 0) * conjugateEvalMatrix α 1 1) :=
      Complex.normSq_pos.mpr hne
    linarith
  intro hzero
  simp only [conjugateEvalMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_one, mul_one, map_sub, map_inv₀] at hzero
  set w : ℂ := 1 - ((starRingEnd ℂ) α)⁻¹
  have hw_sq : 1 + w * w = 0 := hzero
  have hw_re : (1 + w * w).re = 0 := by rw [hw_sq]; rfl
  have hw_im : (1 + w * w).im = 0 := by rw [hw_sq]; rfl
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.add_im, Complex.one_im, Complex.mul_im, zero_add] at hw_re hw_im
  have hw_re_zero : w.re = 0 := by
    by_contra hne_re
    have him0 : w.im = 0 := by
      have : w.re * w.im + w.im * w.re = 2 * w.re * w.im := by ring
      rw [this] at hw_im
      rcases mul_eq_zero.mp hw_im with h2re | him0
      · exfalso
        apply hne_re
        linarith
      · exact him0
    rw [him0] at hw_re
    nlinarith
  have hw_im_sq : w.im * w.im = 1 := by
    rw [hw_re_zero] at hw_re
    linarith
  have hz := exp_fixed_ne_zero hα
  have hns_pos : 0 < Complex.normSq α := Complex.normSq_pos.mpr hz
  have hns_ne : (Complex.normSq α : ℝ) ≠ 0 := hns_pos.ne'
  have hw_coords : w.re = 1 - α.re / Complex.normSq α ∧
      w.im = -α.im / Complex.normSq α := by
    constructor
    · simp [w, Complex.inv_re, Complex.normSq_conj]
    · simp [w, Complex.inv_im, Complex.normSq_conj]
      ring
  have hx_eq : α.re = Complex.normSq α := by
    have h1 := hw_coords.1
    rw [hw_re_zero] at h1
    have h2 : α.re / Complex.normSq α = 1 := by linarith
    exact (div_eq_one_iff_eq hns_ne).mp h2
  have hy_sq : α.im ^ 2 = (Complex.normSq α) ^ 2 := by
    have h2 := hw_coords.2
    have h3 : (-α.im / Complex.normSq α) * (-α.im / Complex.normSq α) = 1 := by
      rw [← h2, hw_im_sq]
    field_simp at h3
    linarith
  have hns_def : Complex.normSq α = α.re ^ 2 + α.im ^ 2 := by
    rw [Complex.normSq_apply]
    ring
  have hns_half : Complex.normSq α = 1 / 2 := by
    nlinarith [hx_eq, hy_sq, hns_def, hns_pos]
  have hre_half : α.re = 1 / 2 := by linarith
  have hexp_eq := normSq_of_exp_fixed hα
  rw [hns_half, hre_half] at hexp_eq
  have hexp_ge : (2 : ℝ) ≤ Real.exp (2 * (1 / 2 : ℝ)) := by
    have h := Real.add_one_le_exp 1
    norm_num
    linarith
  linarith

end
end F1.ThetaLinkModel
