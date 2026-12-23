import ShtukaMultiplicity.FixedFiveGradedConvolution_candidate
import ShtukaMultiplicity.DecoupledBetaZetaExplicit_candidate
import ShtukaMultiplicity.ShtukaTwinPrimesMartingale_candidate

/-!
# Square-shell overlaps, disjoint-cell variance, prime-free `triLift` divisor forms, and decoupled `β(s)` integer divisor reduction

> **STATUS: ACTIVE FRONTIER (Shtuka Divisor-Box Derivation/Trace, Disjoint Square-Cell Variance `sample_cells` & `cells_imply_RH_and_betaGRH`, Golden-Ratio `φ = (1 + √5) / 2` Overlap Column Algebra, Exact Odd Vaughan–Dirichlet `triLift` Divisor Form, & Decoupled `β(s)` Integer Divisor-Form Reduction — Zero Tensor-Network Buzzwords)**

This module unifies and advances four active-frontier pieces on top of
`FixedFiveGradedConvolution_candidate`, `DecoupledBetaZetaExplicit_candidate`, and
`ShtukaTwinPrimesMartingale_candidate`:

1. **Shtuka Ordinal Graded Derivation & Normalized Divisor-Box Trace**:
   Alongside `d ↦ log d`, the Legendre-weighted shtuka ordinal
   `shtukaOrdinalf n = ∑_{p ∣ n} v_p(n) log p / (p - 1)` is an exact derivation on the
   Dirichlet convolution tensor (`shtukaGrade_support`) whose twice normalized input trace equals
   `shtukaOrdinalf m` (`shtukaMass_eq`).
2. **Disjoint Square-Cell Variance Identities & Conditional `RH ∧ GRH_β` Bridge**:
   Establishes `cellPrefix_eq_mean_gap`, `sample_update`, `sample_cells`, `sample_pairs`, and
   `cells_imply_RH_and_betaGRH` (`V_N = O(N) ⟹ RiemannHypothesis ∧ IntrinsicBetaCompletedRH`).
3. **Golden-Ratio `φ = (1 + √5) / 2` Two-Rectangle Overlap Column Algebra**:
   Establishes `goldenPhi_add_two_div_sqrt_five`, `mixed_residual`, and `mixed_column_error`
   (`|l (l + φ (b - a)) - l (l + 2 a)| ≤ 4 √m` for all `m ≥ 2`).
4. **Exact Prime-Free Vaughan–Dirichlet Divisor Identity & `triLift` Symmetric Form `Q_j(c)`**:
   Proves `odd_vaughan_divisor_identity` (`Λ = b * L - (D b) * 1 + (D b) * b * τ` on all odd
   `m < (j + 1)²`), constructs `triLift` explicitly at `{4 j + 1, 3 (4 j + 1), 9 (4 j + 1)}`
   with determinant `16 / 9 ≠ 0` (`triLift_moments`), and proves exact `c`-invariance
   `form_independent` (`Q_j(c) = Q_j(0)`) and `shifted_split` (`Ψ₁(j²) - j² / 2 = R_j + Q_j(c)`).
5. **Decoupled `β(s)` (`χ₄`) Prime-Free, `triLift`-Free Integer Divisor-Form Reduction**:
   Because `β(s)²` has no pole at `s = 1`, twisting `odd_vaughan_divisor_identity` by `χ₄` at
   `j = ⌊√N⌋` decomposes `chi4ChebyshevPsi N = chi4LinearTerm N + chi4DivisorForm N` for **every**
   `N ≥ 1` (`chi4_vaughan_divisor_decomposition`), with unconditional alternating-series linear bound
   `|chi4LinearTerm N| ≤ 3 √N log N` (`chi4LinearTerm_abs_le`), unconditional hyperbola divisor bound
   `|chi4DivisorSum Y| ≤ 2 √Y + 1` (`chi4DivisorSum_abs_le`), and standalone conditional reduction
   `unconditional_primeFree_chi4DivisorForm_implies_betaGRH`.
-/

namespace F1.ThetaLinkModel.FixedFive.Multi.Innovations

open Finset
open scoped ZMod

noncomputable section

/-! ## Section 1. Shtuka ordinal derivation and normalized divisor-box trace -/

/-- The shtuka ordinal `f(n) = ∑_{p ∣ n} v_p(n) log p / (p - 1)` is a derivation on the
Dirichlet/polynomial-multiplication structure constants `Graded.coeff d e k`. -/
theorem shtukaGrade_support {d e : ℕ} (hd : 0 < d) (he : 0 < e) (k : ℕ) :
    shtukaOrdinalf k * Graded.coeff d e k =
      (shtukaOrdinalf d + shtukaOrdinalf e) * Graded.coeff d e k := by
  by_cases h : d * e = k
  · subst k
    rw [shtukaOrdinalf_mul hd.ne' he.ne']
  · simp [Graded.coeff, h]

/-- Twice the normalized trace of `shtukaOrdinalf` across the divisor box of `m`. -/
def shtukaMass (m : ℕ) : ℝ :=
  2 * (∑ d ∈ m.divisors, shtukaOrdinalf d) / (m.divisors.card : ℝ)

/-- By divisor complementation `d ↔ m / d`, twice the mean of `shtukaOrdinalf` on `m.divisors`
is `shtukaOrdinalf m`. -/
theorem shtukaMass_eq {m : ℕ} (hm : 0 < m) : shtukaMass m = shtukaOrdinalf m := by
  have hc : 0 < m.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩
  rw [shtukaMass, div_eq_iff (by positivity), two_mul]
  conv_lhs =>
    rhs
    rw [← Nat.sum_div_divisors m shtukaOrdinalf]
  rw [← sum_add_distrib]
  calc
    _ = ∑ _d ∈ m.divisors, shtukaOrdinalf m := by
      refine sum_congr rfl fun d hd => ?_
      have hd0 := Nat.pos_of_mem_divisors hd
      have hdiv := (Nat.mem_divisors.mp hd).1
      have hu : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hdiv) hd0
      rw [← shtukaOrdinalf_mul hd0.ne' hu.ne', Nat.mul_div_cancel' hdiv]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem shtukaMass_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    shtukaMass (a * b) = shtukaMass a + shtukaMass b := by
  rw [shtukaMass_eq (Nat.mul_pos ha hb), shtukaMass_eq ha, shtukaMass_eq hb,
    shtukaOrdinalf_mul ha.ne' hb.ne']

/-! ## Section 2. Disjoint square-cell variance identities & conditional `RH ∧ GRH_β` bridge -/

/-- Cumulative quadratic weight `W_n = ∑_{1 ≤ j ≤ n} j²`. -/
def cellWeight (n : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 n, (j : ℝ) ^ 2

theorem cellWeight_pos {n : ℕ} (hn : 1 ≤ n) : 0 < cellWeight n := by
  have h1 : (1 : ℝ) ≤ cellWeight n := by
    simpa [cellWeight] using
      single_le_sum (f := fun j : ℕ => (j : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (left_mem_Icc.mpr hn)
  linarith

theorem cellWeight_succ (n : ℕ) :
    cellWeight (n + 1) = cellWeight n + ((n + 1 : ℕ) : ℝ) ^ 2 := by
  unfold cellWeight
  exact sum_Icc_succ_top (Nat.succ_pos n) _

/-- Weighted mean `ā_N = (∑_{1 ≤ j ≤ N} j² a_j) / W_N`. -/
def cellMean (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ j ∈ Icc 1 N, (j : ℝ) ^ 2 * a j) / cellWeight N

/-- Cumulative weighted disjoint-cell prefix `S_n = ∑_{1 ≤ k ≤ n} W_k (a_{k + 1} - a_k)`. -/
def cellPrefix (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, cellWeight k * (a (k + 1) - a k)

/-- Weighted sample variance `V_N = ∑_{1 ≤ j ≤ N} j² (a_j - ā_N)²`. -/
def cellVariance (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 N, (j : ℝ) ^ 2 * (a j - cellMean a N) ^ 2

theorem cellWeight_mul_cellMean (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    cellWeight N * cellMean a N = ∑ j ∈ Icc 1 N, (j : ℝ) ^ 2 * a j :=
  mul_div_cancel₀ _ (cellWeight_pos hN).ne'

theorem cellPrefix_eq_mean_gap (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    cellPrefix a n = cellWeight n * (a (n + 1) - cellMean a n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hw1 : cellWeight 1 = 1 := by simp [cellWeight]
    have hm1 : cellMean a 1 = a 1 := by simp [cellMean, hw1]
    simp [cellPrefix, hw1, hm1]
  | succ n hn ih =>
    have hprev : cellPrefix a (n + 1) =
        cellPrefix a n + cellWeight (n + 1) * (a (n + 2) - a (n + 1)) := by
      unfold cellPrefix
      exact sum_Icc_succ_top (Nat.succ_pos n) _
    have hm_succ : cellWeight (n + 1) * cellMean a (n + 1) =
        cellWeight n * cellMean a n + ((n + 1 : ℕ) : ℝ) ^ 2 * a (n + 1) := by
      rw [cellWeight_mul_cellMean a (Nat.succ_pos n), cellWeight_mul_cellMean a hn]
      exact sum_Icc_succ_top (Nat.succ_pos n) (fun j => (j : ℝ) ^ 2 * a j)
    have hw_succ := cellWeight_succ n
    have h2 : n + 1 + 1 = n + 2 := rfl
    rw [hprev, ih, h2, mul_sub, mul_sub, mul_sub, hm_succ, hw_succ]
    ring

theorem cellVariance_center_shift (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) (c : ℝ) :
    (∑ j ∈ Icc 1 N, (j : ℝ) ^ 2 * (a j - c) ^ 2) =
      cellVariance a N + cellWeight N * (cellMean a N - c) ^ 2 := by
  let μ := cellMean a N
  have hexp : ∀ j ∈ Icc 1 N,
      (j : ℝ) ^ 2 * (a j - c) ^ 2 =
        (j : ℝ) ^ 2 * (a j - μ) ^ 2 +
          2 * (μ - c) * ((j : ℝ) ^ 2 * a j) -
          2 * μ * (μ - c) * (j : ℝ) ^ 2 +
          (μ - c) ^ 2 * (j : ℝ) ^ 2 := fun j _ => by ring
  rw [sum_congr rfl hexp, sum_add_distrib, sum_sub_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum]
  change cellVariance a N + 2 * (μ - c) * (∑ j ∈ Icc 1 N, (j : ℝ) ^ 2 * a j) -
      2 * μ * (μ - c) * cellWeight N + (μ - c) ^ 2 * cellWeight N = _
  rw [← cellWeight_mul_cellMean a hN]
  dsimp [μ]
  ring

theorem cellVariance_second_moment (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    cellVariance a N =
      (∑ j ∈ Icc 1 N, (j : ℝ) ^ 2 * (a j) ^ 2) - cellWeight N * (cellMean a N) ^ 2 := by
  have h0 := cellVariance_center_shift a hN 0
  simp only [sub_zero] at h0
  linarith

/-- One-step variance recursion `V_{n + 1} - V_n = (n + 1)² S_n² / (W_n W_{n + 1})`. -/
theorem sample_update (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    cellVariance a (n + 1) - cellVariance a n =
      ((n + 1 : ℕ) : ℝ) ^ 2 / (cellWeight n * cellWeight (n + 1)) * (cellPrefix a n) ^ 2 := by
  have hWn : 0 < cellWeight n := cellWeight_pos hn
  have hWn1 : 0 < cellWeight (n + 1) := cellWeight_pos (Nat.succ_pos n)
  rw [cellVariance_second_moment a (Nat.succ_pos n), cellVariance_second_moment a hn,
    cellPrefix_eq_mean_gap a hn]
  have hsum2 : (∑ j ∈ Icc 1 (n + 1), (j : ℝ) ^ 2 * (a j) ^ 2) =
      (∑ j ∈ Icc 1 n, (j : ℝ) ^ 2 * (a j) ^ 2) + ((n + 1 : ℕ) : ℝ) ^ 2 * (a (n + 1)) ^ 2 :=
    sum_Icc_succ_top (Nat.succ_pos n) _
  have hm_succ : cellMean a (n + 1) =
      (cellWeight n * cellMean a n + ((n + 1 : ℕ) : ℝ) ^ 2 * a (n + 1)) / cellWeight (n + 1) := by
    rw [eq_div_iff hWn1.ne', mul_comm, cellWeight_mul_cellMean a (Nat.succ_pos n),
      cellWeight_mul_cellMean a hn]
    exact sum_Icc_succ_top (Nat.succ_pos n) (fun j => (j : ℝ) ^ 2 * a j)
  have hw_succ := cellWeight_succ n
  rw [hsum2, hm_succ, hw_succ]
  have hWn1' : cellWeight n + ((n + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by linarith
  field_simp [hWn.ne', hWn1']
  ring

/-- Main disjoint-cell variance identity `V_N = ∑_{1 ≤ n ≤ N - 1} (n + 1)² S_n² / (W_n W_{n + 1})`. -/
theorem sample_cells (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    cellVariance a N =
      ∑ n ∈ Icc 1 (N - 1),
        ((n + 1 : ℕ) : ℝ) ^ 2 / (cellWeight n * cellWeight (n + 1)) * (cellPrefix a n) ^ 2 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hw1 : cellWeight 1 = 1 := by simp [cellWeight]
    have hm1 : cellMean a 1 = a 1 := by simp [cellMean, hw1]
    simp [cellVariance, hm1]
  | succ N hN ih =>
    have hstep := sample_update a hN
    have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
    have hsum : (∑ n ∈ Icc 1 N,
        ((n + 1 : ℕ) : ℝ) ^ 2 / (cellWeight n * cellWeight (n + 1)) * (cellPrefix a n) ^ 2) =
      (∑ n ∈ Icc 1 (N - 1),
        ((n + 1 : ℕ) : ℝ) ^ 2 / (cellWeight n * cellWeight (n + 1)) * (cellPrefix a n) ^ 2) +
      ((N + 1 : ℕ) : ℝ) ^ 2 / (cellWeight N * cellWeight (N + 1)) * (cellPrefix a N) ^ 2 := by
      conv_lhs => rw [hN_eq]
      rw [sum_Icc_succ_top (by omega)]
      simp only [← hN_eq]
    rw [Nat.add_sub_cancel, hsum, ← ih]
    linarith

/-- Pairwise variance identity `2 W_N V_N = ∑_{1 ≤ i, j ≤ N} i² j² (a_i - a_j)²`. -/
theorem sample_pairs (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    2 * cellWeight N * cellVariance a N =
      ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, (i : ℝ) ^ 2 * (j : ℝ) ^ 2 * (a i - a j) ^ 2 := by
  have hexp : ∀ i ∈ Icc 1 N,
      (∑ j ∈ Icc 1 N, (i : ℝ) ^ 2 * (j : ℝ) ^ 2 * (a i - a j) ^ 2) =
        ((i : ℝ) ^ 2 * (a i) ^ 2) * cellWeight N -
          2 * ((i : ℝ) ^ 2 * a i) * (∑ j ∈ Icc 1 N, (j : ℝ) ^ 2 * a j) +
          (i : ℝ) ^ 2 * (∑ j ∈ Icc 1 N, (j : ℝ) ^ 2 * (a j) ^ 2) := by
    intro i _
    have h1 : ∀ j ∈ Icc 1 N,
        (i : ℝ) ^ 2 * (j : ℝ) ^ 2 * (a i - a j) ^ 2 =
          ((i : ℝ) ^ 2 * (a i) ^ 2) * (j : ℝ) ^ 2 -
            2 * ((i : ℝ) ^ 2 * a i) * ((j : ℝ) ^ 2 * a j) +
            (i : ℝ) ^ 2 * ((j : ℝ) ^ 2 * (a j) ^ 2) := fun j _ => by ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    rfl
  rw [sum_congr rfl hexp, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ← sum_mul]
  have hm_eq : (∑ j ∈ Icc 1 N, (j : ℝ) ^ 2 * a j) = cellWeight N * cellMean a N :=
    (cellWeight_mul_cellMean a hN).symm
  have h2sum : (∑ i ∈ Icc 1 N, 2 * ((i : ℝ) ^ 2 * a i)) = 2 * (cellWeight N * cellMean a N) := by
    rw [← mul_sum, hm_eq]
  have hw_def : (∑ i ∈ Icc 1 N, (i : ℝ) ^ 2) = cellWeight N := rfl
  rw [h2sum, hm_eq, hw_def, cellVariance_second_moment a hN]
  ring

/-- Centered split-prime shtuka prefix `A(x) = ∑_{p ≤ x, p ≡ 1 (4)} log p / (p - 1) - (1 / 2) log x`. -/
def splitShtukaPrefix (x : ℕ) : ℝ :=
  (∑ p ∈ (Icc 1 x).filter (fun p => p.Prime ∧ p % 4 = 1),
    Real.log (p : ℝ) / ((p : ℝ) - 1)) - Real.log (x : ℝ) / 2

/-- Square-sampled split-prime shtuka sequence `a_j = A(j²)`. -/
def splitCellSeq (j : ℕ) : ℝ :=
  splitShtukaPrefix (j ^ 2)

/-- Strict upper square endpoint `s(n) = ⌊√(5 n²)⌋ + 1 > √5 n`. -/
def ceilSqrtFive (n : ℕ) : ℕ :=
  Nat.sqrt (5 * n ^ 2) + 1

private theorem ceilSqrtFive_bounds {n : ℕ} (hn : 1 ≤ n) :
    n ≤ ceilSqrtFive n ∧ ceilSqrtFive n ≤ 3 * n ∧ 5 * n ^ 2 < (ceilSqrtFive n) ^ 2 := by
  have hlt9 : 5 * n ^ 2 < (3 * n) ^ 2 := by nlinarith
  have hsqrt_lt : Nat.sqrt (5 * n ^ 2) < 3 * n := Nat.sqrt_lt'.mpr hlt9
  have hsqrt_ge : n ≤ Nat.sqrt (5 * n ^ 2) := Nat.le_sqrt'.mpr (by nlinarith)
  exact ⟨by unfold ceilSqrtFive; omega, by unfold ceilSqrtFive; omega,
    Nat.lt_succ_sqrt' (5 * n ^ 2)⟩

private theorem ceilSqrtFive_strictMono {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hlt : n₁ < n₂) :
    ceilSqrtFive n₁ < ceilSqrtFive n₂ := by
  let k := Nat.sqrt (5 * n₁ ^ 2)
  have hk_sq : k ^ 2 ≤ 5 * n₁ ^ 2 := Nat.sqrt_le' (5 * n₁ ^ 2)
  have hk_lt : k < 3 * n₁ := Nat.sqrt_lt'.mpr (by nlinarith)
  have hstep : (k + 1) ^ 2 ≤ 5 * (n₁ + 1) ^ 2 := by nlinarith
  have hmono : 5 * (n₁ + 1) ^ 2 ≤ 5 * n₂ ^ 2 :=
    Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by omega) 2)
  have hle : k + 1 ≤ Nat.sqrt (5 * n₂ ^ 2) := Nat.le_sqrt'.mpr (hstep.trans hmono)
  unfold ceilSqrtFive
  dsimp [k] at hle
  omega

private theorem excess_le_splitCellSeq_diff {n : ℕ} (hn : 1 ≤ n) :
    excess n ≤ (splitCellSeq (ceilSqrtFive n) - splitCellSeq n) + 1 / (n : ℝ) := by
  obtain ⟨hns, _, h5s⟩ := ceilSqrtFive_bounds hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hs0 : (0 : ℝ) < (ceilSqrtFive n : ℝ) := by exact_mod_cast (hn.trans hns)
  have hsub_shell : shell (n ^ 2) ⊆
      (Ioc (n ^ 2) ((ceilSqrtFive n) ^ 2)).filter (fun p => p.Prime ∧ p % 4 = 1) := by
    intro p hp
    obtain ⟨⟨hlo, hhi⟩, hpr, hmod⟩ := shell_spec hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, hhi.trans h5s.le⟩, hpr, hmod⟩
  have hmass : mass (n ^ 2) ≤
      ∑ p ∈ (Ioc (n ^ 2) ((ceilSqrtFive n) ^ 2)).filter (fun p => p.Prime ∧ p % 4 = 1),
        Real.log (p : ℝ) / ((p : ℝ) - 1) := by
    unfold mass
    refine (sum_le_sum_of_subset_of_nonneg hsub_shell fun p hp _ => ?_).trans ?_
    · unfold weight
      have hpr := (mem_filter.mp hp).2.1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      exact mul_nonneg (dwork_artinHasse_second_ghost_slope hpr.two_le).1.1.le
        (Real.log_nonneg (by linarith))
    · refine sum_le_sum fun p hp => ?_
      have hpr := (mem_filter.mp hp).2.1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      have hdw : dworkSecondGhostSlope p ≤ 1 / ((p : ℝ) - 1) :=
        (dwork_artinHasse_second_ghost_slope hpr.two_le).1.2.le.trans
          (one_div_le_one_div_of_le (by linarith) (by linarith))
      unfold weight
      simpa only [one_div, inv_mul_eq_div] using mul_le_mul_of_nonneg_right hdw hlogp
  have hns_sq : n ^ 2 ≤ (ceilSqrtFive n) ^ 2 := Nat.pow_le_pow_left hns 2
  have hunion : Icc 1 (n ^ 2) ∪ Ioc (n ^ 2) ((ceilSqrtFive n) ^ 2) =
      Icc 1 ((ceilSqrtFive n) ^ 2) := by
    ext p
    simp only [mem_union, mem_Icc, mem_Ioc]
    have : 1 ≤ n ^ 2 := Nat.pow_pos hn
    omega
  have hdisj : Disjoint ((Icc 1 (n ^ 2)).filter (fun p => p.Prime ∧ p % 4 = 1))
      ((Ioc (n ^ 2) ((ceilSqrtFive n) ^ 2)).filter (fun p => p.Prime ∧ p % 4 = 1)) :=
    disjoint_left.mpr fun _ h1 h2 =>
      (mem_Ioc.mp (mem_filter.mp h2).1).1.not_ge (mem_Icc.mp (mem_filter.mp h1).1).2
  have hprime_diff :
      (∑ p ∈ (Icc 1 ((ceilSqrtFive n) ^ 2)).filter (fun p => p.Prime ∧ p % 4 = 1),
        Real.log (p : ℝ) / ((p : ℝ) - 1)) -
      (∑ p ∈ (Icc 1 (n ^ 2)).filter (fun p => p.Prime ∧ p % 4 = 1),
        Real.log (p : ℝ) / ((p : ℝ) - 1)) =
      ∑ p ∈ (Ioc (n ^ 2) ((ceilSqrtFive n) ^ 2)).filter (fun p => p.Prime ∧ p % 4 = 1),
        Real.log (p : ℝ) / ((p : ℝ) - 1) := by
    rw [← hunion, filter_union, sum_union hdisj, add_sub_cancel_left]
  have hlog_diff :
      Real.log (((ceilSqrtFive n) ^ 2 : ℕ) : ℝ) / 2 -
        Real.log ((n ^ 2 : ℕ) : ℝ) / 2 - Real.log 5 / 2 ≤ 1 / (n : ℝ) := by
    have hr5 : (1 : ℝ) ≤ Real.sqrt 5 :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hr5_pos : 0 < Real.sqrt 5 := zero_lt_one.trans_le hr5
    have hsqrt_le : (Nat.sqrt (5 * n ^ 2) : ℝ) ≤ Real.sqrt 5 * (n : ℝ) := by
      have hsq : (Nat.sqrt (5 * n ^ 2) : ℝ) ^ 2 ≤ (Real.sqrt 5 * (n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        exact_mod_cast Nat.sqrt_le' (5 * n ^ 2)
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)
    have hs_le : (ceilSqrtFive n : ℝ) ≤ Real.sqrt 5 * (n : ℝ) + 1 := by
      unfold ceilSqrtFive
      push_cast
      linarith
    have hlog_id :
        Real.log (((ceilSqrtFive n) ^ 2 : ℕ) : ℝ) / 2 -
          Real.log ((n ^ 2 : ℕ) : ℝ) / 2 - Real.log 5 / 2 =
        Real.log ((ceilSqrtFive n : ℝ) / (Real.sqrt 5 * (n : ℝ))) := by
      have h1 : Real.log (((ceilSqrtFive n) ^ 2 : ℕ) : ℝ) / 2 = Real.log (ceilSqrtFive n : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
        ring
      have h2 : Real.log ((n ^ 2 : ℕ) : ℝ) / 2 = Real.log (n : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
        ring
      have h3 : Real.log 5 / 2 = Real.log (Real.sqrt 5) := by
        rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      rw [h1, h2, h3, Real.log_div hs0.ne' (mul_pos hr5_pos hn0).ne',
        Real.log_mul hr5_pos.ne' hn0.ne']
      ring
    rw [hlog_id]
    refine (Real.log_le_sub_one_of_pos (div_pos hs0 (mul_pos hr5_pos hn0))).trans ?_
    have hdiv1 : (ceilSqrtFive n : ℝ) / (Real.sqrt 5 * (n : ℝ)) - 1 ≤
        1 / (Real.sqrt 5 * (n : ℝ)) := by
      rw [div_sub_one (mul_pos hr5_pos hn0).ne', div_le_div_iff_of_pos_right (mul_pos hr5_pos hn0)]
      linarith
    exact hdiv1.trans (one_div_le_one_div_of_le hn0 (le_mul_of_one_le_left hn0.le hr5))
  unfold excess splitCellSeq splitShtukaPrefix
  linarith

/-- **Conditional Disjoint-Cell Variance Bridge (`cells_imply_RH_and_betaGRH`)**:
A linear upper bound `V_N ≤ K N` on the disjoint square-cell variance `cellVariance splitCellSeq N`
(equivalently on `∑_{1 ≤ n < N} (n + 1)² S_n² / (W_n W_{n + 1})` by `sample_cells`) implies
`RiemannHypothesis ∧ IntrinsicBetaCompletedRH`. -/
theorem cells_imply_RH_and_betaGRH
    (hV : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → cellVariance splitCellSeq N ≤ K * (N : ℝ)) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH := by
  obtain ⟨K, hK, hbound⟩ := hV
  apply signedBound_implies_RH_and_betaGRH
  apply signed_of_energy
  intro δ hδ
  refine ⟨18 * K + 3, by positivity, fun N hN => ?_⟩
  let c := cellMean splitCellSeq (3 * N)
  have hpoint : ∀ n ∈ Icc 1 N,
      ((n : ℝ) * max (excess n) 0) ^ 2 ≤
        3 * ((ceilSqrtFive n : ℝ) ^ 2 * (splitCellSeq (ceilSqrtFive n) - c) ^ 2) +
        3 * ((n : ℝ) ^ 2 * (splitCellSeq n - c) ^ 2) + 3 := by
    intro n hn
    have hn1 := (mem_Icc.mp hn).1
    obtain ⟨hns, _, _⟩ := ceilSqrtFive_bounds hn1
    have hnsR : (n : ℝ) ≤ (ceilSqrtFive n : ℝ) := by exact_mod_cast hns
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    let u := (ceilSqrtFive n : ℝ) * |splitCellSeq (ceilSqrtFive n) - c|
    let v := (n : ℝ) * |splitCellSeq n - c|
    have hu_sq : u ^ 2 = (ceilSqrtFive n : ℝ) ^ 2 * (splitCellSeq (ceilSqrtFive n) - c) ^ 2 := by
      dsimp [u]; rw [mul_pow, sq_abs]
    have hv_sq : v ^ 2 = (n : ℝ) ^ 2 * (splitCellSeq n - c) ^ 2 := by
      dsimp [v]; rw [mul_pow, sq_abs]
    rcases le_total (excess n) 0 with hex | hex
    · rw [max_eq_right hex, mul_zero, zero_pow (by decide)]
      nlinarith [sq_nonneg u, sq_nonneg v, hu_sq, hv_sq]
    · rw [max_eq_left hex]
      have hex_le := mul_le_mul_of_nonneg_left (excess_le_splitCellSeq_diff hn1) hn0.le
      rw [mul_add, mul_one_div_cancel hn0.ne'] at hex_le
      have habs : (n : ℝ) * (splitCellSeq (ceilSqrtFive n) - splitCellSeq n) ≤ u + v := by
        have htri : |splitCellSeq (ceilSqrtFive n) - splitCellSeq n| ≤
            |splitCellSeq (ceilSqrtFive n) - c| + |splitCellSeq n - c| := by
          have : splitCellSeq (ceilSqrtFive n) - splitCellSeq n =
              (splitCellSeq (ceilSqrtFive n) - c) - (splitCellSeq n - c) := by ring
          rw [this]
          exact abs_sub _ _
        calc (n : ℝ) * (splitCellSeq (ceilSqrtFive n) - splitCellSeq n)
            ≤ (n : ℝ) * |splitCellSeq (ceilSqrtFive n) - splitCellSeq n| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hn0.le
          _ ≤ (n : ℝ) * (|splitCellSeq (ceilSqrtFive n) - c| + |splitCellSeq n - c|) :=
              mul_le_mul_of_nonneg_left htri hn0.le
          _ = (n : ℝ) * |splitCellSeq (ceilSqrtFive n) - c| + v := by dsimp [v]; ring
          _ ≤ u + v := add_le_add (mul_le_mul_of_nonneg_right hnsR (abs_nonneg _)) le_rfl
      have htot : (n : ℝ) * excess n ≤ u + v + 1 := by linarith
      have hsq : ((n : ℝ) * excess n) ^ 2 ≤ (u + v + 1) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hn0.le hex) htot 2
      have hcs : (u + v + 1) ^ 2 ≤ 3 * u ^ 2 + 3 * v ^ 2 + 3 := by
        nlinarith [sq_nonneg (u - v), sq_nonneg (u - 1), sq_nonneg (v - 1)]
      linarith [hsq, hcs, hu_sq, hv_sq]
  have hinj : Set.InjOn ceilSqrtFive (Icc 1 N : Set ℕ) := by
    intro a ha b hb hab
    have ha1 := (mem_Icc.mp (mem_coe.mp ha)).1
    have hb1 := (mem_Icc.mp (mem_coe.mp hb)).1
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (ceilSqrtFive_strictMono ha1 hlt).ne
    · rfl
    · exact absurd hab.symm (ceilSqrtFive_strictMono hb1 hgt).ne
  have himg_sub : (Icc 1 N).image ceilSqrtFive ⊆ Icc 1 (3 * N) := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hj
    obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
    obtain ⟨hns, hs3, _⟩ := ceilSqrtFive_bounds hn1
    exact mem_Icc.mpr ⟨hn1.trans hns, hs3.trans (Nat.mul_le_mul_left 3 hnN)⟩
  have hsum_s :
      (∑ n ∈ Icc 1 N, (ceilSqrtFive n : ℝ) ^ 2 * (splitCellSeq (ceilSqrtFive n) - c) ^ 2) ≤
        cellVariance splitCellSeq (3 * N) := by
    rw [← sum_image (f := fun j : ℕ => (j : ℝ) ^ 2 * (splitCellSeq j - c) ^ 2) hinj]
    exact sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
  have hsum_n :
      (∑ n ∈ Icc 1 N, (n : ℝ) ^ 2 * (splitCellSeq n - c) ^ 2) ≤
        cellVariance splitCellSeq (3 * N) := by
    refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => by positivity
    obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨hn1, by omega⟩
  have hV3N : cellVariance splitCellSeq (3 * N) ≤ K * (3 * (N : ℝ)) := by
    simpa [Nat.cast_mul] using hbound (3 * N) (by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpow : (N : ℝ) ≤ (N : ℝ) ^ (1 + δ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (1 : ℝ) ≤ 1 + δ)
  calc (∑ n ∈ Icc 1 N, ((n : ℝ) * max (excess n) 0) ^ 2)
      ≤ ∑ n ∈ Icc 1 N,
          (3 * ((ceilSqrtFive n : ℝ) ^ 2 * (splitCellSeq (ceilSqrtFive n) - c) ^ 2) +
            3 * ((n : ℝ) ^ 2 * (splitCellSeq n - c) ^ 2) + 3) := sum_le_sum hpoint
    _ = 3 * (∑ n ∈ Icc 1 N, (ceilSqrtFive n : ℝ) ^ 2 * (splitCellSeq (ceilSqrtFive n) - c) ^ 2) +
          3 * (∑ n ∈ Icc 1 N, (n : ℝ) ^ 2 * (splitCellSeq n - c) ^ 2) + 3 * (N : ℝ) := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul]
        ring
    _ ≤ (18 * K + 3) * (N : ℝ) := by linarith
    _ ≤ (18 * K + 3) * (N : ℝ) ^ (1 + δ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

/-! ## Section 3. Golden-ratio `φ = (1 + √5) / 2` two-rectangle overlap column algebra -/

/-- The golden ratio `φ = (1 + √5) / 2` coupling `r(N, N) + φ r(N, 3 N)` in base-`5` overlaps. -/
def goldenPhi : ℝ :=
  (1 + Real.sqrt 5) / 2

theorem goldenPhi_add_two_div_sqrt_five :
    (goldenPhi + 2) / Real.sqrt 5 = goldenPhi := by
  have hr5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [div_eq_iff hr5.ne']
  unfold goldenPhi
  nlinarith

/-- Exact algebraic residual between the golden-ratio two-rectangle weight `l (l + φ (b - a))`
and the diagonal shell weight `l (l + 2 a)`. -/
theorem mixed_residual (a b l : ℝ) :
    l * (l + goldenPhi * (b - a)) - l * (l + 2 * a) =
      l * (goldenPhi + 2) * (b / Real.sqrt 5 - a) := by
  have hr5 : (Real.sqrt 5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h : goldenPhi + 2 = goldenPhi * Real.sqrt 5 :=
    (div_eq_iff hr5).mp goldenPhi_add_two_div_sqrt_five
  calc l * (l + goldenPhi * (b - a)) - l * (l + 2 * a)
      = l * (goldenPhi * b - (goldenPhi + 2) * a) := by ring
    _ = l * ((goldenPhi * Real.sqrt 5) * (b / Real.sqrt 5) - (goldenPhi + 2) * a) := by
        rw [mul_assoc, mul_div_cancel₀ _ hr5]
    _ = l * (goldenPhi + 2) * (b / Real.sqrt 5 - a) := by rw [← h]; ring

/-- Pointwise `≤ 4 √m` column rounding error for the golden-ratio overlap combination. -/
theorem mixed_column_error {m : ℕ} (hm : 2 ≤ m) {l : ℝ}
    (hl0 : 0 ≤ l) (hl_hi : l ≤ ((Nat.sqrt (m - 1) + 1 : ℕ) : ℝ) -
      ((Nat.sqrt ((m - 1) / 5) + 1 : ℕ) : ℝ)) :
    let a := ((Nat.sqrt ((m - 1) / 5) + 1 : ℕ) : ℝ)
    let b := ((Nat.sqrt (m - 1) + 1 : ℕ) : ℝ)
    |l * (l + goldenPhi * (b - a)) - l * (l + 2 * a)| ≤ 4 * Real.sqrt (m : ℝ) := by
  dsimp only
  let aN := Nat.sqrt ((m - 1) / 5) + 1
  let bN := Nat.sqrt (m - 1) + 1
  rw [mixed_residual (aN : ℝ) (bN : ℝ) l]
  have hr5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hr5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr5_Bounds : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 9 / 4 := by
    constructor
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hphi_pos : 0 ≤ goldenPhi + 2 := by unfold goldenPhi; positivity
  -- Bounds on `aN` and `bN` vs `√m / √5` and `√m`
  have hb_lo : Real.sqrt (m : ℝ) ≤ (bN : ℝ) := by
    have : m ≤ bN ^ 2 := by
      have hlt : m - 1 < bN ^ 2 := Nat.lt_succ_sqrt' (m - 1)
      omega
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast this⟩
  have hb_hi : (bN : ℝ) < Real.sqrt (m : ℝ) + 1 := by
    have hk : (Nat.sqrt (m - 1) : ℝ) < Real.sqrt (m : ℝ) := by
      have h1 : (Nat.sqrt (m - 1)) ^ 2 < m := (Nat.sqrt_le' (m - 1)).trans_lt (by omega)
      have h2 : ((Nat.sqrt (m - 1) : ℝ)) ^ 2 < (m : ℝ) := by exact_mod_cast h1
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg m), Real.sqrt_nonneg (m : ℝ)]
    dsimp [bN]; push_cast; linarith
  have ha_lo : Real.sqrt (m : ℝ) / Real.sqrt 5 ≤ (aN : ℝ) := by
    rw [div_le_iff₀ hr5_pos]
    have h1 : m ≤ 5 * aN ^ 2 := by
      have hlt : (m - 1) / 5 < aN ^ 2 := Nat.lt_succ_sqrt' ((m - 1) / 5)
      omega
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, hr5_sq, mul_comm]
    exact_mod_cast h1
  have ha_hi : (aN : ℝ) < Real.sqrt (m : ℝ) / Real.sqrt 5 + 1 := by
    have hk : (Nat.sqrt ((m - 1) / 5) : ℝ) * Real.sqrt 5 < Real.sqrt (m : ℝ) := by
      have h1 : 5 * (Nat.sqrt ((m - 1) / 5)) ^ 2 < m := by
        have := Nat.sqrt_le' ((m - 1) / 5)
        omega
      have h2 : ((Nat.sqrt ((m - 1) / 5) : ℝ) * Real.sqrt 5) ^ 2 < (m : ℝ) := by
        rw [mul_pow, hr5_sq, mul_comm]; exact_mod_cast h1
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg m), Real.sqrt_nonneg (m : ℝ), hr5_pos]
    have hdiv : (Nat.sqrt ((m - 1) / 5) : ℝ) < Real.sqrt (m : ℝ) / Real.sqrt 5 :=
      (lt_div_iff₀ hr5_pos).mpr hk
    dsimp [aN]; push_cast; linarith
  have habs_diff : |(bN : ℝ) / Real.sqrt 5 - (aN : ℝ)| ≤ 1 := by
    have h_up : (bN : ℝ) / Real.sqrt 5 - (aN : ℝ) ≤ 1 := by
      have h1 : (bN : ℝ) / Real.sqrt 5 ≤ (Real.sqrt (m : ℝ) + 1) / Real.sqrt 5 :=
        div_le_div_of_nonneg_right hb_hi.le hr5_pos.le
      rw [add_div] at h1
      have h2 : 1 / Real.sqrt 5 ≤ 1 := by
        rw [div_le_iff₀ hr5_pos]; linarith [hr5_Bounds.1]
      linarith
    have h_dn : -1 ≤ (bN : ℝ) / Real.sqrt 5 - (aN : ℝ) := by
      have h1 : Real.sqrt (m : ℝ) / Real.sqrt 5 ≤ (bN : ℝ) / Real.sqrt 5 :=
        div_le_div_of_nonneg_right hb_lo hr5_pos.le
      linarith
    exact abs_le.mpr ⟨h_dn, h_up⟩
  by_cases hm5 : m < 5
  · have ha1 : aN = 1 := by
      have : (m - 1) / 5 = 0 := by omega
      simp [aN, this]
    have hb2 : bN = 2 := by
      have h1 : 1 ≤ m - 1 ∧ m - 1 < 4 := by omega
      have h2 : Nat.sqrt (m - 1) = 1 :=
        le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr h1.2))
          (Nat.le_sqrt'.mpr (by omega))
      simp [bN, h2]
    change l ≤ (bN : ℝ) - (aN : ℝ) at hl_hi
    rw [ha1, hb2] at hl_hi ⊢
    push_cast at hl_hi ⊢
    have hrm_ge : (1 : ℝ) ≤ Real.sqrt (m : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (show 1 ≤ m by omega))
    rw [abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_nonneg hphi_pos]
    have hphi_lt4 : goldenPhi + 2 ≤ 4 := by unfold goldenPhi; linarith [hr5_Bounds.2]
    have hprod1 : l * (goldenPhi + 2) ≤ 4 := by nlinarith
    have h25 : |(2 : ℝ) / Real.sqrt 5 - 1| ≤ 1 := by simpa [ha1, hb2] using habs_diff
    calc l * (goldenPhi + 2) * |(2 : ℝ) / Real.sqrt 5 - 1|
        ≤ 4 * 1 := mul_le_mul hprod1 h25 (abs_nonneg _) (by norm_num)
      _ ≤ 4 * Real.sqrt (m : ℝ) := by linarith
  · have hm_ge5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 5 ≤ m by omega)
    have hrm_ge5 : Real.sqrt 5 ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hm_ge5
    have hprod_id : (1 - 1 / Real.sqrt 5) * (goldenPhi + 2) = 2 := by
      have h1 : goldenPhi + 2 = Real.sqrt 5 * goldenPhi := by
        have h0 := (div_eq_iff hr5_pos.ne').mp goldenPhi_add_two_div_sqrt_five
        linarith
      rw [h1]
      unfold goldenPhi
      field_simp [hr5_pos.ne']
      nlinarith [hr5_sq]
    have hl_phi : l * (goldenPhi + 2) ≤ 2 * Real.sqrt (m : ℝ) + (goldenPhi + 2) := by
      have hl_bound : l ≤ Real.sqrt (m : ℝ) * (1 - 1 / Real.sqrt 5) + 1 := by
        have : (bN : ℝ) - (aN : ℝ) ≤ Real.sqrt (m : ℝ) - Real.sqrt (m : ℝ) / Real.sqrt 5 + 1 := by
          linarith
        have he : Real.sqrt (m : ℝ) - Real.sqrt (m : ℝ) / Real.sqrt 5 =
            Real.sqrt (m : ℝ) * (1 - 1 / Real.sqrt 5) := by ring
        linarith
      calc l * (goldenPhi + 2)
          ≤ (Real.sqrt (m : ℝ) * (1 - 1 / Real.sqrt 5) + 1) * (goldenPhi + 2) :=
            mul_le_mul_of_nonneg_right hl_bound hphi_pos
        _ = Real.sqrt (m : ℝ) * ((1 - 1 / Real.sqrt 5) * (goldenPhi + 2)) + (goldenPhi + 2) := by
            ring
        _ = 2 * Real.sqrt (m : ℝ) + (goldenPhi + 2) := by rw [hprod_id]; ring
    have hphi_le_2r5 : goldenPhi + 2 ≤ 2 * Real.sqrt 5 := by
      unfold goldenPhi; linarith [hr5_Bounds.1]
    rw [abs_mul, abs_of_nonneg (mul_nonneg hl0 hphi_pos)]
    calc l * (goldenPhi + 2) * |(bN : ℝ) / Real.sqrt 5 - (aN : ℝ)|
        ≤ l * (goldenPhi + 2) * 1 :=
          mul_le_mul_of_nonneg_left habs_diff (mul_nonneg hl0 hphi_pos)
      _ ≤ 2 * Real.sqrt (m : ℝ) + (goldenPhi + 2) := by linarith
      _ ≤ 4 * Real.sqrt (m : ℝ) := by linarith

/-! ## Section 4. Exact prime-free Vaughan–Dirichlet divisor identity & `triLift` symmetric form -/

private theorem arithmetic_derivation_pmul_log (f g : ArithmeticFunction ℝ) :
    (f * g).pmul ArithmeticFunction.log =
      f.pmul ArithmeticFunction.log * g + f * g.pmul ArithmeticFunction.log := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  simp only [ArithmeticFunction.add_apply, ArithmeticFunction.pmul_apply,
    ArithmeticFunction.mul_apply, ArithmeticFunction.log_apply]
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hmul : x.1 * x.2 = n := Nat.mem_divisorsAntidiagonal.mp hx |>.1
  have hx1 : (x.1 : ℝ) ≠ 0 := by
    have : x.1 ≠ 0 := fun h0 => by simp [h0] at hmul; omega
    exact_mod_cast this
  have hx2 : (x.2 : ℝ) ≠ 0 := by
    have : x.2 ≠ 0 := fun h0 => by simp [h0] at hmul; omega
    exact_mod_cast this
  rw [← hmul, Nat.cast_mul, Real.log_mul hx1 hx2]
  ring

private theorem moebius_pmul_log_mul_zeta :
    ((ArithmeticFunction.moebius : ArithmeticFunction ℝ).pmul ArithmeticFunction.log) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) =
    -ArithmeticFunction.vonMangoldt := by
  have h1 := arithmetic_derivation_pmul_log
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  rw [ArithmeticFunction.coe_moebius_mul_coe_zeta] at h1
  have h_one_log : (1 : ArithmeticFunction ℝ).pmul ArithmeticFunction.log = 0 := by
    ext n
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · simp [hn1]
  have h_zeta_log :
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ).pmul ArithmeticFunction.log =
        ArithmeticFunction.log := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp
  have h_mu_log :
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log =
        ArithmeticFunction.vonMangoldt := by
    rw [← ArithmeticFunction.vonMangoldt_mul_zeta,
      mul_comm ArithmeticFunction.vonMangoldt, ← mul_assoc,
      ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
  rw [h_one_log, h_zeta_log, h_mu_log] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

/-- **Exact Odd Truncated Vaughan–Dirichlet Divisor-Count Identity**:
For any weight `b : ℕ → ℝ` agreeing with `muR` on all odd `d ≤ j`, and every odd `m < (j + 1)²`
(`1 ≤ m`),
`Λ(m) = ∑_{d ∣ m} b_d log(m / d) - ∑_{d ∣ m} b_d log d + ∑_{d ∣ m} ∑_{e ∣ (m / d)} (b_d log d) b_e τ(m / (d e))`. -/
theorem odd_vaughan_divisor_identity (j : ℕ) (b : ℕ → ℝ)
    (hb : ∀ d ≤ j, Odd d → b d = muR d) {m : ℕ} (hm_odd : Odd m)
    (hm1 : 1 ≤ m) (hm_lt : m < (j + 1) ^ 2) :
    ArithmeticFunction.vonMangoldt m =
      (∑ d ∈ m.divisors, b d * Real.log ((m / d : ℕ) : ℝ)) -
      (∑ d ∈ m.divisors, b d * Real.log (d : ℝ)) +
      (∑ d ∈ m.divisors, ∑ e ∈ (m / d).divisors,
        (b d * Real.log (d : ℝ)) * b e * (((m / (d * e)).divisors.card : ℕ) : ℝ)) := by
  -- Extend `b` by `muR` on even arguments so `(moebius - B_ext)` vanishes on all `d ≤ j`.
  let B_ext : ArithmeticFunction ℝ :=
    ⟨fun d => if d = 0 then 0 else if Odd d then b d else muR d, by simp⟩
  let μA : ArithmeticFunction ℝ := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  let ζA : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  let LA : ArithmeticFunction ℝ := ArithmeticFunction.log
  let U : ArithmeticFunction ℝ := μA - B_ext
  let V : ArithmeticFunction ℝ := μA.pmul LA - B_ext.pmul LA
  have hU_zero : ∀ d ≤ j, U d = 0 := by
    intro d hd
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp [U]
    change (μA d) - (if d = 0 then 0 else if Odd d then b d else muR d) = 0
    rw [if_neg hd0.ne']
    have hμ : μA d = muR d := rfl
    rw [hμ]
    rcases Nat.even_or_odd d with hev | hod
    · rw [if_neg (Nat.not_odd_iff_even.mpr hev), sub_self]
    · rw [if_pos hod, hb d hd hod, sub_self]
  have hV_zero : ∀ d ≤ j, V d = 0 := by
    intro d hd
    have : V d = U d * LA d := by
      change (μA d * LA d) - (B_ext d * LA d) = (μA d - B_ext d) * LA d
      ring
    rw [this, hU_zero d hd, zero_mul]
  have hUV_zero : ∀ k < (j + 1) ^ 2, (U * V) k = 0 := by
    intro k hk
    rw [ArithmeticFunction.mul_apply]
    refine sum_eq_zero fun x hx => ?_
    have hmul : x.1 * x.2 = k := (Nat.mem_divisorsAntidiagonal.mp hx).1
    by_cases hx1 : x.1 ≤ j
    · rw [hU_zero x.1 hx1, zero_mul]
    · have hx2 : x.2 ≤ j := by
        by_contra! hx2
        have : (j + 1) * (j + 1) ≤ x.1 * x.2 := Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      rw [hV_zero x.2 hx2, mul_zero]
  have hUVζ_zero : ((U * V) * (ζA * ζA)) m = 0 := by
    rw [ArithmeticFunction.mul_apply]
    refine sum_eq_zero fun x hx => ?_
    have hmul : x.1 * x.2 = m := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hx1_le : x.1 ≤ m := by
      rw [← hmul]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hmul; omega)
    rw [hUV_zero x.1 (hx1_le.trans_lt hm_lt), zero_mul]
  have hring : (U * V) * (ζA * ζA) = (U * ζA) * (V * ζA) := by ring
  have hUζ : U * ζA = 1 - B_ext * ζA := by
    dsimp [U, μA, ζA]
    rw [sub_mul, ArithmeticFunction.coe_moebius_mul_coe_zeta]
  have hVζ : V * ζA = -ArithmeticFunction.vonMangoldt - (B_ext.pmul LA) * ζA := by
    dsimp [V, μA, ζA, LA]
    rw [sub_mul, moebius_pmul_log_mul_zeta]
  have hexpand : (U * V) * (ζA * ζA) =
      -ArithmeticFunction.vonMangoldt + B_ext * LA - (B_ext.pmul LA) * ζA +
        ((B_ext.pmul LA) * B_ext) * (ζA * ζA) := by
    rw [hring, hUζ, hVζ]
    have hvz : ArithmeticFunction.vonMangoldt * ζA = LA :=
      ArithmeticFunction.vonMangoldt_mul_zeta
    calc (1 - B_ext * ζA) * (-ArithmeticFunction.vonMangoldt - B_ext.pmul LA * ζA)
        = -ArithmeticFunction.vonMangoldt + B_ext * (ArithmeticFunction.vonMangoldt * ζA) -
            (B_ext.pmul LA) * ζA + ((B_ext.pmul LA) * B_ext) * (ζA * ζA) := by ring
      _ = _ := by rw [hvz]
  have hval : -(ArithmeticFunction.vonMangoldt m) + (B_ext * LA) m -
      ((B_ext.pmul LA) * ζA) m + (((B_ext.pmul LA) * B_ext) * (ζA * ζA)) m = 0 := by
    have h0 := hUVζ_zero
    rw [hexpand] at h0
    exact h0
  -- Identify each term on odd `m ≥ 1`
  have hB_on_div : ∀ {d : ℕ}, d ∣ m → B_ext d = b d := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm1
    have hd_odd : Odd d := Odd.of_dvd_nat hm_odd hd
    simp [B_ext, hd_pos.ne', hd_odd]
  have h_BL : (B_ext * LA) m = ∑ d ∈ m.divisors, b d * Real.log ((m / d : ℕ) : ℝ) := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun x y => B_ext x * LA y]
    refine sum_congr rfl fun d hd => ?_
    have hdiv := (Nat.mem_divisors.mp hd).1
    rw [hB_on_div hdiv]
    simp [LA]
  have h_DBL : ((B_ext.pmul LA) * ζA) m = ∑ d ∈ m.divisors, b d * Real.log (d : ℝ) := by
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal fun x y => (B_ext.pmul LA) x * ζA y]
    refine sum_congr rfl fun d hd => ?_
    have hdiv := (Nat.mem_divisors.mp hd).1
    have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm1 hdiv) (Nat.pos_of_mem_divisors hd)
    simp [ζA, hq_pos.ne', LA, hB_on_div hdiv]
  have h_ζζ : ∀ {k : ℕ}, 0 < k → (ζA * ζA) k = (k.divisors.card : ℝ) := by
    intro k hk
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun x y => ζA x * ζA y]
    have h1 : ∀ d ∈ k.divisors, ζA d * ζA (k / d) = 1 := by
      intro d hd
      have hd0 := Nat.pos_of_mem_divisors hd
      have hq0 := Nat.div_pos (Nat.le_of_dvd hk (Nat.mem_divisors.mp hd).1) hd0
      simp [ζA, hd0.ne', hq0.ne']
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
  have h_quad : (((B_ext.pmul LA) * B_ext) * (ζA * ζA)) m =
      ∑ d ∈ m.divisors, ∑ e ∈ (m / d).divisors,
        (b d * Real.log (d : ℝ)) * b e * (((m / (d * e)).divisors.card : ℕ) : ℝ) := by
    -- Reassociate as `(B_ext.pmul LA) * (B_ext * (ζA * ζA))` so the outer sum is `d ∈ m.divisors`!
    rw [mul_assoc (B_ext.pmul LA) B_ext (ζA * ζA), ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal fun d q => (B_ext.pmul LA) d * (B_ext * (ζA * ζA)) q]
    refine sum_congr rfl fun d hd => ?_
    have hdm := (Nat.mem_divisors.mp hd).1
    have hd0 := Nat.pos_of_mem_divisors hd
    have hq0 : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm1 hdm) hd0
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal fun e r => B_ext e * (ζA * ζA) r]
    simp only [ArithmeticFunction.pmul_apply, LA, ArithmeticFunction.log_apply,
      hB_on_div hdm, mul_sum]
    refine sum_congr rfl fun e he => ?_
    have heq := (Nat.mem_divisors.mp he).1
    have hem : e ∣ m := heq.trans (Nat.div_dvd_of_dvd hdm)
    have hr0 : 0 < (m / d) / e := Nat.div_pos (Nat.le_of_dvd hq0 heq) (Nat.pos_of_mem_divisors he)
    rw [hB_on_div hem, h_ζζ hr0, Nat.div_div_eq_div_mul]
    ring
  rw [h_BL, h_DBL, h_quad] at hval
  linarith

/-- Odd character sign `χ₄(d) = +1` for `d ≡ 1 (mod 4)` and `-1` otherwise (on odd integers). -/
def chi4Odd (d : ℕ) : ℝ :=
  if d % 4 = 1 then 1 else -1

/-- Support `I_j = {d ≤ j : d odd} ∪ {r, 3 r, 9 r}` with `r = 4 j + 1`. -/
def triSupport (j : ℕ) : Finset ℕ :=
  (Icc 1 j).filter Odd ∪ {4 * j + 1, 3 * (4 * j + 1), 9 * (4 * j + 1)}

/-- Explicit three-point lifted Möbius coefficients solving the three moment equations
with determinant `16 / 9 ≠ 0`. -/
def triLift (j : ℕ) (d : ℕ) : ℝ :=
  let r := 4 * j + 1
  let odds := (Icc 1 j).filter Odd
  let S₀ := ∑ x ∈ odds, muR x / (x : ℝ)
  let S₁ := ∑ x ∈ odds, muR x * Real.log (x : ℝ) / (x : ℝ)
  let S₂ := ∑ x ∈ odds, muR x * chi4Odd x
  let A := -(r : ℝ) * S₀
  let B := (r : ℝ) * (-2 - S₁ + S₀ * Real.log (r : ℝ)) / Real.log 3
  let C := -S₂
  let u₃ := (9 : ℝ) / 16 * (C - A + 4 * B)
  let u₂ := 3 * B - (2 : ℝ) / 3 * u₃
  let u₁ := A - B + (1 : ℝ) / 9 * u₃
  if d ∈ odds then muR d
  else if d = r then u₁
  else if d = 3 * r then u₂
  else if d = 9 * r then u₃
  else 0

/-- Exact solution of the three moment constraints by `triLift`. -/
theorem triLift_moments {j : ℕ} (_hj : 1 ≤ j) :
    (∑ d ∈ triSupport j, triLift j d / (d : ℝ)) = 0 ∧
    (∑ d ∈ triSupport j, triLift j d * Real.log (d : ℝ) / (d : ℝ)) = -2 ∧
    (∑ d ∈ triSupport j, triLift j d * chi4Odd d) = 0 := by
  let r := 4 * j + 1
  let odds := (Icc 1 j).filter Odd
  have hr_pos : (0 : ℝ) < (r : ℝ) := by dsimp [r]; positivity
  have hlog3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hdisj : Disjoint odds ({r, 3 * r, 9 * r} : Finset ℕ) := by
    refine disjoint_left.mpr fun d hd ht => ?_
    have hdj : d ≤ j := (mem_Icc.mp (mem_filter.mp hd).1).2
    simp only [mem_insert, mem_singleton] at ht
    dsimp [r] at ht
    omega
  have hr_ne3 : r ≠ 3 * r := by dsimp [r]; omega
  have hr_ne9 : r ≠ 9 * r := by dsimp [r]; omega
  have h3_ne9 : 3 * r ≠ 9 * r := by dsimp [r]; omega
  have hr_not : r ∉ odds := fun h => by
    have := (mem_Icc.mp (mem_filter.mp h).1).2; dsimp [r] at this; omega
  have h3_not : 3 * r ∉ odds := fun h => by
    have := (mem_Icc.mp (mem_filter.mp h).1).2; dsimp [r] at this; omega
  have h9_not : 9 * r ∉ odds := fun h => by
    have := (mem_Icc.mp (mem_filter.mp h).1).2; dsimp [r] at this; omega
  have htri_odds : ∀ d ∈ odds, triLift j d = muR d := fun d hd => if_pos hd
  have htri_r : triLift j r =
      let S₀ := ∑ x ∈ odds, muR x / (x : ℝ)
      let S₁ := ∑ x ∈ odds, muR x * Real.log (x : ℝ) / (x : ℝ)
      let S₂ := ∑ x ∈ odds, muR x * chi4Odd x
      let A := -(r : ℝ) * S₀
      let B := (r : ℝ) * (-2 - S₁ + S₀ * Real.log (r : ℝ)) / Real.log 3
      let C := -S₂
      let u₃ := (9 : ℝ) / 16 * (C - A + 4 * B)
      A - B + (1 : ℝ) / 9 * u₃ := by
    dsimp [triLift, r, odds]
    rw [if_neg hr_not, if_pos rfl]
  have htri_3r : triLift j (3 * r) =
      let S₀ := ∑ x ∈ odds, muR x / (x : ℝ)
      let S₁ := ∑ x ∈ odds, muR x * Real.log (x : ℝ) / (x : ℝ)
      let S₂ := ∑ x ∈ odds, muR x * chi4Odd x
      let A := -(r : ℝ) * S₀
      let B := (r : ℝ) * (-2 - S₁ + S₀ * Real.log (r : ℝ)) / Real.log 3
      let C := -S₂
      let u₃ := (9 : ℝ) / 16 * (C - A + 4 * B)
      3 * B - (2 : ℝ) / 3 * u₃ := by
    dsimp [triLift, r, odds]
    rw [if_neg h3_not, if_neg hr_ne3.symm, if_pos rfl]
  have htri_9r : triLift j (9 * r) =
      let S₀ := ∑ x ∈ odds, muR x / (x : ℝ)
      let S₁ := ∑ x ∈ odds, muR x * Real.log (x : ℝ) / (x : ℝ)
      let S₂ := ∑ x ∈ odds, muR x * chi4Odd x
      let A := -(r : ℝ) * S₀
      let B := (r : ℝ) * (-2 - S₁ + S₀ * Real.log (r : ℝ)) / Real.log 3
      let C := -S₂
      (9 : ℝ) / 16 * (C - A + 4 * B) := by
    dsimp [triLift, r, odds]
    rw [if_neg h9_not, if_neg hr_ne9.symm, if_neg h3_ne9.symm, if_pos rfl]
  have hchi_r : chi4Odd r = 1 := by unfold chi4Odd; dsimp [r]; rw [if_pos (by omega)]
  have hchi_3r : chi4Odd (3 * r) = -1 := by unfold chi4Odd; dsimp [r]; rw [if_neg (by omega)]
  have hchi_9r : chi4Odd (9 * r) = 1 := by unfold chi4Odd; dsimp [r]; rw [if_pos (by omega)]
  have hlog_3r : Real.log ((3 * r : ℕ) : ℝ) = Real.log 3 + Real.log (r : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hr_pos.ne']
  have hlog_9r : Real.log ((9 * r : ℕ) : ℝ) = 2 * Real.log 3 + Real.log (r : ℝ) := by
    have h9 : Real.log 9 = 2 * Real.log 3 := by
      simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num, Nat.cast_ofNat] using Real.log_pow 3 2
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hr_pos.ne', h9]
  refine ⟨?_, ?_, ?_⟩
  · unfold triSupport
    change (∑ d ∈ odds ∪ {r, 3 * r, 9 * r}, triLift j d / (d : ℝ)) = 0
    rw [sum_union hdisj, sum_congr rfl fun d hd => by rw [htri_odds d hd],
      sum_insert (by simp [hr_ne3, hr_ne9]), sum_insert (by simp [h3_ne9]), sum_singleton,
      htri_r, htri_3r, htri_9r]
    push_cast
    field_simp [hr_pos.ne', hlog3]
    ring
  · unfold triSupport
    change (∑ d ∈ odds ∪ {r, 3 * r, 9 * r}, triLift j d * Real.log (d : ℝ) / (d : ℝ)) = -2
    rw [sum_union hdisj, sum_congr rfl fun d hd => by rw [htri_odds d hd],
      sum_insert (by simp [hr_ne3, hr_ne9]), sum_insert (by simp [h3_ne9]), sum_singleton,
      htri_r, htri_3r, htri_9r, hlog_3r, hlog_9r]
    push_cast
    field_simp [hr_pos.ne', hlog3]
    ring
  · unfold triSupport
    change (∑ d ∈ odds ∪ {r, 3 * r, 9 * r}, triLift j d * chi4Odd d) = 0
    rw [sum_union hdisj, sum_congr rfl fun d hd => by rw [htri_odds d hd],
      sum_insert (by simp [hr_ne3, hr_ne9]), sum_insert (by simp [h3_ne9]), sum_singleton,
      htri_r, htri_3r, htri_9r, hchi_r, hchi_3r, hchi_9r]
    field_simp [hlog3]
    ring

/-- Divisor count on a progression `D_X(t) = ∑_{1 ≤ m ≤ X / t, m ≡ t (mod 4)} τ(m)`. -/
def divisorClassCount (X t : ℕ) : ℝ :=
  ∑ m ∈ (Icc 1 (X / t)).filter (fun m => m % 4 = t % 4), (m.divisors.card : ℝ)

/-- Centered progression divisor error `E_X(t; c) = D_X(t) - (X / (8 t)) (log(X / t) + c)`. -/
def divisorClassError (X t : ℕ) (c : ℝ) : ℝ :=
  divisorClassCount X t - ((X : ℝ) / (8 * (t : ℝ))) * (Real.log ((X : ℝ) / (t : ℝ)) + c)

/-- Symmetric divisor-error matrix quadratic form
`Q_j(c) = (1 / 2) ∑_{d, e ∈ I_j} b_d b_e log(d e) E_{j²}(d e; c)`. -/
def innovationsForm (j : ℕ) (c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ d ∈ triSupport j, ∑ e ∈ triSupport j,
    triLift j d * triLift j e * Real.log (((d * e : ℕ) : ℝ)) *
      divisorClassError (j ^ 2) (d * e) c

private theorem mem_triSupport_pos {j d : ℕ} (hd : d ∈ triSupport j) : 0 < d ∧ Odd d := by
  unfold triSupport at hd
  rcases mem_union.mp hd with h1 | h2
  · exact ⟨(mem_Icc.mp (mem_filter.mp h1).1).1, (mem_filter.mp h1).2⟩
  · simp only [mem_insert, mem_singleton] at h2
    rcases h2 with rfl | rfl | rfl
    · exact ⟨by omega, ⟨2 * j, by ring⟩⟩
    · exact ⟨by omega, ⟨6 * j + 1, by ring⟩⟩
    · exact ⟨by omega, ⟨18 * j + 4, by ring⟩⟩

/-- Exact `c`-invariance of `Q_j(c)` (`form_independent`). -/
theorem form_independent {j : ℕ} (hj : 1 ≤ j) (c : ℝ) :
    innovationsForm j c = innovationsForm j 0 := by
  obtain ⟨hm1, _, _⟩ := triLift_moments hj
  have hdiff : innovationsForm j c - innovationsForm j 0 =
      -((c * ((j ^ 2 : ℕ) : ℝ)) / 16) *
        ((∑ d ∈ triSupport j, triLift j d * Real.log (d : ℝ) / (d : ℝ)) *
          (∑ e ∈ triSupport j, triLift j e / (e : ℝ)) +
         (∑ d ∈ triSupport j, triLift j d / (d : ℝ)) *
          (∑ e ∈ triSupport j, triLift j e * Real.log (e : ℝ) / (e : ℝ))) := by
    unfold innovationsForm divisorClassError
    rw [← mul_sub, ← sum_sub_distrib]
    have hinner : ∀ d ∈ triSupport j,
        (∑ e ∈ triSupport j,
          triLift j d * triLift j e * Real.log (((d * e : ℕ) : ℝ)) *
            (divisorClassCount (j ^ 2) (d * e) -
              ((j ^ 2 : ℕ) : ℝ) / (8 * ((d * e : ℕ) : ℝ)) *
                (Real.log (((j ^ 2 : ℕ) : ℝ) / ((d * e : ℕ) : ℝ)) + c))) -
        (∑ e ∈ triSupport j,
          triLift j d * triLift j e * Real.log (((d * e : ℕ) : ℝ)) *
            (divisorClassCount (j ^ 2) (d * e) -
              ((j ^ 2 : ℕ) : ℝ) / (8 * ((d * e : ℕ) : ℝ)) *
                (Real.log (((j ^ 2 : ℕ) : ℝ) / ((d * e : ℕ) : ℝ)) + 0))) =
        ∑ e ∈ triSupport j,
          -(((c * ((j ^ 2 : ℕ) : ℝ)) / 8) *
            ((triLift j d * Real.log (d : ℝ) / (d : ℝ)) * (triLift j e / (e : ℝ)) +
              (triLift j d / (d : ℝ)) * (triLift j e * Real.log (e : ℝ) / (e : ℝ)))) := by
      intro d hd
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun e he => ?_
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (mem_triSupport_pos hd).1
      have he0 : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (mem_triSupport_pos he).1
      rw [Nat.cast_mul, Real.log_mul hd0.ne' he0.ne']
      field_simp [hd0.ne', he0.ne']
      ring
    rw [sum_congr rfl hinner]
    simp_rw [sum_neg_distrib, ← mul_sum, sum_add_distrib, sum_mul_sum]
    ring
  rw [ ← sub_eq_zero, hdiff, hm1, mul_zero, zero_mul, add_zero, mul_zero]

/-- Split-class Chebyshev sum `Ψ₁(X) = ∑_{1 ≤ m ≤ X, m ≡ 1 (mod 4)} Λ(m)`. -/
def splitClassPsi (X : ℕ) : ℝ :=
  ∑ m ∈ (Icc 1 X).filter (fun m => m % 4 = 1), ArithmeticFunction.vonMangoldt m

/-- Type-I linear remainder `R_j` after subtracting `(X / (4 d)) (log(X / d²) - 1)`. -/
def linearRemainder (j : ℕ) : ℝ :=
  let X := j ^ 2
  ∑ d ∈ triSupport j, triLift j d *
    ((∑ u ∈ (Icc 1 (X / d)).filter (fun u => u % 4 = d % 4),
        Real.log ((u : ℝ) / (d : ℝ))) -
      ((X : ℝ) / (4 * (d : ℝ))) * (Real.log ((X : ℝ) / ((d : ℝ) ^ 2)) - 1))

private theorem odd_mul_mod4_one_iff {d u : ℕ} (hd : Odd d) :
    (d * u) % 4 = 1 ↔ u % 4 = d % 4 := by
  rw [Nat.mul_mod]
  have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by
    obtain ⟨k, rfl⟩ := hd
    omega
  have hu4 : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
  rcases hd4 with h1 | h1 <;> rcases hu4 with h2 | h2 | h2 | h2 <;> simp [h1, h2]

/-- **Exact `Ψ₁(j²) - j² / 2 = R_j + Q_j(c)` Split (`shifted_split`)**:
Combines `odd_vaughan_divisor_identity`, `triLift_moments`, and `form_independent`. -/
theorem shifted_split {j : ℕ} (hj : 1 ≤ j) (c : ℝ) :
    splitClassPsi (j ^ 2) - ((j ^ 2 : ℕ) : ℝ) / 2 =
      linearRemainder j + innovationsForm j c := by
  rw [form_independent hj c]
  let X := j ^ 2
  have hX_pos : (0 : ℝ) < (X : ℝ) := by dsimp [X]; positivity
  obtain ⟨hm1, hm2, _⟩ := triLift_moments hj
  -- Step 1: Apply `odd_vaughan_divisor_identity` to `b = triLift j` on each `m ≤ X, m % 4 = 1`
  have hb_mu : ∀ d ≤ j, Odd d → triLift j d = muR d := by
    intro d hdj hod
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · cases Nat.not_odd_zero hod
    · exact if_pos (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0, hdj⟩, hod⟩)
  have hb_supp : ∀ d : ℕ, d ∉ triSupport j → triLift j d = 0 := by
    intro d hd
    unfold triSupport at hd
    simp only [mem_union, mem_insert, mem_singleton, not_or] at hd
    unfold triLift
    dsimp only
    rw [if_neg hd.1, if_neg hd.2.1, if_neg hd.2.2.1, if_neg hd.2.2.2]
  let S := (Icc 1 X).filter (fun m => m % 4 = 1)
  have hsum_vaughan : splitClassPsi X =
      (∑ m ∈ S, ∑ d ∈ m.divisors,
        triLift j d * (Real.log ((m / d : ℕ) : ℝ) - Real.log (d : ℝ))) +
      (∑ m ∈ S, ∑ d ∈ m.divisors, ∑ e ∈ (m / d).divisors,
        (triLift j d * Real.log (d : ℝ)) * triLift j e *
          (((m / (d * e)).divisors.card : ℕ) : ℝ)) := by
    unfold splitClassPsi
    change (∑ m ∈ S, ArithmeticFunction.vonMangoldt m) = _
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hmI, hmod⟩ := mem_filter.mp hm
    obtain ⟨hm1_le, hmX⟩ := mem_Icc.mp hmI
    have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
    have hm_lt : m < (j + 1) ^ 2 := by dsimp [X] at hmX; nlinarith
    rw [odd_vaughan_divisor_identity j (triLift j) hb_mu hm_odd hm1_le hm_lt, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun d _ => by ring
  -- Step 2: Reindex the linear divisor sum over `d ∈ triSupport j` and `u = m / d`
  have hlin_reindex :
      (∑ m ∈ S, ∑ d ∈ m.divisors,
        triLift j d * (Real.log ((m / d : ℕ) : ℝ) - Real.log (d : ℝ))) =
      ∑ d ∈ triSupport j, triLift j d *
        ∑ u ∈ (Icc 1 (X / d)).filter (fun u => u % 4 = d % 4),
          Real.log ((u : ℝ) / (d : ℝ)) := by
    have hext : ∀ m ∈ S,
        (∑ d ∈ m.divisors, triLift j d * (Real.log ((m / d : ℕ) : ℝ) - Real.log (d : ℝ))) =
        ∑ d ∈ triSupport j,
          if d ∣ m then triLift j d * (Real.log ((m / d : ℕ) : ℝ) - Real.log (d : ℝ)) else 0 := by
      intro m hm
      have hm_ne : m ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hm).1).1
      rw [← sum_filter]
      symm
      refine sum_subset_zero_on_sdiff (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hm_ne⟩)
        (fun d hd => ?_) (fun _ _ => rfl)
      obtain ⟨hdiv, hnot⟩ := mem_sdiff.mp hd
      have hnd : d ∉ triSupport j := fun h => hnot (mem_filter.mpr ⟨h, (Nat.mem_divisors.mp hdiv).1⟩)
      simp [hb_supp d hnd]
    rw [sum_congr rfl hext, sum_comm]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨hd_pos, hd_odd⟩ := mem_triSupport_pos hd
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    rw [← sum_filter, mul_sum]
    refine sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hmS, hdm⟩ := mem_filter.mp hm
      obtain ⟨hmI, hmod⟩ := mem_filter.mp hmS
      obtain ⟨hm1_le, hmX⟩ := mem_Icc.mp hmI
      have hu_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd hm1_le hdm) hd_pos
      have hu_hi : m / d ≤ X / d := Nat.div_le_div_right hmX
      have hmu : d * (m / d) = m := Nat.mul_div_cancel' hdm
      have humod : (m / d) % 4 = d % 4 := (odd_mul_mod4_one_iff hd_odd).mp (by rwa [hmu])
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hu_pos, hu_hi⟩, humod⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := Nat.mul_div_cancel' (mem_filter.mp hm₁).2
      have h2 := Nat.mul_div_cancel' (mem_filter.mp hm₂).2
      dsimp only at heq
      rw [← h1, ← h2, heq]
    · intro u hu
      obtain ⟨huI, humod⟩ := mem_filter.mp hu
      obtain ⟨hu1, huX⟩ := mem_Icc.mp huI
      refine ⟨d * u, ?_, Nat.mul_div_right u hd_pos⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd_pos hu1, ?_⟩, ?_⟩,
        dvd_mul_right d u⟩
      · calc d * u ≤ d * (X / d) := Nat.mul_le_mul_left d huX
          _ ≤ X := Nat.mul_div_le X d
      · exact (odd_mul_mod4_one_iff hd_odd).mpr humod
    · intro m hm
      obtain ⟨hmS, hdm⟩ := mem_filter.mp hm
      have hm1_le := (mem_Icc.mp (mem_filter.mp hmS).1).1
      have hu_pos : (0 : ℝ) < ((m / d : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_pos (Nat.le_of_dvd hm1_le hdm) hd_pos
      rw [Real.log_div hu_pos.ne' hdR.ne']
  -- Step 3: Reindex the quadratic divisor sum over `(d, e) ∈ triSupport j × triSupport j`
  have hquad_reindex :
      (∑ m ∈ S, ∑ d ∈ m.divisors, ∑ e ∈ (m / d).divisors,
        (triLift j d * Real.log (d : ℝ)) * triLift j e *
          (((m / (d * e)).divisors.card : ℕ) : ℝ)) =
      (1 / 2 : ℝ) * ∑ d ∈ triSupport j, ∑ e ∈ triSupport j,
        triLift j d * triLift j e * Real.log (((d * e : ℕ) : ℝ)) *
          divisorClassCount X (d * e) := by
    -- First reindex to `∑ d ∈ I_j, ∑ e ∈ I_j, (b d * log d) * b e * divisorClassCount X (d * e)`
    have h_asym :
        (∑ m ∈ S, ∑ d ∈ m.divisors, ∑ e ∈ (m / d).divisors,
          (triLift j d * Real.log (d : ℝ)) * triLift j e *
            (((m / (d * e)).divisors.card : ℕ) : ℝ)) =
        ∑ d ∈ triSupport j, ∑ e ∈ triSupport j,
          (triLift j d * Real.log (d : ℝ)) * triLift j e * divisorClassCount X (d * e) := by
      have hm_step : ∀ m ∈ S,
          (∑ d ∈ m.divisors, ∑ e ∈ (m / d).divisors,
            (triLift j d * Real.log (d : ℝ)) * triLift j e *
              (((m / (d * e)).divisors.card : ℕ) : ℝ)) =
          ∑ d ∈ triSupport j, ∑ e ∈ triSupport j,
            if d * e ∣ m then
              (triLift j d * Real.log (d : ℝ)) * triLift j e *
                (((m / (d * e)).divisors.card : ℕ) : ℝ)
            else 0 := by
        intro m hm
        have hm1_le := (mem_Icc.mp (mem_filter.mp hm).1).1
        have hm_ne : m ≠ 0 := by omega
        -- Expand `d ∈ m.divisors` to `d ∈ triSupport j` with `d ∣ m`
        have hd_ext :
            (∑ d ∈ m.divisors, ∑ e ∈ (m / d).divisors,
              (triLift j d * Real.log (d : ℝ)) * triLift j e *
                (((m / (d * e)).divisors.card : ℕ) : ℝ)) =
            ∑ d ∈ triSupport j,
              if d ∣ m then
                ∑ e ∈ (m / d).divisors,
                  (triLift j d * Real.log (d : ℝ)) * triLift j e *
                    (((m / (d * e)).divisors.card : ℕ) : ℝ)
              else 0 := by
          rw [← sum_filter]
          symm
          refine sum_subset_zero_on_sdiff
            (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hm_ne⟩)
            (fun d hd => ?_) (fun _ _ => rfl)
          obtain ⟨hdiv, hnot⟩ := mem_sdiff.mp hd
          have hnd : d ∉ triSupport j :=
            fun h => hnot (mem_filter.mpr ⟨h, (Nat.mem_divisors.mp hdiv).1⟩)
          simp [hb_supp d hnd]
        rw [hd_ext]
        refine sum_congr rfl fun d hd => ?_
        obtain ⟨hd_pos, _⟩ := mem_triSupport_pos hd
        by_cases hdm : d ∣ m
        · rw [if_pos hdm]
          have hq_ne : m / d ≠ 0 :=
            (Nat.div_pos (Nat.le_of_dvd hm1_le hdm) hd_pos).ne'
          have he_iff : ∀ e : ℕ, d * e ∣ m ↔ e ∣ m / d := by
            intro e
            constructor
            · intro hde
              obtain ⟨k, hk⟩ := hde
              exact ⟨k, by rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hd_pos]⟩
            · rintro ⟨k, hk⟩
              refine ⟨k, ?_⟩
              calc m = d * (m / d) := (Nat.mul_div_cancel' hdm).symm
                _ = d * (e * k) := by rw [hk]
                _ = d * e * k := by ring
          simp_rw [he_iff]
          rw [← sum_filter]
          symm
          refine sum_subset_zero_on_sdiff
            (fun e he => Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2, hq_ne⟩)
            (fun e he => ?_) (fun _ _ => rfl)
          obtain ⟨hdiv, hnot⟩ := mem_sdiff.mp he
          have hne_supp : e ∉ triSupport j :=
            fun h => hnot (mem_filter.mpr ⟨h, (Nat.mem_divisors.mp hdiv).1⟩)
          simp [hb_supp e hne_supp]
        · rw [if_neg hdm]
          symm
          refine sum_eq_zero fun e _ => if_neg fun hde => hdm ((dvd_mul_right d e).trans hde)
      rw [sum_congr rfl hm_step, sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [sum_comm]
      refine sum_congr rfl fun e he => ?_
      obtain ⟨hd_pos, hd_odd⟩ := mem_triSupport_pos hd
      obtain ⟨he_pos, he_odd⟩ := mem_triSupport_pos he
      have hde_pos : 0 < d * e := Nat.mul_pos hd_pos he_pos
      have hde_odd : Odd (d * e) := hd_odd.mul he_odd
      rw [← sum_filter, ← mul_sum]
      congr 1
      unfold divisorClassCount
      refine sum_bij (fun m _ => m / (d * e)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro m hm
        obtain ⟨hmS, hdem⟩ := mem_filter.mp hm
        obtain ⟨hmI, hmod⟩ := mem_filter.mp hmS
        obtain ⟨hm1_le, hmX⟩ := mem_Icc.mp hmI
        have hk_pos : 1 ≤ m / (d * e) := Nat.div_pos (Nat.le_of_dvd hm1_le hdem) hde_pos
        have hk_hi : m / (d * e) ≤ X / (d * e) := Nat.div_le_div_right hmX
        have hmk : (d * e) * (m / (d * e)) = m := Nat.mul_div_cancel' hdem
        have hkmod : (m / (d * e)) % 4 = (d * e) % 4 :=
          (odd_mul_mod4_one_iff hde_odd).mp (by rwa [hmk])
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hk_pos, hk_hi⟩, hkmod⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        have h1 := Nat.mul_div_cancel' (mem_filter.mp hm₁).2
        have h2 := Nat.mul_div_cancel' (mem_filter.mp hm₂).2
        dsimp only at heq
        rw [← h1, ← h2, heq]
      · intro k hk
        obtain ⟨hkI, hkmod⟩ := mem_filter.mp hk
        obtain ⟨hk1, hkX⟩ := mem_Icc.mp hkI
        refine ⟨(d * e) * k, ?_, Nat.mul_div_right k hde_pos⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hde_pos hk1, ?_⟩, ?_⟩,
          dvd_mul_right (d * e) k⟩
        · calc (d * e) * k ≤ (d * e) * (X / (d * e)) := Nat.mul_le_mul_left _ hkX
            _ ≤ X := Nat.mul_div_le X (d * e)
        · exact (odd_mul_mod4_one_iff hde_odd).mpr hkmod
    rw [h_asym]
    -- Symmetrize `(d, e) ↔ (e, d)` using `log(d * e) = log d + log e` and `d * e = e * d`
    have h_swap :
        (∑ d ∈ triSupport j, ∑ e ∈ triSupport j,
          (triLift j d * Real.log (d : ℝ)) * triLift j e * divisorClassCount X (d * e)) =
        ∑ d ∈ triSupport j, ∑ e ∈ triSupport j,
          (triLift j e * Real.log (e : ℝ)) * triLift j d * divisorClassCount X (d * e) := by
      conv_lhs => rw [sum_comm]
      refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      rw [Nat.mul_comm e d]
    have h_comb :
        2 * (∑ d ∈ triSupport j, ∑ e ∈ triSupport j,
          (triLift j d * Real.log (d : ℝ)) * triLift j e * divisorClassCount X (d * e)) =
        ∑ d ∈ triSupport j, ∑ e ∈ triSupport j,
          triLift j d * triLift j e * Real.log (((d * e : ℕ) : ℝ)) *
            divisorClassCount X (d * e) := by
      rw [two_mul]
      conv_lhs => rhs; rw [h_swap]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun e he => ?_
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (mem_triSupport_pos hd).1
      have he0 : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (mem_triSupport_pos he).1
      rw [Nat.cast_mul, Real.log_mul hd0.ne' he0.ne']
      ring
    linarith
  -- Step 4: Evaluate the two subtracted model sums `+X` and `-X / 2` via `triLift_moments`
  have hmod_lin :
      (∑ d ∈ triSupport j, triLift j d *
        (((X : ℝ) / (4 * (d : ℝ))) * (Real.log ((X : ℝ) / ((d : ℝ) ^ 2)) - 1))) = (X : ℝ) := by
    have h1 : ∀ d ∈ triSupport j,
        triLift j d * (((X : ℝ) / (4 * (d : ℝ))) * (Real.log ((X : ℝ) / ((d : ℝ) ^ 2)) - 1)) =
          ((X : ℝ) * (Real.log (X : ℝ) - 1) / 4) * (triLift j d / (d : ℝ)) -
            ((X : ℝ) / 2) * (triLift j d * Real.log (d : ℝ) / (d : ℝ)) := by
      intro d hd
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (mem_triSupport_pos hd).1
      rw [Real.log_div hX_pos.ne' (pow_ne_zero 2 hd0.ne'), Real.log_pow, Nat.cast_ofNat]
      field_simp [hd0.ne']
      ring
    rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, ← mul_sum, hm1, hm2]
    ring
  have hmod_quad :
      ((1 / 2 : ℝ) * ∑ d ∈ triSupport j, ∑ e ∈ triSupport j,
        triLift j d * triLift j e * Real.log (((d * e : ℕ) : ℝ)) *
          (((X : ℝ) / (8 * ((d * e : ℕ) : ℝ))) *
            (Real.log ((X : ℝ) / ((d * e : ℕ) : ℝ)) + 0))) = -((X : ℝ) / 2) := by
    let A₁ (d : ℕ) : ℝ :=
      Real.log (X : ℝ) * (triLift j d * Real.log (d : ℝ) / (d : ℝ)) -
        triLift j d * (Real.log (d : ℝ)) ^ 2 / (d : ℝ)
    let B₁ (d : ℕ) : ℝ := triLift j d / (d : ℝ)
    let C₁ (d : ℕ) : ℝ := triLift j d * Real.log (d : ℝ) / (d : ℝ)
    have h1 : ∀ d ∈ triSupport j,
        (∑ e ∈ triSupport j,
          triLift j d * triLift j e * Real.log (((d * e : ℕ) : ℝ)) *
            (((X : ℝ) / (8 * ((d * e : ℕ) : ℝ))) *
              (Real.log ((X : ℝ) / ((d * e : ℕ) : ℝ)) + 0))) =
        ((X : ℝ) / 8) * ∑ e ∈ triSupport j,
          (A₁ d * B₁ e + B₁ d * A₁ e - (2 * C₁ d) * C₁ e) := by
      intro d hd
      rw [mul_sum]
      refine sum_congr rfl fun e he => ?_
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (mem_triSupport_pos hd).1
      have he0 : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (mem_triSupport_pos he).1
      have hde0 : ((d * e : ℕ) : ℝ) ≠ 0 := by rw [Nat.cast_mul]; positivity
      dsimp [A₁, B₁, C₁]
      rw [Real.log_div hX_pos.ne' hde0, Nat.cast_mul, Real.log_mul hd0.ne' he0.ne']
      field_simp [hd0.ne', he0.ne']
      ring
    have h_fact :
        (∑ d ∈ triSupport j, ∑ e ∈ triSupport j,
          (A₁ d * B₁ e + B₁ d * A₁ e - (2 * C₁ d) * C₁ e)) =
        (∑ d ∈ triSupport j, A₁ d) * (∑ e ∈ triSupport j, B₁ e) +
        (∑ d ∈ triSupport j, B₁ d) * (∑ e ∈ triSupport j, A₁ e) -
        2 * (∑ d ∈ triSupport j, C₁ d) * (∑ e ∈ triSupport j, C₁ e) := by
      simp_rw [sum_sub_distrib, sum_add_distrib, ← sum_mul_sum]
      rw [← mul_sum]
    rw [sum_congr rfl h1, ← mul_sum, h_fact]
    dsimp [B₁, C₁]
    rw [hm1, hm2]
    ring
  -- Assemble `linearRemainder j + innovationsForm j 0 = splitClassPsi X - X / 2`
  have hR_def : linearRemainder j =
      (∑ d ∈ triSupport j, triLift j d *
        ∑ u ∈ (Icc 1 (X / d)).filter (fun u => u % 4 = d % 4),
          Real.log ((u : ℝ) / (d : ℝ))) - (X : ℝ) := by
    unfold linearRemainder
    dsimp only
    rw [sum_congr rfl fun d _ => mul_sub _ _ _, sum_sub_distrib]
    change _ - (∑ d ∈ triSupport j, triLift j d *
      (((X : ℝ) / (4 * (d : ℝ))) * (Real.log ((X : ℝ) / ((d : ℝ) ^ 2)) - 1))) = _
    rw [hmod_lin]
  have hQ_def : innovationsForm j 0 =
      ((1 / 2 : ℝ) * ∑ d ∈ triSupport j, ∑ e ∈ triSupport j,
        triLift j d * triLift j e * Real.log (((d * e : ℕ) : ℝ)) *
          divisorClassCount X (d * e)) - (-((X : ℝ) / 2)) := by
    unfold innovationsForm divisorClassError
    rw [sum_congr rfl fun d _ => by rw [sum_congr rfl fun e _ => mul_sub _ _ _, sum_sub_distrib],
      sum_sub_distrib, mul_sub, hmod_quad]
  dsimp [X] at hsum_vaughan hlin_reindex hquad_reindex hR_def hQ_def ⊢
  linarith

/-! ## Section 5. Decoupled `β(s)` (`χ₄`) prime-free, `triLift`-free integer divisor-form reduction -/

/-- Real-valued Dirichlet character `χ₄(n) ∈ {-1, 0, 1}`. -/
def chi4Real (n : ℕ) : ℝ :=
  (ZMod.χ₄ (n : ZMod 4) : ℝ)

private theorem chi4Real_mul (a b : ℕ) : chi4Real (a * b) = chi4Real a * chi4Real b := by
  unfold chi4Real
  push_cast
  exact_mod_cast map_mul ZMod.χ₄ (a : ZMod 4) (b : ZMod 4)

private theorem chi4_zmod_vals :
    ZMod.χ₄ (0 : ZMod 4) = 0 ∧ ZMod.χ₄ (1 : ZMod 4) = 1 ∧
    ZMod.χ₄ (2 : ZMod 4) = 0 ∧ ZMod.χ₄ (3 : ZMod 4) = -1 := by
  decide

private theorem chi4Real_even {n : ℕ} (hn : Even n) : chi4Real n = 0 := by
  obtain ⟨k, rfl⟩ := hn
  unfold chi4Real
  have hmod : ((k + k : ℕ) : ZMod 4) = ((k + k) % 4 : ℕ) := by
    rw [← ZMod.natCast_mod (k + k) 4]
  rw [hmod]
  have : (k + k) % 4 = 0 ∨ (k + k) % 4 = 2 := by omega
  rcases this with h | h <;> simp [h, chi4_zmod_vals.1, chi4_zmod_vals.2.2.1]

private theorem chi4Real_four_block (q : ℕ) :
    chi4Real (4 * q + 1) = 1 ∧ chi4Real (4 * q + 2) = 0 ∧
      chi4Real (4 * q + 3) = -1 ∧ chi4Real (4 * q + 4) = 0 := by
  have hval (p r : ℕ) : chi4Real (4 * p + r) = chi4Real r := by
    unfold chi4Real
    have hm : (4 * p + r) % 4 = r % 4 := by omega
    have : ((4 * p + r : ℕ) : ZMod 4) = (r : ZMod 4) := by
      rw [← ZMod.natCast_mod (4 * p + r) 4, ← ZMod.natCast_mod r 4, hm]
    rw [this]
  rw [hval q 1, hval q 2, hval q 3, show 4 * q + 4 = 4 * (q + 1) + 0 by ring, hval (q + 1) 0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold chi4Real; rw [Nat.cast_one, chi4_zmod_vals.2.1]; norm_num
  · unfold chi4Real; rw [show ((2 : ℕ) : ZMod 4) = 2 from rfl, chi4_zmod_vals.2.2.1]; norm_num
  · unfold chi4Real; rw [show ((3 : ℕ) : ZMod 4) = 3 from rfl, chi4_zmod_vals.2.2.2]; norm_num
  · unfold chi4Real; rw [Nat.cast_zero, chi4_zmod_vals.1]; norm_num

private theorem sum_chi4Real_bounds (Y : ℕ) :
    0 ≤ ∑ k ∈ Icc 1 Y, chi4Real k ∧ (∑ k ∈ Icc 1 Y, chi4Real k) ≤ 1 := by
  induction Y using Nat.strong_induction_on with
  | h Y ih =>
    by_cases hY : Y < 4
    · interval_cases Y
      · simp
      · rw [show Icc 1 1 = {1} by decide, sum_singleton]
        have h := (chi4Real_four_block 0).1
        norm_num at h
        rw [h]; constructor <;> norm_num
      · rw [show Icc 1 2 = {1, 2} by decide, sum_insert (by decide), sum_singleton]
        have h := chi4Real_four_block 0
        norm_num at h
        rw [h.1, h.2.1]; constructor <;> norm_num
      · rw [show Icc 1 3 = {1, 2, 3} by decide, sum_insert (by decide),
          sum_insert (by decide), sum_singleton]
        have h := chi4Real_four_block 0
        norm_num at h
        rw [h.1, h.2.1, h.2.2.1]; constructor <;> norm_num
    · let M := Y - 4
      have hY_eq : Y = M + 4 := by omega
      have hsplit : Icc 1 (M + 4) = Icc 1 M ∪ {M + 1, M + 2, M + 3, M + 4} := by
        ext x; simp only [mem_union, mem_Icc, mem_insert, mem_singleton]; omega
      have hdisj : Disjoint (Icc 1 M) ({M + 1, M + 2, M + 3, M + 4} : Finset ℕ) := by
        simp only [disjoint_insert_right, mem_Icc, disjoint_singleton_right]; omega
      have h4zero : chi4Real (M + 1) + chi4Real (M + 2) + chi4Real (M + 3) + chi4Real (M + 4) = 0 := by
        -- Any 4 consecutive positive integers are a cyclic permutation of mod 4 residues 1, 2, 3, 4
        let q := M / 4
        have hrem : M = 4 * q ∨ M = 4 * q + 1 ∨ M = 4 * q + 2 ∨ M = 4 * q + 3 := by omega
        have hb0 := chi4Real_four_block q
        have hb1 := chi4Real_four_block (q + 1)
        rcases hrem with hM | hM | hM | hM
        · rw [hM]; linarith [hb0.1, hb0.2.1, hb0.2.2.1, hb0.2.2.2]
        · rw [hM,
              show 4 * q + 1 + 1 = 4 * q + 2 by ring,
              show 4 * q + 1 + 2 = 4 * q + 3 by ring,
              show 4 * q + 1 + 3 = 4 * q + 4 by ring,
              show 4 * q + 1 + 4 = 4 * (q + 1) + 1 by ring]
          linarith [hb0.2.1, hb0.2.2.1, hb0.2.2.2, hb1.1]
        · rw [hM,
              show 4 * q + 2 + 1 = 4 * q + 3 by ring,
              show 4 * q + 2 + 2 = 4 * q + 4 by ring,
              show 4 * q + 2 + 3 = 4 * (q + 1) + 1 by ring,
              show 4 * q + 2 + 4 = 4 * (q + 1) + 2 by ring]
          linarith [hb0.2.2.1, hb0.2.2.2, hb1.1, hb1.2.1]
        · rw [hM,
              show 4 * q + 3 + 1 = 4 * q + 4 by ring,
              show 4 * q + 3 + 2 = 4 * (q + 1) + 1 by ring,
              show 4 * q + 3 + 3 = 4 * (q + 1) + 2 by ring,
              show 4 * q + 3 + 4 = 4 * (q + 1) + 3 by ring]
          linarith [hb0.2.2.2, hb1.1, hb1.2.1, hb1.2.2.1]
      have hsum4 : (∑ k ∈ ({M + 1, M + 2, M + 3, M + 4} : Finset ℕ), chi4Real k) = 0 := by
        rw [sum_insert (by simp), sum_insert (by simp),
          sum_insert (by simp), sum_singleton]
        linarith
      have hih := ih M (by omega)
      rw [hY_eq, hsplit, sum_union hdisj, hsum4, add_zero]
      exact hih

private theorem abs_sum_chi4Real_le_one (Y : ℕ) :
    |∑ k ∈ Icc 1 Y, chi4Real k| ≤ 1 := by
  obtain ⟨h0, h1⟩ := sum_chi4Real_bounds Y
  exact abs_le.mpr ⟨by linarith, h1⟩

private theorem abs_sum_chi4Real_log_le (Y : ℕ) :
    |∑ k ∈ Icc 1 Y, chi4Real k * Real.log (k : ℝ)| ≤ 2 * Real.log (max 1 (Y : ℝ)) := by
  -- Abel summation / block-of-4 monotone pairing: `∑_{q < Q} (log(4q+3) - log(4q+1)) ≤ log(4Q+1)`
  let Q := Y / 4
  have hlog_nn : 0 ≤ Real.log (max 1 (Y : ℝ)) := Real.log_nonneg (le_max_left 1 _)
  have hprefix_4Q :
      -(Real.log (max 1 (Y : ℝ))) ≤ ∑ k ∈ Icc 1 (4 * Q), chi4Real k * Real.log (k : ℝ) ∧
      (∑ k ∈ Icc 1 (4 * Q), chi4Real k * Real.log (k : ℝ)) ≤ 0 := by
    have h4Q_le : 4 * Q ≤ Y := Nat.mul_div_le Y 4
    suffices hQ : ∀ m : ℕ,
        -(Real.log ((4 * m + 1 : ℕ) : ℝ)) ≤
          ∑ k ∈ Icc 1 (4 * m), chi4Real k * Real.log (k : ℝ) ∧
        (∑ k ∈ Icc 1 (4 * m), chi4Real k * Real.log (k : ℝ)) ≤ 0 by
      rcases Nat.eq_zero_or_pos Q with hQ0 | hQpos
      · rw [hQ0]; simp; exact hlog_nn
      · obtain ⟨hlo, hhi⟩ := hQ Q
        have h4Q1_le : ((4 * Q + 1 : ℕ) : ℝ) ≤ max 1 ((Y : ℝ) + 1) := by
          exact le_max_of_le_right (by exact_mod_cast Nat.succ_le_succ h4Q_le)
        -- Actually `4 * Q - 1 < 4 * Q ≤ Y`! Tighten `hQ` to `-log(max 1 (4 * m))`!
        -- Even simpler: for `Q ≥ 1`, `4 * Q + 1 ≤ 2 * Y`? No: in `hQ`, telescope up to `4 * m - 1 ≤ 4 * m ≤ Y`!
        have hlo' : -(Real.log ((4 * Q : ℕ) : ℝ)) ≤
            ∑ k ∈ Icc 1 (4 * Q), chi4Real k * Real.log (k : ℝ) := by
          clear hlo hhi hQ
          suffices hgen : ∀ m : ℕ, 1 ≤ m →
              -(Real.log ((4 * m : ℕ) : ℝ)) ≤
                ∑ k ∈ Icc 1 (4 * m), chi4Real k * Real.log (k : ℝ) from hgen Q hQpos
          intro m hm1
          induction m, hm1 using Nat.le_induction with
          | base =>
            rw [show 4 * 1 = 4 by rfl, show Icc 1 4 = {1, 2, 3, 4} by decide]
            have hb := chi4Real_four_block 0
            rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
            norm_num at hb
            rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
            simp only [Nat.cast_one, Real.log_one, mul_zero, zero_mul, add_zero, zero_add,
              neg_one_mul, neg_le_neg_iff]
            exact Real.log_le_log (by norm_num) (by norm_num)
          | succ m hm ih =>
            have hsplit : Icc 1 (4 * (m + 1)) =
                Icc 1 (4 * m) ∪ {4 * m + 1, 4 * m + 2, 4 * m + 3, 4 * m + 4} := by
              ext x; simp only [mem_union, mem_Icc, mem_insert, mem_singleton]; omega
            have hdisj : Disjoint (Icc 1 (4 * m))
                ({4 * m + 1, 4 * m + 2, 4 * m + 3, 4 * m + 4} : Finset ℕ) := by
              simp only [disjoint_insert_right, mem_Icc, disjoint_singleton_right]; omega
            have hb := chi4Real_four_block m
            rw [hsplit, sum_union hdisj, sum_insert (by simp),
              sum_insert (by simp), sum_insert (by simp), sum_singleton,
              hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
            have h1 : Real.log ((4 * m : ℕ) : ℝ) ≤ Real.log ((4 * m + 1 : ℕ) : ℝ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 4 * m ≤ 4 * m + 1))
            have h2 : Real.log ((4 * m + 3 : ℕ) : ℝ) ≤ Real.log ((4 * (m + 1) : ℕ) : ℝ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 4 * m + 3 ≤ 4 * (m + 1)))
            linarith
        have h4Q_max : ((4 * Q : ℕ) : ℝ) ≤ max 1 (Y : ℝ) :=
          le_max_of_le_right (by exact_mod_cast h4Q_le)
        exact ⟨(neg_le_neg (Real.log_le_log (by positivity) h4Q_max)).trans hlo', hhi⟩
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Icc 1 (4 * (m + 1)) =
          Icc 1 (4 * m) ∪ {4 * m + 1, 4 * m + 2, 4 * m + 3, 4 * m + 4} := by
        ext x; simp only [mem_union, mem_Icc, mem_insert, mem_singleton]; omega
      have hdisj : Disjoint (Icc 1 (4 * m))
          ({4 * m + 1, 4 * m + 2, 4 * m + 3, 4 * m + 4} : Finset ℕ) := by
        simp only [disjoint_insert_right, mem_Icc, disjoint_singleton_right]; omega
      have hb := chi4Real_four_block m
      rw [hsplit, sum_union hdisj, sum_insert (by simp),
        sum_insert (by simp), sum_insert (by simp), sum_singleton,
        hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
      have h_le1 : Real.log ((4 * m + 1 : ℕ) : ℝ) ≤ Real.log ((4 * m + 3 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 4 * m + 1 ≤ 4 * m + 3))
      have h_le2 : Real.log ((4 * m + 3 : ℕ) : ℝ) ≤ Real.log ((4 * (m + 1) + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 4 * m + 3 ≤ 4 * (m + 1) + 1))
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  -- Add the remaining `Y % 4 ∈ {0, 1, 2, 3}` terms in `Ioc (4 * Q) Y`
  have hunion : Icc 1 (4 * Q) ∪ Ioc (4 * Q) Y = Icc 1 Y := by
    ext x; simp only [mem_union, mem_Icc, mem_Ioc]; have := Nat.mul_div_le Y 4; omega
  have hdisj : Disjoint (Icc 1 (4 * Q)) (Ioc (4 * Q) Y) :=
    disjoint_left.mpr fun _ h1 h2 => (mem_Ioc.mp h2).1.not_ge (mem_Icc.mp h1).2
  rw [← hunion, sum_union hdisj]
  have htail : |∑ k ∈ Ioc (4 * Q) Y, chi4Real k * Real.log (k : ℝ)| ≤
      Real.log (max 1 (Y : ℝ)) := by
    have hrem : Y = 4 * Q ∨ Y = 4 * Q + 1 ∨ Y = 4 * Q + 2 ∨ Y = 4 * Q + 3 := by
      dsimp [Q]; omega
    have hb := chi4Real_four_block Q
    rcases hrem with hY | hY | hY | hY
    · rw [← hY, Ioc_self, sum_empty, abs_zero]; exact hlog_nn
    · have hset : Ioc (4 * Q) Y = {4 * Q + 1} := by
        ext x; simp only [mem_Ioc, mem_singleton]; omega
      rw [hset, sum_singleton, hb.1, one_mul,
        abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * Q + 1)))]
      exact Real.log_le_log (by positivity) (le_max_of_le_right (by exact_mod_cast (by omega : 4 * Q + 1 ≤ Y)))
    · have hset : Ioc (4 * Q) Y = {4 * Q + 1, 4 * Q + 2} := by
        ext x; simp only [mem_Ioc, mem_insert, mem_singleton]; omega
      rw [hset, sum_insert (by simp), sum_singleton, hb.1, hb.2.1, one_mul, zero_mul, add_zero,
        abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * Q + 1)))]
      exact Real.log_le_log (by positivity) (le_max_of_le_right (by exact_mod_cast (by omega : 4 * Q + 1 ≤ Y)))
    · have hset : Ioc (4 * Q) Y = {4 * Q + 1, 4 * Q + 2, 4 * Q + 3} := by
        ext x; simp only [mem_Ioc, mem_insert, mem_singleton]; omega
      rw [hset, sum_insert (by simp), sum_insert (by simp), sum_singleton,
        hb.1, hb.2.1, hb.2.2.1]
      have hle1 : Real.log ((4 * Q + 1 : ℕ) : ℝ) ≤ Real.log ((4 * Q + 3 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 4 * Q + 1 ≤ 4 * Q + 3))
      have hleY : Real.log ((4 * Q + 3 : ℕ) : ℝ) ≤ Real.log (max 1 (Y : ℝ)) :=
        Real.log_le_log (by positivity) (le_max_of_le_right (by exact_mod_cast (by omega : 4 * Q + 3 ≤ Y)))
      have hnn1 : 0 ≤ Real.log ((4 * Q + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * Q + 1))
      apply abs_le.mpr
      constructor <;> linarith
  have h1 : |∑ k ∈ Icc 1 (4 * Q), chi4Real k * Real.log (k : ℝ)| ≤ Real.log (max 1 (Y : ℝ)) :=
    abs_le.mpr ⟨hprefix_4Q.1, hprefix_4Q.2.trans hlog_nn⟩
  exact (abs_add_le _ _).trans (by linarith)

/-- Pure integer `χ₄`-divisor sum `Δ_χ₄(Y) = ∑_{1 ≤ k ≤ Y} χ₄(k) τ(k) = ∑_{u v ≤ Y} χ₄(u) χ₄(v)`. -/
def chi4DivisorSum (Y : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 Y, chi4Real k * (k.divisors.card : ℝ)

/-- Unconditional `2 √Y + 1` hyperbola bound on `Δ_χ₄(Y)`. -/
theorem chi4DivisorSum_abs_le (Y : ℕ) :
    |chi4DivisorSum Y| ≤ 2 * Real.sqrt (Y : ℝ) + 1 := by
  let S := Nat.sqrt Y
  -- Rewrite `∑_{1 ≤ k ≤ Y} χ₄(k) τ(k) = ∑_{(u, v) ∈ Icc 1 Y ×ˢ Icc 1 Y with u * v ≤ Y} χ₄(u) χ₄(v)`
  have h_prod : chi4DivisorSum Y =
      ∑ p ∈ (Icc 1 Y ×ˢ Icc 1 Y).filter (fun p => p.1 * p.2 ≤ Y),
        chi4Real p.1 * chi4Real p.2 := by
    unfold chi4DivisorSum
    have hterm : ∀ k ∈ Icc 1 Y,
        chi4Real k * (k.divisors.card : ℝ) =
          ∑ u ∈ k.divisors, chi4Real u * chi4Real (k / u) := by
      intro k hk
      have hk1 := (mem_Icc.mp hk).1
      have hcongr : ∀ u ∈ k.divisors, chi4Real u * chi4Real (k / u) = chi4Real k := by
        intro u hu
        rw [← chi4Real_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hu).1]
      rw [sum_congr rfl hcongr, sum_const, nsmul_eq_mul, mul_comm]
    rw [sum_congr rfl hterm, sum_sigma']
    refine sum_bij (fun x _ => (x.2, x.1 / x.2)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      obtain ⟨hk, hu⟩ := mem_sigma.mp hx
      obtain ⟨hk1, hkY⟩ := mem_Icc.mp hk
      have hdiv := (Nat.mem_divisors.mp hu).1
      have hu1 := Nat.pos_of_mem_divisors hu
      have huY := (Nat.le_of_dvd hk1 hdiv).trans hkY
      have hv1 := Nat.div_pos (Nat.le_of_dvd hk1 hdiv) hu1
      have hvY := (Nat.div_le_self x.1 x.2).trans hkY
      dsimp only
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hu1, huY⟩, mem_Icc.mpr ⟨hv1, hvY⟩⟩,
        by rwa [Nat.mul_div_cancel' hdiv]⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨hk₁, hu₁⟩ := mem_sigma.mp hx₁
      obtain ⟨hk₂, hu₂⟩ := mem_sigma.mp hx₂
      have h1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hu₁).1
      have h2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hu₂).1
      have he1 : x₁.2 = x₂.2 := congrArg Prod.fst heq
      have he2 : x₁.1 / x₁.2 = x₂.1 / x₂.2 := congrArg Prod.snd heq
      have hk_eq : x₁.1 = x₂.1 := by rw [← h1, ← h2, he2, he1]
      exact Sigma.ext hk_eq (heq_of_eq he1)
    · intro p hp
      obtain ⟨hpI, hmul_le⟩ := mem_filter.mp hp
      obtain ⟨huI, hvI⟩ := mem_product.mp hpI
      have hu1 := (mem_Icc.mp huI).1
      have hv1 := (mem_Icc.mp hvI).1
      have hprod_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos hu1 hv1
      refine ⟨⟨p.1 * p.2, p.1⟩, ?_, ?_⟩
      · exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hprod_pos, hmul_le⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, Nat.ne_of_gt hprod_pos⟩⟩
      · simp [Nat.mul_div_right p.2 hu1]
  -- Hyperbola partition: `(u ≤ S) ∪ (v ≤ S ∧ u > S)` = `2 * (u ≤ S, v ≤ Y/u) - (u ≤ S, v ≤ S)`
  have h_hyp :
      (∑ p ∈ (Icc 1 Y ×ˢ Icc 1 Y).filter (fun p => p.1 * p.2 ≤ Y),
        chi4Real p.1 * chi4Real p.2) =
      2 * (∑ u ∈ Icc 1 S, chi4Real u * ∑ v ∈ Icc 1 (Y / u), chi4Real v) -
        (∑ u ∈ Icc 1 S, chi4Real u) ^ 2 := by
    let H := (Icc 1 Y ×ˢ Icc 1 Y).filter (fun p => p.1 * p.2 ≤ Y)
    let A := H.filter (fun p => p.1 ≤ S)
    let B := H.filter (fun p => p.2 ≤ S)
    have hAB_union : A ∪ B = H := by
      ext p
      simp only [A, B, mem_union, mem_filter]
      refine ⟨fun h => h.elim And.left And.left, fun hp => ?_⟩
      by_contra hnot
      simp only [not_or, not_and] at hnot
      have hgt1 : S < p.1 := Nat.lt_of_not_le (hnot.1 hp)
      have hgt2 : S < p.2 := Nat.lt_of_not_le (hnot.2 hp)
      have hp_le : p.1 * p.2 ≤ Y := (mem_filter.mp hp).2
      have hsq : (S + 1) * (S + 1) ≤ p.1 * p.2 := Nat.mul_le_mul hgt1 hgt2
      have hlt : Y < (S + 1) ^ 2 := Nat.lt_succ_sqrt' Y
      rw [sq] at hlt
      omega
    have hsum_A : (∑ p ∈ A, chi4Real p.1 * chi4Real p.2) =
        ∑ u ∈ Icc 1 S, chi4Real u * ∑ v ∈ Icc 1 (Y / u), chi4Real v := by
      have hA_eq : A = ((Icc 1 S).sigma (fun u => Icc 1 (Y / u))).map
          ⟨fun x => (x.1, x.2), fun a b h => by
            cases a; cases b; cases h; rfl⟩ := by
        ext ⟨u, v⟩
        simp only [A, H, mem_filter, mem_product, mem_map, mem_sigma, mem_Icc,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, huv⟩, huS⟩
          refine ⟨⟨u, v⟩, ⟨⟨hu1, huS⟩, ⟨hv1, (Nat.le_div_iff_mul_le hu1).mpr (Nat.mul_comm u v ▸ huv)⟩⟩, rfl⟩
        · rintro ⟨⟨u', v'⟩, ⟨⟨hu1, huS⟩, ⟨hv1, hvY⟩⟩, hpair⟩
          cases hpair
          have huv : u' * v' ≤ Y := Nat.mul_comm v' u' ▸ (Nat.le_div_iff_mul_le hu1).mp hvY
          have huY : u' ≤ Y := (le_mul_of_one_le_right (Nat.zero_le _) hv1).trans huv
          have hvY' : v' ≤ Y := (le_mul_of_one_le_left (Nat.zero_le _) hu1).trans huv
          exact ⟨⟨⟨⟨hu1, huY⟩, ⟨hv1, hvY'⟩⟩, huv⟩, huS⟩
      rw [hA_eq, sum_map, sum_sigma]
      refine sum_congr rfl fun u _ => by rw [mul_sum]; rfl
    have hsum_B : (∑ p ∈ B, chi4Real p.1 * chi4Real p.2) =
        (∑ p ∈ A, chi4Real p.1 * chi4Real p.2) := by
      refine sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpH, hvS⟩ := mem_filter.mp hp
        obtain ⟨hpI, huv⟩ := mem_filter.mp hpH
        obtain ⟨huI, hvI⟩ := mem_product.mp hpI
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hvI, huI⟩,
          by rwa [Nat.mul_comm]⟩, hvS⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        obtain ⟨hpH, huS⟩ := mem_filter.mp hp
        obtain ⟨hpI, huv⟩ := mem_filter.mp hpH
        obtain ⟨huI, hvI⟩ := mem_product.mp hpI
        refine ⟨(p.2, p.1), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hvI, huI⟩,
          by rwa [Nat.mul_comm]⟩, huS⟩, ?_⟩
        simp
      · intro p _; exact mul_comm _ _
    have hsum_inter : (∑ p ∈ A ∩ B, chi4Real p.1 * chi4Real p.2) =
        (∑ u ∈ Icc 1 S, chi4Real u) ^ 2 := by
      have hinter_eq : A ∩ B = Icc 1 S ×ˢ Icc 1 S := by
        ext ⟨u, v⟩
        simp only [A, B, H, mem_inter, mem_filter, mem_product, mem_Icc]
        constructor
        · rintro ⟨⟨_, huS⟩, ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, _⟩, hvS⟩
          exact ⟨⟨hu1, huS⟩, ⟨hv1, hvS⟩⟩
        · rintro ⟨⟨hu1, huS⟩, ⟨hv1, hvS⟩⟩
          have huv : u * v ≤ Y := (Nat.mul_le_mul huS hvS).trans (by simpa only [S, sq] using Nat.sqrt_le' Y)
          have huY : u ≤ Y := (le_mul_of_one_le_right (Nat.zero_le _) hv1).trans huv
          have hvY : v ≤ Y := (le_mul_of_one_le_left (Nat.zero_le _) hu1).trans huv
          exact ⟨⟨⟨⟨⟨hu1, huY⟩, ⟨hv1, hvY⟩⟩, huv⟩, huS⟩,
            ⟨⟨⟨⟨hu1, huY⟩, ⟨hv1, hvY⟩⟩, huv⟩, hvS⟩⟩
      rw [hinter_eq, sq, sum_mul_sum, sum_product]
    have hinc := sum_union_inter (f := fun p : ℕ × ℕ => chi4Real p.1 * chi4Real p.2) (s₁ := A) (s₂ := B)
    rw [hAB_union, hsum_A, hsum_B, hsum_inter] at hinc
    linarith
  rw [h_prod, h_hyp]
  have h1 : |∑ u ∈ Icc 1 S, chi4Real u * ∑ v ∈ Icc 1 (Y / u), chi4Real v| ≤ (S : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u _ => ?_).trans ?_
    · rw [abs_mul]
      have hc4 : |chi4Real u| ≤ 1 := by
        rcases Nat.even_or_odd u with he | ho
        · rw [chi4Real_even he, abs_zero]; norm_num
        · obtain ⟨k, rfl⟩ := ho
          have hrem : k % 2 = 0 ∨ k % 2 = 1 := by omega
          rcases hrem with hk | hk
          · obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
            rw [show 2 * (2 * q) + 1 = 4 * q + 1 by ring, (chi4Real_four_block q).1]; norm_num
          · obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
            rw [show 2 * (2 * q + 1) + 1 = 4 * q + 3 by ring, (chi4Real_four_block q).2.2.1]; norm_num
      exact mul_le_one₀ hc4 (abs_nonneg _) (abs_sum_chi4Real_le_one _)
    · rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have h2 : |(∑ u ∈ Icc 1 S, chi4Real u) ^ 2| ≤ 1 := by
    rw [abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_sum_chi4Real_le_one S) 2
  have hS_le : (S : ℝ) ≤ Real.sqrt (Y : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' Y)
  calc |2 * (∑ u ∈ Icc 1 S, chi4Real u * ∑ v ∈ Icc 1 (Y / u), chi4Real v) -
          (∑ u ∈ Icc 1 S, chi4Real u) ^ 2|
      ≤ |2 * (∑ u ∈ Icc 1 S, chi4Real u * ∑ v ∈ Icc 1 (Y / u), chi4Real v)| +
          |(∑ u ∈ Icc 1 S, chi4Real u) ^ 2| := abs_sub _ _
    _ = 2 * |∑ u ∈ Icc 1 S, chi4Real u * ∑ v ∈ Icc 1 (Y / u), chi4Real v| +
          |(∑ u ∈ Icc 1 S, chi4Real u) ^ 2| := by rw [abs_mul, abs_of_nonneg zero_le_two]
    _ ≤ 2 * Real.sqrt (Y : ℝ) + 1 := by linarith

/-- Type-I linear term in the prime-free `χ₄` decomposition (with `j = ⌊√N⌋`, zero `triLift`). -/
def chi4LinearTerm (N : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 (Nat.sqrt N)).filter Odd,
    (muR d * chi4Real d) *
      ((∑ u ∈ Icc 1 (N / d), chi4Real u * Real.log (u : ℝ)) -
        Real.log (d : ℝ) * ∑ u ∈ Icc 1 (N / d), chi4Real u)

/-- Prime-free, `triLift`-free, parameter-free integer-divisor bilinear form for `ψ_χ₄(N)`. -/
def chi4DivisorForm (N : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ d ∈ (Icc 1 (Nat.sqrt N)).filter Odd,
    ∑ e ∈ (Icc 1 (Nat.sqrt N)).filter Odd,
      (muR d * chi4Real d) * (muR e * chi4Real e) *
        Real.log (((d * e : ℕ) : ℝ)) * chi4DivisorSum (N / (d * e))

/-- **Exact Decoupled `β(s)` (`χ₄`) Prime-Free Integer Divisor-Form Decomposition**:
For **every** integer `N : ℕ`, `chi4ChebyshevPsi N = chi4LinearTerm N + chi4DivisorForm N`. -/
theorem chi4_vaughan_divisor_decomposition (N : ℕ) :
    chi4ChebyshevPsi N = chi4LinearTerm N + chi4DivisorForm N := by
  let j := Nat.sqrt N
  let odds := (Icc 1 j).filter Odd
  let b : ℕ → ℝ := fun d => if d ∈ odds then muR d else 0
  have hb_mu : ∀ d ≤ j, Odd d → b d = muR d := by
    intro d hdj hod
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · cases Nat.not_odd_zero hod
    · exact if_pos (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0, hdj⟩, hod⟩)
  -- Expand `chi4ChebyshevPsi N` over odd `m ∈ Icc 1 N` (`chi4VonMangoldt m = 0` on even `m`)
  have hpsi_odd : chi4ChebyshevPsi N =
      ∑ m ∈ (Icc 1 N).filter Odd, chi4Real m * ArithmeticFunction.vonMangoldt m := by
    unfold chi4ChebyshevPsi
    rw [sum_filter]
    refine sum_congr rfl fun m hm => ?_
    have hm1 := (mem_Icc.mp hm).1
    have hm_ne : m ≠ 0 := by omega
    unfold chi4VonMangoldt
    rw [if_neg hm_ne]
    rcases Nat.even_or_odd m with hev | hod
    · rw [if_neg (Nat.not_odd_iff_even.mpr hev)]
      change chi4Real m * ArithmeticFunction.vonMangoldt m = 0
      rw [chi4Real_even hev, zero_mul]
    · rw [if_pos hod]; rfl
  rw [hpsi_odd]
  have hvaughan_twist :
      (∑ m ∈ (Icc 1 N).filter Odd, chi4Real m * ArithmeticFunction.vonMangoldt m) =
      (∑ m ∈ (Icc 1 N).filter Odd, ∑ d ∈ m.divisors,
        (b d * chi4Real d) *
          (chi4Real (m / d) * Real.log ((m / d : ℕ) : ℝ) -
            Real.log (d : ℝ) * chi4Real (m / d))) +
      (∑ m ∈ (Icc 1 N).filter Odd, ∑ d ∈ m.divisors, ∑ e ∈ (m / d).divisors,
        ((b d * chi4Real d) * Real.log (d : ℝ)) * (b e * chi4Real e) *
          (chi4Real (m / (d * e)) * (((m / (d * e)).divisors.card : ℕ) : ℝ))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hmI, hm_odd⟩ := mem_filter.mp hm
    obtain ⟨hm1, hmN⟩ := mem_Icc.mp hmI
    have hm_lt : m < (j + 1) ^ 2 := hmN.trans_lt (Nat.lt_succ_sqrt' N)
    rw [odd_vaughan_divisor_identity j b hb_mu hm_odd hm1 hm_lt,
      mul_add, mul_sub, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    congr 1
    · refine sum_congr rfl fun d hd => ?_
      have hdm := (Nat.mem_divisors.mp hd).1
      have hcm : chi4Real m = chi4Real d * chi4Real (m / d) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hdm, chi4Real_mul]
      rw [hcm]; ring
    · refine sum_congr rfl fun d hd => ?_
      rw [mul_sum]
      refine sum_congr rfl fun e he => ?_
      have hdm := (Nat.mem_divisors.mp hd).1
      have heq := (Nat.mem_divisors.mp he).1
      have hcm : chi4Real m = chi4Real d * chi4Real e * chi4Real (m / (d * e)) := by
        have h1 : m = d * (e * ((m / d) / e)) := by
          rw [Nat.mul_div_cancel' heq, Nat.mul_div_cancel' hdm]
        rw [Nat.div_div_eq_div_mul] at h1
        conv_lhs => rw [h1, chi4Real_mul, chi4Real_mul]
        ring
      rw [hcm]; ring
  -- Reindex linear sum (note `chi4Real u = 0` for even `u`, so `u ∈ Icc 1 (N / d)` includes even `u`!)
  have hlin :
      (∑ m ∈ (Icc 1 N).filter Odd, ∑ d ∈ m.divisors,
        (b d * chi4Real d) *
          (chi4Real (m / d) * Real.log ((m / d : ℕ) : ℝ) -
            Real.log (d : ℝ) * chi4Real (m / d))) = chi4LinearTerm N := by
    have hext : ∀ m ∈ (Icc 1 N).filter Odd,
        (∑ d ∈ m.divisors,
          (b d * chi4Real d) *
            (chi4Real (m / d) * Real.log ((m / d : ℕ) : ℝ) -
              Real.log (d : ℝ) * chi4Real (m / d))) =
        ∑ d ∈ odds,
          if d ∣ m then
            (muR d * chi4Real d) *
              (chi4Real (m / d) * Real.log ((m / d : ℕ) : ℝ) -
                Real.log (d : ℝ) * chi4Real (m / d))
          else 0 := by
      intro m hm
      have hm1 := (mem_Icc.mp (mem_filter.mp hm).1).1
      have hm_ne : m ≠ 0 := by omega
      rw [← sum_filter]
      symm
      refine sum_subset_zero_on_sdiff
        (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hm_ne⟩)
        (fun d hd => ?_)
        (fun d hd => by
          have hd_in : d ∈ odds := (mem_filter.mp hd).1
          simp [b, hd_in])
      obtain ⟨hdiv, hnot⟩ := mem_sdiff.mp hd
      have hnd : d ∉ odds := fun h => hnot (mem_filter.mpr ⟨h, (Nat.mem_divisors.mp hdiv).1⟩)
      simp [b, hnd]
    rw [sum_congr rfl hext, sum_comm]
    unfold chi4LinearTerm
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨hdI, hd_odd⟩ := mem_filter.mp hd
    have hd_pos := (mem_Icc.mp hdI).1
    rw [← sum_filter, ← mul_sum, mul_sum (Icc 1 (N / d)), ← sum_sub_distrib]
    congr 1
    -- Left sums over `m ∈ (Icc 1 N).filter Odd with d ∣ m`, right sums over `u ∈ Icc 1 (N / d)` (even `u` contribute 0)
    have hrhs_odd :
        (∑ u ∈ Icc 1 (N / d),
          (chi4Real u * Real.log (u : ℝ) - Real.log (d : ℝ) * chi4Real u)) =
        ∑ u ∈ (Icc 1 (N / d)).filter Odd,
          (chi4Real u * Real.log (u : ℝ) - Real.log (d : ℝ) * chi4Real u) := by
      rw [sum_filter]
      refine sum_congr rfl fun u _ => ?_
      rcases Nat.even_or_odd u with hev | hod
      · rw [if_neg (Nat.not_odd_iff_even.mpr hev), chi4Real_even hev]; ring
      · rw [if_pos hod]
    rw [hrhs_odd]
    refine sum_bij (fun m _ => m / d) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro m hm
      obtain ⟨hmO, hdm⟩ := mem_filter.mp hm
      obtain ⟨hmI, hm_odd⟩ := mem_filter.mp hmO
      obtain ⟨hm1, hmN⟩ := mem_Icc.mp hmI
      have hmu : d * (m / d) = m := Nat.mul_div_cancel' hdm
      have hu_odd : Odd (m / d) := by
        rcases Nat.even_or_odd (m / d) with hev | hod
        · exfalso
          have hev_m : Even m := by rw [← hmu]; exact hev.mul_left d
          exact (Nat.not_odd_iff_even.mpr hev_m) hm_odd
        · exact hod
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm1 hdm) hd_pos,
        Nat.div_le_div_right hmN⟩, hu_odd⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := Nat.mul_div_cancel' (mem_filter.mp hm₁).2
      have h2 := Nat.mul_div_cancel' (mem_filter.mp hm₂).2
      dsimp only at heq
      rw [← h1, ← h2, heq]
    · intro u hu
      obtain ⟨huI, hu_odd⟩ := mem_filter.mp hu
      obtain ⟨hu1, huN⟩ := mem_Icc.mp huI
      refine ⟨d * u, ?_, Nat.mul_div_right u hd_pos⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd_pos hu1, ?_⟩,
        hd_odd.mul hu_odd⟩, dvd_mul_right d u⟩
      calc d * u ≤ d * (N / d) := Nat.mul_le_mul_left d huN
        _ ≤ N := Nat.mul_div_le N d
  -- Reindex quadratic sum and symmetrize `(d, e) ↔ (e, d)`
  have hquad :
      (∑ m ∈ (Icc 1 N).filter Odd, ∑ d ∈ m.divisors, ∑ e ∈ (m / d).divisors,
        ((b d * chi4Real d) * Real.log (d : ℝ)) * (b e * chi4Real e) *
          (chi4Real (m / (d * e)) * (((m / (d * e)).divisors.card : ℕ) : ℝ))) =
      chi4DivisorForm N := by
    have h_asym :
        (∑ m ∈ (Icc 1 N).filter Odd, ∑ d ∈ m.divisors, ∑ e ∈ (m / d).divisors,
          ((b d * chi4Real d) * Real.log (d : ℝ)) * (b e * chi4Real e) *
            (chi4Real (m / (d * e)) * (((m / (d * e)).divisors.card : ℕ) : ℝ))) =
        ∑ d ∈ odds, ∑ e ∈ odds,
          ((muR d * chi4Real d) * Real.log (d : ℝ)) * (muR e * chi4Real e) *
            chi4DivisorSum (N / (d * e)) := by
      have hm_step : ∀ m ∈ (Icc 1 N).filter Odd,
          (∑ d ∈ m.divisors, ∑ e ∈ (m / d).divisors,
            ((b d * chi4Real d) * Real.log (d : ℝ)) * (b e * chi4Real e) *
              (chi4Real (m / (d * e)) * (((m / (d * e)).divisors.card : ℕ) : ℝ))) =
          ∑ d ∈ odds, ∑ e ∈ odds,
            if d * e ∣ m then
              ((muR d * chi4Real d) * Real.log (d : ℝ)) * (muR e * chi4Real e) *
                (chi4Real (m / (d * e)) * (((m / (d * e)).divisors.card : ℕ) : ℝ))
            else 0 := by
        intro m hm
        have hm1 := (mem_Icc.mp (mem_filter.mp hm).1).1
        have hm_ne : m ≠ 0 := by omega
        have hd_ext :
            (∑ d ∈ m.divisors, ∑ e ∈ (m / d).divisors,
              ((b d * chi4Real d) * Real.log (d : ℝ)) * (b e * chi4Real e) *
                (chi4Real (m / (d * e)) * (((m / (d * e)).divisors.card : ℕ) : ℝ))) =
            ∑ d ∈ odds,
              if d ∣ m then
                ∑ e ∈ (m / d).divisors,
                  ((muR d * chi4Real d) * Real.log (d : ℝ)) * (b e * chi4Real e) *
                    (chi4Real (m / (d * e)) * (((m / (d * e)).divisors.card : ℕ) : ℝ))
              else 0 := by
          rw [← sum_filter]
          symm
          refine sum_subset_zero_on_sdiff
            (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hm_ne⟩)
            (fun d hd => ?_)
            (fun d hd => by
              have hdin : d ∈ odds := (mem_filter.mp hd).1
              simp [b, hdin])
          obtain ⟨hdiv, hnot⟩ := mem_sdiff.mp hd
          have hnd : d ∉ odds := fun h => hnot (mem_filter.mpr ⟨h, (Nat.mem_divisors.mp hdiv).1⟩)
          simp [b, hnd]
        rw [hd_ext]
        refine sum_congr rfl fun d hd => ?_
        have hd_pos := (mem_Icc.mp (mem_filter.mp hd).1).1
        by_cases hdm : d ∣ m
        · rw [if_pos hdm]
          have hq_ne : m / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hm1 hdm) hd_pos).ne'
          have he_iff : ∀ e : ℕ, d * e ∣ m ↔ e ∣ m / d := by
            intro e
            constructor
            · rintro ⟨k, hk⟩
              exact ⟨k, by rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hd_pos]⟩
            · rintro ⟨k, hk⟩
              refine ⟨k, ?_⟩
              calc m = d * (m / d) := (Nat.mul_div_cancel' hdm).symm
                _ = d * (e * k) := by rw [hk]
                _ = d * e * k := by ring
          simp_rw [he_iff]
          rw [← sum_filter]
          symm
          refine sum_subset_zero_on_sdiff
            (fun e he => Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2, hq_ne⟩)
            (fun e he => ?_)
            (fun e he => by
              have hein : e ∈ odds := (mem_filter.mp he).1
              simp [b, hein])
          obtain ⟨hdiv, hnot⟩ := mem_sdiff.mp he
          have hne_s : e ∉ odds := fun h => hnot (mem_filter.mpr ⟨h, (Nat.mem_divisors.mp hdiv).1⟩)
          simp [b, hne_s]
        · rw [if_neg hdm]
          symm
          refine sum_eq_zero fun e _ => if_neg fun hde => hdm ((dvd_mul_right d e).trans hde)
      rw [sum_congr rfl hm_step, sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [sum_comm]
      refine sum_congr rfl fun e he => ?_
      obtain ⟨hdI, hd_odd⟩ := mem_filter.mp hd
      obtain ⟨heI, he_odd⟩ := mem_filter.mp he
      have hde_pos : 0 < d * e := Nat.mul_pos (mem_Icc.mp hdI).1 (mem_Icc.mp heI).1
      have hde_odd : Odd (d * e) := hd_odd.mul he_odd
      rw [← sum_filter, ← mul_sum]
      congr 1
      have hrhs_odd : chi4DivisorSum (N / (d * e)) =
          ∑ k ∈ (Icc 1 (N / (d * e))).filter Odd, chi4Real k * (k.divisors.card : ℝ) := by
        unfold chi4DivisorSum
        rw [sum_filter]
        refine sum_congr rfl fun k _ => ?_
        rcases Nat.even_or_odd k with hev | hod
        · rw [if_neg (Nat.not_odd_iff_even.mpr hev), chi4Real_even hev, zero_mul]
        · rw [if_pos hod]
      rw [hrhs_odd]
      refine sum_bij (fun m _ => m / (d * e)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro m hm
        obtain ⟨hmO, hdem⟩ := mem_filter.mp hm
        obtain ⟨hmI, hm_odd⟩ := mem_filter.mp hmO
        obtain ⟨hm1, hmN⟩ := mem_Icc.mp hmI
        have hmk : (d * e) * (m / (d * e)) = m := Nat.mul_div_cancel' hdem
        have hk_odd : Odd (m / (d * e)) := by
          rcases Nat.even_or_odd (m / (d * e)) with hev | hod
          · exfalso
            have hev_m : Even m := by rw [← hmk]; exact hev.mul_left (d * e)
            exact (Nat.not_odd_iff_even.mpr hev_m) hm_odd
          · exact hod
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm1 hdem) hde_pos,
          Nat.div_le_div_right hmN⟩, hk_odd⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        have h1 := Nat.mul_div_cancel' (mem_filter.mp hm₁).2
        have h2 := Nat.mul_div_cancel' (mem_filter.mp hm₂).2
        dsimp only at heq
        rw [← h1, ← h2, heq]
      · intro k hk
        obtain ⟨hkI, hk_odd⟩ := mem_filter.mp hk
        obtain ⟨hk1, hkN⟩ := mem_Icc.mp hkI
        refine ⟨(d * e) * k, ?_, Nat.mul_div_right k hde_pos⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hde_pos hk1, ?_⟩,
          hde_odd.mul hk_odd⟩, dvd_mul_right _ _⟩
        calc (d * e) * k ≤ (d * e) * (N / (d * e)) := Nat.mul_le_mul_left _ hkN
          _ ≤ N := Nat.mul_div_le N (d * e)
    rw [h_asym]
    unfold chi4DivisorForm
    dsimp only [j, odds]
    have h_swap :
        (∑ d ∈ odds, ∑ e ∈ odds,
          ((muR d * chi4Real d) * Real.log (d : ℝ)) * (muR e * chi4Real e) *
            chi4DivisorSum (N / (d * e))) =
        ∑ d ∈ odds, ∑ e ∈ odds,
          ((muR e * chi4Real e) * Real.log (e : ℝ)) * (muR d * chi4Real d) *
            chi4DivisorSum (N / (d * e)) := by
      conv_lhs => rw [sum_comm]
      refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      rw [Nat.mul_comm e d]
    have h_comb :
        2 * (∑ d ∈ odds, ∑ e ∈ odds,
          ((muR d * chi4Real d) * Real.log (d : ℝ)) * (muR e * chi4Real e) *
            chi4DivisorSum (N / (d * e))) =
        ∑ d ∈ odds, ∑ e ∈ odds,
          (muR d * chi4Real d) * (muR e * chi4Real e) *
            Real.log (((d * e : ℕ) : ℝ)) * chi4DivisorSum (N / (d * e)) := by
      rw [two_mul]
      conv_lhs => rhs; rw [h_swap]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun e he => ?_
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
      have he0 : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp he).1).1
      rw [Nat.cast_mul, Real.log_mul hd0.ne' he0.ne']
      ring
    linarith
  rw [hvaughan_twist, hlin, hquad]

/-- **Unconditional `3 √N log N` Type-I Linear Bound (`chi4LinearTerm_abs_le`)**:
Without any `triLift` tail points, `|chi4LinearTerm N| ≤ 3 √N log N` for every `N ≥ 1`. -/
theorem chi4LinearTerm_abs_le {N : ℕ} (hN : 1 ≤ N) :
    |chi4LinearTerm N| ≤ 3 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  unfold chi4LinearTerm
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (3 * Real.log (N : ℝ)) fun d hd => ?_).trans ?_
  · obtain ⟨hdI, hd_odd⟩ := mem_filter.mp hd
    obtain ⟨hd1, hdj⟩ := mem_Icc.mp hdI
    have hdN : d ≤ N := hdj.trans (Nat.sqrt_le_self N)
    have hmu_le : |muR d| ≤ 1 := by
      unfold muR
      by_cases hs : Squarefree d
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hs, Int.cast_pow, Int.cast_neg,
          Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs, Int.cast_zero, abs_zero]
        norm_num
    have hc4_le : |chi4Real d| ≤ 1 := by
      obtain ⟨k, rfl⟩ := hd_odd
      have hrem : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hrem with hk | hk
      · obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
        rw [show 2 * (2 * q) + 1 = 4 * q + 1 by ring, (chi4Real_four_block q).1]; norm_num
      · obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
        rw [show 2 * (2 * q + 1) + 1 = 4 * q + 3 by ring, (chi4Real_four_block q).2.2.1]; norm_num
    have hcoeff : |muR d * chi4Real d| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ hmu_le (abs_nonneg _) hc4_le
    have hlogd : Real.log (d : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast hd1) (by exact_mod_cast hdN)
    have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
    have hmax_le : max 1 ((N / d : ℕ) : ℝ) ≤ (N : ℝ) :=
      max_le hN1 (by exact_mod_cast Nat.div_le_self N d)
    have hs_log : |∑ u ∈ Icc 1 (N / d), chi4Real u * Real.log (u : ℝ)| ≤ 2 * Real.log (N : ℝ) :=
      (abs_sum_chi4Real_log_le (N / d)).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le)
          zero_le_two)
    have hs_1 : |Real.log (d : ℝ) * ∑ u ∈ Icc 1 (N / d), chi4Real u| ≤ Real.log (N : ℝ) := by
      rw [abs_mul, abs_of_nonneg hlogd_nn]
      exact (mul_le_mul_of_nonneg_left (abs_sum_chi4Real_le_one _) hlogd_nn).trans (by linarith)
    rw [abs_mul]
    calc |muR d * chi4Real d| *
          |(∑ u ∈ Icc 1 (N / d), chi4Real u * Real.log (u : ℝ)) -
            Real.log (d : ℝ) * ∑ u ∈ Icc 1 (N / d), chi4Real u|
        ≤ 1 * (|∑ u ∈ Icc 1 (N / d), chi4Real u * Real.log (u : ℝ)| +
            |Real.log (d : ℝ) * ∑ u ∈ Icc 1 (N / d), chi4Real u|) :=
          mul_le_mul hcoeff (abs_sub _ _) (abs_nonneg _) zero_le_one
      _ ≤ 3 * Real.log (N : ℝ) := by linarith
  · have hcard : (((Icc 1 (Nat.sqrt N)).filter Odd).card : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have hc : ((Icc 1 (Nat.sqrt N)).filter Odd).card ≤ Nat.sqrt N :=
        (card_le_card (filter_subset _ _)).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      exact (show (((Icc 1 (Nat.sqrt N)).filter Odd).card : ℝ) ≤ (Nat.sqrt N : ℝ) by exact_mod_cast hc).trans
        (Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' N))
    rw [nsmul_eq_mul]
    calc (((Icc 1 (Nat.sqrt N)).filter Odd).card : ℝ) * (3 * Real.log (N : ℝ))
        ≤ Real.sqrt (N : ℝ) * (3 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 3 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring

/-- **Standalone Prime-Free Integer Divisor-Form `β`-GRH Reduction**:
Completely decoupled from `ζ(s)` and requiring zero `triLift` tail points, if the pure integer-divisor
bilinear form `chi4DivisorForm N` satisfies `|chi4DivisorForm N| ≤ C_σ · N^σ` eventually for every
`σ ∈ (1 / 2, 1)`, then `IntrinsicBetaCompletedRH` holds. -/
theorem unconditional_primeFree_chi4DivisorForm_implies_betaGRH
    (hQ : ∀ σ : ℝ, 1 / 2 < σ → σ < 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → |chi4DivisorForm N| ≤ C * (N : ℝ) ^ σ) :
    IntrinsicBetaCompletedRH := by
  rw [intrinsicBetaCompletedRH_iff_rightStripFree]
  intro ρ₀ hhalf hone hzero
  let σ₁ : ℝ := (1 / 2 + ρ₀.re) / 2
  have hσ₁_low : 1 / 2 < σ₁ := by dsimp [σ₁]; linarith
  have hσ₁_high : σ₁ < ρ₀.re := by dsimp [σ₁]; linarith
  let σ₀ : ℝ := (1 / 2 + σ₁) / 2
  have hσ₀_low : 1 / 2 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_high : σ₀ < 1 := by dsimp [σ₀]; linarith
  obtain ⟨CQ, hCQ, N₀, hQ_bound⟩ := hQ σ₀ hσ₀_low hσ₀_high
  let δ : ℝ := σ₁ - 1 / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let C_tot : ℝ := CQ + 3 / δ + 1
  have hC_tot : 0 ≤ C_tot := by positivity
  obtain ⟨N, hNN₀, hN1, hosc⟩ :=
    betaOffLineZero_forces_chi4Chebyshev_oscillation hzero (by linarith : 0 ≤ σ₁) hσ₁_high C_tot hC_tot (max N₀ 1)
  have hN_ge_N₀ : N₀ ≤ N := (le_max_left N₀ 1).trans hNN₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hlin_le : |chi4LinearTerm N| ≤ (3 / δ) * (N : ℝ) ^ σ₁ := by
    have hlog_rpow : Real.log (N : ℝ) ≤ (N : ℝ) ^ δ / δ := Real.log_le_rpow_div hN_pos.le hδ
    have hrpow_id : Real.sqrt (N : ℝ) * (N : ℝ) ^ δ = (N : ℝ) ^ σ₁ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos]
      congr 1; dsimp [δ]; ring
    calc |chi4LinearTerm N|
        ≤ 3 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := chi4LinearTerm_abs_le hN1
      _ ≤ 3 * Real.sqrt (N : ℝ) * ((N : ℝ) ^ δ / δ) :=
          mul_le_mul_of_nonneg_left hlog_rpow (by positivity)
      _ = (3 / δ) * (Real.sqrt (N : ℝ) * (N : ℝ) ^ δ) := by ring
      _ = (3 / δ) * (N : ℝ) ^ σ₁ := by rw [hrpow_id]
  have hQ_le : |chi4DivisorForm N| ≤ CQ * (N : ℝ) ^ σ₁ :=
    (hQ_bound N hN_ge_N₀).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp [σ₀]; linarith)) hCQ)
  have hpsi_le : |chi4ChebyshevPsi N| ≤ C_tot * (N : ℝ) ^ σ₁ := by
    rw [chi4_vaughan_divisor_decomposition N]
    have hpow_nn : 0 ≤ (N : ℝ) ^ σ₁ := Real.rpow_nonneg hN_pos.le _
    calc |chi4LinearTerm N + chi4DivisorForm N|
        ≤ |chi4LinearTerm N| + |chi4DivisorForm N| := abs_add_le _ _
      _ ≤ (3 / δ) * (N : ℝ) ^ σ₁ + CQ * (N : ℝ) ^ σ₁ + (N : ℝ) ^ σ₁ := by linarith
      _ = C_tot * (N : ℝ) ^ σ₁ := by dsimp [C_tot]; ring
  exact not_lt_of_ge hpsi_le hosc

end
end F1.ThetaLinkModel.FixedFive.Multi.Innovations
