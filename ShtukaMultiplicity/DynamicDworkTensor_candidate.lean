import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Wilson
import F1.ThetaLinkModel.LabelPadicNorm_candidate

/-!
# Dynamic global integer binomial tensor and local block-restricted Dwork valuation jump

> **STATUS: NON-FRONTIER (Archived Pre-Pivot Exploration — 2026-12-14)**
> Retired from the active frontier. The arithmetic-tensor framing (`binomTransTensor`,
> outer/inner tensor legs) is superseded by intrinsic shtuka variation, Borger `𝔽₁`
> (`Λ`-ring) / Artin–Hasse / Pólya lifts, and native CM curve geometry without tensor-network
> vocabulary or external radices. Retained as a compiled historical proof artifact.

This module formalizes the dynamic resolution of the static `M_alg` zero-sum trap:
pulling Dwork's uniformizer `π_p` (`π_p^(p - 1) = -p`) out of the global tensor entries
and into a determinant-`1` local `p`-adic block-restricted change of basis.

1. **Single global integer binomial matrix and 3-point translation tensor**:
   `binomTransMatrix n x` has ordinary integer entries `choose d r * x^(d - r)` for
   `r ≤ d` (and `0` for `r > d`), independent of every prime `p`, with determinant `1`.

2. **Volume-preserving local block-restricted diagonal scaling**:
   Scaling the outer degree leg by `D_1(π) = diag(π^d / d!)` and the inner tap leg by
   `D_2(π) = diag(r! / π^r)` satisfies `D_1(π) * D_2(π) = 1` (hence `det D_1 * det D_2 = 1`)
   and transforms the integer binomial matrix into the truncated Dwork exponential matrix
   `(π x)^(d - r) / (d - r)!`. By Legendre's digit-sum identity, the `k`-th subdiagonal
   has normalized `p`-adic valuation `s_p(k) / (p - 1)`, which drops to `1 / (p - 1)` at `k = p`.

3. **Unipotent local Dwork splitting twist and universal `+1` valuation jump**:
   Left-multiplying by the unipotent (`det = 1`) Toeplitz twist of `1 - π x U^p` changes
   the `(p, 0)` entry to `(π x)^p / p! - π x = -(π / (p - 1)!) * (x^p + (p - 1)! * x)`.
   By Fermat's Little Theorem and Wilson's Theorem, `p ∣ (x^p + (p - 1)! * x)` while
   `p ∤ (p - 1)!` for **every prime `p` and every integer `x ∈ ℤ`**, producing an
   automatic `+1` valuation jump across all primes simultaneously from one integer matrix.
   We also prove the exact Artin-Hasse / Dwork slope bound `(p - 1) / p^2` at all levels `j ≥ 2`.
-/

namespace F1.ThetaLinkModel
noncomputable section

open scoped BigOperators

/-- Lower-unipotent determinant lemma: any `n × n` matrix that vanishes above the
diagonal and has `1` along the diagonal has determinant `1`. -/
theorem det_eq_one_of_lower_unipotent {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) R),
      (∀ i j : Fin n, i.val < j.val → M i j = 0) →
      (∀ i : Fin n, M i i = 1) →
      M.det = 1
  | 0, M, _, _ => by simp
  | n + 1, M, hlow, hdiag => by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have h00 : M 0 0 = 1 := hdiag 0
      have htail : ∑ k : Fin n,
          (-1 : R) ^ ((Fin.succ k : Fin (n + 1)) : ℕ) * M 0 (Fin.succ k) *
            (M.submatrix Fin.succ (Fin.succ k).succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hzero : M 0 (Fin.succ k) = 0 := hlow 0 (Fin.succ k) (Nat.succ_pos k.val)
        rw [hzero, mul_zero, zero_mul]
      rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, h00, one_mul,
        Fin.succAbove_zero]
      apply det_eq_one_of_lower_unipotent n (M.submatrix Fin.succ Fin.succ)
      · intro i j hij
        exact hlow (Fin.succ i) (Fin.succ j) (Nat.succ_lt_succ hij)
      · intro i
        exact hdiag (Fin.succ i)

/-!
## 1. Global integer binomial translation matrix and 3-point tensor
-/

/-- The global `n × n` integer binomial translation matrix with entries
`choose d r * x^(d - r)` for `r ≤ d` and `0` for `r > d`. -/
def binomTransMatrix (n : ℕ) (x : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun d r =>
    if r.val ≤ d.val then (Nat.choose d.val r.val : ℤ) * x ^ (d.val - r.val) else 0

/-- The 3-point global integer translation tensor indexed by `(i, d, r)` for an
integer signal `x : I → ℤ`. -/
def binomTransTensor {I : Type*} (n : ℕ) (x : I → ℤ) : I → Fin n → Fin n → ℤ :=
  fun i d r => binomTransMatrix n (x i) d r

/-- Explicit `4 × 4` integer matrix check matching `d, r ∈ {0, 1, 2, 3}`. -/
theorem binomTransMatrix_four (x : ℤ) :
    binomTransMatrix 4 x =
      !![1, 0, 0, 0;
         x, 1, 0, 0;
         x ^ 2, 2 * x, 1, 0;
         x ^ 3, 3 * x ^ 2, 3 * x, 1] := by
  ext d r
  fin_cases d <;> fin_cases r <;>
    simp [binomTransMatrix, Nat.choose]

/-- Every `binomTransMatrix n x` has determinant `1`. -/
theorem det_binomTransMatrix (n : ℕ) (x : ℤ) :
    (binomTransMatrix n x).det = 1 := by
  apply det_eq_one_of_lower_unipotent n (binomTransMatrix n x)
  · intro d r hdr
    unfold binomTransMatrix
    rw [if_neg (not_le_of_gt hdr)]
  · intro d
    unfold binomTransMatrix
    simp

/-!
## 2. Volume-preserving local diagonal scaling and Legendre subdiagonal slope
-/

/-- Left local diagonal scaling `D_1(π) = diag(π^d / d!)` on the outer degree leg. -/
def dworkDiagLeft {K : Type*} [Field K] (n : ℕ) (π : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun d => π ^ d.val / (d.val.factorial : K)

/-- Right local diagonal scaling `D_2(π) = diag(r! / π^r)` on the inner tap leg. -/
def dworkDiagRight {K : Type*} [Field K] (n : ℕ) (π : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun r => (r.val.factorial : K) / π ^ r.val

/-- `D_1(π)` and `D_2(π)` are inverse matrices whenever `π ≠ 0` in characteristic zero. -/
theorem dworkDiagLeft_mul_dworkDiagRight {K : Type*} [Field K] [CharZero K]
    (n : ℕ) {π : K} (hπ : π ≠ 0) :
    dworkDiagLeft n π * dworkDiagRight n π = 1 := by
  unfold dworkDiagLeft dworkDiagRight
  rw [Matrix.diagonal_mul_diagonal]
  ext d r
  by_cases hdr : d = r
  · subst hdr
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    have hfac : (d.val.factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d.val)
    have hpow : π ^ d.val ≠ 0 := pow_ne_zero d.val hπ
    field_simp
  · simp [Matrix.diagonal_apply_ne _ hdr, Matrix.one_apply_ne hdr]

/-- Volume preservation of the local block-restricted diagonal scaling:
`det D_1(π) * det D_2(π) = 1`. -/
theorem det_dworkDiagLeft_mul_det_dworkDiagRight {K : Type*} [Field K] [CharZero K]
    (n : ℕ) {π : K} (hπ : π ≠ 0) :
    (dworkDiagLeft n π).det * (dworkDiagRight n π).det = 1 := by
  rw [← Matrix.det_mul, dworkDiagLeft_mul_dworkDiagRight n hπ, Matrix.det_one]

/-- The truncated Dwork exponential matrix with entries `(π x)^(d - r) / (d - r)!`
for `r ≤ d` and `0` for `r > d`. -/
def dworkExpMatrix {K : Type*} [Field K] (n : ℕ) (π : K) (x : ℤ) :
    Matrix (Fin n) (Fin n) K :=
  fun d r =>
    if r.val ≤ d.val then (π * (x : K)) ^ (d.val - r.val) / ((d.val - r.val).factorial : K)
    else 0

/-- Local diagonal scaling converts the global integer binomial matrix `M(x)` into
the truncated Dwork exponential matrix `M̃_π(x)`. -/
theorem dworkDiag_binomTransMatrix_eq_dworkExpMatrix
    {K : Type*} [Field K] [CharZero K] (n : ℕ) {π : K} (hπ : π ≠ 0) (x : ℤ) :
    dworkDiagLeft n π * (binomTransMatrix n x).map (Int.castRingHom K) * dworkDiagRight n π =
      dworkExpMatrix n π x := by
  ext d r
  simp only [dworkDiagLeft, dworkDiagRight, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.map_apply, Int.coe_castRingHom, binomTransMatrix, dworkExpMatrix]
  by_cases hdr : r.val ≤ d.val
  · simp only [hdr, ↓reduceIte, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
    have hchoose_nat := Nat.choose_mul_factorial_mul_factorial hdr
    have hchoose : (Nat.choose d.val r.val : K) * (r.val.factorial : K) *
        ((d.val - r.val).factorial : K) = (d.val.factorial : K) := by
      exact_mod_cast hchoose_nat
    have hpow_split : π ^ d.val = π ^ (d.val - r.val) * π ^ r.val := by
      rw [← pow_add, Nat.sub_add_cancel hdr]
    have hdfac : (d.val.factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hrfac : (r.val.factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkfac : ((d.val - r.val).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hπr : π ^ r.val ≠ 0 := pow_ne_zero _ hπ
    rw [hpow_split, mul_pow]
    field_simp
    rw [← hchoose]
    ring
  · simp [hdr]

/-- On the 3-point global integer tensor `binomTransTensor`, applying the local
block-restricted operation `(Id, D_1(π), D_2(π))` yields `dworkExpMatrix n π (x i)`
simultaneously in every signal slice `i`. -/
theorem dworkDiag_binomTransTensor_slice {K : Type*} [Field K] [CharZero K]
    {I : Type*} (n : ℕ) {π : K} (hπ : π ≠ 0) (x : I → ℤ) (i : I) :
    dworkDiagLeft n π *
        (Matrix.of fun d r => (binomTransTensor n x i d r : K)) *
        dworkDiagRight n π =
      dworkExpMatrix n π (x i) :=
  dworkDiag_binomTransMatrix_eq_dworkExpMatrix n hπ (x i)

/-- Normalized `p`-adic valuation of the `k`-th subdiagonal coefficient `π_p^k / k!`
when `v_p(π_p) = 1 / (p - 1)`. -/
def dworkSubdiagValuation (p k : ℕ) : ℚ :=
  (k : ℚ) / ((p : ℚ) - 1) - (padicValNat p k.factorial : ℚ)

/-- Legendre's digit-sum valuation formula on the `k`-th subdiagonal:
`v_p(π_p^k / k!) = s_p(k) / (p - 1)`. -/
theorem dworkSubdiagValuation_eq_digitSum (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    dworkSubdiagValuation p k = ((p.digits k).sum : ℚ) / ((p : ℚ) - 1) := by
  unfold dworkSubdiagValuation
  have hleg := sub_one_mul_padicValNat_factorial (p := p) k
  have hle : (p.digits k).sum ≤ k := Nat.digit_sum_le p k
  have hp1_nat : 1 ≤ p := hp.out.one_le
  have hrat : ((p : ℚ) - 1) * (padicValNat p k.factorial : ℚ) =
      (k : ℚ) - ((p.digits k).sum : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hleg
    rw [Nat.cast_mul, Nat.cast_sub hp1_nat, Nat.cast_sub hle] at h
    exact h
  have hp1_ne : ((p : ℚ) - 1) ≠ 0 := by
    have : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
    linarith
  field_simp
  linarith

/-- At degree `k = p`, the base-`p` digit sum of `p` is `1`, so the untwisted
`(p, 0)` coefficient `π_p^p / p!` drops to valuation `1 / (p - 1)`. -/
theorem dworkSubdiagValuation_at_prime (p : ℕ) [hp : Fact p.Prime] :
    dworkSubdiagValuation p p = 1 / ((p : ℚ) - 1) := by
  rw [dworkSubdiagValuation_eq_digitSum p p]
  have hdigits : p.digits p = [0, 1] := by
    have hp_prime : Nat.Prime p := hp.out
    rw [Nat.digits_eq_cons_digits_div hp_prime.two_le hp_prime.ne_zero,
      Nat.mod_self, Nat.div_self hp_prime.pos,
      Nat.digits_of_lt p 1 one_ne_zero hp_prime.one_lt]
  rw [hdigits]
  simp

/-!
## 3. Unipotent local Dwork splitting twist and universal `+1` valuation jump
-/

/-- The unipotent (`det = 1`) lower-triangular Dwork splitting twist matrix subtracting
`π x` at shift `p` (`1 - π x U^p` truncated). -/
def dworkSplitTwist {K : Type*} [CommRing K] (n p : ℕ) (π : K) (x : ℤ) :
    Matrix (Fin n) (Fin n) K :=
  fun d r =>
    if d = r then 1
    else if r.val + p = d.val ∧ 0 < p then -(π * (x : K))
    else 0

/-- The Dwork splitting twist is unipotent (`det = 1`). -/
theorem det_dworkSplitTwist {K : Type*} [CommRing K] (n p : ℕ) (π : K) (x : ℤ) :
    (dworkSplitTwist n p π x).det = 1 := by
  apply det_eq_one_of_lower_unipotent n (dworkSplitTwist n p π x)
  · intro d r hdr
    unfold dworkSplitTwist
    have hne : d ≠ r := fun h => by subst h; exact lt_irrefl _ hdr
    rw [if_neg hne, if_neg]
    rintro ⟨heq, _⟩
    omega
  · intro d
    simp [dworkSplitTwist]

/-- Explicit `(p, 0)` entry after applying `dworkSplitTwist` to `dworkExpMatrix`. -/
theorem dworkSplitTwist_mul_dworkExpMatrix_p_zero
    {K : Type*} [Field K] {n p : ℕ} (hp : 0 < p) (hpn : p < n)
    (π : K) (x : ℤ) :
    (dworkSplitTwist n p π x * dworkExpMatrix n π x) ⟨p, hpn⟩ ⟨0, lt_trans hp hpn⟩ =
      (π * (x : K)) ^ p / (p.factorial : K) - π * (x : K) := by
  rw [Matrix.mul_apply]
  have hsum :
      ∑ k : Fin n,
        dworkSplitTwist n p π x ⟨p, hpn⟩ k * dworkExpMatrix n π x k ⟨0, lt_trans hp hpn⟩ =
      ∑ k ∈ ({⟨p, hpn⟩, ⟨0, lt_trans hp hpn⟩} : Finset (Fin n)),
        dworkSplitTwist n p π x ⟨p, hpn⟩ k * dworkExpMatrix n π x k ⟨0, lt_trans hp hpn⟩ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hne_p : (⟨p, hpn⟩ : Fin n) ≠ k := Ne.symm hk.1
    have hne_0 : k.val ≠ 0 := fun h0 => hk.2 (Fin.ext h0)
    have htwist0 : dworkSplitTwist n p π x ⟨p, hpn⟩ k = 0 := by
      unfold dworkSplitTwist
      rw [if_neg hne_p, if_neg]
      rintro ⟨hsum0, _⟩
      dsimp only at hsum0
      exact hne_0 (by omega)
    rw [htwist0, zero_mul]
  have hne_p0 : (⟨p, hpn⟩ : Fin n) ≠ ⟨0, lt_trans hp hpn⟩ := by
    intro h
    have hv : (⟨p, hpn⟩ : Fin n).val = (⟨0, lt_trans hp hpn⟩ : Fin n).val :=
      congrArg Fin.val h
    dsimp only at hv
    omega
  rw [hsum, Finset.sum_pair hne_p0]
  simp [dworkSplitTwist, dworkExpMatrix, hne_p0, hp]
  ring

/-- Concrete `4 × 4` check at `p = 2` (`π₂ = -2`):
before the twist entry `(2, 0)` is `2 x^2`; after the twist it is `2 x (x + 1)`,
which is divisible by `4` for every `x ∈ ℤ` (valuation jump from `1` to `≥ 2`). -/
theorem dworkSplitTwist_four_two_jump (x : ℤ) :
    dworkExpMatrix 4 (-2 : ℚ) x 2 0 = ((2 * x ^ 2 : ℤ) : ℚ) ∧
    (dworkSplitTwist 4 2 (-2 : ℚ) x * dworkExpMatrix 4 (-2 : ℚ) x) 2 0 =
      ((2 * x * (x + 1) : ℤ) : ℚ) ∧
    (4 : ℤ) ∣ 2 * x * (x + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [dworkExpMatrix, Nat.factorial]
    ring
  · have h := dworkSplitTwist_mul_dworkExpMatrix_p_zero
      (by decide : 0 < 2) (by decide : 2 < 4) (-2 : ℚ) x
    simpa [Nat.factorial] using (h.trans (by ring))
  · rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k * (2 * k + 1), ?_⟩
      ring
    · refine ⟨(2 * k + 1) * (k + 1), ?_⟩
      ring

/-- Concrete `4 × 4` check at `p = 3` (`π₃^2 = -3`):
before the twist entry `(3, 0)` is `-(π₃ / 2) x^3`; after the twist it is
`-(π₃ / 2) ((x^3 - x) + 3 x)`, where `3 ∣ ((x^3 - x) + 3 x)` for every `x ∈ ℤ`
(valuation jump from `1/2` to `≥ 3/2`). -/
theorem dworkSplitTwist_four_three_jump {K : Type*} [Field K] [CharZero K]
    {π₃ : K} (hπ₃ : π₃ ^ 2 = -3) (x : ℤ) :
    dworkExpMatrix 4 π₃ x 3 0 = -(π₃ / 2) * (x : K) ^ 3 ∧
    (dworkSplitTwist 4 3 π₃ x * dworkExpMatrix 4 π₃ x) 3 0 =
      -(π₃ / 2) * (((x ^ 3 - x) + 3 * x : ℤ) : K) ∧
    (3 : ℤ) ∣ (x ^ 3 - x) + 3 * x := by
  have hπ_cub : π₃ ^ 3 = -3 * π₃ := by
    calc π₃ ^ 3 = π₃ ^ 2 * π₃ := by ring
      _ = -3 * π₃ := by rw [hπ₃]
  refine ⟨?_, ?_, ?_⟩
  · have h3val : (3 : Fin 4).val = 3 := rfl
    have h0val : (0 : Fin 4).val = 0 := rfl
    simp only [dworkExpMatrix, h3val, h0val, zero_le, ↓reduceIte,
      Nat.sub_zero, mul_pow]
    rw [hπ_cub]
    norm_num [Nat.factorial]
    ring
  · have h := dworkSplitTwist_mul_dworkExpMatrix_p_zero
      (by decide : 0 < 3) (by decide : 3 < 4) π₃ x
    have hrew : (π₃ * (x : K)) ^ 3 / (Nat.factorial 3 : K) - π₃ * (x : K) =
        -(π₃ / 2) * (((x ^ 3 - x) + 3 * x : ℤ) : K) := by
      rw [mul_pow, hπ_cub]
      norm_num [Nat.factorial]
      push_cast
      ring
    exact h.trans hrew
  · haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    refine dvd_add ?_ ⟨x, rfl⟩
    change ((3 : ℕ) : ℤ) ∣ x ^ 3 - x
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card, sub_self]

/-- General Dwork `(p, 0)` algebraic factorization for all primes `p`:
when `π^(p - 1) = -p`, `(π x)^p / p! - π x = -(π / (p - 1)!) * (x^p + (p - 1)! * x)`. -/
theorem dwork_entry_p_zero_factor {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : 0 < p) {π : K} (hπ : π ^ (p - 1) = -(p : K)) (x : ℤ) :
    (π * (x : K)) ^ p / (p.factorial : K) - π * (x : K) =
      -(π / ((p - 1).factorial : K)) * ((x ^ p + ((p - 1).factorial : ℤ) * x : ℤ) : K) := by
  have hπ_pow : π ^ p = -(p : K) * π := by
    calc π ^ p = π ^ (p - 1 + 1) := by rw [Nat.sub_add_cancel hp]
      _ = π ^ (p - 1) * π := pow_succ π (p - 1)
      _ = -(p : K) * π := by rw [hπ]
  have hfac : (p.factorial : K) = (p : K) * ((p - 1).factorial : K) := by
    have hnat : p.factorial = p * (p - 1).factorial := by
      cases p with
      | zero => omega
      | succ k => simp [Nat.factorial_succ]
    exact_mod_cast hnat
  have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpred_ne : ((p - 1).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [mul_pow, hπ_pow, hfac]
  push_cast
  field_simp
  ring

/-- Universal `+1` divisibility theorem (Fermat + Wilson):
for every prime `p` and every integer `x ∈ ℤ`,
`p ∣ (x^p + (p - 1)! * x)` while `p ∤ (p - 1)!`. -/
theorem prime_dvd_pow_add_pred_factorial_mul (p : ℕ) [hp : Fact p.Prime] (x : ℤ) :
    (p : ℤ) ∣ x ^ p + ((p - 1).factorial : ℤ) * x ∧
    ¬ (p ∣ (p - 1).factorial) ∧
    padicValNat p (p - 1).factorial = 0 := by
  have hnot_dvd : ¬ (p ∣ (p - 1).factorial) := by
    intro hdvd
    have hz : ((p - 1).factorial : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [ZMod.wilsons_lemma p] at hz
    exact neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0) hz
  refine ⟨?_, hnot_dvd, padicValNat.eq_zero_of_not_dvd hnot_dvd⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, ZMod.wilsons_lemma p]
  ring

/-!
## 4. Exact Artin-Hasse / Dwork ERH prime slope `d_p = (p - 1) / p^2`
-/

/-- The Dwork / ERH prime weight `d_p = (p - 1) / p^2`. -/
def erhPrimeSlope (p : ℕ) : ℚ := ((p : ℚ) - 1) / ((p : ℚ) ^ 2)

/-- At level `j = 2`, the Artin-Hasse / Dwork factor valuation bound
`r * ((p^j - 1) / (p - 1) - j)` agrees **exactly** with `r * p^2 * d_p`. -/
theorem dwork_artinHasse_slope_eq_at_two {p : ℕ} (hp : 2 ≤ p) (r : ℕ) :
    (r : ℚ) * (((p : ℚ) ^ 2 - 1) / ((p : ℚ) - 1) - 2) =
      (r : ℚ) * (p : ℚ) ^ 2 * erhPrimeSlope p := by
  unfold erhPrimeSlope
  have hp_ne : (p : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  have hp1_ne : ((p : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  field_simp
  ring

/-- For every `p ≥ 2`, `j ≥ 2`, and `r ∈ ℕ`, the Artin-Hasse / Dwork valuation lower bound
dominates `r * p^j * d_p` (`d_p = (p - 1) / p^2`). -/
theorem dwork_artinHasse_slope_ge_erhPrimeSlope {p j : ℕ} (hp : 2 ≤ p) (hj : 2 ≤ j) (r : ℕ) :
    (r : ℚ) * (p : ℚ) ^ j * erhPrimeSlope p ≤
      (r : ℚ) * (((p : ℚ) ^ j - 1) / ((p : ℚ) - 1) - (j : ℚ)) := by
  have hr : (0 : ℚ) ≤ r := Nat.cast_nonneg r
  suffices hcore :
      (p : ℚ) ^ j * erhPrimeSlope p ≤ ((p : ℚ) ^ j - 1) / ((p : ℚ) - 1) - (j : ℚ) by
    calc (r : ℚ) * (p : ℚ) ^ j * erhPrimeSlope p
        = (r : ℚ) * ((p : ℚ) ^ j * erhPrimeSlope p) := by ring
      _ ≤ (r : ℚ) * (((p : ℚ) ^ j - 1) / ((p : ℚ) - 1) - (j : ℚ)) :=
          mul_le_mul_of_nonneg_left hcore hr
  have hp_q : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < p := by linarith
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction m with
  | zero =>
      have h2 := dwork_artinHasse_slope_eq_at_two hp 1
      simp only [Nat.cast_one, one_mul, Nat.add_zero] at h2 ⊢
      linarith
  | succ m ih =>
      have hstep :
          (((p : ℚ) ^ (2 + (m + 1)) - 1) / ((p : ℚ) - 1) - ((2 + (m + 1) : ℕ) : ℚ)) -
            (((p : ℚ) ^ (2 + m) - 1) / ((p : ℚ) - 1) - ((2 + m : ℕ) : ℚ)) =
          (p : ℚ) ^ (2 + m) - 1 := by
        push_cast
        have hpow : (p : ℚ) ^ (2 + (m + 1)) = (p : ℚ) * (p : ℚ) ^ (2 + m) := by
          rw [← add_assoc, pow_succ']
        rw [hpow]
        field_simp
        ring
      have hrhs_step :
          (p : ℚ) ^ (2 + (m + 1)) * erhPrimeSlope p - (p : ℚ) ^ (2 + m) * erhPrimeSlope p =
            (p : ℚ) ^ m * ((p : ℚ) - 1) ^ 2 := by
        unfold erhPrimeSlope
        have hpow1 : (p : ℚ) ^ (2 + m) = (p : ℚ) ^ 2 * (p : ℚ) ^ m := pow_add _ 2 m
        have hpow2 : (p : ℚ) ^ (2 + (m + 1)) = (p : ℚ) * ((p : ℚ) ^ 2 * (p : ℚ) ^ m) := by
          rw [← add_assoc, pow_succ', hpow1]
        rw [hpow2, hpow1]
        field_simp
      have hdiff_nonneg :
          (p : ℚ) ^ m * ((p : ℚ) - 1) ^ 2 ≤ (p : ℚ) ^ (2 + m) - 1 := by
        have hpm_ge : (1 : ℚ) ≤ (p : ℚ) ^ m := one_le_pow₀ (by linarith)
        have h2p1 : (1 : ℚ) ≤ 2 * (p : ℚ) - 1 := by linarith
        have hprod : (1 : ℚ) ≤ (p : ℚ) ^ m * (2 * (p : ℚ) - 1) :=
          one_le_mul_of_one_le_of_one_le hpm_ge h2p1
        have halg : ((p : ℚ) ^ (2 + m) - 1) - (p : ℚ) ^ m * ((p : ℚ) - 1) ^ 2 =
            (p : ℚ) ^ m * (2 * (p : ℚ) - 1) - 1 := by
          rw [pow_add]
          ring
        linarith
      have ih' := ih (by omega)
      linarith

end
end F1.ThetaLinkModel
