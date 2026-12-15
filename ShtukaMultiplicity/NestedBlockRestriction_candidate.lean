import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import F1.ProductFormulaRegulator_core
import F1.ExponentialCoverPrimeWeight_candidate

/-!
# Nested block-restricted 3-point tensors versus 2D collapse and static Dwork cancellation

> **STATUS: NON-FRONTIER (Archived Pre-Pivot Exploration — 2026-12-14)**
> Retired from the active frontier. The active project direction pivots away from
> arithmetic-tensor network vocabulary and auxiliary-radix-`q` constructions toward
> intrinsic shtuka variation, Borger `𝔽₁` (`Λ`-ring) Pólya lifts, and the two unit-circle
> CM curves (`v^2 = u^3 - u` and `v^2 = u^3 ± 1`). Retained as a compiled historical proof
> artifact only.

This module formalizes the `4 × 4` nested block matrix `M(w₂, w₃)` indexed by the
squarefree integers `n ∈ {1, 2, 3, 6}`, outer prime blocks `p ∈ {2, 3}`, and inner
exponent columns `z ∈ {0, 1}`:

1. **Unrestricted 2D collapse**:
   For all `w₂, w₃`, `Row(1) + Row(6) = Row(2) + Row(3)` and `det M(w₂, w₃) = 0`.
   For all invertible `w₂, w₃`, `M(w₂, w₃)` lies in the same unrestricted `GL_4 × GL_4`
   orbit as `M(1, 1)` and `diag(1, 1, 1, 0)`. Ordinary 2D equivalence erases `w₂ ≠ w₃`.

2. **Block-restricted 3-point survival (`L * M * (A ⊗ B)`)**:
   Under 3-point block-restricted operations `L ∈ GL_4`, `A, B ∈ GL_2`, the existence
   of a rank-at-most-one nonzero combination in the exponent slice pencil `α S_0 + β S_1`
   is strictly invariant. For nonzero `w₂, w₃`, this pencil degenerates if and only if
   `w₂ = w₃`. In particular, for the prime weights `w₂ = log 2` and `w₃ = log 3 / 2`,
   `M(w₂, w₃)` is 2D-equivalent to `M(1, 1)` yet strictly inequivalent under `LM(A ⊗ B)`.

3. **Static algebraic uniformizer matrix `M_alg = M(-2, √(-3))`**:
   Over `ℤ[√(-3)]` and `ℂ`, `M_alg` is 3-point indecomposable in characteristic zero,
   while its `z = 1` slice drops rank modulo `2` and modulo `√(-3)`. Measuring the
   `2 × 2` minor `Δ = -2 √(-3)` on both sides of the product formula gives exact
   cancellation (`net surplus = 0`) and strict deficit against the Frobenius norm `√18`.
-/

namespace F1.ThetaLinkModel
noncomputable section

open scoped BigOperators
open F1.ExponentialCoverFlow

/-- The 3-point nested prime-exponent tensor for `n ∈ {1, 2, 3, 6}`,
outer prime index `p ∈ {2, 3}`, and inner exponent index `z ∈ {0, 1}`. -/
def nestedPrimeTensor {R : Type*} [Zero R] [One R] (w₂ w₃ : R) :
    Fin 4 → Fin 2 → Fin 2 → R
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => w₂
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => w₃
  | ⟨3, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨3, _⟩, ⟨0, _⟩, ⟨1, _⟩ => w₂
  | ⟨3, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨3, _⟩, ⟨1, _⟩, ⟨1, _⟩ => w₃

/-- Flattened `4 × 4` matrix view of `nestedPrimeTensor w₂ w₃` with columns
ordered as `(2,0), (2,1), (3,0), (3,1)`. -/
def nestedPrimeMatrixFlat {R : Type*} [Zero R] [One R] (w₂ w₃ : R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 1, 0;
     0, w₂, 1, 0;
     1, 0, 0, w₃;
     0, w₂, 0, w₃]

/-- Explicit column flattening bijection `(p, z) ∈ Fin 2 × Fin 2 ≃ Fin 4`. -/
def nestedColEquiv : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun
    | (⟨0, _⟩, ⟨0, _⟩) => 0
    | (⟨0, _⟩, ⟨1, _⟩) => 1
    | (⟨1, _⟩, ⟨0, _⟩) => 2
    | (⟨1, _⟩, ⟨1, _⟩) => 3
  invFun
    | ⟨0, _⟩ => (0, 0)
    | ⟨1, _⟩ => (0, 1)
    | ⟨2, _⟩ => (1, 0)
    | ⟨3, _⟩ => (1, 1)
  left_inv := by
    rintro ⟨p, z⟩
    fin_cases p <;> fin_cases z <;> rfl
  right_inv := by
    intro j
    fin_cases j <;> rfl

/-- The flattened `4 × 4` matrix agrees entrywise with `nestedPrimeTensor`. -/
theorem nestedPrimeMatrixFlat_eq_tensor {R : Type*} [Zero R] [One R]
    (w₂ w₃ : R) (i : Fin 4) (p z : Fin 2) :
    nestedPrimeMatrixFlat w₂ w₃ i (nestedColEquiv (p, z)) =
      nestedPrimeTensor w₂ w₃ i p z := by
  fin_cases i <;> fin_cases p <;> fin_cases z <;> rfl

/-!
## 1. Unrestricted 2D linear-algebra collapse
-/

/-- Universal row dependence `Row(1) + Row(6) = Row(2) + Row(3)`. -/
theorem nestedPrimeMatrixFlat_row_dep {R : Type*} [CommRing R]
    (w₂ w₃ : R) (j : Fin 4) :
    nestedPrimeMatrixFlat w₂ w₃ 0 j + nestedPrimeMatrixFlat w₂ w₃ 3 j =
      nestedPrimeMatrixFlat w₂ w₃ 1 j + nestedPrimeMatrixFlat w₂ w₃ 2 j := by
  fin_cases j <;> simp [nestedPrimeMatrixFlat]

/-- The 2D determinant of `nestedPrimeMatrixFlat w₂ w₃` vanishes for all `w₂, w₃`. -/
theorem det_nestedPrimeMatrixFlat {R : Type*} [CommRing R] (w₂ w₃ : R) :
    (nestedPrimeMatrixFlat w₂ w₃).det = 0 := by
  have hs00 : (0 : Fin 4).succAbove 0 = 1 := by decide
  have hs01 : (0 : Fin 4).succAbove 1 = 2 := by decide
  have hs02 : (0 : Fin 4).succAbove 2 = 3 := by decide
  have hs12 : (1 : Fin 4).succAbove 2 = 3 := by decide
  have hs22 : (2 : Fin 4).succAbove 2 = 3 := by decide
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, nestedPrimeMatrixFlat,
    hs00, hs01, hs02, hs12, hs22]
  ring

/-- Unrestricted 2D matrix equivalence `M₂ = L * M₁ * K` with `L, K ∈ GL_4(R)`. -/
def IsTwoDimEquiv {R : Type*} [CommRing R]
    (M₁ M₂ : Matrix (Fin 4) (Fin 4) R) : Prop :=
  ∃ L K : (Matrix (Fin 4) (Fin 4) R)ˣ, L.val * M₁ * K.val = M₂

/-- Right diagonal column-scaling unit `diag(1, w₂⁻¹, 1, w₃⁻¹)` in `GL_4(R)`. -/
def colScaleUnit {R : Type*} [CommRing R] (w₂ w₃ : Rˣ) :
    (Matrix (Fin 4) (Fin 4) R)ˣ where
  val := Matrix.diagonal ![1, (↑w₂⁻¹ : R), 1, (↑w₃⁻¹ : R)]
  inv := Matrix.diagonal ![1, (w₂ : R), 1, (w₃ : R)]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Every `nestedPrimeMatrixFlat w₂ w₃` with invertible weights is 2D-equivalent
to the equal-weight matrix `nestedPrimeMatrixFlat 1 1`. -/
theorem isTwoDimEquiv_nestedPrimeMatrixFlat_one {R : Type*} [CommRing R]
    (w₂ w₃ : Rˣ) :
    IsTwoDimEquiv (nestedPrimeMatrixFlat (w₂ : R) (w₃ : R))
      (nestedPrimeMatrixFlat 1 1) := by
  refine ⟨1, colScaleUnit w₂ w₃, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [colScaleUnit, nestedPrimeMatrixFlat, Matrix.mul_apply, Matrix.diagonal]

/-- Unimodular row reduction unit taking `M(1, 1)` to upper-echelon form. -/
def rowReduceUnit {R : Type*} [CommRing R] : (Matrix (Fin 4) (Fin 4) R)ˣ where
  val :=
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       1, 0, -1, 0;
       1, -1, -1, 1]
  inv :=
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       1, 0, -1, 0;
       0, 1, -1, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Unimodular column reduction unit taking row-reduced `M(1, 1)` to `diag(1, 1, 1, 0)`. -/
def colReduceUnit {R : Type*} [CommRing R] : (Matrix (Fin 4) (Fin 4) R)ˣ where
  val :=
    !![1, 0, -1, -1;
       0, 1, -1, -1;
       0, 0, 1, 1;
       0, 0, 0, 1]
  inv :=
    !![1, 0, 1, 0;
       0, 1, 1, 0;
       0, 0, 1, -1;
       0, 0, 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Every `nestedPrimeMatrixFlat w₂ w₃` with invertible weights collapses in 2D
to `diag(1, 1, 1, 0)`. -/
theorem isTwoDimEquiv_nestedPrimeMatrixFlat_diag {R : Type*} [CommRing R]
    (w₂ w₃ : Rˣ) :
    IsTwoDimEquiv (nestedPrimeMatrixFlat (w₂ : R) (w₃ : R))
      (Matrix.diagonal ![1, 1, 1, 0]) := by
  refine ⟨rowReduceUnit, colScaleUnit w₂ w₃ * colReduceUnit, ?_⟩
  have h1 : (1 : (Matrix (Fin 4) (Fin 4) R)ˣ).val *
      nestedPrimeMatrixFlat (w₂ : R) (w₃ : R) * (colScaleUnit w₂ w₃).val =
      nestedPrimeMatrixFlat 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [colScaleUnit, nestedPrimeMatrixFlat, Matrix.mul_apply, Matrix.diagonal]
  simp only [Units.val_one, Matrix.one_mul] at h1
  have hassoc : rowReduceUnit.val * nestedPrimeMatrixFlat (w₂ : R) (w₃ : R) *
      (colScaleUnit w₂ w₃ * colReduceUnit).val =
      rowReduceUnit.val *
        (nestedPrimeMatrixFlat (w₂ : R) (w₃ : R) * (colScaleUnit w₂ w₃).val) *
        colReduceUnit.val := by
    simp [Units.val_mul, Matrix.mul_assoc]
  rw [hassoc, h1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rowReduceUnit, colReduceUnit, nestedPrimeMatrixFlat,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal]

/-!
## 2. Block-restricted 3-point equivalence `L * M * (A ⊗ B)`
-/

/-- 3-point block-restricted action `T ↦ L * T * (A ⊗ B)` where `L` acts on rows,
`A` acts on outer prime blocks, and `B` acts identically on inner exponent columns. -/
def blockRestrictAct {R : Type*} [CommRing R]
    (L : Matrix (Fin 4) (Fin 4) R)
    (A B : Matrix (Fin 2) (Fin 2) R)
    (T : Fin 4 → Fin 2 → Fin 2 → R) :
    Fin 4 → Fin 2 → Fin 2 → R :=
  fun i p z =>
    ∑ i' : Fin 4, ∑ p' : Fin 2, ∑ z' : Fin 2,
      L i i' * T i' p' z' * A p' p * B z' z

/-- Explicit Kronecker product of two `2 × 2` matrices indexed by `Fin 2 × Fin 2`. -/
def kroneckerTwo {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  fun i j => A i.1 j.1 * B i.2 j.2

/-- Flattening `(p, z)` identifies `blockRestrictAct L A B` with right-multiplication
by the Kronecker product `kroneckerTwo A B`. -/
theorem blockRestrictAct_eq_kronecker {R : Type*} [CommRing R]
    (L : Matrix (Fin 4) (Fin 4) R)
    (A B : Matrix (Fin 2) (Fin 2) R)
    (T : Fin 4 → Fin 2 → Fin 2 → R)
    (i : Fin 4) (p z : Fin 2) :
    blockRestrictAct L A B T i p z =
      (L * Matrix.of (fun r (pz : Fin 2 × Fin 2) => T r pz.1 pz.2) * kroneckerTwo A B)
        i (p, z) := by
  simp only [blockRestrictAct, Matrix.mul_apply, Matrix.of_apply, kroneckerTwo,
    Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two]
  ring

/-- Block-restricted 3-point equivalence under `GL_4(R) × GL_2(R) × GL_2(R)`. -/
def IsBlockRestrictedEquiv {R : Type*} [CommRing R]
    (T₁ T₂ : Fin 4 → Fin 2 → Fin 2 → R) : Prop :=
  ∃ (L : (Matrix (Fin 4) (Fin 4) R)ˣ) (A B : (Matrix (Fin 2) (Fin 2) R)ˣ),
    blockRestrictAct L.val A.val B.val T₁ = T₂

/-- Group composition law for `blockRestrictAct`. -/
theorem blockRestrictAct_comp {R : Type*} [CommRing R]
    (L₂ L₁ : Matrix (Fin 4) (Fin 4) R)
    (A₂ A₁ B₂ B₁ : Matrix (Fin 2) (Fin 2) R)
    (T : Fin 4 → Fin 2 → Fin 2 → R) :
    blockRestrictAct L₂ A₂ B₂ (blockRestrictAct L₁ A₁ B₁ T) =
      blockRestrictAct (L₂ * L₁) (A₁ * A₂) (B₁ * B₂) T := by
  funext i p z
  simp only [blockRestrictAct, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  ring

/-- Identity law for `blockRestrictAct`. -/
theorem blockRestrictAct_one {R : Type*} [CommRing R]
    (T : Fin 4 → Fin 2 → Fin 2 → R) :
    blockRestrictAct (1 : Matrix (Fin 4) (Fin 4) R) 1 1 T = T := by
  funext i p z
  simp [blockRestrictAct, Matrix.one_apply]

/-- Symmetry of `IsBlockRestrictedEquiv`. -/
theorem IsBlockRestrictedEquiv.symm {R : Type*} [CommRing R]
    {T₁ T₂ : Fin 4 → Fin 2 → Fin 2 → R}
    (h : IsBlockRestrictedEquiv T₁ T₂) :
    IsBlockRestrictedEquiv T₂ T₁ := by
  rcases h with ⟨L, A, B, hT⟩
  refine ⟨L⁻¹, A⁻¹, B⁻¹, ?_⟩
  rw [← hT, blockRestrictAct_comp]
  simp [blockRestrictAct_one]

/-- Block-respecting pencil invariant: there exists a nonzero linear combination
`α S_0 + β S_1` of the `z = 0` and `z = 1` exponent slices of rank at most `1`. -/
def HasRankLeOnePencilSlice {k : Type*} [Field k]
    (T : Fin 4 → Fin 2 → Fin 2 → k) : Prop :=
  ∃ α β : k, (α ≠ 0 ∨ β ≠ 0) ∧
    ∃ (u : Fin 4 → k) (v : Fin 2 → k),
      ∀ i p, α * T i p 0 + β * T i p 1 = u i * v p

/-- `HasRankLeOnePencilSlice` is preserved backwards along `blockRestrictAct` by units. -/
theorem hasRankLeOnePencilSlice_of_blockRestrictAct {k : Type*} [Field k]
    (L : (Matrix (Fin 4) (Fin 4) k)ˣ) (A B : (Matrix (Fin 2) (Fin 2) k)ˣ)
    {T : Fin 4 → Fin 2 → Fin 2 → k}
    (h : HasRankLeOnePencilSlice (blockRestrictAct L.val A.val B.val T)) :
    HasRankLeOnePencilSlice T := by
  rcases h with ⟨α, β, hαβ, u, v, huv⟩
  let α' : k := B.val 0 0 * α + B.val 0 1 * β
  let β' : k := B.val 1 0 * α + B.val 1 1 * β
  have hαβ' : α' ≠ 0 ∨ β' ≠ 0 := by
    by_contra hboth
    push_neg at hboth
    rcases hboth with ⟨hα0, hβ0⟩
    have hinv : B.inv * B.val = 1 := B.inv_val
    have h00 := congrFun (congrFun hinv 0) 0
    have h01 := congrFun (congrFun hinv 0) 1
    have h10 := congrFun (congrFun hinv 1) 0
    have h11 := congrFun (congrFun hinv 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h01 h10 h11
    have hα_zero : α = 0 := by
      calc α = (B.inv 0 0 * B.val 0 0 + B.inv 0 1 * B.val 1 0) * α +
              (B.inv 0 0 * B.val 0 1 + B.inv 0 1 * B.val 1 1) * β := by
            rw [h00, h01]; ring
        _ = B.inv 0 0 * α' + B.inv 0 1 * β' := by ring
        _ = 0 := by rw [hα0, hβ0]; ring
    have hβ_zero : β = 0 := by
      calc β = (B.inv 1 0 * B.val 0 0 + B.inv 1 1 * B.val 1 0) * α +
              (B.inv 1 0 * B.val 0 1 + B.inv 1 1 * B.val 1 1) * β := by
            rw [h10, h11]; ring
        _ = B.inv 1 0 * α' + B.inv 1 1 * β' := by ring
        _ = 0 := by rw [hα0, hβ0]; ring
    rcases hαβ with h1 | h2
    · exact h1 hα_zero
    · exact h2 hβ_zero
  refine ⟨α', β', hαβ',
    fun i₀ => ∑ i : Fin 4, L.inv i₀ i * u i,
    fun p₀ => ∑ p : Fin 2, v p * A.inv p p₀, ?_⟩
  intro i₀ p₀
  have hsum_eq :
      ∑ i : Fin 4, ∑ p : Fin 2,
        L.inv i₀ i * (α * blockRestrictAct L.val A.val B.val T i p 0 +
          β * blockRestrictAct L.val A.val B.val T i p 1) * A.inv p p₀ =
      (∑ i : Fin 4, L.inv i₀ i * u i) * (∑ p : Fin 2, v p * A.inv p p₀) := by
    simp_rw [huv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [← hsum_eq]
  have hL : L.inv * L.val = 1 := L.inv_val
  have hA : A.val * A.inv = 1 := A.val_inv
  have hLi : ∀ i' : Fin 4, ∑ i : Fin 4, L.inv i₀ i * L.val i i' = if i₀ = i' then 1 else 0 := by
    intro i'
    have h1 := congrFun (congrFun hL i₀) i'
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  have hAp : ∀ p' : Fin 2, ∑ p : Fin 2, A.val p' p * A.inv p p₀ = if p' = p₀ then 1 else 0 := by
    intro p'
    have h1 := congrFun (congrFun hA p') p₀
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  have hpen : ∀ i p,
      α * blockRestrictAct L.val A.val B.val T i p 0 +
        β * blockRestrictAct L.val A.val B.val T i p 1 =
      ∑ i' : Fin 4, ∑ p' : Fin 2,
        L.val i i' * (α' * T i' p' 0 + β' * T i' p' 1) * A.val p' p := by
    intro i p
    simp only [blockRestrictAct, Fin.sum_univ_two, α', β', Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i' _ => ?_
    ring
  simp_rw [hpen]
  have hcollapse :
      ∑ i : Fin 4, ∑ p : Fin 2,
        L.inv i₀ i *
          (∑ i' : Fin 4, ∑ p' : Fin 2,
            L.val i i' * (α' * T i' p' 0 + β' * T i' p' 1) * A.val p' p) *
          A.inv p p₀ =
      ∑ i' : Fin 4, ∑ p' : Fin 2,
        (∑ i : Fin 4, L.inv i₀ i * L.val i i') *
          (α' * T i' p' 0 + β' * T i' p' 1) *
          (∑ p : Fin 2, A.val p' p * A.inv p p₀) := by
    simp only [Fin.sum_univ_four, Fin.sum_univ_two]
    ring
  rw [hcollapse]
  simp_rw [hLi, hAp]
  simp

/-- Clean invariance of `HasRankLeOnePencilSlice` under `IsBlockRestrictedEquiv`. -/
theorem HasRankLeOnePencilSlice.iff_of_isBlockRestrictedEquiv {k : Type*} [Field k]
    {T₁ T₂ : Fin 4 → Fin 2 → Fin 2 → k}
    (h : IsBlockRestrictedEquiv T₁ T₂) :
    HasRankLeOnePencilSlice T₁ ↔ HasRankLeOnePencilSlice T₂ := by
  constructor
  · intro h1
    rcases h.symm with ⟨L, A, B, hT⟩
    apply hasRankLeOnePencilSlice_of_blockRestrictAct L A B
    rwa [hT]
  · intro h2
    rcases h with ⟨L, A, B, hT⟩
    apply hasRankLeOnePencilSlice_of_blockRestrictAct L A B
    rwa [hT]

/-- Sharp 3-point pencil theorem: for nonzero weights `w₂, w₃` over any field `k`,
`nestedPrimeTensor w₂ w₃` admits a rank-at-most-one pencil slice if and only if `w₂ = w₃`. -/
theorem hasRankLeOnePencilSlice_nestedPrimeTensor_iff {k : Type*} [Field k]
    {w₂ w₃ : k} (hw₂ : w₂ ≠ 0) (hw₃ : w₃ ≠ 0) :
    HasRankLeOnePencilSlice (nestedPrimeTensor w₂ w₃) ↔ w₂ = w₃ := by
  constructor
  · rintro ⟨α, β, hαβ, u, v, huv⟩
    have h00 := huv 0 0
    have h01 := huv 0 1
    have h10 := huv 1 0
    have h11 := huv 1 1
    have h20 := huv 2 0
    have h21 := huv 2 1
    simp only [nestedPrimeTensor, Fin.isValue, mul_one, mul_zero, add_zero, zero_add]
      at h00 h01 h10 h11 h20 h21
    have hminor01 : α * (α - β * w₂) = 0 := by
      have h : (u 0 * v 0) * (u 1 * v 1) - (u 0 * v 1) * (u 1 * v 0) = 0 := by ring
      rw [← h00, ← h11, ← h01, ← h10] at h
      linear_combination h
    have hminor02 : α * (β * w₃ - α) = 0 := by
      have h : (u 0 * v 0) * (u 2 * v 1) - (u 0 * v 1) * (u 2 * v 0) = 0 := by ring
      rw [← h00, ← h21, ← h01, ← h20] at h
      linear_combination h
    have hminor12 : (β * w₂) * (β * w₃) - α * α = 0 := by
      have h : (u 1 * v 0) * (u 2 * v 1) - (u 1 * v 1) * (u 2 * v 0) = 0 := by ring
      rw [← h10, ← h21, ← h11, ← h20] at h
      linear_combination h
    have hα_ne : α ≠ 0 := by
      intro hα0
      rw [hα0] at hminor12
      simp only [mul_zero, sub_zero] at hminor12
      have hβw₂ : β * w₂ = 0 := (mul_eq_zero.mp hminor12).elim id
        (fun hβw₃ => by
          have hβ0 : β = 0 := (mul_eq_zero.mp hβw₃).resolve_right hw₃
          simp [hβ0])
      have hβ0 : β = 0 := (mul_eq_zero.mp hβw₂).resolve_right hw₂
      rcases hαβ with h1 | h2
      · exact h1 hα0
      · exact h2 hβ0
    have hw₂_eq : α = β * w₂ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hminor01).resolve_left hα_ne)
    have hw₃_eq : β * w₃ = α :=
      sub_eq_zero.mp ((mul_eq_zero.mp hminor02).resolve_left hα_ne)
    have hβ_ne : β ≠ 0 := by
      intro hβ0
      rw [hβ0, zero_mul] at hw₂_eq
      exact hα_ne hw₂_eq
    apply mul_left_cancel₀ hβ_ne
    rw [← hw₂_eq, hw₃_eq]
  · rintro rfl
    refine ⟨w₂, 1, Or.inr one_ne_zero, fun _ => 1, fun _ => w₂, ?_⟩
    intro i p
    fin_cases i <;> fin_cases p <;>
      simp [nestedPrimeTensor]

/-- Inner exponent scaling unit `diag(1, w⁻¹)` in `GL_2(k)`. -/
def innerExpScaleUnit {k : Type*} [Field k] {w : k} (hw : w ≠ 0) :
    (Matrix (Fin 2) (Fin 2) k)ˣ where
  val := !![1, 0; 0, w⁻¹]
  inv := !![1, 0; 0, w]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hw]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hw]

/-- Complete 3-point block-restricted classification: for nonzero `w₂, w₃`,
`nestedPrimeTensor w₂ w₃` is block-restricted equivalent to `nestedPrimeTensor 1 1`
if and only if `w₂ = w₃`. -/
theorem isBlockRestrictedEquiv_nestedPrimeTensor_one_iff {k : Type*} [Field k]
    {w₂ w₃ : k} (hw₂ : w₂ ≠ 0) (hw₃ : w₃ ≠ 0) :
    IsBlockRestrictedEquiv (nestedPrimeTensor w₂ w₃) (nestedPrimeTensor 1 1) ↔
      w₂ = w₃ := by
  constructor
  · intro hequiv
    have h1 : HasRankLeOnePencilSlice (nestedPrimeTensor (1 : k) 1) :=
      (hasRankLeOnePencilSlice_nestedPrimeTensor_iff one_ne_zero one_ne_zero).mpr rfl
    have h2 : HasRankLeOnePencilSlice (nestedPrimeTensor w₂ w₃) :=
      (HasRankLeOnePencilSlice.iff_of_isBlockRestrictedEquiv hequiv).mpr h1
    exact (hasRankLeOnePencilSlice_nestedPrimeTensor_iff hw₂ hw₃).mp h2
  · rintro rfl
    refine ⟨1, 1, innerExpScaleUnit hw₂, ?_⟩
    funext i p z
    fin_cases i <;> fin_cases p <;> fin_cases z <;>
      simp [blockRestrictAct, nestedPrimeTensor, innerExpScaleUnit,
        Fin.sum_univ_two, Matrix.one_apply, hw₂]

/-- The real prime weights at `p = 2` and `p = 3` are distinct (`log 2 ≠ log 3 / 2`). -/
theorem primeWeight_two_ne_primeWeight_three :
    primeWeight 2 ≠ primeWeight 3 := by
  intro h
  unfold primeWeight at h
  have hlog : 2 * Real.log 2 = Real.log 3 := by linarith
  have hexp := congrArg Real.exp hlog
  have hlhs : Real.exp (2 * Real.log 2) = 4 := by
    have h2 : (2 : ℝ) * Real.log 2 = Real.log 2 + Real.log 2 := by ring
    rw [h2, Real.exp_add, Real.exp_log (by norm_num)]
    norm_num
  rw [hlhs, Real.exp_log (by norm_num)] at hexp
  norm_num at hexp

/-- `primeWeight 3` is nonzero. -/
theorem primeWeight_three_ne_zero : primeWeight 3 ≠ 0 := by
  unfold primeWeight
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hden : (0 : ℝ) < (3 : ℝ) - 1 := by norm_num
  exact (div_pos hlog hden).ne'

/-- Main 2D-versus-3-point separation theorem for the actual prime weights
`(w₂, w₃) = (log 2, log 3 / 2)`:
their nested matrix collapses in 2D to `M(1, 1)`, yet is strictly inequivalent
to `M(1, 1)` under 3-point block-restricted maps `LM(A ⊗ B)`. -/
theorem primeWeight_two_three_twoDim_collapse_yet_blockRestricted_distinct :
    IsTwoDimEquiv
      (nestedPrimeMatrixFlat (primeWeight 2) (primeWeight 3))
      (nestedPrimeMatrixFlat 1 1) ∧
    ¬ IsBlockRestrictedEquiv
      (nestedPrimeTensor (primeWeight 2) (primeWeight 3))
      (nestedPrimeTensor 1 1) := by
  refine ⟨?_, ?_⟩
  · exact isTwoDimEquiv_nestedPrimeMatrixFlat_one
      (Units.mk0 (primeWeight 2) primeWeight_two_ne_zero)
      (Units.mk0 (primeWeight 3) primeWeight_three_ne_zero)
  · rw [isBlockRestrictedEquiv_nestedPrimeTensor_one_iff
      primeWeight_two_ne_zero primeWeight_three_ne_zero]
    exact primeWeight_two_ne_primeWeight_three

/-!
## 3. Static algebraic uniformizer matrix `M_alg = M(-2, √(-3))` and zero-sum balance
-/

/-- Dwork uniformizer `π₂ = -2` in `ℤ[√(-3)]`, satisfying `π₂^(2 - 1) = -2`. -/
def dworkPi2Zsqrtd : Zsqrtd (-3) := -2

/-- Dwork uniformizer `π₃ = √(-3)` in `ℤ[√(-3)]`, satisfying `π₃^(3 - 1) = -3`. -/
def dworkPi3Zsqrtd : Zsqrtd (-3) := ⟨0, 1⟩

theorem dworkPi3Zsqrtd_sq : dworkPi3Zsqrtd ^ 2 = -3 := by
  ext <;> simp [dworkPi3Zsqrtd, sq]

/-- At `p = 2`, the entire `(2, 1)` column of `M_alg` over `ℤ[√(-3)]` vanishes modulo `2`. -/
theorem dworkAlg_col_two_one_dvd_two (i : Fin 4) :
    (2 : Zsqrtd (-3)) ∣ nestedPrimeTensor dworkPi2Zsqrtd dworkPi3Zsqrtd i 0 1 := by
  fin_cases i <;> simp [nestedPrimeTensor, dworkPi2Zsqrtd]

/-- At `p_3 = (√(-3))`, the entire `(3, 1)` column of `M_alg` over `ℤ[√(-3)]`
vanishes modulo `√(-3)`. -/
theorem dworkAlg_col_three_one_dvd_pi3 (i : Fin 4) :
    dworkPi3Zsqrtd ∣ nestedPrimeTensor dworkPi2Zsqrtd dworkPi3Zsqrtd i 1 1 := by
  fin_cases i <;> simp [nestedPrimeTensor, dworkPi3Zsqrtd]

/-- Every `2 × 2` minor of the `z = 1` slice `S_1` of `M_alg` over `ℤ[√(-3)]` is
simultaneously divisible by both `2` and `√(-3)` (rank drop to `≤ 1` at both primes). -/
theorem dworkAlg_sliceOne_minor_dvd_two_and_pi3 (i₁ i₂ : Fin 4) :
    let S₁ := fun i p => nestedPrimeTensor dworkPi2Zsqrtd dworkPi3Zsqrtd i p 1
    let minor := S₁ i₁ 0 * S₁ i₂ 1 - S₁ i₁ 1 * S₁ i₂ 0
    (2 : Zsqrtd (-3)) ∣ minor ∧ dworkPi3Zsqrtd ∣ minor := by
  dsimp only
  refine ⟨?_, ?_⟩
  · exact dvd_sub ((dworkAlg_col_two_one_dvd_two i₁).mul_right _)
      ((dworkAlg_col_two_one_dvd_two i₂).mul_left _)
  · exact dvd_sub ((dworkAlg_col_three_one_dvd_pi3 i₂).mul_left _)
      ((dworkAlg_col_three_one_dvd_pi3 i₁).mul_right _)

/-- Complex embedding of `π₂ = -2`. -/
def dworkPi2Complex : ℂ := -2

/-- Complex embedding of `π₃ = i √3`. -/
def dworkPi3Complex : ℂ := (Real.sqrt 3 : ℂ) * Complex.I

/-- Characteristic-zero nondegeneracy of `M_alg`: over `ℂ`, `M(-2, i √3)` is
block-restricted indecomposable (`¬ HasRankLeOnePencilSlice`). -/
theorem not_hasRankLeOnePencilSlice_dworkAlgComplex :
    ¬ HasRankLeOnePencilSlice (nestedPrimeTensor dworkPi2Complex dworkPi3Complex) := by
  have h2 : dworkPi2Complex ≠ 0 := by norm_num [dworkPi2Complex]
  have h3 : dworkPi3Complex ≠ 0 := by
    unfold dworkPi3Complex
    refine mul_ne_zero ?_ Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [hasRankLeOnePencilSlice_nestedPrimeTensor_iff h2 h3]
  intro heq
  have him := congrArg Complex.im heq
  simp [dworkPi2Complex, dworkPi3Complex] at him
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- Top `2 × 2` minor `Δ = -2 * (i √3)` of the `z = 1` slice of `M_alg` over `ℂ`. -/
def dworkAlgMinorComplex : ℂ := dworkPi2Complex * dworkPi3Complex

/-- Archimedean log-size of `Δ = -2 √(-3)` equals `primeWeight 2 + primeWeight 3`. -/
theorem log_norm_dworkAlgMinorComplex :
    Real.log ‖dworkAlgMinorComplex‖ = primeWeight 2 + primeWeight 3 := by
  unfold dworkAlgMinorComplex dworkPi2Complex dworkPi3Complex primeWeight
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
  rw [Real.log_mul (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num)),
    Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
  ring

/-- Normalized `p`-adic valuation weights of `Δ = -2 √(-3)` at `p ∈ {2, 3}`:
`v₂(Δ) = 1` and `v₃(Δ) = 1 / 2`. -/
def dworkAlgValuationWeight (p : ℕ) : ℝ :=
  if p = 2 then 1 else if p = 3 then (1 / 2 : ℝ) else 0

/-- The finite-place divisibility regulator of `Δ` over `{2, 3}` equals
`primeWeight 2 + primeWeight 3`. -/
theorem finitePlaceRegulator_dworkAlgMinor :
    F1.finitePlaceRegulator ({2, 3} : Finset ℕ) dworkAlgValuationWeight =
      primeWeight 2 + primeWeight 3 := by
  unfold F1.finitePlaceRegulator dworkAlgValuationWeight primeWeight
  rw [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  norm_num
  ring

/-- Zero-sum product-formula cancellation of the static algebraic matrix `M_alg`:
every `p`-adic saving `primeWeight 2 + primeWeight 3` on `Δ` is paid back
penny-for-penny by the archimedean cost `log ‖Δ‖`. -/
theorem dworkAlgMinor_productFormula_zero_surplus :
    F1.finiteProductFormulaBalance (-Real.log ‖dworkAlgMinorComplex‖)
      ({2, 3} : Finset ℕ) dworkAlgValuationWeight := by
  unfold F1.finiteProductFormulaBalance
  rw [log_norm_dworkAlgMinorComplex, finitePlaceRegulator_dworkAlgMinor]
  ring

/-- Squared Frobenius norm of `M_alg` over `ℂ` equals `18`, strictly larger than
`‖Δ‖^2 = 12`, so the full static matrix has strictly negative net surplus. -/
theorem frobeniusNormSq_dworkAlgComplex :
    (∑ i : Fin 4, ∑ j : Fin 4,
      Complex.normSq (nestedPrimeMatrixFlat dworkPi2Complex dworkPi3Complex i j)) = 18 ∧
    F1.finitePlaceRegulator ({2, 3} : Finset ℕ) dworkAlgValuationWeight <
      Real.log (Real.sqrt 18) := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · simp [Fin.sum_univ_four, nestedPrimeMatrixFlat, dworkPi2Complex, dworkPi3Complex]
    norm_num [hsq3]
  · have hnorm : ‖dworkAlgMinorComplex‖ = 2 * Real.sqrt 3 := by
      unfold dworkAlgMinorComplex dworkPi2Complex dworkPi3Complex
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
    rw [finitePlaceRegulator_dworkAlgMinor, ← log_norm_dworkAlgMinorComplex, hnorm]
    apply Real.log_lt_log
    · positivity
    · have h12 : 2 * Real.sqrt 3 = Real.sqrt 12 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
        norm_num
      rw [h12]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end
end F1.ThetaLinkModel
