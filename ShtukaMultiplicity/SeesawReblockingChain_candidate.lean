import Mathlib.Data.Matrix.ColumnRowPartitioned
import ShtukaMultiplicity.ArakelovSubmodularCarry_candidate

/-!
# Native `ℤ[i]` Functorial Seesaw Reblocking, Generalized Clifford Linearization, & `α^j`-Coset-Cut Shtuka Chains

> **STATUS: ACTIVE FRONTIER (Functorial Seesaw Reblocking, Higher-Degree Clifford Linearization, & Multi-Level `ℤ[i]` Coset-Cut Chain Engines — Zero Tensor Vocabulary)**

Building on the unconditional Input 1 scale-shell discharge (`FrobeniusShellArakelov_candidate`)
and the CM residue-tower / rectangular Bost–Arakelov minor / Hall-unfolding engines
(`ArakelovSubmodularCarry_candidate`), this active-frontier module bridges two structural lessons
directly onto the lemniscatic CM curve `v^2 = u^3 - u` (`ℤ[i]`):

1. **Why a Single Quadratic Form Hits a Ceiling — Generalized Clifford Linearization (`Cl_4` on
   `ℤ[i]`, `Cl_3` on `ℤ[ω]`) & the Fixed-Field `ℤ[i]` Weyl Ceiling**
   (`noncomm_weyl_cubic_linearization`, `noncomm_weyl_quartic_linearization`,
   `cmQuarticClifford_lemniscatic_linearization`, `cmCubicClifford_equianharmonic_linearization`,
   `gaussianInt_pow_eq_one_iff_mem_mu4`, `no_primitive_weyl_commutation_over_gaussianInt`):
   - Proves universal noncommutative generalized-Clifford power linearizations in any `R`-algebra
     `A`: whenever `Y * X = ζ • (X * Y)` with `1 + ζ + ζ^2 = 0`, `(X + Y)^3 = X^3 + Y^3`; whenever
     `Y * X = ζ • (X * Y)` with `ζ^2 = -1`, `(X + Y)^4 = X^4 + Y^4`.
   - Instantiates explicit integral generalized-Clifford clock-and-shift matrices on both unit-circle
     CM rings:
     * Over `ℤ[i]` (`j = 1728`), `cmQuarticClock` and `cmQuarticNegShift` in `M_4(ℤ[i])` satisfy
       `(u • C_4 + v • S_4')^4 = (u^4 - v^4) • 1` (recovering the lemniscatic differential radical
       `1 - u^4` at `v = 1` with zero cross-terms), while `(u • C_4 + v • S_4)^4 = (u^4 + v^4) • 1`.
     * Over `ℤ[ω]` (`HalfQuadInt 1`, `j = 0`), `cmCubicClock` and `cmCubicShift` in `M_3(ℤ[ω])`
       satisfy `(u • C_3 + v • S_3)^3 = (u^3 + v^3) • 1` (recovering the equianharmonic cubic
       `u^3 + 1` at `v = 1`).
   - Proves the **Fixed-Field `ℤ[i]` Weyl Root-of-Unity Ceiling**: every root of unity in `ℤ[i]`
     satisfies `z^4 = 1` (`z ∈ {1, -1, i, -i}`), so for every degree `d ≥ 1` with `¬(d ∣ 4)` (in
     particular **every odd prime `q ≥ 3`**, including all split CM primes `q = N(α) ≡ 1 mod 4`),
     no nonsingular matrices `C, S ∈ M_d(ℂ)` can satisfy `S * C = (ζ : ℂ) • (C * S)` for an element
     `ζ ∈ ℤ[i]` of exact multiplicative order `d`. Consequently, staying over fixed `ℚ(i)` (without
     adjoining `ζ_m` and multiplying archimedean product-formula places by `φ(m)`) requires
     **functorial multi-step seesaw chaining** rather than single-step `ζ_m` clock-shift.

2. **Integral `ℤ[i]`-Hermitian Form-Adjoint, Seesaw Arrow-Reblocking, & Middle-Space Intertwining**
   (`cmSignDiag`, `cmSignDiag_sq_and_conjTranspose`, `cmFormAdjoint`,
   `cmFormAdjoint_involutive_and_mul`, `cmSeesawReblock`, `cmSeesawReblockEquiv`,
   `cmSeesawReblock_intertwines_and_gram_blocks`):
   - Formulates `lsernau`-style seesaw reblocking (`Hom(V, W) × Hom(W, U) ≃ Hom(W, flip(V) ⊕ U)`)
     purely over `ℤ[i]` with zero denominators: `cmFormAdjoint s_a s_b X = J_a * Xᴴ * J_b` is an
     exact involution reversing composition, and `(X, Y) ↦ Matrix.fromRows (cmFormAdjoint s_a s_b X) Y`
     defines an additive isomorphism `M_{b × a}(ℤ[i]) × M_{c × b}(ℤ[i]) ≃+ M_{(a ⊕ c) × b}(ℤ[i])`.
   - Proves the **Integral Seesaw Intertwining & Off-Diagonal Composition Theorem**: any `J_b`-unitary
     automorphism `g_W ∈ M_b(ℤ[i])` (`g_W * g_W' = 1`, `g_Wᴴ * J_b * g_W = J_b`) preserves the
     composed two-step correspondence `(Y * g_W) * (g_W' * X) = Y * X` while intertwining opposite
     edge actions into a single right action `cmSeesawReblock (g_W' * X) (Y * g_W) =
     cmSeesawReblock X Y * g_W`. Moreover, the bottom-left `(c × a)` block of `Z * Zᴴ` equals the
     composed two-step operator `(Y * J_b * X) * J_a`, the signed quadratic form `Zᴴ * J_{-a ⊕ c} * Z`
     equals `Yᴴ * J_c * Y - J_b * (X * J_a * Xᴴ) * J_b`, and complex row `ℓ²`-norms of `Z` match
     column `ℓ²`-norms of `X` and row `ℓ²`-norms of `Y` identically.

3. **Shared CM Residue Gluing Across the Middle Space & Non-Factorizability**
   (`cmResidueGluedMatrix`, `cmResidueGluedMatrix_factorization_and_nonFactorizable`,
   `threeShare_cubic_allBipartitions_full_cutRank`):
   - Proves that summing rank-`1` left/right edge profiles across a shared finite residue space `ℛ`
     (such as `ℤ[i] / (α^j) ≃ ZMod (q^j)`) produces an operator of exact image rank `Fintype.card ℛ`
     over **every** field `𝔽` whenever the edge profiles are linearly independent, certifying strict
     non-factorizability (`cmResidueGluedMatrix L M ≠ Matrix.of (fun i j => f i * g j)`) whenever
     `2 ≤ Fintype.card ℛ`.
   - Proves simultaneous full cut-rank `= Fintype.card G` across **all** nonempty proper share
     bipartitions `(S | Sᶜ)` (in particular all three cubic/trilinear 3-share cuts) over any finite
     abelian group `G` and any field `𝔽` of arbitrary characteristic.

4. **Functorial `2m`-Step Correspondence Chains, Pair-Regrouping, & CM `CosetCut` Weighted Sums**
   (`shtukaChainComp`, `shtukaPairedStep`, `shtukaChainComp_add`, `shtukaChainComp_pairRegroup`,
   `CMCosetCut`, `cmCosetCut_mult_isUnit_mod_prime_and_arch_bound`, `cmWeightedCutChain`,
   `map_cmWeightedCutChain`, `cmWeightedCutChain_fixed_of_equivariant`,
   `cmWeightedCutChain_norm_le`, `canonicalCMResidueTowerCut`, `canonicalCMResidueTowerCut_card`):
   - Proves functorial `2m`-step chain pair-regrouping over any commutative semiring `R`: composing
     `2m` single module steps `L_0, …, L_{2m-1}` equals composing `m` seesaw-paired double steps
     `L_{2i+1} ∘ L_{2i}`.
   - Formalizes `CMCosetCut` with `q`-power coverage denominators (`mult t ∣ q^j`), proving unit
     invertibility in `ZMod p` and `ℤ[i] / (p)` at every prime `p` coprime to `q = N(α)` (zero
     `p`-adic denominator loss across `W.primes`), archimedean `L¹` weight bound `≤ |points|`,
     linearity, `k`-stage operator norm bound `≤ (∏_{i < k} |points_i|) * B`, joint cut-subgroup
     equivariant fixed-point invariance across `k` stages, and an explicit inhabited cut of exact
     cardinality `q^j` on the CM residue tower.

5. **Seesaw-Reblocked `ℤ[i]` Operator Producer, Worked `(q = 5, p = 13)` Benchmark, &
   Single-Hypothesis Seesaw-Chain RH Reducers**
   (`explicit_twoStep_cmSeesawReblock_benchmark`, `CMSeesawReblockedChainWitness`,
   `cmSeesawReblockedChain_margin_bound`,
   `single_hypothesis_cmSeesawChain_implies_RH_and_betaGRH`,
   `single_hypothesis_cmSeesawChain_implies_standalone_betaGRH`,
   `single_hypothesis_cmSeesawChain_implies_standalone_zetaRH`):
   - Verifies an explicit `2`-step seesaw-reblocked pair `(X, Y)` over `ℤ[i]` at `α = 2 + i`
     (`q = 5`) and split prime `p = 13`: every entry of `Z = cmSeesawReblock X Y` is coprime to `13`,
     its `2 × 2` determinant is nonzero in `ℤ[i] / (2 + i) ≃ 𝔽_5`, and an explicit `SL_2(ℤ[i])` row
     detector exposes `13`-adic valuation `v_13(|N(det Z)|) = 2`.
   - Connects `CMSeesawReblockedChainWitness W u` directly to `rectangular_arakelov_minor_slope_bound`
     via the seesaw column-to-row `ℓ²`-norm identity, bounding `(W.q ^ u : ℝ) * W.margin ≤
     slope_deficit + arch_overhead` and establishing vacuity-immune single-hypothesis seesaw-chain
     reducers for coupled `ζ`-RH ∧ `β`-GRH, standalone `β`-GRH, and standalone `ζ`-RH.
-/

namespace F1.ThetaLinkModel

noncomputable section

open Complex Filter Topology MeasureTheory Set Finset Matrix

/-! ## Section 1. Generalized Clifford Linearization (`Cl_4` on `ℤ[i]`, `Cl_3` on `ℤ[ω]`) & Fixed-Field `ℤ[i]` Weyl Ceiling -/

/-- **Universal Noncommutative Cubic Weyl–Clifford Linearization**:
In any `R`-algebra `A` over a commutative ring `R`, if `X, Y : A` satisfy `Y * X = ζ • (X * Y)`
for a scalar `ζ : R` with `1 + ζ + ζ ^ 2 = 0`, then all degree-`3` cross-terms cancel identically:
`(X + Y) ^ 3 = X ^ 3 + Y ^ 3`. -/
theorem noncomm_weyl_cubic_linearization {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {ζ : R} (hζ : 1 + ζ + ζ ^ 2 = 0) (X Y : A) (hcomm : Y * X = ζ • (X * Y)) :
    (X + Y) ^ 3 = X ^ 3 + Y ^ 3 := by
  have hY2X : Y ^ 2 * X = (ζ ^ 2) • (X * Y ^ 2) := by
    calc Y ^ 2 * X = Y * (Y * X) := by rw [sq, mul_assoc]
      _ = Y * (ζ • (X * Y)) := by rw [hcomm]
      _ = ζ • ((Y * X) * Y) := by rw [mul_smul_comm, mul_assoc]
      _ = ζ • ((ζ • (X * Y)) * Y) := by rw [hcomm]
      _ = (ζ ^ 2) • (X * Y ^ 2) := by rw [smul_mul_assoc, smul_smul, sq, sq, mul_assoc]
  have hXYX : X * Y * X = ζ • (X ^ 2 * Y) := by
    calc X * Y * X = X * (Y * X) := by rw [mul_assoc]
      _ = X * (ζ • (X * Y)) := by rw [hcomm]
      _ = ζ • (X ^ 2 * Y) := by rw [mul_smul_comm, sq, mul_assoc]
  have hexp : (X + Y) ^ 3 =
      X ^ 3 + (1 + ζ + ζ ^ 2) • (X ^ 2 * Y) + (1 + ζ + ζ ^ 2) • (X * Y ^ 2) + Y ^ 3 := by
    have h2 : (X + Y) ^ 2 = X ^ 2 + (1 + ζ) • (X * Y) + Y ^ 2 := by
      rw [sq (X + Y), add_mul, mul_add, mul_add, hcomm, ← sq, ← sq, add_smul, one_smul]
      abel
    have h3 : (X + Y) ^ 3 = (X + Y) ^ 2 * (X + Y) := by rw [pow_succ, sq]
    rw [h3, h2, mul_add, add_mul, add_mul, add_mul, add_mul,
      smul_mul_assoc, smul_mul_assoc, hXYX, hY2X, smul_smul]
    have hX3 : X ^ 2 * X = X ^ 3 := by rw [← pow_succ]
    have hY3 : Y ^ 2 * Y = Y ^ 3 := by rw [← pow_succ]
    have hXY2 : X * Y * Y = X * Y ^ 2 := by rw [mul_assoc, ← sq]
    have hc1 : (1 + ζ) * ζ = ζ + ζ ^ 2 := by ring
    rw [hX3, hY3, hXY2, hc1]
    simp only [add_smul, one_smul]
    abel
  rw [hexp, hζ, zero_smul, zero_smul, add_zero, add_zero]

/-- **Universal Noncommutative Quartic Weyl–Clifford Linearization**:
In any `R`-algebra `A` over a commutative ring `R`, if `X, Y : A` satisfy `Y * X = ζ • (X * Y)`
for a scalar `ζ : R` with `ζ ^ 2 = -1`, then all degree-`4` cross-terms cancel identically:
`(X + Y) ^ 4 = X ^ 4 + Y ^ 4`. -/
theorem noncomm_weyl_quartic_linearization {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {ζ : R} (hζ : ζ ^ 2 = -1) (X Y : A) (hcomm : Y * X = ζ • (X * Y)) :
    (X + Y) ^ 4 = X ^ 4 + Y ^ 4 := by
  have hYX2 : Y * X ^ 2 = -(X ^ 2 * Y) := by
    calc Y * X ^ 2 = (Y * X) * X := by rw [sq, mul_assoc]
      _ = (ζ • (X * Y)) * X := by rw [hcomm]
      _ = ζ • (X * (Y * X)) := by rw [smul_mul_assoc, mul_assoc]
      _ = ζ • (X * (ζ • (X * Y))) := by rw [hcomm]
      _ = (ζ ^ 2) • (X ^ 2 * Y) := by rw [mul_smul_comm, smul_smul, sq, sq, mul_assoc]
      _ = -(X ^ 2 * Y) := by rw [hζ, neg_one_smul]
  have hY2X : Y ^ 2 * X = -(X * Y ^ 2) := by
    calc Y ^ 2 * X = Y * (Y * X) := by rw [sq, mul_assoc]
      _ = Y * (ζ • (X * Y)) := by rw [hcomm]
      _ = ζ • ((Y * X) * Y) := by rw [mul_smul_comm, mul_assoc]
      _ = ζ • ((ζ • (X * Y)) * Y) := by rw [hcomm]
      _ = (ζ ^ 2) • (X * Y ^ 2) := by rw [smul_mul_assoc, smul_smul, sq, sq, mul_assoc]
      _ = -(X * Y ^ 2) := by rw [hζ, neg_one_smul]
  have hY2X2 : Y ^ 2 * X ^ 2 = X ^ 2 * Y ^ 2 := by
    calc Y ^ 2 * X ^ 2 = Y * (Y * X ^ 2) := by rw [sq Y, mul_assoc]
      _ = Y * (-(X ^ 2 * Y)) := by rw [hYX2]
      _ = -((Y * X ^ 2) * Y) := by rw [mul_neg, mul_assoc]
      _ = -(-(X ^ 2 * Y) * Y) := by rw [hYX2]
      _ = X ^ 2 * Y ^ 2 := by rw [neg_mul, neg_neg, mul_assoc, ← sq Y]
  have hXY_sq : (X * Y) * (X * Y) = ζ • (X ^ 2 * Y ^ 2) := by
    calc (X * Y) * (X * Y) = X * ((Y * X) * Y) := by simp only [mul_assoc]
      _ = X * ((ζ • (X * Y)) * Y) := by rw [hcomm]
      _ = ζ • (X ^ 2 * Y ^ 2) := by
          rw [smul_mul_assoc, mul_smul_comm, sq X, sq Y]
          simp only [mul_assoc]
  have hanti_X : X ^ 2 * (X * Y) + (X * Y) * X ^ 2 = 0 := by
    have h1 : (X * Y) * X ^ 2 = -(X ^ 2 * (X * Y)) := by
      calc (X * Y) * X ^ 2 = X * (Y * X ^ 2) := by rw [mul_assoc]
        _ = X * (-(X ^ 2 * Y)) := by rw [hYX2]
        _ = -(X ^ 2 * (X * Y)) := by rw [mul_neg, sq X]; simp only [mul_assoc]
    rw [h1, add_neg_cancel]
  have hanti_Y : Y ^ 2 * (X * Y) + (X * Y) * Y ^ 2 = 0 := by
    have h1 : Y ^ 2 * (X * Y) = -((X * Y) * Y ^ 2) := by
      calc Y ^ 2 * (X * Y) = (Y ^ 2 * X) * Y := by rw [mul_assoc]
        _ = (-(X * Y ^ 2)) * Y := by rw [hY2X]
        _ = -((X * Y) * Y ^ 2) := by rw [neg_mul, sq Y]; simp only [mul_assoc]
    rw [h1, neg_add_cancel]
  let P : A := X ^ 2 + Y ^ 2
  let Q : A := (1 + ζ) • (X * Y)
  have h2 : (X + Y) ^ 2 = P + Q := by
    dsimp [P, Q]
    rw [sq (X + Y), add_mul, mul_add, mul_add, hcomm, ← sq, ← sq, add_smul, one_smul]
    abel
  have h4_eq : (X + Y) ^ 4 = (X + Y) ^ 2 * (X + Y) ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]
  have hmid : P * Q + Q * P = 0 := by
    dsimp [P, Q]
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    have hsum0 : (X ^ 2 + Y ^ 2) * (X * Y) + (X * Y) * (X ^ 2 + Y ^ 2) =
        (X ^ 2 * (X * Y) + (X * Y) * X ^ 2) + (Y ^ 2 * (X * Y) + (X * Y) * Y ^ 2) := by
      simp only [add_mul, mul_add]
      abel
    rw [hsum0, hanti_X, hanti_Y, add_zero, smul_zero]
  have hlast : Q * Q = (-2 : R) • (X ^ 2 * Y ^ 2) := by
    dsimp [Q]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hXY_sq, smul_smul]
    have hscalar : (1 + ζ) * (1 + ζ) * ζ = -2 := by
      calc (1 + ζ) * (1 + ζ) * ζ = (1 + 2 * ζ + ζ ^ 2) * ζ := by ring
        _ = (1 + 2 * ζ + (-1)) * ζ := by rw [hζ]
        _ = 2 * ζ ^ 2 := by ring
        _ = -2 := by rw [hζ]; ring
    rw [hscalar]
  have hfirst : P * P = X ^ 4 + (2 : R) • (X ^ 2 * Y ^ 2) + Y ^ 4 := by
    dsimp [P]
    rw [add_mul, mul_add, mul_add, hY2X2]
    have hX4 : X ^ 2 * X ^ 2 = X ^ 4 := by rw [← pow_add]
    have hY4 : Y ^ 2 * Y ^ 2 = Y ^ 4 := by rw [← pow_add]
    rw [hX4, hY4, two_smul R (X ^ 2 * Y ^ 2)]
    abel
  have hexpand_PQ : (P + Q) * (P + Q) = P * P + (P * Q + Q * P) + Q * Q := by
    calc (P + Q) * (P + Q)
        = P * (P + Q) + Q * (P + Q) := add_mul P Q (P + Q)
      _ = (P * P + P * Q) + (Q * P + Q * Q) := by rw [mul_add P P Q, mul_add Q P Q]
      _ = P * P + (P * Q + Q * P) + Q * Q := by abel
  rw [h4_eq, h2, hexpand_PQ, hmid, add_zero, hfirst, hlast]
  have hcancel :
      X ^ 4 + (2 : R) • (X ^ 2 * Y ^ 2) + Y ^ 4 + (-2 : R) • (X ^ 2 * Y ^ 2) =
      X ^ 4 + Y ^ 4 + ((2 : R) • (X ^ 2 * Y ^ 2) + (-2 : R) • (X ^ 2 * Y ^ 2)) := by abel
  rw [hcancel, ← add_smul]
  norm_num

/-- The `4 × 4` Gaussian-integer clock generator `diag(1, i, -1, -i)` of `Cl_4` on `ℤ[i]`. -/
def cmQuarticClock : Matrix (Fin 4) (Fin 4) GaussianInt :=
  Matrix.diagonal ![(1 : GaussianInt), ⟨0, 1⟩, -1, ⟨0, -1⟩]

/-- The `4 × 4` cyclic shift generator of `Cl_4` on `ℤ[i]` (`S_4^4 = +1`). -/
def cmQuarticShift : Matrix (Fin 4) (Fin 4) GaussianInt :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0]]

/-- The `4 × 4` negacyclic (lemniscatic) shift generator of `Cl_4` on `ℤ[i]` (`(S_4')^4 = -1`). -/
def cmQuarticNegShift : Matrix (Fin 4) (Fin 4) GaussianInt :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0]]

/-- **Lemniscatic Quartic Generalized-Clifford Linearization over `ℤ[i]`**:
Over `ℤ[i]` (`j = 1728`, `v^2 = u^3 - u`), `cmQuarticClock`, `cmQuarticShift`, and
`cmQuarticNegShift` satisfy `S_4 * C_4 = i • (C_4 * S_4)`, `S_4' * C_4 = i • (C_4 * S_4')`, and
for all `u, v ∈ ℤ[i]`:
1. `(u • C_4 + v • S_4)^4 = (u^4 + v^4) • 1`;
2. `(u • C_4 + v • S_4')^4 = (u^4 - v^4) • 1` (linearizing the lemniscatic radical `1 - u^4` at
   `v = 1` with zero cross-terms in characteristic `0`). -/
theorem cmQuarticClifford_lemniscatic_linearization :
    let i_G : GaussianInt := ⟨0, 1⟩
    cmQuarticClock ^ 4 = 1 ∧
      cmQuarticShift ^ 4 = 1 ∧
      cmQuarticNegShift ^ 4 = -1 ∧
      cmQuarticShift * cmQuarticClock = i_G • (cmQuarticClock * cmQuarticShift) ∧
      cmQuarticNegShift * cmQuarticClock = i_G • (cmQuarticClock * cmQuarticNegShift) ∧
      (∀ u v : GaussianInt,
        (u • cmQuarticClock + v • cmQuarticShift) ^ 4 =
          (u ^ 4 + v ^ 4) • (1 : Matrix (Fin 4) (Fin 4) GaussianInt)) ∧
      (∀ u v : GaussianInt,
        (u • cmQuarticClock + v • cmQuarticNegShift) ^ 4 =
          (u ^ 4 - v ^ 4) • (1 : Matrix (Fin 4) (Fin 4) GaussianInt)) := by
  intro i_G
  have hi_sq : i_G ^ 2 = -1 := by decide
  have hC4 : cmQuarticClock ^ 4 = 1 := by
    have h2 : cmQuarticClock ^ 2 = Matrix.diagonal ![(1 : GaussianInt), -1, 1, -1] := by
      apply Matrix.ext; intro r c
      fin_cases r <;> fin_cases c <;>
        simp [sq, cmQuarticClock, Matrix.mul_apply, Fin.sum_univ_four] <;> decide
    have h4 : cmQuarticClock ^ 4 = cmQuarticClock ^ 2 * cmQuarticClock ^ 2 :=
      pow_add cmQuarticClock 2 2
    rw [h4, h2]
    apply Matrix.ext; intro r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hS4 : cmQuarticShift ^ 4 = 1 := by
    have h2 : cmQuarticShift ^ 2 =
        (![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]] :
          Matrix (Fin 4) (Fin 4) GaussianInt) := by
      apply Matrix.ext; intro r c
      fin_cases r <;> fin_cases c <;>
        simp [sq, cmQuarticShift, Matrix.mul_apply, Fin.sum_univ_four]
    have h4 : cmQuarticShift ^ 4 = cmQuarticShift ^ 2 * cmQuarticShift ^ 2 :=
      pow_add cmQuarticShift 2 2
    rw [h4, h2]
    apply Matrix.ext; intro r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hSn4 : cmQuarticNegShift ^ 4 = -1 := by
    have h2 : cmQuarticNegShift ^ 2 =
        (![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]] :
          Matrix (Fin 4) (Fin 4) GaussianInt) := by
      apply Matrix.ext; intro r c
      fin_cases r <;> fin_cases c <;>
        simp [sq, cmQuarticNegShift, Matrix.mul_apply, Fin.sum_univ_four]
    have h4 : cmQuarticNegShift ^ 4 = cmQuarticNegShift ^ 2 * cmQuarticNegShift ^ 2 :=
      pow_add cmQuarticNegShift 2 2
    rw [h4, h2]
    apply Matrix.ext; intro r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hcomm_pos : cmQuarticShift * cmQuarticClock = i_G • (cmQuarticClock * cmQuarticShift) := by
    apply Matrix.ext; intro r c
    fin_cases r <;> fin_cases c <;>
      simp [cmQuarticShift, cmQuarticClock, i_G, Matrix.mul_apply, Fin.sum_univ_four] <;> decide
  have hcomm_neg :
      cmQuarticNegShift * cmQuarticClock = i_G • (cmQuarticClock * cmQuarticNegShift) := by
    apply Matrix.ext; intro r c
    fin_cases r <;> fin_cases c <;>
      simp [cmQuarticNegShift, cmQuarticClock, i_G, Matrix.mul_apply, Fin.sum_univ_four] <;> decide
  refine ⟨hC4, hS4, hSn4, hcomm_pos, hcomm_neg, ?_, ?_⟩
  · intro u v
    have hc : (v • cmQuarticShift) * (u • cmQuarticClock) =
        i_G • ((u • cmQuarticClock) * (v • cmQuarticShift)) := by
      simp only [smul_mul_assoc, mul_smul_comm, hcomm_pos, smul_smul]
      exact congrArg (fun x : GaussianInt => x • (cmQuarticClock * cmQuarticShift)) (by ring)
    rw [noncomm_weyl_quartic_linearization hi_sq (u • cmQuarticClock) (v • cmQuarticShift) hc,
      smul_pow, smul_pow, hC4, hS4, ← add_smul]
  · intro u v
    have hc : (v • cmQuarticNegShift) * (u • cmQuarticClock) =
        i_G • ((u • cmQuarticClock) * (v • cmQuarticNegShift)) := by
      simp only [smul_mul_assoc, mul_smul_comm, hcomm_neg, smul_smul]
      exact congrArg (fun x : GaussianInt => x • (cmQuarticClock * cmQuarticNegShift)) (by ring)
    rw [noncomm_weyl_quartic_linearization hi_sq (u • cmQuarticClock) (v • cmQuarticNegShift) hc,
      smul_pow, smul_pow, hC4, hSn4, smul_neg, sub_eq_add_neg, add_smul, neg_smul]

/-- The `3 × 3` Eisenstein-integer clock generator `diag(1, ζ_3, ζ_3^2)` of `Cl_3` on `ℤ[ω]`
(`HalfQuadInt 1`, where `ζ_3 = ω_1 - 1 = ⟨-1, 1⟩` and `ζ_3^2 = -ω_1 = ⟨0, -1⟩`). -/
def cmCubicClock : Matrix (Fin 3) (Fin 3) (HalfQuadInt 1) :=
  Matrix.diagonal ![(1 : HalfQuadInt 1), ⟨-1, 1⟩, ⟨0, -1⟩]

/-- The `3 × 3` cyclic shift generator of `Cl_3` on `ℤ[ω]` (`S_3^3 = +1`). -/
def cmCubicShift : Matrix (Fin 3) (Fin 3) (HalfQuadInt 1) :=
  ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]

/-- **Equianharmonic Cubic Generalized-Clifford Linearization over `ℤ[ω]`**:
Over `ℤ[ω]` (`HalfQuadInt 1`, `j = 0`, `v^2 = u^3 + 1`), `cmCubicClock` and `cmCubicShift` satisfy
`S_3 * C_3 = ζ_3 • (C_3 * S_3)` with `1 + ζ_3 + ζ_3^2 = 0`, and for all `u, v ∈ ℤ[ω]`,
`(u • C_3 + v • S_3)^3 = (u^3 + v^3) • 1`. -/
theorem cmCubicClifford_equianharmonic_linearization :
    let ζ₃ : HalfQuadInt 1 := ⟨-1, 1⟩
    1 + ζ₃ + ζ₃ ^ 2 = 0 ∧
      cmCubicClock ^ 3 = 1 ∧
      cmCubicShift ^ 3 = 1 ∧
      cmCubicShift * cmCubicClock = ζ₃ • (cmCubicClock * cmCubicShift) ∧
      (∀ u v : HalfQuadInt 1,
        (u • cmCubicClock + v • cmCubicShift) ^ 3 =
          (u ^ 3 + v ^ 3) • (1 : Matrix (Fin 3) (Fin 3) (HalfQuadInt 1))) := by
  intro ζ₃
  have hζ₃ : 1 + ζ₃ + ζ₃ ^ 2 = 0 := by
    ext <;> simp [ζ₃, sq]
  have hC3 : cmCubicClock ^ 3 = 1 := by
    have h2 : cmCubicClock ^ 2 =
        Matrix.diagonal ![(1 : HalfQuadInt 1), ⟨0, -1⟩, ⟨-1, 1⟩] := by
      apply Matrix.ext; intro r c
      fin_cases r <;> fin_cases c <;>
        simp [sq, cmCubicClock, Matrix.mul_apply, Fin.sum_univ_three] <;> ext <;> simp
    have h3 : cmCubicClock ^ 3 = cmCubicClock ^ 2 * cmCubicClock := pow_succ cmCubicClock 2
    rw [h3, h2]
    apply Matrix.ext; intro r c
    fin_cases r <;> fin_cases c <;>
      simp [cmCubicClock, Matrix.mul_apply, Fin.sum_univ_three] <;> ext <;> simp
  have hS3 : cmCubicShift ^ 3 = 1 := by
    have h2 : cmCubicShift ^ 2 =
        (![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]] :
          Matrix (Fin 3) (Fin 3) (HalfQuadInt 1)) := by
      apply Matrix.ext; intro r c
      fin_cases r <;> fin_cases c <;>
        simp [sq, cmCubicShift, Matrix.mul_apply, Fin.sum_univ_three]
    have h3 : cmCubicShift ^ 3 = cmCubicShift ^ 2 * cmCubicShift := pow_succ cmCubicShift 2
    rw [h3, h2]
    apply Matrix.ext; intro r c
    fin_cases r <;> fin_cases c <;>
      simp [cmCubicShift, Matrix.mul_apply, Fin.sum_univ_three]
  have hcomm : cmCubicShift * cmCubicClock = ζ₃ • (cmCubicClock * cmCubicShift) := by
    apply Matrix.ext; intro r c
    fin_cases r <;> fin_cases c <;>
      simp [cmCubicShift, cmCubicClock, ζ₃, Matrix.mul_apply, Fin.sum_univ_three] <;>
      ext <;> simp
  refine ⟨hζ₃, hC3, hS3, hcomm, ?_⟩
  intro u v
  have hc : (v • cmCubicShift) * (u • cmCubicClock) =
      ζ₃ • ((u • cmCubicClock) * (v • cmCubicShift)) := by
    simp only [smul_mul_assoc, mul_smul_comm, hcomm, smul_smul]
    exact congrArg (fun x : HalfQuadInt 1 => x • (cmCubicClock * cmCubicShift)) (by ring)
  rw [noncomm_weyl_cubic_linearization hζ₃ (u • cmCubicClock) (v • cmCubicShift) hc,
    smul_pow, smul_pow, hC3, hS3, ← add_smul]

/-- **Classification of All Roots of Unity in `ℤ[i]` (`μ(ℤ[i]) = μ_4`)**:
For every `z : GaussianInt`, `(∃ d : ℕ, 1 ≤ d ∧ z ^ d = 1)` holds if and only if
`z ∈ ({1, -1, ⟨0, 1⟩, ⟨0, -1⟩} : Finset GaussianInt)` (equivalently `z ^ 4 = 1`). -/
theorem gaussianInt_pow_eq_one_iff_mem_mu4 (z : GaussianInt) :
    (∃ d : ℕ, 1 ≤ d ∧ z ^ d = 1) ↔
      (z ∈ ({(1 : GaussianInt), -1, ⟨0, 1⟩, ⟨0, -1⟩} : Finset GaussianInt) ∧ z ^ 4 = 1) := by
  constructor
  · rintro ⟨d, hd1, hzd⟩
    have hnorm_pow_all : ∀ k : ℕ, Zsqrtd.norm (z ^ k) = (Zsqrtd.norm z) ^ k := by
      intro k
      induction k with
      | zero => simp [Zsqrtd.norm]
      | succ s ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]
    have hnorm_nn : 0 ≤ Zsqrtd.norm z := by
      have h1 : Zsqrtd.norm z = z.re ^ 2 + z.im ^ 2 := by simp only [Zsqrtd.norm]; ring
      rw [h1]; positivity
    have hnorm_d : (Zsqrtd.norm z) ^ d = 1 := by
      rw [← hnorm_pow_all d, hzd]
      rfl
    have hnorm1 : Zsqrtd.norm z = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h0 : Zsqrtd.norm z = 0 := by omega
        rw [h0, zero_pow (by omega : d ≠ 0)] at hnorm_d
        norm_num at hnorm_d
      · have h2 : (2 : ℤ) ^ d ≤ (Zsqrtd.norm z) ^ d :=
          pow_le_pow_left₀ (by norm_num) (by omega) d
        have h2d : (2 : ℤ) ≤ (2 : ℤ) ^ d := by
          calc (2 : ℤ) = (2 : ℤ) ^ (1 : ℕ) := (pow_one 2).symm
            _ ≤ (2 : ℤ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
        linarith
    have hsum_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h1 : Zsqrtd.norm z = z.re ^ 2 + z.im ^ 2 := by simp only [Zsqrtd.norm]; ring
      linarith
    have hre_le : z.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.im]
    have hcases : (z.re = 1 ∧ z.im = 0) ∨ (z.re = -1 ∧ z.im = 0) ∨
        (z.re = 0 ∧ z.im = 1) ∨ (z.re = 0 ∧ z.im = -1) := by
      have hre_abs : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by
        have h1 : -1 ≤ z.re ∧ z.re ≤ 1 := by
          constructor <;> nlinarith
        omega
      rcases hre_abs with hre_m1 | hre_0 | hre_1
      · have him0 : z.im = 0 := by
          have : z.im ^ 2 = 0 := by rw [hre_m1] at hsum_sq; linarith
          exact eq_zero_of_pow_eq_zero this
        exact Or.inr (Or.inl ⟨hre_m1, him0⟩)
      · have him_sq : z.im ^ 2 = 1 := by rw [hre_0] at hsum_sq; linarith
        have him_abs : z.im = -1 ∨ z.im = 1 := by
          have h1 : -1 ≤ z.im ∧ z.im ≤ 1 := by constructor <;> nlinarith
          have hne0 : z.im ≠ 0 := by intro h0; rw [h0] at him_sq; norm_num at him_sq
          omega
        rcases him_abs with him_m1 | him_1
        · exact Or.inr (Or.inr (Or.inr ⟨hre_0, him_m1⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hre_0, him_1⟩))
      · have him0 : z.im = 0 := by
          have : z.im ^ 2 = 0 := by rw [hre_1] at hsum_sq; linarith
          exact eq_zero_of_pow_eq_zero this
        exact Or.inl ⟨hre_1, him0⟩
    rcases hcases with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩
    · have hz : z = 1 := by ext <;> simp [hr, hi]
      subst hz; simp
    · have hz : z = -1 := by ext <;> simp [hr, hi]
      subst hz; refine ⟨by simp, by decide⟩
    · have hz : z = ⟨0, 1⟩ := by ext <;> simp [hr, hi]
      subst hz; refine ⟨by simp, by decide⟩
    · have hz : z = ⟨0, -1⟩ := by ext <;> simp [hr, hi]
      subst hz; refine ⟨by simp, by decide⟩
  · rintro ⟨_, hz4⟩
    exact ⟨4, by omega, hz4⟩

/-- **Fixed-Field `ℤ[i]` Single-Step Weyl Clock-Shift Ceiling**:
For every degree `d ≥ 1` with `¬(d ∣ 4)` (in particular **every odd prime `d = q ≥ 3`**, including
every split CM prime `q = N(α) ≡ 1 mod 4`), there do **not** exist nonsingular complex matrices
`C, S : Matrix (Fin d) (Fin d) ℂ` (`C.det ≠ 0`, `S.det ≠ 0`) and a scalar `ζ : GaussianInt`
satisfying `∀ m, 1 ≤ m → m < d → ζ^m ≠ 1` and `S * C = (ζ : ℂ) • (C * S)`. -/
theorem no_primitive_weyl_commutation_over_gaussianInt {d : ℕ} (hd1 : 1 ≤ d) (hnot4 : ¬(d ∣ 4)) :
    (¬∃ ζ : GaussianInt, ζ ^ d = 1 ∧ ∀ m : ℕ, 1 ≤ m → m < d → ζ ^ m ≠ 1) ∧
    (¬∃ (C S : Matrix (Fin d) (Fin d) ℂ) (ζ : GaussianInt),
      C.det ≠ 0 ∧ S.det ≠ 0 ∧
      (∀ m : ℕ, 1 ≤ m → m < d → ζ ^ m ≠ 1) ∧
      S * C = (ζ : ℂ) • (C * S)) := by
  have hno_ord : ¬∃ ζ : GaussianInt, ζ ^ d = 1 ∧ ∀ m : ℕ, 1 ≤ m → m < d → ζ ^ m ≠ 1 := by
    rintro ⟨ζ, hζd, hprim⟩
    rcases (gaussianInt_pow_eq_one_iff_mem_mu4 ζ).mp ⟨d, hd1, hζd⟩ with ⟨_, hζ4⟩
    by_cases hd5 : 5 ≤ d
    · exact hprim 4 (by omega) (by omega) hζ4
    · have hd3 : d = 3 := by
        by_contra hne3
        have hcases : d = 1 ∨ d = 2 ∨ d = 4 := by omega
        rcases hcases with rfl | rfl | rfl <;> exact hnot4 (by decide)
      subst hd3
      have hζ1 : ζ = 1 := by
        calc ζ = ζ ^ 4 := by
              have h4 : ζ ^ 4 = ζ ^ 3 * ζ := by ring
              rw [h4, hζd, one_mul]
          _ = 1 := hζ4
      exact hprim 1 (by omega) (by omega) (by rw [pow_one, hζ1])
  refine ⟨hno_ord, ?_⟩
  rintro ⟨C, S, ζ, hC, hS, hprim, hcomm⟩
  have hdet := congrArg Matrix.det hcomm
  rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul] at hdet
  have hprod_ne : C.det * S.det ≠ 0 := mul_ne_zero hC hS
  have hζC_pow : ((ζ : ℂ)) ^ d = 1 := by
    apply mul_right_cancel₀ hprod_ne
    rw [one_mul, ← hdet, mul_comm]
  have hζ_pow : ζ ^ d = 1 := by
    have hcast : (((ζ ^ d : GaussianInt) : ℂ)) = ((1 : GaussianInt) : ℂ) := by
      change (GaussianInt.toComplex (ζ ^ d)) = GaussianInt.toComplex 1
      rw [map_pow, map_one]
      exact hζC_pow
    exact GaussianInt.toComplex_injective hcast
  exact hno_ord ⟨ζ, hζ_pow, hprim⟩

/-! ## Section 2. Integral `ℤ[i]`-Hermitian Form-Adjoint, Seesaw Arrow-Reblocking, & Middle-Space Intertwining -/

/-- Diagonal sign matrix `diag(s)` in `Matrix ι ι GaussianInt` attached to `s : ι → ℤˣ`. -/
def cmSignDiag {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℤˣ) :
    Matrix ι ι GaussianInt :=
  Matrix.diagonal fun i => ((s i : ℤ) : GaussianInt)

/-- Every `cmSignDiag s` is self-inverse (`J^2 = 1`) and Hermitian (`Jᴴ = J`) over `ℤ[i]`. -/
theorem cmSignDiag_sq_and_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℤˣ) :
    cmSignDiag s * cmSignDiag s = 1 ∧ (cmSignDiag s).conjTranspose = cmSignDiag s := by
  have hunit_sq : ∀ u : ℤˣ, ((u : ℤ) : GaussianInt) * ((u : ℤ) : GaussianInt) = 1 := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  constructor
  · rw [cmSignDiag, Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : ι => ((s i : ℤ) : GaussianInt) * ((s i : ℤ) : GaussianInt)) =
        fun _ : ι => (1 : GaussianInt) := funext fun i => hunit_sq (s i)
    rw [h1, Matrix.diagonal_one]
  · apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij
      simp only [cmSignDiag, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
      ext <;> simp [star]
    · have hji : j ≠ i := fun h => hij h.symm
      simp [cmSignDiag, hij, hji]

/-- **Integral `ℤ[i]`-Hermitian Form-Adjoint** (porting `Space.formAdjoint` from
`GRHCMHermitianAdjointReblocking` with zero denominators, using `J_a⁻¹ = J_a`):
for `X : Matrix b a GaussianInt`, `cmFormAdjoint s_a s_b X = J_a * Xᴴ * J_b ∈ M_{a × b}(ℤ[i])`. -/
def cmFormAdjoint {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (s_a : a → ℤˣ) (s_b : b → ℤˣ) (X : Matrix b a GaussianInt) :
    Matrix a b GaussianInt :=
  cmSignDiag s_a * X.conjTranspose * cmSignDiag s_b

/-- `cmFormAdjoint` is an exact involution reversing matrix composition over `ℤ[i]`. -/
theorem cmFormAdjoint_involutive_and_mul
    {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c]
    (s_a : a → ℤˣ) (s_b : b → ℤˣ) (s_c : c → ℤˣ) :
    (∀ X : Matrix b a GaussianInt,
      cmFormAdjoint s_b s_a (cmFormAdjoint s_a s_b X) = X) ∧
    (∀ (X : Matrix b a GaussianInt) (Y : Matrix c b GaussianInt),
      cmFormAdjoint s_a s_c (Y * X) =
        cmFormAdjoint s_a s_b X * cmFormAdjoint s_b s_c Y) ∧
    (∀ X₁ X₂ : Matrix b a GaussianInt,
      cmFormAdjoint s_a s_b (X₁ + X₂) = cmFormAdjoint s_a s_b X₁ + cmFormAdjoint s_a s_b X₂) := by
  rcases cmSignDiag_sq_and_conjTranspose s_a with ⟨hJa2, hJaH⟩
  rcases cmSignDiag_sq_and_conjTranspose s_b with ⟨hJb2, hJbH⟩
  refine ⟨?_, ?_, ?_⟩
  · intro X
    simp only [cmFormAdjoint, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hJaH, hJbH]
    calc cmSignDiag s_b * (cmSignDiag s_b * (X * cmSignDiag s_a)) * cmSignDiag s_a
        = (cmSignDiag s_b * cmSignDiag s_b) * X * (cmSignDiag s_a * cmSignDiag s_a) := by
            simp only [Matrix.mul_assoc]
      _ = X := by rw [hJb2, hJa2, Matrix.one_mul, Matrix.mul_one]
  · intro X Y
    simp only [cmFormAdjoint, Matrix.conjTranspose_mul]
    calc cmSignDiag s_a * (X.conjTranspose * Y.conjTranspose) * cmSignDiag s_c
        = cmSignDiag s_a * X.conjTranspose * (cmSignDiag s_b * cmSignDiag s_b) *
            Y.conjTranspose * cmSignDiag s_c := by
              rw [hJb2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (cmSignDiag s_a * X.conjTranspose * cmSignDiag s_b) *
            (cmSignDiag s_b * Y.conjTranspose * cmSignDiag s_c) := by
              simp only [Matrix.mul_assoc]
  · intro X₁ X₂
    simp only [cmFormAdjoint, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]

/-- **Integral Seesaw Arrow-Reblocking** (`Hom(V, W) × Hom(W, U) → Hom(W, flip(V) ⊕ U)`):
stacks `cmFormAdjoint s_a s_b X : Matrix a b GaussianInt` above `Y : Matrix c b GaussianInt`
into one reblocked `((a ⊕ c) × b)` Gaussian-integer matrix sharing the middle column space `b`. -/
def cmSeesawReblock {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (s_a : a → ℤˣ) (s_b : b → ℤˣ)
    (X : Matrix b a GaussianInt) (Y : Matrix c b GaussianInt) :
    Matrix (a ⊕ c) b GaussianInt :=
  Matrix.fromRows (cmFormAdjoint s_a s_b X) Y

/-- Canonical additive isomorphism `M_{b × a}(ℤ[i]) × M_{c × b}(ℤ[i]) ≃+ M_{(a ⊕ c) × b}(ℤ[i])`
induced by `cmSeesawReblock`. -/
def cmSeesawReblockEquiv {a b c : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b]
    (s_a : a → ℤˣ) (s_b : b → ℤˣ) :
    (Matrix b a GaussianInt × Matrix c b GaussianInt) ≃+ Matrix (a ⊕ c) b GaussianInt where
  toFun P := cmSeesawReblock s_a s_b P.1 P.2
  invFun Z := (cmFormAdjoint s_b s_a (Z.submatrix Sum.inl id), Z.submatrix Sum.inr id)
  left_inv := by
    rintro ⟨X, Y⟩
    have hinv := (cmFormAdjoint_involutive_and_mul s_a s_b (fun _ : Unit => 1)).1 X
    have htop : (cmSeesawReblock s_a s_b X Y).submatrix Sum.inl id = cmFormAdjoint s_a s_b X := by
      apply Matrix.ext; intro i k; rfl
    have hbot : (cmSeesawReblock s_a s_b X Y).submatrix Sum.inr id = Y := by
      apply Matrix.ext; intro j k; rfl
    dsimp only
    rw [htop, hbot, hinv]
  right_inv := by
    intro Z
    have hinv := (cmFormAdjoint_involutive_and_mul s_b s_a (fun _ : Unit => 1)).1
      (Z.submatrix Sum.inl id)
    apply Matrix.ext; intro r k
    cases r with
    | inl i =>
        change (cmFormAdjoint s_a s_b (cmFormAdjoint s_b s_a (Z.submatrix Sum.inl id))) i k =
          Z (Sum.inl i) k
        rw [hinv]; rfl
    | inr j => rfl
  map_add' := by
    rintro ⟨X₁, Y₁⟩ ⟨X₂, Y₂⟩
    have hadd := (cmFormAdjoint_involutive_and_mul s_a s_b (fun _ : Unit => 1)).2.2 X₁ X₂
    apply Matrix.ext; intro r k
    cases r with
    | inl i =>
        change cmFormAdjoint s_a s_b (X₁ + X₂) i k =
          cmFormAdjoint s_a s_b X₁ i k + cmFormAdjoint s_a s_b X₂ i k
        rw [hadd]; rfl
    | inr j => rfl

/-- **Integral Seesaw Middle-Space Intertwining, Off-Diagonal Composition, & Row-Norm Conservation**:
For any `X : Matrix b a GaussianInt`, `Y : Matrix c b GaussianInt`, and `Z = cmSeesawReblock s_a s_b X Y`:
1. **Middle-space intertwining**: for every `g_W, g_W' : Matrix b b GaussianInt` with
   `g_W * g_W' = 1`, `g_W' * g_W = 1`, and `g_Wᴴ * J_b * g_W = J_b`,
   `(Y * g_W) * (g_W' * X) = Y * X` and
   `cmSeesawReblock s_a s_b (g_W' * X) (Y * g_W) = Z * g_W`;
2. **Hermitian Gram block recovery of the two-step composite**:
   - top-left `(a × a)` block of `Z * Zᴴ` equals `J_a * (Xᴴ * X) * J_a`,
   - bottom-right `(c × c)` block of `Z * Zᴴ` equals `Y * Yᴴ`,
   - bottom-left `(c × a)` off-diagonal block of `Z * Zᴴ` equals `(Y * J_b * X) * J_a`;
3. **Signed seesaw difference identity on `b × b`**:
   `Zᴴ * cmSignDiag (Sum.elim (-s_a) s_c) * Z = Yᴴ * J_c * Y - J_b * (X * J_a * Xᴴ) * J_b`;
4. **Complex Euclidean row-norm conservation**:
   - for `i : a`, `∑ k : b, ‖(Z (Sum.inl i) k : ℂ)‖^2 = ∑ k : b, ‖(X k i : ℂ)‖^2` (column norm of `X`),
   - for `j : c`, `∑ k : b, ‖(Z (Sum.inr j) k : ℂ)‖^2 = ∑ k : b, ‖(Y j k : ℂ)‖^2` (row norm of `Y`). -/
theorem cmSeesawReblock_intertwines_and_gram_blocks
    {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c]
    (s_a : a → ℤˣ) (s_b : b → ℤˣ) (s_c : c → ℤˣ)
    (X : Matrix b a GaussianInt) (Y : Matrix c b GaussianInt) :
    let Z := cmSeesawReblock s_a s_b X Y
    (∀ g_W g_W' : Matrix b b GaussianInt,
      g_W * g_W' = 1 → g_W' * g_W = 1 →
      g_W.conjTranspose * cmSignDiag s_b * g_W = cmSignDiag s_b →
      (Y * g_W) * (g_W' * X) = Y * X ∧
        cmSeesawReblock s_a s_b (g_W' * X) (Y * g_W) = Z * g_W) ∧
    ((Z * Z.conjTranspose).submatrix Sum.inl Sum.inl =
        cmSignDiag s_a * (X.conjTranspose * X) * cmSignDiag s_a ∧
      (Z * Z.conjTranspose).submatrix Sum.inr Sum.inr = Y * Y.conjTranspose ∧
      (Z * Z.conjTranspose).submatrix Sum.inr Sum.inl =
        (Y * cmSignDiag s_b * X) * cmSignDiag s_a) ∧
    (Z.conjTranspose * cmSignDiag (Sum.elim (-s_a) s_c) * Z =
      Y.conjTranspose * cmSignDiag s_c * Y -
        cmSignDiag s_b * (X * cmSignDiag s_a * X.conjTranspose) * cmSignDiag s_b) ∧
    ((∀ i : a,
        (∑ k : b, ‖((Z (Sum.inl i) k : GaussianInt) : ℂ)‖ ^ 2) =
          ∑ k : b, ‖((X k i : GaussianInt) : ℂ)‖ ^ 2) ∧
      (∀ j : c,
        (∑ k : b, ‖((Z (Sum.inr j) k : GaussianInt) : ℂ)‖ ^ 2) =
          ∑ k : b, ‖((Y j k : GaussianInt) : ℂ)‖ ^ 2)) := by
  intro Z
  rcases cmSignDiag_sq_and_conjTranspose s_a with ⟨hJa2, hJaH⟩
  rcases cmSignDiag_sq_and_conjTranspose s_b with ⟨hJb2, hJbH⟩
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro g_W g_W' hgg' _ hunit_W
    have hcomp_inv : (Y * g_W) * (g_W' * X) = Y * X := by
      calc (Y * g_W) * (g_W' * X) = Y * (g_W * g_W') * X := by simp only [Matrix.mul_assoc]
        _ = Y * X := by rw [hgg', Matrix.mul_one]
    have hg'_adj : g_W'.conjTranspose * cmSignDiag s_b = cmSignDiag s_b * g_W := by
      calc g_W'.conjTranspose * cmSignDiag s_b
          = g_W'.conjTranspose * (g_W.conjTranspose * cmSignDiag s_b * g_W) := by rw [hunit_W]
        _ = (g_W * g_W').conjTranspose * cmSignDiag s_b * g_W := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = cmSignDiag s_b * g_W := by
              rw [hgg', Matrix.conjTranspose_one, Matrix.one_mul]
    have htop_eq : cmFormAdjoint s_a s_b (g_W' * X) = cmFormAdjoint s_a s_b X * g_W := by
      calc cmFormAdjoint s_a s_b (g_W' * X)
          = cmSignDiag s_a * (X.conjTranspose * g_W'.conjTranspose) * cmSignDiag s_b := by
              simp only [cmFormAdjoint, Matrix.conjTranspose_mul]
        _ = cmSignDiag s_a * X.conjTranspose * (g_W'.conjTranspose * cmSignDiag s_b) := by
              simp only [Matrix.mul_assoc]
        _ = (cmSignDiag s_a * X.conjTranspose * cmSignDiag s_b) * g_W := by
              rw [hg'_adj]; simp only [Matrix.mul_assoc]
    refine ⟨hcomp_inv, ?_⟩
    dsimp [Z, cmSeesawReblock]
    rw [htop_eq, Matrix.fromRows_mul]
  · have hsub_top : Z.submatrix Sum.inl id = cmFormAdjoint s_a s_b X := by
      apply Matrix.ext; intro i k; rfl
    have hblock : (Z * Z.conjTranspose).submatrix Sum.inl Sum.inl =
        (Z.submatrix Sum.inl id) * (Z.submatrix Sum.inl id).conjTranspose := by
      apply Matrix.ext; intro i₁ i₂
      simp [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [hblock, hsub_top]
    simp only [cmFormAdjoint, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hJaH, hJbH]
    calc (cmSignDiag s_a * X.conjTranspose * cmSignDiag s_b) *
          (cmSignDiag s_b * (X * cmSignDiag s_a))
        = cmSignDiag s_a * X.conjTranspose * (cmSignDiag s_b * cmSignDiag s_b) *
            X * cmSignDiag s_a := by simp only [Matrix.mul_assoc]
      _ = cmSignDiag s_a * (X.conjTranspose * X) * cmSignDiag s_a := by
            rw [hJb2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  · have hsub_bot : Z.submatrix Sum.inr id = Y := by
      apply Matrix.ext; intro j k; rfl
    have hblock : (Z * Z.conjTranspose).submatrix Sum.inr Sum.inr =
        (Z.submatrix Sum.inr id) * (Z.submatrix Sum.inr id).conjTranspose := by
      apply Matrix.ext; intro j₁ j₂
      simp [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [hblock, hsub_bot]
  · have hsub_top : Z.submatrix Sum.inl id = cmFormAdjoint s_a s_b X := by
      apply Matrix.ext; intro i k; rfl
    have hsub_bot : Z.submatrix Sum.inr id = Y := by
      apply Matrix.ext; intro j k; rfl
    have hblock : (Z * Z.conjTranspose).submatrix Sum.inr Sum.inl =
        (Z.submatrix Sum.inr id) * (Z.submatrix Sum.inl id).conjTranspose := by
      apply Matrix.ext; intro j i
      simp [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [hblock, hsub_bot, hsub_top]
    simp only [cmFormAdjoint, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hJaH, hJbH]
    simp only [Matrix.mul_assoc]
  · have hlhs : Z.conjTranspose * cmSignDiag (Sum.elim (-s_a) s_c) * Z =
        (cmFormAdjoint s_a s_b X).conjTranspose * (-cmSignDiag s_a) *
            cmFormAdjoint s_a s_b X +
          Y.conjTranspose * cmSignDiag s_c * Y := by
      apply Matrix.ext; intro k₁ k₂
      have h1 : (Z.conjTranspose * cmSignDiag (Sum.elim (-s_a) s_c) * Z) k₁ k₂ =
          ∑ r : a ⊕ c, (Z.conjTranspose k₁ r *
            (((Sum.elim (-s_a) s_c r : ℤˣ) : ℤ) : GaussianInt)) * Z r k₂ := by
        rw [Matrix.mul_apply]
        simp only [cmSignDiag, Matrix.mul_diagonal]
      have h2 : ((cmFormAdjoint s_a s_b X).conjTranspose * (-cmSignDiag s_a) *
            cmFormAdjoint s_a s_b X) k₁ k₂ =
          ∑ i : a, ((cmFormAdjoint s_a s_b X).conjTranspose k₁ i *
            (-((s_a i : ℤ) : GaussianInt))) * cmFormAdjoint s_a s_b X i k₂ := by
        rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [cmSignDiag, Matrix.mul_diagonal]
        ring
      have h3 : (Y.conjTranspose * cmSignDiag s_c * Y) k₁ k₂ =
          ∑ j : c, (Y.conjTranspose k₁ j * ((s_c j : ℤ) : GaussianInt)) * Y j k₂ := by
        rw [Matrix.mul_apply]
        simp only [cmSignDiag, Matrix.mul_diagonal]
      rw [h1, Matrix.add_apply, h2, h3, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
      simp [Z, cmSeesawReblock]
    have hfirst_simp :
        (cmFormAdjoint s_a s_b X).conjTranspose * (-cmSignDiag s_a) * cmFormAdjoint s_a s_b X =
          -(cmSignDiag s_b * (X * cmSignDiag s_a * X.conjTranspose) * cmSignDiag s_b) := by
      simp only [cmFormAdjoint, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hJaH, hJbH, Matrix.mul_neg, Matrix.neg_mul]
      congr 1
      calc cmSignDiag s_b * (X * cmSignDiag s_a) * cmSignDiag s_a *
            (cmSignDiag s_a * X.conjTranspose * cmSignDiag s_b)
          = cmSignDiag s_b * X * (cmSignDiag s_a * cmSignDiag s_a) *
              cmSignDiag s_a * X.conjTranspose * cmSignDiag s_b := by
                simp only [Matrix.mul_assoc]
        _ = cmSignDiag s_b * (X * cmSignDiag s_a * X.conjTranspose) * cmSignDiag s_b := by
              rw [hJa2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hlhs, hfirst_simp, neg_add_eq_sub]
  · intro i
    have hC_sq : ∀ r : GaussianInt, ‖((r : GaussianInt) : ℂ)‖ ^ 2 = (Zsqrtd.norm r : ℝ) := by
      intro r
      have h2 : Zsqrtd.norm r = r.re ^ 2 + r.im ^ 2 := by simp only [Zsqrtd.norm]; ring
      rw [h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
      push_cast
      ring
    have hunit_norm : ∀ u : ℤˣ, Zsqrtd.norm (((u : ℤ) : GaussianInt)) = 1 := by
      intro u
      rcases Int.units_eq_one_or u with rfl | rfl <;> decide
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hC_sq, hC_sq]
    congr 1
    have hentry : Z (Sum.inl i) k =
        ((s_a i : ℤ) : GaussianInt) * star (X k i) * ((s_b k : ℤ) : GaussianInt) := by
      change (cmFormAdjoint s_a s_b X) i k = _
      simp [cmFormAdjoint, cmSignDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [hentry, Zsqrtd.norm_mul, Zsqrtd.norm_mul, hunit_norm (s_a i), hunit_norm (s_b k),
      one_mul, mul_one]
    simp [Zsqrtd.norm]
  · intro j
    rfl

/-! ## Section 3. Shared CM Residue Gluing Across the Middle Space & Non-Factorizability -/

/-- **Shared-Residue Glued Correspondence Operator** (porting `doubleLiftGluing` from
`ResidueReblockingTensor` with zero tensor-network vocabulary):
couples a family of left edge profiles `L : ℛ → ι₁ → R` and right edge profiles `M : ℛ → ι₂ → R`
across a shared finite residue space `ℛ` (such as `ℤ[i] / (α^j) ≃ ZMod (q^j)`). -/
def cmResidueGluedMatrix {ℛ ι₁ ι₂ R : Type*} [Fintype ℛ] [CommRing R]
    (L : ℛ → ι₁ → R) (M : ℛ → ι₂ → R) : Matrix ι₁ ι₂ R :=
  ∑ y : ℛ, Matrix.of fun i j => L y i * M y j

/-- **Residue-Glued Rank Retention & Non-Factorizability Theorem**:
1. Over any commutative ring `R`, `cmResidueGluedMatrix L M` factors through the shared residue
   index space `ℛ` as `(Matrix.of fun i y => L y i) * (Matrix.of fun y j => M y j)`.
2. Over **every** field `𝔽`, whenever `L : ℛ → (ι₁ → 𝔽)` and `M : ℛ → (ι₂ → 𝔽)` are linearly
   independent, `Module.finrank 𝔽 (LinearMap.range (cmResidueGluedMatrix L M).mulVecLin) =
   Fintype.card ℛ`, and whenever `2 ≤ Fintype.card ℛ` (in particular for `ℛ = ℤ[i] / (α^j) ≃
   ZMod (q^j)` at any `q ≥ 2, j ≥ 1`), `cmResidueGluedMatrix L M` **cannot** factor as a single
   uncoupled rank-`1` product `Matrix.of (fun i j => f i * g j)`. -/
theorem cmResidueGluedMatrix_factorization_and_nonFactorizable :
    (∀ {ℛ ι₁ ι₂ R : Type} [Fintype ℛ] [CommRing R]
        (L : ℛ → ι₁ → R) (M : ℛ → ι₂ → R),
      cmResidueGluedMatrix L M =
        (Matrix.of fun i y => L y i) * (Matrix.of fun y j => M y j)) ∧
    (∀ {ℛ ι₁ ι₂ 𝔽 : Type} [Fintype ℛ] [DecidableEq ℛ]
        [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Field 𝔽]
        (L : ℛ → ι₁ → 𝔽) (M : ℛ → ι₂ → 𝔽),
      LinearIndependent 𝔽 L → LinearIndependent 𝔽 M →
      Module.finrank 𝔽 (LinearMap.range (cmResidueGluedMatrix L M).mulVecLin) =
        Fintype.card ℛ ∧
      (2 ≤ Fintype.card ℛ →
        ∀ (f : ι₁ → 𝔽) (g : ι₂ → 𝔽),
          cmResidueGluedMatrix L M ≠ Matrix.of fun i j => f i * g j)) := by
  have hfac : ∀ {ℛ ι₁ ι₂ R : Type} [Fintype ℛ] [CommRing R]
      (L : ℛ → ι₁ → R) (M : ℛ → ι₂ → R),
      cmResidueGluedMatrix L M =
        (Matrix.of fun i y => L y i) * (Matrix.of fun y j => M y j) := by
    intro ℛ ι₁ ι₂ R _ _ L M
    ext i j
    simp [cmResidueGluedMatrix, Matrix.sum_apply, Matrix.mul_apply]
  refine ⟨hfac, ?_⟩
  intro ℛ ι₁ ι₂ 𝔽 _ _ _ _ _ _ _ L M hL hM
  let L_mat : Matrix ι₁ ℛ 𝔽 := Matrix.of fun i y => L y i
  let M_mat : Matrix ℛ ι₂ 𝔽 := Matrix.of fun y j => M y j
  have hGM : cmResidueGluedMatrix L M = L_mat * M_mat := hfac L M
  -- First prove `M_mat.mulVecLin : (ι₂ → 𝔽) →ₗ[𝔽] (ℛ → 𝔽)` is surjective from `LinearIndependent 𝔽 M`
  have hM_surj : Function.Surjective M_mat.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    by_contra hne_top
    let W : Submodule 𝔽 (ℛ → 𝔽) := LinearMap.range M_mat.mulVecLin
    have hex_not : ∃ z : ℛ → 𝔽, z ∉ W := by
      by_contra hno
      push_neg at hno
      exact hne_top (Submodule.eq_top_iff'.mpr hno)
    rcases hex_not with ⟨z, hz_not⟩
    let Q := (ℛ → 𝔽) ⧸ W
    have hmk_ne0 : W.mkQ z ≠ 0 := by
      intro h0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      exact hz_not h0
    let bQ : Module.Basis (Fin (Module.finrank 𝔽 Q)) 𝔽 Q := Module.finBasis 𝔽 Q
    have hex_idx : ∃ idx : Fin (Module.finrank 𝔽 Q), bQ.repr (W.mkQ z) idx ≠ 0 := by
      by_contra hall0
      push_neg at hall0
      apply hmk_ne0
      apply bQ.repr.injective
      ext idx
      rw [map_zero, Finsupp.zero_apply]
      exact hall0 idx
    rcases hex_idx with ⟨idx, hidx_ne0⟩
    let φ : (ℛ → 𝔽) →ₗ[𝔽] 𝔽 := (bQ.coord idx).comp W.mkQ
    let c : ℛ → 𝔽 := fun y => φ (Pi.single y 1)
    have hφ_expand : ∀ w : ℛ → 𝔽, φ w = ∑ y : ℛ, c y * w y := by
      intro w
      have hw_sum : w = ∑ y : ℛ, w y • (Pi.single y 1 : ℛ → 𝔽) := by
        ext y
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      conv_lhs => rw [hw_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hc_sum0 : (∑ y : ℛ, c y • M y) = 0 := by
      ext j
      have hmem : M_mat.mulVecLin (Pi.single j 1) ∈ W := LinearMap.mem_range_self _ _
      have hφ0 : φ (M_mat.mulVecLin (Pi.single j 1)) = 0 := by
        change (bQ.coord idx) (W.mkQ (M_mat.mulVecLin (Pi.single j 1))) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hmem, map_zero]
      rw [hφ_expand] at hφ0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hφ0]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [M_mat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    have hc0 : ∀ y : ℛ, c y = 0 := Fintype.linearIndependent_iff.mp hM c hc_sum0
    have hφz0 : φ z = 0 := by
      rw [hφ_expand]
      exact Finset.sum_eq_zero fun y _ => by rw [hc0 y, zero_mul]
    exact hidx_ne0 hφz0
  have hrank :
      Module.finrank 𝔽 (LinearMap.range (cmResidueGluedMatrix L M).mulVecLin) =
        Fintype.card ℛ := by
    apply le_antisymm
    · have hle_L :
          LinearMap.range (cmResidueGluedMatrix L M).mulVecLin ≤
            LinearMap.range L_mat.mulVecLin := by
        rw [hGM, Matrix.mulVecLin_mul]
        exact LinearMap.range_comp_le_range _ _
      calc Module.finrank 𝔽 (LinearMap.range (cmResidueGluedMatrix L M).mulVecLin)
          ≤ Module.finrank 𝔽 (LinearMap.range L_mat.mulVecLin) := Submodule.finrank_mono hle_L
        _ ≤ Module.finrank 𝔽 (ℛ → 𝔽) := LinearMap.finrank_range_le L_mat.mulVecLin
        _ = Fintype.card ℛ := Module.finrank_pi 𝔽
    · let imgL : ℛ → LinearMap.range (cmResidueGluedMatrix L M).mulVecLin :=
        fun y =>
          let x_y := Classical.choose (hM_surj (Pi.single y 1))
          ⟨(cmResidueGluedMatrix L M).mulVecLin x_y, LinearMap.mem_range_self _ _⟩
      have himgL_val : ∀ y : ℛ, (imgL y).1 = L y := by
        intro y
        change (cmResidueGluedMatrix L M).mulVecLin
          (Classical.choose (hM_surj (Pi.single y 1))) = L y
        rw [hGM, Matrix.mulVecLin_mul, LinearMap.comp_apply,
          Classical.choose_spec (hM_surj (Pi.single y 1))]
        ext i
        simp only [L_mat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      have hli_img : LinearIndependent 𝔽 imgL := by
        rw [Fintype.linearIndependent_iff]
        intro a ha
        have ha_val : (∑ y : ℛ, a y • L y) = 0 := by
          have h1 : (∑ y : ℛ, a y • imgL y).1 = 0 := by rw [ha]; rfl
          have h2 : ∀ S : Finset ℛ,
              (∑ y ∈ S, a y • imgL y).1 = ∑ y ∈ S, a y • (imgL y).1 := by
            intro S
            induction S using Finset.cons_induction with
            | empty => rfl
            | cons y S _ ih =>
                rw [Finset.sum_cons, Finset.sum_cons, Submodule.coe_add, SetLike.val_smul, ih]
          rw [h2 Finset.univ] at h1
          simpa only [himgL_val] using h1
        exact Fintype.linearIndependent_iff.mp hL a ha_val
      exact hli_img.fintype_card_le_finrank
  refine ⟨hrank, ?_⟩
  intro hcard2 f g heq
  let F_col : Matrix ι₁ Unit 𝔽 := Matrix.of fun i _ => f i
  let G_row : Matrix Unit ι₂ 𝔽 := Matrix.of fun _ j => g j
  have hfg_fac : (Matrix.of fun i j => f i * g j) = F_col * G_row := by
    ext i j
    simp [F_col, G_row, Matrix.mul_apply]
  have hrank_le1 :
      Module.finrank 𝔽 (LinearMap.range (cmResidueGluedMatrix L M).mulVecLin) ≤ 1 := by
    rw [heq, hfg_fac, Matrix.mulVecLin_mul]
    calc Module.finrank 𝔽 (LinearMap.range (F_col.mulVecLin.comp G_row.mulVecLin))
        ≤ Module.finrank 𝔽 (LinearMap.range F_col.mulVecLin) :=
          Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
      _ ≤ Module.finrank 𝔽 (Unit → 𝔽) := LinearMap.finrank_range_le F_col.mulVecLin
      _ = 1 := by rw [Module.finrank_pi, Fintype.card_unit]
  omega

/-- **Cubic / Multi-Share Full Cut-Rank Across All Nonempty Proper Bipartitions**:
Over **every** finite abelian group `G` (including `G = ℤ[i] / (α^N) ≃ ZMod (q^N)`) and **every**
field `𝔽` of arbitrary characteristic, every proper nonempty share subset `S ⊂ Fin k`
(`0 < S.card`, `S.card < k`, covering all three cubic/trilinear cuts of `k = 3` shares) induces
a zero-sum share cut matrix `zeroSumShareCutMatrix G {i : Fin k // i ∈ S} {j : Fin k // j ∉ S} 𝔽`
of exact image rank `Fintype.card G`. -/
theorem threeShare_cubic_allBipartitions_full_cutRank
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    {k : ℕ} (S : Finset (Fin k)) (hS_pos : 0 < S.card) (hS_lt : S.card < k)
    (𝔽 : Type*) [Field 𝔽] :
    Module.finrank 𝔽
      (LinearMap.range
        (zeroSumShareCutMatrix G {i : Fin k // i ∈ S} {j : Fin k // j ∉ S} 𝔽).mulVecLin) =
      Fintype.card G := by
  rcases Finset.card_pos.mp hS_pos with ⟨i₀, hi₀⟩
  have hcompl_pos : 0 < (Finset.univ \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  rcases Finset.card_pos.mp hcompl_pos with ⟨j₀, hj₀⟩
  have hj₀_not : j₀ ∉ S := (Finset.mem_sdiff.mp hj₀).2
  exact zeroSumShareCutMatrix_rank_eq_card_over_any_field G ⟨i₀, hi₀⟩ ⟨j₀, hj₀_not⟩ 𝔽

/-! ## Section 4. Functorial `2m`-Step Correspondence Chains, Pair-Regrouping, & CM `CosetCut` Weighted Sums -/

/-- Functorial `k`-step linear correspondence chain `L_{k-1} ∘ ⋯ ∘ L_0 : M 0 →ₗ[R] M k`
(porting `compUpTo` from `GRHCMTensorChainReblocking` over arbitrary commutative semirings `R`). -/
def shtukaChainComp {R : Type*} [CommSemiring R]
    {M : ℕ → Type*} [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]
    (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1)) : ∀ k : ℕ, M 0 →ₗ[R] M k
  | 0 => LinearMap.id
  | k + 1 => (L k).comp (shtukaChainComp L k)

/-- Seesaw double-step `L (2 * i + 1) ∘ L (2 * i) : M (2 * i) →ₗ[R] M (2 * (i + 1))`
(porting `liftInPairs` from `GRHCMTensorChainReblocking`). -/
def shtukaPairedStep {R : Type*} [CommSemiring R]
    {M : ℕ → Type*} [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]
    (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1)) (i : ℕ) :
    M (2 * i) →ₗ[R] M (2 * (i + 1)) :=
  (L (2 * i + 1)).comp (L (2 * i))

/-- **Functorial Correspondence Chain Concatenation & `2m`-Step Seesaw Pair-Regrouping**:
Over any commutative semiring `R`:
1. Composing `k₁ + k₂` steps factors as `shtukaChainComp (shifted by k₁) k₂ ∘ shtukaChainComp L k₁`
   up to `Nat.add` cast;
2. Composing `2 * m` single steps `L_0, …, L_{2m-1}` equals composing `m` seesaw-paired double
   steps `shtukaPairedStep L i = L_{2i+1} ∘ L_{2i}` (`i < m`). -/
theorem shtukaChainComp_pairRegroup {R : Type*} [CommSemiring R]
    {M : ℕ → Type*} [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]
    (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1)) (m : ℕ) :
    shtukaChainComp (M := fun i => M (2 * i)) (shtukaPairedStep L) m =
      shtukaChainComp L (2 * m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      ext x
      change L (2 * m + 1) (L (2 * m)
        (shtukaChainComp (M := fun i => M (2 * i)) (shtukaPairedStep L) m x)) =
        L (2 * m + 1) (L (2 * m) (shtukaChainComp L (2 * m) x))
      rw [ih]

/-- **Native CM Coset Cut** (porting `CosetCut` from `GRHCMSeesawWeightedCuts`):
a finite set of cosets in `G ⧸ J` stable under `(S ⊓ A)` whose coverage multiplicities `mult t ≥ 1`
are `(S ⊓ A)`-invariant and divide powers `q^j` of the CM endomorphism norm `q = N(α)`. -/
structure CMCosetCut {G : Type*} [Group G] (S A J : Subgroup G) (q : ℕ) where
  points : Finset (G ⧸ J)
  stable : ∀ (a : S), a.1 ∈ A → ∀ t : G ⧸ J, t ∈ points ↔ (a : G) • t ∈ points
  mult : (G ⧸ J) → ℕ
  mult_pos : ∀ t ∈ points, 1 ≤ mult t
  mult_smul : ∀ (a : S), a.1 ∈ A → ∀ t : G ⧸ J, mult ((a : G) • t) = mult t
  mult_dvd_q_pow : ∀ t ∈ points, ∃ j : ℕ, mult t ∣ q ^ j

/-- **CM Coset-Cut Coprime-Prime Integrality & Archimedean `L¹` Weight Bound**:
For any `cut : CMCosetCut S A J q`:
1. At **every** rational prime `p` coprime to `q` (`Nat.Coprime p q`, covering all primes
   `p ∈ W.primes` since `p > q^u ≥ q`), every coverage denominator `cut.mult t` (`t ∈ cut.points`)
   is invertible in `ZMod p` and has an explicit `ℤ[i]` inverse modulo `(p : GaussianInt)`
   (zero `p`-adic denominator loss);
2. Every weight `(cut.mult t : ℝ)⁻¹` lies in `(0, 1]`, and
   `∑ t ∈ cut.points, (cut.mult t : ℝ)⁻¹ ≤ (cut.points.card : ℝ)`. -/
theorem cmCosetCut_mult_isUnit_mod_prime_and_arch_bound
    {G : Type*} [Group G] {S A J : Subgroup G} {q : ℕ} (cut : CMCosetCut S A J q) :
    (∀ {p : ℕ}, Nat.Coprime p q → ∀ t ∈ cut.points,
      IsUnit ((cut.mult t : ZMod p)) ∧
      ∃ inv_p : GaussianInt, (p : GaussianInt) ∣ inv_p * (cut.mult t : GaussianInt) - 1) ∧
    (∀ t ∈ cut.points, 0 < ((cut.mult t : ℝ))⁻¹ ∧ ((cut.mult t : ℝ))⁻¹ ≤ 1) ∧
    (∑ t ∈ cut.points, ((cut.mult t : ℝ))⁻¹) ≤ (cut.points.card : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hcop_pq t ht
    rcases cut.mult_dvd_q_pow t ht with ⟨j, hmult_dvd⟩
    have hcop_qj : Nat.Coprime p (q ^ j) := hcop_pq.pow_right j
    have hcop_pm : Nat.Coprime p (cut.mult t) := hcop_qj.coprime_dvd_right hmult_dvd
    have hunit_zmod : IsUnit ((cut.mult t : ZMod p)) :=
      (ZMod.isUnit_iff_coprime (cut.mult t) p).mpr hcop_pm.symm
    let u_bez : ℤ := Int.gcdA (cut.mult t : ℤ) (p : ℤ)
    let v_bez : ℤ := Int.gcdB (cut.mult t : ℤ) (p : ℤ)
    have hgcd1 : Int.gcd (cut.mult t : ℤ) (p : ℤ) = 1 := by
      simpa [Int.gcd_natCast_natCast, Nat.gcd_comm] using hcop_pm
    have hbez : (cut.mult t : ℤ) * u_bez + (p : ℤ) * v_bez = 1 := by
      have h1 := Int.gcd_eq_gcd_ab (cut.mult t : ℤ) (p : ℤ)
      rw [hgcd1, Nat.cast_one] at h1
      linarith
    refine ⟨hunit_zmod, (u_bez : GaussianInt), ⟨-(v_bez : GaussianInt), ?_⟩⟩
    have hcast := congrArg (Int.cast : ℤ → GaussianInt) hbez
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at hcast
    linear_combination hcast
  · intro t ht
    have hm1 : (1 : ℝ) ≤ (cut.mult t : ℝ) := by exact_mod_cast cut.mult_pos t ht
    have hm_pos : (0 : ℝ) < (cut.mult t : ℝ) := lt_of_lt_of_le zero_lt_one hm1
    exact ⟨inv_pos.mpr hm_pos, inv_le_one_of_one_le₀ hm1⟩
  · calc (∑ t ∈ cut.points, ((cut.mult t : ℝ))⁻¹)
        ≤ ∑ _t ∈ cut.points, (1 : ℝ) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hm1 : (1 : ℝ) ≤ (cut.mult t : ℝ) := by exact_mod_cast cut.mult_pos t ht
          exact inv_le_one_of_one_le₀ hm1
      _ = (cut.points.card : ℝ) := by simp

/-- Stage-`j` coset-cut weighted update `sumAt` over an arbitrary `ℂ`-module `M`. -/
def cmWeightedCutSumAt {G : ℕ → Type*} [∀ i, Group (G i)]
    {S A J : ∀ i, Subgroup (G i)} {q : ℕ}
    (cuts : ∀ i, CMCosetCut (S i) (A i) (J i) q)
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (j : ℕ) (f : (∀ i, G i ⧸ J i) → M) (c : ∀ i, G i ⧸ J i) : M :=
  ∑ x ∈ (cuts j).points,
    (((cuts j).mult x : ℂ))⁻¹ • f (Function.update c j x)

/-- Iterated `k`-stage coset-cut weighted chain `weightedSum` over an arbitrary `ℂ`-module `M`
(porting `CosetCut.weightedSum` from `GRHCMSeesawWeightedCuts`). -/
def cmWeightedCutChain {G : ℕ → Type*} [∀ i, Group (G i)]
    {S A J : ∀ i, Subgroup (G i)} {q : ℕ}
    (cuts : ∀ i, CMCosetCut (S i) (A i) (J i) q)
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : (∀ i, G i ⧸ J i) → M) : ℕ → M
  | 0 => f fun _ => ⟦1⟧
  | k + 1 => cmWeightedCutChain cuts (cmWeightedCutSumAt cuts k f) k

/-- `ℂ`-linear maps commute identically with `cmWeightedCutChain`. -/
theorem map_cmWeightedCutChain {G : ℕ → Type*} [∀ i, Group (G i)]
    {S A J : ∀ i, Subgroup (G i)} {q : ℕ}
    (cuts : ∀ i, CMCosetCut (S i) (A i) (J i) q)
    {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
    (L : M →ₗ[ℂ] M') (k : ℕ) (f : (∀ i, G i ⧸ J i) → M) :
    L (cmWeightedCutChain cuts f k) = cmWeightedCutChain cuts (L ∘ f) k := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
      simp only [cmWeightedCutChain, ih]
      congr 1
      funext c
      simp [cmWeightedCutSumAt, map_sum, map_smul]

/-- **Joint Cut-Subgroup Equivariance & Fixed-Point Theorem for `cmWeightedCutChain`**
(porting `CosetCut.weightedSum_comp_smul` and `fixed_weightedSum_of_equivariant`):
If `h : ∀ i, S i` satisfies `(h i : G i) ∈ A i` for `i < k` and `h i = 1` for `k ≤ i`, then
`cmWeightedCutChain` is invariant under joint translation `c ↦ (fun i => (h i : G i) • c i)`,
and any linear endomorphism `L : M →ₗ[ℂ] M` intertwining `L (f c) = f (fun i => (h i : G i) • c i)`
fixes `cmWeightedCutChain cuts f k`. -/
theorem cmWeightedCutChain_fixed_of_equivariant {G : ℕ → Type*} [∀ i, Group (G i)]
    {S A J : ∀ i, Subgroup (G i)} {q : ℕ}
    (cuts : ∀ i, CMCosetCut (S i) (A i) (J i) q)
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (k : ℕ) (f : (∀ i, G i ⧸ J i) → M)
    (h : ∀ i, S i) (hl : ∀ i < k, (h i).1 ∈ A i) (hh : ∀ i, k ≤ i → h i = 1) :
    cmWeightedCutChain cuts (fun c => f fun i => (h i : G i) • c i) k =
      cmWeightedCutChain cuts f k ∧
    (∀ L : M →ₗ[ℂ] M,
      (∀ c, L (f c) = f fun i => (h i : G i) • c i) →
      L (cmWeightedCutChain cuts f k) = cmWeightedCutChain cuts f k) := by
  have hsumAt_smul : ∀ {m : ℕ} (g : (∀ i, G i ⧸ J i) → M) (h' : ∀ i, S i),
      (h' m).1 ∈ A m → ∀ c,
      cmWeightedCutSumAt cuts m (fun c' => g fun i => (h' i : G i) • c' i) c =
        cmWeightedCutSumAt cuts m g (fun i => ((Function.update h' m 1 i : S i) : G i) • c i) := by
    intro m g h' hmA c
    dsimp [cmWeightedCutSumAt]
    let perm : (G m ⧸ J m) ≃ (G m ⧸ J m) := MulAction.toPerm (h' m : G m)
    refine Finset.sum_equiv perm (fun x => (cuts m).stable (h' m) hmA x) (fun x _ => ?_)
    have hupd :
        (fun i => (h' i : G i) • Function.update c m x i) =
          Function.update (fun i => ((Function.update h' m 1 i : S i) : G i) • c i)
            m ((h' m : G m) • x) := by
      funext i
      by_cases him : i = m
      · subst him; simp
      · simp [him]
    change (((cuts m).mult x : ℂ))⁻¹ • g (fun i => (h' i : G i) • Function.update c m x i) =
      (((cuts m).mult ((h' m : G m) • x) : ℂ))⁻¹ •
        g (Function.update (fun i => ((Function.update h' m 1 i : S i) : G i) • c i)
            m ((h' m : G m) • x))
    rw [(cuts m).mult_smul (h' m) hmA x, hupd]
  have hinv : ∀ (n : ℕ) (g : (∀ i, G i ⧸ J i) → M) (h' : ∀ i, S i),
      (∀ i < n, (h' i).1 ∈ A i) → (∀ i, n ≤ i → h' i = 1) →
      cmWeightedCutChain cuts (fun c => g fun i => (h' i : G i) • c i) n =
        cmWeightedCutChain cuts g n := by
    intro n
    induction n with
    | zero =>
        intro g h' _ hh0
        dsimp [cmWeightedCutChain]
        congr 1; funext i
        rw [hh0 i (Nat.zero_le i)]
        simp
    | succ n ih =>
        intro g h' hln hhn
        rw [cmWeightedCutChain, cmWeightedCutChain]
        have hstep :
            cmWeightedCutSumAt cuts n (fun c' => g fun i => (h' i : G i) • c' i) =
              fun c => cmWeightedCutSumAt cuts n g
                (fun i => ((Function.update h' n 1 i : S i) : G i) • c i) :=
          funext (hsumAt_smul g h' (hln n (Nat.lt_succ_self n)))
        rw [hstep]
        refine ih (cmWeightedCutSumAt cuts n g) (Function.update h' n 1) ?_ ?_
        · intro i hi
          have hne : i ≠ n := hi.ne
          simpa [hne] using hln i (Nat.lt_succ_of_lt hi)
        · intro i hi
          rcases eq_or_lt_of_le hi with rfl | hlt
          · simp
          · have hne : i ≠ n := hlt.ne'
            simpa [hne] using hhn i hlt
  have hmain := hinv k f h hl hh
  refine ⟨hmain, ?_⟩
  intro L hL
  rw [map_cmWeightedCutChain]
  have hcomp : L ∘ f = fun c => f fun i => (h i : G i) • c i := funext hL
  rw [hcomp, hmain]

/-- **Archimedean Norm Bound Across a `k`-Stage CM Coset-Cut Chain**:
Over any normed `ℂ`-space `M`, if `‖f c‖ ≤ B` (`0 ≤ B`) for all coset tuples `c`, then
`‖cmWeightedCutChain cuts f k‖ ≤ (∏ i ∈ Finset.range k, ((cuts i).points.card : ℝ)) * B`. -/
theorem cmWeightedCutChain_norm_le {G : ℕ → Type*} [∀ i, Group (G i)]
    {S A J : ∀ i, Subgroup (G i)} {q : ℕ}
    (cuts : ∀ i, CMCosetCut (S i) (A i) (J i) q)
    {M : Type*} [SeminormedAddCommGroup M] [NormedSpace ℂ M]
    (k : ℕ) (f : (∀ i, G i ⧸ J i) → M) {B : ℝ} (hB_nn : 0 ≤ B)
    (hf : ∀ c, ‖f c‖ ≤ B) :
    ‖cmWeightedCutChain cuts f k‖ ≤
      (∏ i ∈ Finset.range k, ((cuts i).points.card : ℝ)) * B := by
  induction k generalizing f B with
  | zero =>
      simpa [cmWeightedCutChain] using hf _
  | succ k ih =>
      rw [cmWeightedCutChain]
      have hsum_bound : ∀ c,
          ‖cmWeightedCutSumAt cuts k f c‖ ≤ ((cuts k).points.card : ℝ) * B := by
        intro c
        calc ‖cmWeightedCutSumAt cuts k f c‖
            ≤ ∑ x ∈ (cuts k).points,
                ‖(((cuts k).mult x : ℂ))⁻¹ • f (Function.update c k x)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _x ∈ (cuts k).points, (1 : ℝ) * B := by
              refine Finset.sum_le_sum fun x hx => ?_
              rw [norm_smul, norm_inv, Complex.norm_natCast]
              have hm1 : (1 : ℝ) ≤ ((cuts k).mult x : ℝ) := by
                exact_mod_cast (cuts k).mult_pos x hx
              exact mul_le_mul (inv_le_one_of_one_le₀ hm1) (hf _) (norm_nonneg _) zero_le_one
          _ = ((cuts k).points.card : ℝ) * B := by simp
      have hcard_nn : 0 ≤ ((cuts k).points.card : ℝ) * B :=
        mul_nonneg (Nat.cast_nonneg _) hB_nn
      calc ‖cmWeightedCutChain cuts (cmWeightedCutSumAt cuts k f) k‖
          ≤ (∏ i ∈ Finset.range k, ((cuts i).points.card : ℝ)) *
              (((cuts k).points.card : ℝ) * B) :=
            ih (cmWeightedCutSumAt cuts k f) hcard_nn hsum_bound
        _ = (∏ i ∈ Finset.range (k + 1), ((cuts i).points.card : ℝ)) * B := by
            rw [Finset.prod_range_succ, mul_assoc]

/-- Canonical inhabited `CMCosetCut` of exact cardinality `q ^ j` on the multiplicative group
`Multiplicative (ZMod (q ^ j))` underlying the CM residue tower `ℤ[i] / (α^j) ≃+* ZMod (q^j)`. -/
def canonicalCMResidueTowerCut (q j : ℕ) [NeZero (q ^ j)] :
    CMCosetCut (⊤ : Subgroup (Multiplicative (ZMod (q ^ j))))
      (⊤ : Subgroup (Multiplicative (ZMod (q ^ j))))
      (⊥ : Subgroup (Multiplicative (ZMod (q ^ j)))) q :=
  letI : Fintype (Multiplicative (ZMod (q ^ j)) ⧸
      (⊥ : Subgroup (Multiplicative (ZMod (q ^ j))))) :=
    Fintype.ofEquiv (Multiplicative (ZMod (q ^ j)))
      QuotientGroup.quotientBot.toEquiv.symm
  { points := Finset.univ
    stable := fun _ _ _ => by simp
    mult := fun _ => 1
    mult_pos := fun _ _ => le_rfl
    mult_smul := fun _ _ _ => rfl
    mult_dvd_q_pow := fun _ _ => ⟨0, by simp⟩ }

/-- The canonical CM residue-tower coset cut at height `j` has exact cardinality `q ^ j`. -/
theorem canonicalCMResidueTowerCut_card (q j : ℕ) (hq : 1 ≤ q) :
    letI : NeZero (q ^ j) := ⟨(pow_pos (lt_of_lt_of_le Nat.zero_lt_one hq) j).ne'⟩
    (canonicalCMResidueTowerCut q j).points.card = q ^ j := by
  have hpos : 0 < q ^ j := pow_pos (lt_of_lt_of_le Nat.zero_lt_one hq) j
  letI : NeZero (q ^ j) := ⟨hpos.ne'⟩
  letI instF : Fintype (Multiplicative (ZMod (q ^ j)) ⧸
      (⊥ : Subgroup (Multiplicative (ZMod (q ^ j))))) :=
    Fintype.ofEquiv (Multiplicative (ZMod (q ^ j)))
      QuotientGroup.quotientBot.toEquiv.symm
  change (@Finset.univ (Multiplicative (ZMod (q ^ j)) ⧸
      (⊥ : Subgroup (Multiplicative (ZMod (q ^ j))))) instF).card = q ^ j
  rw [Finset.card_univ, Fintype.card_congr QuotientGroup.quotientBot.toEquiv,
    Fintype.card_congr Multiplicative.toAdd, ZMod.card]

/-! ## Section 5. Seesaw-Reblocked `ℤ[i]` Operator Producer, Worked `(q = 5, p = 13)` Benchmark, & Seesaw-Chain RH Reducers -/

/-- **Explicit Worked `2`-Step Seesaw-Reblocked `ℤ[i]` Benchmark (`α = 2 + i`, `q = 5`, `p = 13`)**:
For the two-step Gaussian-integer correspondence `X : Fin 2 → Fin 1` (`X = ![![1], ![1]]`) and
`Y : Fin 1 → Fin 2` (`Y = ![![1, 1 + 13]]`) reblocked via `Z = cmSeesawReblock 1 1 X Y` across the
middle space `Fin 2`:
1. Every entry of `Z` is coprime to `p = 13` (`¬((13 : GaussianInt) ∣ Z r k)`);
2. Reindexing rows `(Fin 2 ≃ Fin 1 ⊕ Fin 1)`, `Z_sub` has `det Z_sub = 13`, whose reduction modulo
   the split CM prime `α₅ = 2 + i` (`N(2 + i) = 5`) is nonzero in `ℤ[i] / (2 + i) ≃ 𝔽_5`;
3. The unimodular detector `L₁₃ = ![![1, 0], ![-1, 1]]` (`det L₁₃ = 1`) diagonalizes mod-`13`
   row divisibility (`L₁₃ * Z_sub = ![![1, 1], ![0, 13]]`), exposing `v_13(|N(det Z_sub)|) = 2`. -/
theorem explicit_twoStep_cmSeesawReblock_benchmark :
    let α₅ : GaussianInt := ⟨2, 1⟩
    let s₁ : Fin 1 → ℤˣ := fun _ => 1
    let s₂ : Fin 2 → ℤˣ := fun _ => 1
    let X : Matrix (Fin 2) (Fin 1) GaussianInt := Matrix.of fun _ _ => 1
    let Y : Matrix (Fin 1) (Fin 2) GaussianInt := ![![1, (14 : GaussianInt)]]
    let Z := cmSeesawReblock s₁ s₂ X Y
    let rEmb : Fin 2 → Fin 1 ⊕ Fin 1 := ![Sum.inl 0, Sum.inr 0]
    let Z_sub : Matrix (Fin 2) (Fin 2) GaussianInt := Z.submatrix rEmb id
    let L₁₃ : Matrix (Fin 2) (Fin 2) GaussianInt := ![![1, 0], ![-1, 1]]
    Zsqrtd.norm α₅ = 5 ∧
      (∀ r : Fin 1 ⊕ Fin 1, ∀ k : Fin 2, ¬((13 : GaussianInt) ∣ Z r k)) ∧
      ((Z_sub.map (Ideal.Quotient.mk (Ideal.span ({α₅} : Set GaussianInt)))).det ≠ 0) ∧
      L₁₃.det = 1 ∧
      L₁₃ * Z_sub = ![![1, 1], ![0, (13 : GaussianInt)]] ∧
      padicValNat 13 (Zsqrtd.norm Z_sub.det).natAbs = 2 := by
  intro α₅ s₁ s₂ X Y Z rEmb Z_sub L₁₃
  have hnorm_α5 : Zsqrtd.norm α₅ = 5 := by decide
  have hZ_sub_eq : Z_sub = ![![1, 1], ![1, (14 : GaussianInt)]] := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Z_sub, Z, rEmb, cmSeesawReblock, cmFormAdjoint, cmSignDiag, X, Y,
        Matrix.mul_apply] <;> decide
  have h13_prime : Nat.Prime 13 := by decide
  rcases unit_entry_congruent_matrix_adelic_gap 13 5 h13_prime (by decide) with
    ⟨hnot_dvd_U, hL_det, _, _, hp_val, _⟩
  have hU_eq : (![![1, 1], ![1, 1 + (13 : GaussianInt)]] :
      Matrix (Fin 2) (Fin 2) GaussianInt) = Z_sub := by
    rw [hZ_sub_eq]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hnot_dvd_Z : ∀ r : Fin 1 ⊕ Fin 1, ∀ k : Fin 2, ¬((13 : GaussianInt) ∣ Z r k) := by
    intro r k
    cases r with
    | inl i =>
        rw [Subsingleton.elim i 0]
        have h0 : Z (Sum.inl 0) k = Z_sub 0 k := rfl
        rw [h0, ← hU_eq]
        exact hnot_dvd_U 0 k
    | inr j =>
        rw [Subsingleton.elim j 0]
        have h1 : Z (Sum.inr 0) k = Z_sub 1 k := rfl
        rw [h1, ← hU_eq]
        exact hnot_dvd_U 1 k
  have hZ_det : Z_sub.det = (13 : GaussianInt) := by
    rw [hZ_sub_eq]
    simp [Matrix.det_fin_two]
    decide
  have hmod_ne0 :
      (Z_sub.map (Ideal.Quotient.mk (Ideal.span ({α₅} : Set GaussianInt)))).det ≠ 0 := by
    let mkQ := Ideal.Quotient.mk (Ideal.span ({α₅} : Set GaussianInt))
    change (Z_sub.map mkQ).det ≠ 0
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det mkQ Z_sub, hZ_det]
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    have hdvd5 : ((5 ^ 1 : ℕ) : ℤ) ∣ (13 : ℤ) :=
      (intCast_mem_cmPrimePowIdeal_iff (by decide : Nat.Prime 5) (by decide) hnorm_α5 1 13).mp
        (by simpa using h0)
    norm_num at hdvd5
  have hLZ : L₁₃ * Z_sub = ![![1, 1], ![0, (13 : GaussianInt)]] := by
    rw [hZ_sub_eq]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      (ext <;> norm_num [L₁₃, Matrix.mul_apply, Fin.sum_univ_two])
  have hp_val_Z : padicValNat 13 (Zsqrtd.norm Z_sub.det).natAbs = 2 := by
    simpa only [hU_eq] using hp_val
  exact ⟨hnorm_α5, hnot_dvd_Z, hmod_ne0, hL_det, hLZ, hp_val_Z⟩

/-- **Seesaw-Reblocked `ℤ[i]` Chain Witness on a Pure Split-Prime CM Shell `(W, u)`**:
Packages a seesaw-reblocked pair `(X, Y)` over `ℤ[i]` (`Z = cmSeesawReblock s_left s_mid X Y`)
whose column `ℓ²`-norms on `X` and row `ℓ²`-norms on `Y` are bounded by `H_row`, whose `r × r`
minor `Z.submatrix rIdx cIdx` is nonsingular in `ℤ[i] / (W.α) ≃ 𝔽_q`, and whose coprime-to-`p`
row detectors `L_det p` expose cumulative Frobenius slope `E_min p / r` matching multiplicity
`m = W.q^u` up to `slope_deficit`. -/
structure CMSeesawReblockedChainWitness (W : ScaleCalibratedCMShtukaWindow) (u : ℕ) where
  d_left : ℕ
  d_mid : ℕ
  d_right : ℕ
  s_left : Fin d_left → ℤˣ
  s_mid : Fin d_mid → ℤˣ
  X_left : Matrix (Fin d_mid) (Fin d_left) GaussianInt
  Y_right : Matrix (Fin d_right) (Fin d_mid) GaussianInt
  r_rank : ℕ
  r_rank_pos : 1 ≤ r_rank
  rIdx : Fin r_rank → Fin d_left ⊕ Fin d_right
  cIdx : Fin r_rank → Fin d_mid
  mod_alpha_det_ne_zero :
    (((cmSeesawReblock s_left s_mid X_left Y_right).submatrix rIdx cIdx).map
      (Ideal.Quotient.mk (Ideal.span ({W.cmEndo} : Set GaussianInt)))).det ≠ 0
  L_det : ℕ → Matrix (Fin d_left ⊕ Fin d_right) (Fin d_left ⊕ Fin d_right) GaussianInt
  e_exp : ℕ → (Fin d_left ⊕ Fin d_right) → ℕ
  E_min : ℕ → ℕ
  coprime_L : ∀ p ∈ W.primes, Nat.Coprime p (Zsqrtd.norm (L_det p).det).natAbs
  detect_dvd :
    ∀ p ∈ W.primes, ∀ a : Fin d_left ⊕ Fin d_right, ∀ b : Fin d_mid,
      (p : GaussianInt) ^ (e_exp p a) ∣
        ((L_det p) * cmSeesawReblock s_left s_mid X_left Y_right) a b
  min_subset_sum :
    ∀ p ∈ W.primes, ∀ J : Finset (Fin d_left ⊕ Fin d_right), J.card = r_rank →
      E_min p ≤ ∑ a ∈ J, e_exp p a
  H_row : ℝ
  H_row_pos : 0 < H_row
  col_X_norm_le :
    ∀ i : Fin d_left,
      (∑ k : Fin d_mid, ‖((X_left k i : GaussianInt) : ℂ)‖ ^ 2) ≤ H_row ^ 2
  row_Y_norm_le :
    ∀ j : Fin d_right,
      (∑ k : Fin d_mid, ‖((Y_right j k : GaussianInt) : ℂ)‖ ^ 2) ≤ H_row ^ 2
  slope_deficit : ℝ
  deficit_nonneg : 0 ≤ slope_deficit
  slope_lower :
    ((W.q ^ u : ℕ) : ℝ) * (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) -
        slope_deficit ≤
      ∑ p ∈ W.primes, ((E_min p : ℝ) / (r_rank : ℝ)) * Real.log (p : ℝ)
  arch_overhead : ℝ
  overhead_nonneg : 0 ≤ arch_overhead
  row_height_budget :
    Real.log H_row ≤ ((W.q ^ u : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2) + arch_overhead

/-- Total per-rank loss `slope_deficit + arch_overhead` of a `CMSeesawReblockedChainWitness`. -/
def CMSeesawReblockedChainWitness.totalOverhead
    {W : ScaleCalibratedCMShtukaWindow} {u : ℕ} (S_w : CMSeesawReblockedChainWitness W u) : ℝ :=
  S_w.slope_deficit + S_w.arch_overhead

/-- **Seesaw-Reblocked Chain Arakelov Minor & Margin Bound**:
Combining `cmSeesawReblock_intertwines_and_gram_blocks` (which converts column `ℓ²`-norms of `X`
and row `ℓ²`-norms of `Y` into row `ℓ²`-norms of `Z = cmSeesawReblock X Y`) with
`rectangular_arakelov_minor_slope_bound` proves that every `S_w : CMSeesawReblockedChainWitness W u`
certifies `¬(W.α ∣ Δ)`, `Δ ≠ 0`, and `((W.q ^ u : ℕ) : ℝ) * W.margin ≤ S_w.totalOverhead`. -/
theorem cmSeesawReblockedChain_margin_bound
    {W : ScaleCalibratedCMShtukaWindow} {u : ℕ} (S_w : CMSeesawReblockedChainWitness W u) :
    let Z := cmSeesawReblock S_w.s_left S_w.s_mid S_w.X_left S_w.Y_right
    let Δ : GaussianInt := (Z.submatrix S_w.rIdx S_w.cIdx).det
    ¬(W.cmEndo ∣ Δ) ∧ Δ ≠ 0 ∧
      ((W.q ^ u : ℕ) : ℝ) * W.margin ≤ S_w.totalOverhead := by
  intro Z Δ
  rcases (cmSeesawReblock_intertwines_and_gram_blocks
    S_w.s_left S_w.s_mid (fun _ : Fin S_w.d_right => 1) S_w.X_left S_w.Y_right).2.2.2 with
    ⟨hnorm_inl, hnorm_inr⟩
  -- Check row `ℓ²`-norm bound on `Z.submatrix rIdx cIdx` via subset sum over `Finset.image cIdx`
  -- Wait: note `cIdx : Fin r_rank → Fin d_mid` need not even be assumed separately injective here
  -- because `det (Z.submatrix rIdx cIdx) ≠ 0` forces `Function.Injective cIdx`!
  have hcIdx_inj : Function.Injective S_w.cIdx := by
    by_contra hnot_inj
    simp only [Function.Injective, not_forall] at hnot_inj
    rcases hnot_inj with ⟨v₁, v₂, hv_eq, hv_ne⟩
    apply S_w.mod_alpha_det_ne_zero
    refine Matrix.det_zero_of_column_eq hv_ne ?_
    intro u_r
    simp [hv_eq]
  have hrow_Z_sub : ∀ u_r : Fin S_w.r_rank,
      (∑ v : Fin S_w.r_rank,
        ‖((Z (S_w.rIdx u_r) (S_w.cIdx v) : GaussianInt) : ℂ)‖ ^ 2) ≤ S_w.H_row ^ 2 := by
    intro u_r
    have hsub_sum :
        (∑ v : Fin S_w.r_rank,
          ‖((Z (S_w.rIdx u_r) (S_w.cIdx v) : GaussianInt) : ℂ)‖ ^ 2) ≤
        ∑ k : Fin S_w.d_mid, ‖((Z (S_w.rIdx u_r) k : GaussianInt) : ℂ)‖ ^ 2 := by
      rw [← Finset.sum_image (f := fun k : Fin S_w.d_mid =>
        ‖((Z (S_w.rIdx u_r) k : GaussianInt) : ℂ)‖ ^ 2) (fun _ _ _ _ h => hcIdx_inj h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    cases h_r : S_w.rIdx u_r with
    | inl i =>
        rw [h_r] at hsub_sum
        exact hsub_sum.trans ((hnorm_inl i).le.trans (S_w.col_X_norm_le i))
    | inr j =>
        rw [h_r] at hsub_sum
        exact hsub_sum.trans ((hnorm_inr j).le.trans (S_w.row_Y_norm_le j))
  -- Apply our rectangular Bost–Arakelov minor slope bound across `(Fin d_left ⊕ Fin d_right)`
  have e_fin : (Fin S_w.d_left ⊕ Fin S_w.d_right) ≃ Fin (S_w.d_left + S_w.d_right) :=
    finSumFinEquiv
  let Z_fin : Matrix (Fin (S_w.d_left + S_w.d_right)) (Fin S_w.d_mid) GaussianInt :=
    Z.submatrix e_fin.symm id
  let rIdx_fin : Fin S_w.r_rank → Fin (S_w.d_left + S_w.d_right) := e_fin ∘ S_w.rIdx
  let L_fin : ℕ → Matrix (Fin (S_w.d_left + S_w.d_right))
      (Fin (S_w.d_left + S_w.d_right)) GaussianInt :=
    fun p => Matrix.reindex e_fin e_fin (S_w.L_det p)
  let e_exp_fin : ℕ → Fin (S_w.d_left + S_w.d_right) → ℕ :=
    fun p a => S_w.e_exp p (e_fin.symm a)
  have hsub_eq : Z_fin.submatrix rIdx_fin S_w.cIdx = Z.submatrix S_w.rIdx S_w.cIdx := by
    apply Matrix.ext; intro u_r v_r
    simp [Z_fin, rIdx_fin]
  have hL_det_eq : ∀ p, (L_fin p).det = (S_w.L_det p).det := by
    intro p
    exact Matrix.det_reindex_self e_fin (S_w.L_det p)
  have hLZ_entry : ∀ p a b,
      ((L_fin p) * Z_fin) a b = ((S_w.L_det p) * Z) (e_fin.symm a) b := by
    intro p a b
    simp only [L_fin, Z_fin, Matrix.reindex_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    exact e_fin.symm.sum_comp (fun x => S_w.L_det p (e_fin.symm a) x * Z x b)
  have hprimes : ∀ p ∈ W.primes, Nat.Prime p := fun p hp => (W.primes_split_gt p hp).1
  have hmod_fin :
      ((Z_fin.submatrix rIdx_fin S_w.cIdx).map
        (Ideal.Quotient.mk (Ideal.span ({W.cmEndo} : Set GaussianInt)))).det ≠ 0 := by
    rw [hsub_eq]
    exact S_w.mod_alpha_det_ne_zero
  have hcop_fin : ∀ p ∈ W.primes, Nat.Coprime p (Zsqrtd.norm (L_fin p).det).natAbs := by
    intro p hp; rw [hL_det_eq p]; exact S_w.coprime_L p hp
  have hdet_fin : ∀ p ∈ W.primes, ∀ a b,
      (p : GaussianInt) ^ (e_exp_fin p a) ∣ ((L_fin p) * Z_fin) a b := by
    intro p hp a b; rw [hLZ_entry]; exact S_w.detect_dvd p hp (e_fin.symm a) b
  have hmin_fin : ∀ p ∈ W.primes, ∀ J : Finset (Fin (S_w.d_left + S_w.d_right)),
      J.card = S_w.r_rank → S_w.E_min p ≤ ∑ a ∈ J, e_exp_fin p a := by
    intro p hp J hJ
    let J_sum : Finset (Fin S_w.d_left ⊕ Fin S_w.d_right) := J.map e_fin.symm.toEmbedding
    have hcard_sum : J_sum.card = S_w.r_rank := by rw [Finset.card_map, hJ]
    have hsum_eq : (∑ a ∈ J_sum, S_w.e_exp p a) = ∑ a ∈ J, e_exp_fin p a := by
      simp [J_sum, e_exp_fin]
    rw [← hsum_eq]
    exact S_w.min_subset_sum p hp J_sum hcard_sum
  have hrow_fin : ∀ u_r : Fin S_w.r_rank,
      (∑ v : Fin S_w.r_rank,
        ‖((Z_fin (rIdx_fin u_r) (S_w.cIdx v) : GaussianInt) : ℂ)‖ ^ 2) ≤ S_w.H_row ^ 2 := by
    intro u_r
    have heq_row : ∀ v, Z_fin (rIdx_fin u_r) (S_w.cIdx v) = Z (S_w.rIdx u_r) (S_w.cIdx v) := by
      intro v; simp [Z_fin, rIdx_fin]
    simp_rw [heq_row]
    exact hrow_Z_sub u_r
  have hrect := rectangular_arakelov_minor_slope_bound S_w.r_rank_pos Z_fin rIdx_fin S_w.cIdx
    hmod_fin W.primes hprimes L_fin e_exp_fin S_w.E_min hcop_fin hdet_fin hmin_fin
    S_w.H_row_pos hrow_fin
  have hnot_α : ¬(W.cmEndo ∣ Δ) := by
    have h1 : ¬(W.cmEndo ∣ (Z_fin.submatrix rIdx_fin S_w.cIdx).det) := hrect.1
    simpa only [hsub_eq] using h1
  have hΔ_ne0 : Δ ≠ 0 := by
    have h1 : (Z_fin.submatrix rIdx_fin S_w.cIdx).det ≠ 0 := hrect.2.1
    simpa only [hsub_eq] using h1
  have hminor_slope :
      ∑ p ∈ W.primes, ((S_w.E_min p : ℝ) / (S_w.r_rank : ℝ)) * Real.log (p : ℝ) ≤
        Real.log S_w.H_row :=
    hrect.2.2.1.trans hrect.2.2.2
  have hslope_le :
      ((W.q ^ u : ℕ) : ℝ) * (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) -
          S_w.slope_deficit ≤
        ((W.q ^ u : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2) + S_w.arch_overhead :=
    S_w.slope_lower.trans (hminor_slope.trans S_w.row_height_budget)
  have hdwork_mul :
      ((W.q ^ u : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2 + W.margin) ≤
        ((W.q ^ u : ℕ) : ℝ) * (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) :=
    mul_le_mul_of_nonneg_left W.dworkWeightedSum_ge (Nat.cast_nonneg _)
  refine ⟨hnot_α, hΔ_ne0, ?_⟩
  dsimp [CMSeesawReblockedChainWitness.totalOverhead]
  linarith

/-- **Single-Hypothesis Seesaw-Reblocked Chain Reducer for Coupled `ζ`-RH ∧ `β`-GRH**:
Combines our unconditionally proved Input 1 (`not_RH_forces_asymptotic_splitPrime_cmShell_family`)
with `cmSeesawReblockedChain_margin_bound`. -/
theorem single_hypothesis_cmSeesawChain_implies_RH_and_betaGRH
    (h_seesaw :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ : ℕ) (B₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ S_w : CMSeesawReblockedChainWitness W u, S_w.totalOverhead ≤ B₀) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH := by
  by_contra hnot
  rcases not_RH_forces_asymptotic_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_seesaw hε_pos hε_lt with ⟨q₀, B₀, hsw⟩
  let R₀ : ℝ := max B₀ 0 + 1
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, hscale, hlt_p, hsurplus⟩
  rcases hsw W u hu hq hscale hlt_p with ⟨S_w, hSw_le⟩
  have hmargin := (cmSeesawReblockedChain_margin_bound S_w).2.2
  have hlt : S_w.totalOverhead < R₀ := by
    have h1 : S_w.totalOverhead ≤ max B₀ 0 := hSw_le.trans (le_max_left B₀ 0)
    dsimp [R₀]; linarith
  linarith

/-- **Single-Hypothesis Seesaw-Reblocked Chain Reducer for Standalone `IntrinsicBetaCompletedRH` (`β`-GRH)**. -/
theorem single_hypothesis_cmSeesawChain_implies_standalone_betaGRH
    (h_seesaw :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ : ℕ) (B₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ S_w : CMSeesawReblockedChainWitness W u, S_w.totalOverhead ≤ B₀) :
    IntrinsicBetaCompletedRH := by
  by_contra hnot
  rcases not_betaGRH_forces_asymptotic_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_seesaw hε_pos hε_lt with ⟨q₀, B₀, hsw⟩
  let R₀ : ℝ := max B₀ 0 + 1
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, hscale, hlt_p, hsurplus⟩
  rcases hsw W u hu hq hscale hlt_p with ⟨S_w, hSw_le⟩
  have hmargin := (cmSeesawReblockedChain_margin_bound S_w).2.2
  have hlt : S_w.totalOverhead < R₀ := by
    have h1 : S_w.totalOverhead ≤ max B₀ 0 := hSw_le.trans (le_max_left B₀ 0)
    dsimp [R₀]; linarith
  linarith

/-- **Single-Hypothesis Seesaw-Reblocked Chain Reducer for Standalone `RiemannHypothesis` (`ζ`-RH)**. -/
theorem single_hypothesis_cmSeesawChain_implies_standalone_zetaRH
    (h_seesaw :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ : ℕ) (B₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ S_w : CMSeesawReblockedChainWitness W u, S_w.totalOverhead ≤ B₀) :
    RiemannHypothesis := by
  by_contra hnot
  rcases not_zetaRH_forces_asymptotic_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_seesaw hε_pos hε_lt with ⟨q₀, B₀, hsw⟩
  let R₀ : ℝ := max B₀ 0 + 1
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, hscale, hlt_p, hsurplus⟩
  rcases hsw W u hu hq hscale hlt_p with ⟨S_w, hSw_le⟩
  have hmargin := (cmSeesawReblockedChain_margin_bound S_w).2.2
  have hlt : S_w.totalOverhead < R₀ := by
    have h1 : S_w.totalOverhead ≤ max B₀ 0 := hSw_le.trans (le_max_left B₀ 0)
    dsimp [R₀]; linarith
  linarith

end

end F1.ThetaLinkModel
