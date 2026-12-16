import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ShtukaMultiplicity.FrobeniusShellArakelov_candidate

/-!
# Arakelov Submodular Carry-Tower Engines, Rectangular Minor Filtration, & Hall Unfolding Matchings

> **STATUS: ACTIVE FRONTIER (First-Principles Input 2 Submodular Arakelov, Residue-Tower, Unfolding, & Three-Stage Cascade Engines)**

With **Input 1 (Scale-Shell Extraction)** unconditionally discharged and audited against GRH in
`FrobeniusShellArakelov_candidate.lean`, this active-frontier module constructs the concrete,
first-principles mathematical engines governing **Input 2** natively on the lemniscatic CM curve
`v^2 = u^3 - u` (`ℤ[i]`):

1. **Section 1 — Exact CM Residue-Tower Ring Isomorphism `ℤ / q^j ℤ ≃+* ℤ[i] / (α^j)` &
   Characteristic-Independent Zero-Sum Share Cut-Rank**
   (`isCoprime_cmSplitPrime_star`, `intCast_mem_cmPrimePowIdeal_iff`,
   `ramified_two_cmIdeal_inter_int_counterexample`, `cmResidueTowerRingEquiv`,
   `zeroSumShareCutMatrix_factorization_and_identity_minor`,
   `zeroSumShareCutMatrix_rank_eq_card_over_any_field`):
   - Proves explicit Bézout coprimality `IsCoprime (α ^ j) ((star α) ^ j)` in `ℤ[i]` for every
     split Gaussian prime `α ∈ ℤ[i]` of odd prime norm `q = N(α)` (`q ≠ 2`), establishing
     `(α^j) ∩ ℤ = q^j ℤ` for all `j ≥ 0` (contrasted with the ramified failure at `q = 2, α = 1 + i,
     j = 2` where `(1 + i)^2 ∣ 2` while `4 ∤ 2`), and constructs the canonical ring isomorphism
     `cmResidueTowerRingEquiv : ZMod (q ^ j) ≃+* (GaussianInt ⧸ Ideal.span {α ^ j})`.
   - Proves from pure linear algebra that across any proper bipartition of `k ≥ 2` additive shares
     over any finite abelian group `G` (in particular `G = ℤ[i] / (α^N) ≅ ℤ / q^N ℤ`), the zero-sum
     share transition matrix `zeroSumShareCutMatrix` factors through `G` and embeds a `|G| × |G|`
     identity submatrix over **every** commutative ring `R`, so its linear rank equals `|G|`
     identically over **every** field `𝔽`—including both `ℚ(i)` (characteristic `0`) and
     `𝔽_q ≅ ℤ[i] / (α)` (characteristic `q`, even when `q ∣ |G|`)! This explains from first
     principles why the zero-share baseline cancels identically between characteristic `0` and
     characteristic `q`.

2. **Section 2 — Rectangular Hermitian Gram–Hadamard Bound, Multilinear Cauchy–Binet Minor
   Divisibility, & Bost–Arakelov Filtered Slope Inequality**
   (`complex_rectangular_gram_hadamard_bound`, `complex_hadamard_det_sq_le_prod_row_l2`,
   `cauchy_binet_diagonal_minor_divisibility`, `unit_entry_congruent_matrix_adelic_gap`,
   `rectangular_arakelov_minor_slope_bound`):
   - Proves the general `r × n` Hermitian Gram–Hadamard determinant inequality over `ℂ` via
     orthogonal projection in `EuclideanSpace ℂ (Fin n)`:
     `0 ≤ ((M * Mᴴ).det).re ≤ ∏_{i < r} ∑_{j < n} ‖M_{i, j}‖^2`, yielding classical Hadamard
     `‖M.det‖^2 ≤ ∏_{i < r} ∑_{j < r} ‖M_{i, j}‖^2` at `n = r`.
   - Proves multilinear Cauchy–Binet minor divisibility for rectangular factorizations
     `A * diagonal d * B` and combines it with `cmResidueTowerRingEquiv` (`j = 1`) to establish a
     genuine **rank-filtered Bost–Arakelov–Hadamard slope bound on rectangular `m × n`
     Gaussian-integer shtuka operators**: any `r × r` minor nonsingular modulo `α` simultaneously
     certifies `𝔽_q`-residue rank `≥ r`, `ℚ(i)`-rank `≥ r`, `α ∤ Δ`, Cauchy–Binet `p`-divisibility
     across every test prime `p ∈ S`, and Hadamard archimedean row-norm control.

3. **Section 3 — Submodular Support-Split Calculus, Closed-Form Aperture & Unfolded-Reflection
   Integrals, & Hall Regular Bipartite Outer-Product Matchings**
   (`submodular_support_split_identity`, `fan_split_quadrant_overlap_exact_and_bound`,
   `cmApertureDelta`, `cmApertureDelta_integral_and_lower_bound`,
   `unfoldedReflection_mirror_integral_and_tail_bound`,
   `regular_bipartite_exists_bijection`, `fullRowRank_outerProduct_bijection`):
   - Proves the exact submodular convex-hull support identity and closed-form quadrant angular
     overlap `∫_0^(π/2) max(2 D₀ cos φ - L sin φ, 0) dφ = √(L^2 + 4 D₀^2) - L ≤ 2 D₀^2 / L`.
   - Evaluates the exact CM aperture constant
     `cmApertureDelta = (1 / 2) ∫_2^3 ((1 + t^2) √(1 + t^2))⁻¹ dt = (1 / 2)(3 / √10 - 2 / √5) > 1 / 38`
     and the unfolded-strip reflection integral
     `(1 / 2) ∫_1^T (u - 1) / ((1 + u^2) √(1 + u^2)) du = (1 / 2)(√2 - (T + 1) / √(T^2 + 1))`
     with tail defect `≤ 1 / (2 T)`.
   - Proves via Hall's Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_existsInjective'`)
     that every positive-degree regular bipartite relation admits a bijection, and applies
     `GL_L(𝔽)` transitivity + transpose symmetry to construct the full-row-rank matrix bijection
     `σ_v` satisfying `A * (σ_v A)ᵀ = v vᵀ` for all `d × L` full-row-rank matrices over any finite
     field `𝔽` whenever `L ≥ 2 d` (even when `v = 0`).

4. **Section 4 — Convex Carry Extrapolation, Three-Share Algebraic-Integer Carry Box Entropy, &
   Three-Stage Frobenius Scale-Cascade Decay**
   (`convex_carry_extrapolation_lower_bound`, `gaussianInt_norm_ball_card_le`,
   `threeShare_cmCarry_norm_and_box_entropy`, `threeStage_frobenius_cascade_bound`):
   - Proves convex carry extrapolation from depth `τ ∈ (0, 1]` to scale `1` and balanced
     `τ = R^(-1/2)` digit-error decay.
   - Proves exact `ℤ[i]` norm-ball lattice-point cardinality `≤ (2 ⌊R⌋₊ + 1)^2` and bounds the
     exact algebraic-integer carry `C = (w - U₁ - U₂ - U₃) / α^N ∈ ℤ[i]` using balanced mod-`α^N`
     representatives `‖U_i‖ ≤ q^(N/2) / √2`.
   - Proves the three-stage Frobenius scale-cascade bound showing how Stage-1 prime-excess surplus
     `r₁ = (m · margin) / 2` propagates to `O(m^2)` Stage-3 dilation batches with `exp(-r₃ / 2) ≤ m^(-3)`.

5. **Section 5 — Concrete Digit-Circuit Producer for `CMShtukaCarryTowerRealization` &
   End-to-End Dedekind / `β`-GRH / `ζ`-RH Reducers**
   (`CMDigitCircuitTowerData`, `cmDigitCircuitTower_produces_carryTowerRealization`,
   `cmDigitCircuitTower_contradiction`,
   `single_hypothesis_cmDigitCircuit_implies_RH_and_betaGRH`,
   `single_hypothesis_cmDigitCircuit_implies_standalone_betaGRH`,
   `single_hypothesis_cmDigitCircuit_implies_standalone_zetaRH`):
   - Eliminates opaque functional inequalities by proving that concrete `CMDigitCircuitTowerData`
     (parameterized directly by `cmApertureDelta`, balanced carry precisions `R_j`, Gaussian-integer
     carry radius `R_carry`, and three-stage cascade upper error) automatically inhabits
     `CMShtukaCarryTowerRealization` and closes coupled `ζ`-RH ∧ `β`-GRH, standalone `β`-GRH, and
     standalone `ζ`-RH via our unconditionally proved Input 1.
-/

namespace F1.ThetaLinkModel

noncomputable section

open Complex Filter Topology MeasureTheory Set Finset Matrix

/-! ## Section 1. CM Residue-Tower Ring Isomorphism `ℤ / q^j ℤ ≃+* ℤ[i] / (α^j)` & Zero-Sum Share Rank -/

/-- Explicit `2`-element `ℤ`-basis `{1, i}` of `ℤ[i]` for quotient cardinality calculations. -/
private def cmGaussianIntLinearEquiv : GaussianInt ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun z := ![z.re, z.im]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  invFun v := ⟨v 0, v 1⟩
  left_inv _ := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl

private def cmGaussianIntBasis : Module.Basis (Fin 2) ℤ GaussianInt :=
  Module.Basis.ofEquivFun cmGaussianIntLinearEquiv

private lemma cmAlgebra_norm_gaussianInt_eq (β : GaussianInt) :
    Algebra.norm ℤ β = β.norm := by
  letI : Module.Free ℤ GaussianInt := Module.Free.of_basis cmGaussianIntBasis
  letI : Module.Finite ℤ GaussianInt := Module.Finite.of_basis cmGaussianIntBasis
  rw [Algebra.norm_eq_matrix_det cmGaussianIntBasis, Matrix.det_fin_two]
  have hb0 : cmGaussianIntBasis 0 = ⟨1, 0⟩ := by
    ext <;> simp [cmGaussianIntBasis, cmGaussianIntLinearEquiv]
  have hb1 : cmGaussianIntBasis 1 = ⟨0, 1⟩ := by
    ext <;> simp [cmGaussianIntBasis, cmGaussianIntLinearEquiv]
  have hrepr0 : ∀ z : GaussianInt, cmGaussianIntBasis.repr z 0 = z.re := fun z => by
    simp [cmGaussianIntBasis, cmGaussianIntLinearEquiv]
  have hrepr1 : ∀ z : GaussianInt, cmGaussianIntBasis.repr z 1 = z.im := fun z => by
    simp [cmGaussianIntBasis, cmGaussianIntLinearEquiv]
  have h00 : Algebra.leftMulMatrix cmGaussianIntBasis β 0 0 = β.re := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb0, hrepr0]; simp
  have h01 : Algebra.leftMulMatrix cmGaussianIntBasis β 0 1 = -β.im := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb1, hrepr0]; simp
  have h10 : Algebra.leftMulMatrix cmGaussianIntBasis β 1 0 = β.im := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb0, hrepr1]; simp
  have h11 : Algebra.leftMulMatrix cmGaussianIntBasis β 1 1 = β.re := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb1, hrepr1]; simp
  rw [h00, h01, h10, h11]
  simp only [Zsqrtd.norm]
  ring

private lemma natCard_gaussianInt_quot_span {β : GaussianInt} (_hβ : β ≠ 0) :
    Nat.card (GaussianInt ⧸ Ideal.span ({β} : Set GaussianInt)) = β.norm.natAbs := by
  letI : Module.Free ℤ GaussianInt := Module.Free.of_basis cmGaussianIntBasis
  letI : Module.Finite ℤ GaussianInt := Module.Finite.of_basis cmGaussianIntBasis
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
    Ideal.absNorm_span_singleton, cmAlgebra_norm_gaussianInt_eq]

/-- **Explicit Bézout Coprimality of Conjugate Split Gaussian Prime Powers**:
For any `α ∈ ℤ[i]` whose norm `q = N(α)` is an odd rational prime (`q ≠ 2`), `α` and `star α`
are coprime in `ℤ[i]`, as are `α^j` and `(star α)^j` for every `j ∈ ℕ`. -/
theorem isCoprime_cmSplitPrime_star {α : GaussianInt} {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hnorm : Zsqrtd.norm α = (q : ℤ)) :
    IsCoprime α (star α) ∧ ∀ j : ℕ, IsCoprime (α ^ j) ((star α) ^ j) := by
  have hnorm_eq : α.re ^ 2 + α.im ^ 2 = (q : ℤ) := by
    have h1 : α.re * α.re - (-1) * α.im * α.im = (q : ℤ) := hnorm
    linarith
  have him_ne0 : α.im ≠ 0 := by
    intro him0
    rw [him0] at hnorm_eq
    have hsq : α.re.natAbs ^ 2 = q := by
      have h1 : (α.re.natAbs : ℤ) ^ 2 = (q : ℤ) := by
        rw [Int.natAbs_sq]; linarith
      exact_mod_cast h1
    have hdvd : α.re.natAbs ∣ q := ⟨α.re.natAbs, by linarith [sq α.re.natAbs]⟩
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq_eq
    · rw [h1] at hsq; norm_num at hsq; exact hq.ne_one hsq.symm
    · rw [hq_eq] at hsq
      have h2 := hq.two_le
      nlinarith
  have hnot_dvd : ¬((q : ℤ) ∣ 2 * α.im) := by
    intro hdvd
    have hdvd_nat : q ∣ (2 * α.im).natAbs := Int.natCast_dvd.mp hdvd
    rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl] at hdvd_nat
    rcases hq.dvd_mul.mp hdvd_nat with hq_dvd2 | hq_dvdim
    · have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hq_dvd2
      have hge : 2 ≤ q := hq.two_le
      exact hq2 (by omega)
    · have him_pos : 0 < α.im.natAbs := Int.natAbs_pos.mpr him_ne0
      have hle : q ≤ α.im.natAbs := Nat.le_of_dvd him_pos hq_dvdim
      have hsq_le : α.im.natAbs ^ 2 ≤ q := by
        have h1 : (α.im.natAbs : ℤ) ^ 2 ≤ (q : ℤ) := by
          rw [Int.natAbs_sq]; nlinarith [sq_nonneg α.re]
        exact_mod_cast h1
      have hge : 2 ≤ q := hq.two_le
      nlinarith
  have hgcd1 : Int.gcd (2 * α.im) (q : ℤ) = 1 := by
    have hdvd_q : Int.gcd (2 * α.im) (q : ℤ) ∣ q := by
      have h1 : (Int.gcd (2 * α.im) (q : ℤ) : ℤ) ∣ (q : ℤ) := Int.gcd_dvd_right _ _
      exact_mod_cast h1
    rcases (Nat.dvd_prime hq).mp hdvd_q with h1 | hq_eq
    · exact h1
    · exfalso
      apply hnot_dvd
      have h2 : (Int.gcd (2 * α.im) (q : ℤ) : ℤ) ∣ 2 * α.im := Int.gcd_dvd_left _ _
      rwa [hq_eq] at h2
  let u : ℤ := Int.gcdA (2 * α.im) (q : ℤ)
  let v : ℤ := Int.gcdB (2 * α.im) (q : ℤ)
  have hbez : 2 * α.im * u + (q : ℤ) * v = 1 := by
    have h1 := Int.gcd_eq_gcd_ab (2 * α.im) (q : ℤ)
    rw [hgcd1, Nat.cast_one] at h1
    linarith
  have hcop : IsCoprime α (star α) := by
    refine ⟨(⟨0, -u⟩ : GaussianInt) + (v : GaussianInt) * star α, (⟨0, u⟩ : GaussianInt), ?_⟩
    ext
    · simp [star]
      linear_combination (v * hnorm_eq) + hbez
    · simp [star]
      ring
  exact ⟨hcop, fun j => hcop.pow⟩

/-- **Unramified Intersection Identity `(α^j) ∩ ℤ = q^j ℤ`**:
For any split Gaussian prime `α ∈ ℤ[i]` of odd prime norm `q = N(α)` (`q ≠ 2`), every rational
integer `n : ℤ` belongs to `Ideal.span {α ^ j}` if and only if `q^j ∣ n` in `ℤ`. -/
theorem intCast_mem_cmPrimePowIdeal_iff {α : GaussianInt} {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hnorm : Zsqrtd.norm α = (q : ℤ))
    (j : ℕ) (n : ℤ) :
    (n : GaussianInt) ∈ Ideal.span ({α ^ j} : Set GaussianInt) ↔ ((q ^ j : ℕ) : ℤ) ∣ n := by
  rw [Ideal.mem_span_singleton]
  have hmul_q : α * star α = (q : GaussianInt) := by
    have h1 : α.re * α.re - (-1) * α.im * α.im = (q : ℤ) := hnorm
    ext
    · simp [star]; linarith
    · simp [star]; ring
  have hmul_pow : α ^ j * (star α) ^ j = ((q ^ j : ℕ) : GaussianInt) := by
    rw [← mul_pow, hmul_q, Nat.cast_pow]
  constructor
  · intro hdvd
    have hstar_n : star (n : GaussianInt) = (n : GaussianInt) := by
      ext <;> simp [star]
    have hdvd_conj : (star α) ^ j ∣ (n : GaussianInt) := by
      rcases hdvd with ⟨w, hw⟩
      refine ⟨star w, ?_⟩
      have h1 := congrArg star hw
      rw [hstar_n, StarMul.star_mul, star_pow, mul_comm] at h1
      exact h1
    have hcop_j := (isCoprime_cmSplitPrime_star hq hq2 hnorm).2 j
    have hdvd_prod : α ^ j * (star α) ^ j ∣ (n : GaussianInt) :=
      hcop_j.mul_dvd hdvd hdvd_conj
    rw [hmul_pow] at hdvd_prod
    rcases hdvd_prod with ⟨c, hc⟩
    refine ⟨c.re, ?_⟩
    have hre := congrArg Zsqrtd.re hc
    have hn_re : (n : GaussianInt).re = n := rfl
    have hq_re : (((q ^ j : ℕ) : GaussianInt)).re = ((q ^ j : ℕ) : ℤ) := rfl
    have hq_im : (((q ^ j : ℕ) : GaussianInt)).im = 0 := rfl
    simp only [Zsqrtd.re_mul, hn_re, hq_re, hq_im] at hre
    linarith
  · rintro ⟨k, hk⟩
    have hn_cast : (n : GaussianInt) = ((q ^ j : ℕ) : GaussianInt) * (k : GaussianInt) := by
      have hk' : (n : GaussianInt) = ((((q ^ j : ℕ) : ℤ) * k : ℤ) : GaussianInt) :=
        congrArg Int.cast hk
      simpa only [Int.cast_mul, Int.cast_natCast] using hk'
    rw [hn_cast, ← hmul_pow, mul_assoc]
    exact dvd_mul_right (α ^ j) _

/-- **Ramified `q = 2` Counterexample to `(α^j) ∩ ℤ = q^j ℤ`**:
At the unique ramified prime `q = 2` of `ℤ[i]` (`α = 1 + i`, `N(1 + i) = 2`), `(1 + i)^2 = 2 i`
divides `2` in `ℤ[i]`, so `(2 : ℤ[i]) ∈ Ideal.span {(1 + i)^2}` even though `2^2 = 4 ∤ 2` in `ℤ`.
Unramified splitting (`q ≡ 1 mod 4`) is thus genuinely required for the residue-tower isomorphism. -/
theorem ramified_two_cmIdeal_inter_int_counterexample :
    let α₂ : GaussianInt := ⟨1, 1⟩
    Zsqrtd.norm α₂ = 2 ∧
      ((2 : ℤ) : GaussianInt) ∈ Ideal.span ({α₂ ^ 2} : Set GaussianInt) ∧
      ¬(((2 ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ)) := by
  intro α₂
  refine ⟨by decide, ?_, by norm_num⟩
  rw [Ideal.mem_span_singleton]
  refine ⟨⟨0, -1⟩, ?_⟩
  decide

/-- **Canonical CM Residue-Tower Ring Isomorphism `ℤ / q^j ℤ ≃+* ℤ[i] / (α^j)`**:
For every split Gaussian prime `α ∈ ℤ[i]` of odd prime norm `q = N(α)` (`q ≠ 2`) and every
tower height `j : ℕ`, the canonical integer embedding induces a ring isomorphism
`ZMod (q ^ j) ≃+* (GaussianInt ⧸ Ideal.span {α ^ j})`. -/
def cmResidueTowerRingEquiv {α : GaussianInt} {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hnorm : Zsqrtd.norm α = (q : ℤ)) (j : ℕ) :
    ZMod (q ^ j) ≃+* (GaussianInt ⧸ Ideal.span ({α ^ j} : Set GaussianInt)) := by
  let I : Ideal GaussianInt := Ideal.span ({α ^ j} : Set GaussianInt)
  have hqj_pos : 0 < q ^ j := pow_pos hq.pos j
  haveI : NeZero (q ^ j) := ⟨hqj_pos.ne'⟩
  have hmk_eq_of_dvd : ∀ a b : ℤ, ((q ^ j : ℕ) : ℤ) ∣ (a - b) →
      Ideal.Quotient.mk I (a : GaussianInt) = Ideal.Quotient.mk I (b : GaussianInt) := by
    intro a b hdvd
    rw [Ideal.Quotient.eq]
    have hcast : (a : GaussianInt) - (b : GaussianInt) = ((a - b : ℤ) : GaussianInt) := by
      push_cast; rfl
    rw [hcast]
    exact (intCast_mem_cmPrimePowIdeal_iff hq hq2 hnorm j (a - b)).mpr hdvd
  let φ : ZMod (q ^ j) →+* (GaussianInt ⧸ I) := {
    toFun := fun x => Ideal.Quotient.mk I ((x.val : ℤ) : GaussianInt)
    map_zero' := by simp [ZMod.val_zero]
    map_one' := by
      rw [← map_one (Ideal.Quotient.mk I)]
      have hone : (1 : GaussianInt) = ((1 : ℤ) : GaussianInt) := rfl
      rw [hone]
      apply hmk_eq_of_dvd
      rw [ZMod.val_one_eq_one_mod]
      refine ⟨-(1 / ((q ^ j : ℕ) : ℤ)), ?_⟩
      have hmod := Int.emod_add_mul_ediv (1 : ℤ) ((q ^ j : ℕ) : ℤ)
      have hcast_mod : (((1 % (q ^ j) : ℕ) : ℤ)) = (1 : ℤ) % ((q ^ j : ℕ) : ℤ) := by
        exact_mod_cast (Int.natCast_emod 1 (q ^ j)).symm
      rw [hcast_mod]
      linarith
    map_add' := fun x y => by
      rw [← map_add (Ideal.Quotient.mk I)]
      have hcast : (((x.val : ℤ) : GaussianInt) + ((y.val : ℤ) : GaussianInt)) =
          (((x.val : ℤ) + (y.val : ℤ) : ℤ) : GaussianInt) := by push_cast; rfl
      rw [hcast]
      apply hmk_eq_of_dvd
      rw [ZMod.val_add]
      have hmod := Nat.mod_add_div (x.val + y.val) (q ^ j)
      refine ⟨-(((x.val + y.val) / (q ^ j) : ℕ) : ℤ), ?_⟩
      have hmodZ : (((x.val + y.val) % (q ^ j) : ℕ) : ℤ) +
          ((q ^ j : ℕ) : ℤ) * (((x.val + y.val) / (q ^ j) : ℕ) : ℤ) =
          (x.val : ℤ) + (y.val : ℤ) := by exact_mod_cast hmod
      linarith
    map_mul' := fun x y => by
      rw [← map_mul (Ideal.Quotient.mk I)]
      have hcast : (((x.val : ℤ) : GaussianInt) * ((y.val : ℤ) : GaussianInt)) =
          (((x.val : ℤ) * (y.val : ℤ) : ℤ) : GaussianInt) := by push_cast; rfl
      rw [hcast]
      apply hmk_eq_of_dvd
      rw [ZMod.val_mul]
      have hmod := Nat.mod_add_div (x.val * y.val) (q ^ j)
      refine ⟨-(((x.val * y.val) / (q ^ j) : ℕ) : ℤ), ?_⟩
      have hmodZ : (((x.val * y.val) % (q ^ j) : ℕ) : ℤ) +
          ((q ^ j : ℕ) : ℤ) * (((x.val * y.val) / (q ^ j) : ℕ) : ℤ) =
          (x.val : ℤ) * (y.val : ℤ) := by exact_mod_cast hmod
      linarith
  }
  have hinj : Function.Injective φ := by
    intro x y hxy
    have hmem : (((x.val : ℤ) - (y.val : ℤ) : ℤ) : GaussianInt) ∈ I := by
      have h1 : Ideal.Quotient.mk I ((x.val : ℤ) : GaussianInt) =
          Ideal.Quotient.mk I ((y.val : ℤ) : GaussianInt) := hxy
      rw [Ideal.Quotient.eq] at h1
      simpa using h1
    have hdvd : ((q ^ j : ℕ) : ℤ) ∣ ((x.val : ℤ) - (y.val : ℤ)) :=
      (intCast_mem_cmPrimePowIdeal_iff hq hq2 hnorm j ((x.val : ℤ) - (y.val : ℤ))).mp hmem
    have hx_lt : x.val < q ^ j := ZMod.val_lt x
    have hy_lt : y.val < q ^ j := ZMod.val_lt y
    have hdiff0 : (x.val : ℤ) - (y.val : ℤ) = 0 := by
      rcases hdvd with ⟨k, hk⟩
      have hlt_pos : (x.val : ℤ) - (y.val : ℤ) < ((q ^ j : ℕ) : ℤ) := by omega
      have hgt_neg : -((q ^ j : ℕ) : ℤ) < (x.val : ℤ) - (y.val : ℤ) := by omega
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      exact hk
    exact ZMod.val_injective (q ^ j) (by omega)
  have hnorm_pow_all : ∀ k : ℕ, Zsqrtd.norm (α ^ k) = ((q ^ k : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero => simp [Zsqrtd.norm]
    | succ m ih =>
        rw [pow_succ, Zsqrtd.norm_mul, ih, hnorm, pow_succ]
        push_cast; ring
  have hnorm_pow : Zsqrtd.norm (α ^ j) = ((q ^ j : ℕ) : ℤ) := hnorm_pow_all j
  have hαj_ne0 : α ^ j ≠ 0 := by
    intro h0
    rw [h0] at hnorm_pow
    simp [Zsqrtd.norm] at hnorm_pow
    linarith [hqj_pos]
  have hcard_I : Nat.card (GaussianInt ⧸ I) = q ^ j := by
    rw [natCard_gaussianInt_quot_span hαj_ne0, hnorm_pow, Int.natAbs_natCast]
  haveI : Finite (GaussianInt ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hcard_I]; exact hqj_pos.ne')
  letI : Fintype (GaussianInt ⧸ I) := Fintype.ofFinite (GaussianInt ⧸ I)
  have hcard_eq : Fintype.card (ZMod (q ^ j)) = Fintype.card (GaussianInt ⧸ I) := by
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard_I]
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩
  exact RingEquiv.ofBijective φ hbij

/-- Bipartite zero-sum additive share transition matrix across two nonempty share index sets
`ι₁, ι₂` over an arbitrary finite abelian group `G` and coefficient ring `R`: entry `(u, v)` is
`1` when `(∑_{i ∈ ι₁} u_i) + (∑_{j ∈ ι₂} v_j) = 0` in `G` and `0` otherwise. -/
def zeroSumShareCutMatrix (G : Type*) [AddCommGroup G] [DecidableEq G]
    (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] (R : Type*) [CommRing R] :
    Matrix (ι₁ → G) (ι₂ → G) R :=
  Matrix.of fun u v => if (∑ i : ι₁, u i) + (∑ j : ι₂, v j) = 0 then 1 else 0

/-- **Universal Factorization & Embedded Identity Minor of the Zero-Sum Share Cut Matrix**:
Over **every** commutative ring `R` and **every** finite abelian group `G`, whenever both sides
`ι₁, ι₂` of a share bipartition are nonempty (`i₀ : ι₁`, `j₀ : ι₂`):
1. `zeroSumShareCutMatrix` factors through `G` as `P_row * P_col` (`(ι₁ → G) → G → (ι₂ → G)`);
2. `zeroSumShareCutMatrix` contains an explicit `|G| × |G|` submatrix equal to the identity
   matrix `(1 : Matrix G G R)` with determinant `1`. -/
theorem zeroSumShareCutMatrix_factorization_and_identity_minor
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (i₀ : ι₁) (j₀ : ι₂) (R : Type*) [CommRing R] :
    (∃ (P_row : Matrix (ι₁ → G) G R) (P_col : Matrix G (ι₂ → G) R),
      zeroSumShareCutMatrix G ι₁ ι₂ R = P_row * P_col) ∧
    (∃ (rEmb : G → (ι₁ → G)) (cEmb : G → (ι₂ → G)),
      (zeroSumShareCutMatrix G ι₁ ι₂ R).submatrix rEmb cEmb = (1 : Matrix G G R) ∧
      ((zeroSumShareCutMatrix G ι₁ ι₂ R).submatrix rEmb cEmb).det = 1) := by
  constructor
  · let P_row : Matrix (ι₁ → G) G R :=
      Matrix.of fun u g => if (∑ i : ι₁, u i) = g then 1 else 0
    let P_col : Matrix G (ι₂ → G) R :=
      Matrix.of fun g v => if g + (∑ j : ι₂, v j) = 0 then 1 else 0
    refine ⟨P_row, P_col, ?_⟩
    ext u v
    simp only [zeroSumShareCutMatrix, P_row, P_col, Matrix.mul_apply, Matrix.of_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · let rEmb : G → (ι₁ → G) := fun g i => if i = i₀ then g else 0
    let cEmb : G → (ι₂ → G) := fun g j => if j = j₀ then -g else 0
    have hsub : (zeroSumShareCutMatrix G ι₁ ι₂ R).submatrix rEmb cEmb = (1 : Matrix G G R) := by
      ext g₁ g₂
      simp only [Matrix.submatrix_apply, zeroSumShareCutMatrix, Matrix.of_apply, rEmb, cEmb,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply, add_neg_eq_zero]
    exact ⟨rEmb, cEmb, hsub, by rw [hsub, Matrix.det_one]⟩

/-- **Characteristic-Independent Zero-Sum Share Cut-Rank Theorem**:
Over **every** field `𝔽` (covering both `ℚ(i)` in characteristic `0` and `𝔽_q ≅ ℤ[i] / (α)` in
characteristic `q`, even when `char(𝔽) = q` divides `|G| = q^N`), the image dimension
`Module.finrank 𝔽 (LinearMap.range (zeroSumShareCutMatrix G ι₁ ι₂ 𝔽).mulVecLin)` across any
nonempty proper share bipartition equals `Fintype.card G` with **zero** reduction loss. -/
theorem zeroSumShareCutMatrix_rank_eq_card_over_any_field
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (i₀ : ι₁) (j₀ : ι₂) (𝔽 : Type*) [Field 𝔽] :
    Module.finrank 𝔽 (LinearMap.range (zeroSumShareCutMatrix G ι₁ ι₂ 𝔽).mulVecLin) =
      Fintype.card G := by
  rcases zeroSumShareCutMatrix_factorization_and_identity_minor G i₀ j₀ 𝔽 with
    ⟨⟨P_row, P_col, hfac⟩, ⟨rEmb, cEmb, hsub, _⟩⟩
  apply le_antisymm
  · have hrange_le :
        LinearMap.range (zeroSumShareCutMatrix G ι₁ ι₂ 𝔽).mulVecLin ≤
          LinearMap.range P_row.mulVecLin := by
      rw [hfac, Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    calc Module.finrank 𝔽 (LinearMap.range (zeroSumShareCutMatrix G ι₁ ι₂ 𝔽).mulVecLin)
        ≤ Module.finrank 𝔽 (LinearMap.range P_row.mulVecLin) :=
          Submodule.finrank_mono hrange_le
      _ ≤ Module.finrank 𝔽 (G → 𝔽) := LinearMap.finrank_range_le P_row.mulVecLin
      _ = Fintype.card G := Module.finrank_pi 𝔽
  · letI : DecidableEq (ι₂ → G) := Classical.decEq _
    let colVec : G → LinearMap.range (zeroSumShareCutMatrix G ι₁ ι₂ 𝔽).mulVecLin :=
      fun g => ⟨(zeroSumShareCutMatrix G ι₁ ι₂ 𝔽).mulVecLin (Pi.single (cEmb g) 1),
        LinearMap.mem_range_self _ _⟩
    have hli : LinearIndependent 𝔽 colVec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc g₀
      have hval : (∑ g : G, c g • (colVec g).1) (rEmb g₀) = 0 := by
        have h1 : (∑ g : G, c g • colVec g).1 = 0 := by rw [hc]; rfl
        have h2 : ∀ S : Finset G,
            (∑ g ∈ S, c g • colVec g).1 = ∑ g ∈ S, c g • (colVec g).1 := by
          intro S
          induction S using Finset.cons_induction with
          | empty => rfl
          | cons g S _ ih =>
              rw [Finset.sum_cons, Finset.sum_cons, Submodule.coe_add, SetLike.val_smul, ih]
        rw [← h2 Finset.univ, h1]; rfl
      simp only [colVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
      have hentry : ∀ g : G,
          zeroSumShareCutMatrix G ι₁ ι₂ 𝔽 (rEmb g₀) (cEmb g) = if g₀ = g then 1 else 0 := by
        intro g
        have h1 := congrFun (congrFun hsub g₀) g
        simpa only [Matrix.submatrix_apply, Matrix.one_apply] using h1
      simp only [hentry, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] at hval
      exact hval
    exact hli.fintype_card_le_finrank

/-! ## Section 2. Rectangular Hermitian Gram–Hadamard Bound & Bost–Arakelov Minor Filtration -/

/-- **General Rectangular Hermitian Gram–Hadamard Determinant Bound over `ℂ`**:
For every `r n : ℕ` and every rectangular complex matrix `M : Matrix (Fin r) (Fin n) ℂ`,
`(M * M.conjTranspose).det` is a nonnegative real number bounded above by the product of the
squared Euclidean row norms of `M`:
`(M * Mᴴ).det = (((M * Mᴴ).det).re : ℂ)`, `0 ≤ ((M * Mᴴ).det).re`, and
`((M * Mᴴ).det).re ≤ ∏_{i < r} ∑_{j < n} ‖M i j‖^2`. -/
theorem complex_rectangular_gram_hadamard_bound {r n : ℕ} (M : Matrix (Fin r) (Fin n) ℂ) :
    (M * M.conjTranspose).det = (((M * M.conjTranspose).det).re : ℂ) ∧
      0 ≤ ((M * M.conjTranspose).det).re ∧
      ((M * M.conjTranspose).det).re ≤ ∏ i : Fin r, (∑ j : Fin n, ‖M i j‖ ^ 2) := by
  induction r with
  | zero =>
      simp
  | succ r ih =>
      let E_space := EuclideanSpace ℂ (Fin n)
      let toE : (Fin n → ℂ) → E_space := (WithLp.equiv 2 (Fin n → ℂ)).symm
      let rowVec : Fin (r + 1) → E_space := fun i => toE (M i)
      let W : Submodule ℂ E_space :=
        Submodule.span ℂ (Set.range fun k : Fin r => rowVec k.succ)
      let w : E_space := W.starProjection (rowVec 0)
      let u : E_space := rowVec 0 - w
      have hw_mem : w ∈ W := Submodule.starProjection_apply_mem W (rowVec 0)
      have hu_orth : ∀ y ∈ W, inner ℂ u y = 0 :=
        Submodule.starProjection_inner_eq_zero (rowVec 0)
      have hpyth : ‖u‖ ^ 2 ≤ ‖rowVec 0‖ ^ 2 := by
        have h1 := W.orthogonalProjectionFn_norm_sq (rowVec 0)
        rw [Submodule.orthogonalProjectionFn_eq, Submodule.coe_orthogonalProjection_apply] at h1
        change ‖rowVec 0‖ * ‖rowVec 0‖ = ‖u‖ * ‖u‖ + ‖w‖ * ‖w‖ at h1
        nlinarith [sq_nonneg ‖w‖]
      obtain ⟨c, hc_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw_mem
      let M_tail : Matrix (Fin r) (Fin n) ℂ := Matrix.of fun k j => M k.succ j
      let M' : Matrix (Fin (r + 1)) (Fin n) ℂ :=
        Matrix.of fun i j =>
          if i = 0 then (WithLp.equiv 2 (Fin n → ℂ) u) j else M i j
      let L_mat : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
        Matrix.of fun i l =>
          if i = 0 then
            if h : l = 0 then 1 else c (l.pred h)
          else
            if i = l then 1 else 0
      have hL_upper : L_mat.BlockTriangular id := by
        intro i l hil
        have hi0 : i ≠ 0 := by intro h0; rw [h0] at hil; exact not_lt_of_ge (Fin.zero_le l) hil
        have hil_ne : i ≠ l := hil.ne'
        simp [L_mat, hi0, hil_ne]
      have hL_det : L_mat.det = 1 := by
        rw [Matrix.det_of_upperTriangular hL_upper]
        refine Finset.prod_eq_one fun i _ => ?_
        by_cases hi : i = 0 <;> simp [L_mat, hi]
      have hM_fac : M = L_mat * M' := by
        ext i j
        by_cases hi : i = 0
        · subst hi
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          have h0 : L_mat 0 0 * M' 0 j = (WithLp.equiv 2 (Fin n → ℂ) u) j := by
            simp [L_mat, M']
          have htail_sum : (∑ k : Fin r, L_mat 0 k.succ * M' k.succ j) =
              (WithLp.equiv 2 (Fin n → ℂ) w) j := by
            have hcw : (WithLp.equiv 2 (Fin n → ℂ) w) j = ∑ k : Fin r, c k * M k.succ j := by
              rw [← hc_eq]
              have hlp : ∀ S : Finset (Fin r),
                  (WithLp.equiv 2 (Fin n → ℂ) (∑ k ∈ S, c k • rowVec k.succ)) j =
                    ∑ k ∈ S, c k * M k.succ j := by
                intro S
                induction S using Finset.cons_induction with
                | empty => rfl
                | cons k S _ ih =>
                    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
                    rfl
              exact hlp Finset.univ
            rw [hcw]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [L_mat, M']
          rw [h0, htail_sum]
          have huw : (WithLp.equiv 2 (Fin n → ℂ) u) j + (WithLp.equiv 2 (Fin n → ℂ) w) j = M 0 j := by
            change (M 0 j - (WithLp.equiv 2 (Fin n → ℂ) w) j) + (WithLp.equiv 2 (Fin n → ℂ) w) j = M 0 j
            ring
          exact huw.symm
        · rw [Matrix.mul_apply]
          have hsingle : ∀ l : Fin (r + 1),
              L_mat i l * M' l j = if l = i then M i j else 0 := by
            intro l
            by_cases hli : l = i
            · subst hli; simp [L_mat, M', hi]
            · have hil : i ≠ l := fun h => hli h.symm
              simp [L_mat, hi, hil, hli]
          simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hgram_det_eq : (M * M.conjTranspose).det = (M' * M'.conjTranspose).det := by
        rw [hM_fac, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc L_mat,
          Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hL_det, star_one,
          one_mul, mul_one]
      let G' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := M' * M'.conjTranspose
      have hG'_00 : G' 0 0 = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
        simp only [G', M', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          ↓reduceIte]
        rw [EuclideanSpace.norm_sq_eq]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        change (WithLp.equiv 2 (Fin n → ℂ) u) j *
          (starRingEnd ℂ) ((WithLp.equiv 2 (Fin n → ℂ) u) j) =
          (((‖(WithLp.equiv 2 (Fin n → ℂ) u) j‖ : ℝ) : ℂ)) ^ 2
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hG'_0succ : ∀ k : Fin r, G' 0 k.succ = 0 := by
        intro k
        have hk_mem : rowVec k.succ ∈ W :=
          Submodule.subset_span ⟨k, rfl⟩
        have h_in0 : inner ℂ (rowVec k.succ) u = 0 :=
          inner_eq_zero_symm.mp (hu_orth (rowVec k.succ) hk_mem)
        rw [PiLp.inner_apply] at h_in0
        simp only [G', M', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          ↓reduceIte, Fin.succ_ne_zero]
        simpa [rowVec, toE] using h_in0
      have hG'_sub : G'.submatrix Fin.succ Fin.succ = M_tail * M_tail.conjTranspose := by
        ext k₁ k₂
        simp only [G', M', M_tail, Matrix.submatrix_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte]
      have hG'_det : G'.det = ((‖u‖ ^ 2 : ℝ) : ℂ) * (M_tail * M_tail.conjTranspose).det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have htail0 : (∑ k : Fin r, (-1) ^ (k.succ : ℕ) * G' 0 k.succ *
            (G'.submatrix Fin.succ k.succ.succAbove).det) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [hG'_0succ k, mul_zero, zero_mul]
        rw [htail0, add_zero]
        simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul,
          Fin.succAbove_zero, hG'_00, hG'_sub]
      rcases ih M_tail with ⟨hC_tail, hnn_tail, hle_tail⟩
      have hG_eq_C : (M * M.conjTranspose).det =
          ((‖u‖ ^ 2 * ((M_tail * M_tail.conjTranspose).det).re : ℝ) : ℂ) := by
        calc (M * M.conjTranspose).det
            = (M' * M'.conjTranspose).det := hgram_det_eq
          _ = ((‖u‖ ^ 2 : ℝ) : ℂ) * (M_tail * M_tail.conjTranspose).det := hG'_det
          _ = ((‖u‖ ^ 2 : ℝ) : ℂ) * (((M_tail * M_tail.conjTranspose).det).re : ℂ) :=
                congrArg (((‖u‖ ^ 2 : ℝ) : ℂ) * ·) hC_tail
          _ = ((‖u‖ ^ 2 * ((M_tail * M_tail.conjTranspose).det).re : ℝ) : ℂ) := by
                push_cast; ring
      have hG_re : ((M * M.conjTranspose).det).re =
          ‖u‖ ^ 2 * ((M_tail * M_tail.conjTranspose).det).re := by
        rw [hG_eq_C, Complex.ofReal_re]
      refine ⟨by rw [hG_re]; exact hG_eq_C, ?_, ?_⟩
      · rw [hG_re]
        exact mul_nonneg (sq_nonneg _) hnn_tail
      · rw [hG_re, Fin.prod_univ_succ]
        have hrow0 : ‖rowVec 0‖ ^ 2 = ∑ j : Fin n, ‖M 0 j‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          rfl
        have hprod_tail : (∏ k : Fin r, ∑ j : Fin n, ‖M_tail k j‖ ^ 2) =
            ∏ k : Fin r, ∑ j : Fin n, ‖M k.succ j‖ ^ 2 := rfl
        rw [← hrow0, ← hprod_tail]
        exact mul_le_mul hpyth hle_tail hnn_tail (sq_nonneg _)

/-- **Classical Square Complex Hadamard Determinant Inequality**:
For every `r : ℕ` and every `M : Matrix (Fin r) (Fin r) ℂ`,
`‖M.det‖ ^ 2 ≤ ∏ i : Fin r, (∑ j : Fin r, ‖M i j‖ ^ 2)`. -/
theorem complex_hadamard_det_sq_le_prod_row_l2 {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) :
    ‖M.det‖ ^ 2 ≤ ∏ i : Fin r, (∑ j : Fin r, ‖M i j‖ ^ 2) := by
  have hdet_gram : (M * M.conjTranspose).det = ((‖M.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose]
    change M.det * (starRingEnd ℂ) M.det = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre : ((M * M.conjTranspose).det).re = ‖M.det‖ ^ 2 := by
    rw [hdet_gram, Complex.ofReal_re]
  rw [← hre]
  exact (complex_rectangular_gram_hadamard_bound M).2.2

/-- **Multilinear Cauchy–Binet Minor Divisibility Lemma**:
Over any commutative ring `R`, for rectangular matrices `A : Matrix (Fin r) (Fin m) R`,
`B : Matrix (Fin m) (Fin r) R`, and diagonal weights `d : Fin m → R`, if `π : R` divides
`∏ a ∈ J, d a` for every `r`-element subset `J ⊆ Fin m` (`J.card = r`), then
`π ∣ (A * Matrix.diagonal d * B).det`. -/
theorem cauchy_binet_diagonal_minor_divisibility {R : Type*} [CommRing R] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) R) (d : Fin m → R) (B : Matrix (Fin m) (Fin r) R)
    (π : R) (hdvd : ∀ J : Finset (Fin m), J.card = r → π ∣ ∏ a ∈ J, d a) :
    π ∣ (A * Matrix.diagonal d * B).det := by
  have hentry : ∀ u v : Fin r,
      (A * Matrix.diagonal d * B) u v = ∑ a : Fin m, A u a * d a * B a v := by
    intro u v
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diagonal_mul, ← mul_assoc]
  have hexpand : (A * Matrix.diagonal d * B).det =
      ∑ f : Fin r → Fin m,
        (A.submatrix id f).det * ((∏ u : Fin r, d (f u)) * (∏ u : Fin r, B (f u) u)) := by
    rw [Matrix.det_apply]
    simp_rw [hentry]
    have hswap :
        (∑ σ : Equiv.Perm (Fin r),
          Equiv.Perm.sign σ • ∏ u : Fin r, ∑ a : Fin m, A (σ u) a * d a * B a u) =
        ∑ σ : Equiv.Perm (Fin r), ∑ f : Fin r → Fin m,
          Equiv.Perm.sign σ • ∏ u : Fin r, (A (σ u) (f u) * d (f u) * B (f u) u) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Fintype.prod_sum, Finset.smul_sum]
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply]
    simp only [Matrix.submatrix_apply, id_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hprod_split :
        (∏ u : Fin r, (A (σ u) (f u) * d (f u) * B (f u) u)) =
        (∏ u : Fin r, A (σ u) (f u)) * ((∏ u : Fin r, d (f u)) * (∏ u : Fin r, B (f u) u)) := by
      simp only [Finset.prod_mul_distrib, mul_assoc]
    rw [hprod_split, smul_mul_assoc]
  rw [hexpand]
  refine Finset.dvd_sum fun f _ => ?_
  by_cases hinj : Function.Injective f
  · let J : Finset (Fin m) := Finset.univ.image f
    have hJ_card : J.card = r := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hprod_eq : (∏ u : Fin r, d (f u)) = ∏ a ∈ J, d a :=
      (Finset.prod_image fun _ _ _ _ h => hinj h).symm
    rw [hprod_eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hdvd J hJ_card) _) _
  · simp only [Function.Injective, not_forall] at hinj
    rcases hinj with ⟨u₁, u₂, hf_eq, hu_ne⟩
    have hdet0 : (A.submatrix id f).det = 0 := by
      refine Matrix.det_zero_of_column_eq hu_ne ?_
      intro i
      simp [hf_eq]
    rw [hdet0, zero_mul]
    exact dvd_zero π

/-- **Unit-Entry Congruent Matrix Adelic Gap Witness**:
For any odd prime `p` coprime to `q`, the `2 × 2` Gaussian-integer matrix
`U_p = ![![1, 1], ![1, 1 + p]]` has every entry coprime to `p`, yet unimodular Gaussian-integer
basis changes reduce `U_p` to `diag(1, p)`, exposing `v_p(|N(det U_p)|) = 2` while retaining
full `2 × 2` invertibility modulo `q`. -/
theorem unit_entry_congruent_matrix_adelic_gap (p q : ℕ) (hp : Nat.Prime p)
    (hcop_pq : Nat.Coprime p q) :
    let U : Matrix (Fin 2) (Fin 2) GaussianInt := ![![1, 1], ![1, 1 + (p : GaussianInt)]]
    let L : Matrix (Fin 2) (Fin 2) GaussianInt := ![![1, 0], ![-1, 1]]
    let R : Matrix (Fin 2) (Fin 2) GaussianInt := ![![1, -1], ![0, 1]]
    (∀ i j : Fin 2, ¬((p : GaussianInt) ∣ U i j)) ∧
      L.det = 1 ∧ R.det = 1 ∧
      L * U * R = ![![1, 0], ![0, (p : GaussianInt)]] ∧
      padicValNat p (Zsqrtd.norm U.det).natAbs = 2 ∧
      IsUnit ((p : ZMod q)) := by
  intro U L R
  have hnot_dvd1 : ¬((p : GaussianInt) ∣ (1 : GaussianInt)) := by
    intro hdvd
    rcases hdvd with ⟨w, hw⟩
    have hnorm1 := congrArg (fun z : GaussianInt => (Zsqrtd.norm z).natAbs) hw
    simp only [Zsqrtd.norm_one, Zsqrtd.norm_mul, Int.natAbs_one, Int.natAbs_mul] at hnorm1
    have hp_norm : (Zsqrtd.norm (p : GaussianInt)).natAbs = p ^ 2 := by
      have h1 : Zsqrtd.norm (p : GaussianInt) = ((p ^ 2 : ℕ) : ℤ) := by
        change (p : ℤ) * (p : ℤ) - (-1) * (0 * 0) = ((p ^ 2 : ℕ) : ℤ); push_cast; ring
      rw [h1, Int.natAbs_natCast]
    rw [hp_norm] at hnorm1
    have hp_sq_le : p ^ 2 ≤ 1 :=
      Nat.le_of_dvd Nat.one_pos ⟨(Zsqrtd.norm w).natAbs, hnorm1⟩
    have hp4 : 4 ≤ p ^ 2 := by
      have hp2 := hp.two_le
      calc 4 = 2 * 2 := rfl
        _ ≤ p * p := Nat.mul_le_mul hp2 hp2
        _ = p ^ 2 := (sq p).symm
    omega
  have hunit : ∀ i j : Fin 2, ¬((p : GaussianInt) ∣ U i j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hnot_dvd1
    · exact hnot_dvd1
    · exact hnot_dvd1
    · intro hdvd
      apply hnot_dvd1
      have hsub : (1 : GaussianInt) = (1 + (p : GaussianInt)) - (p : GaussianInt) := by ring
      rw [hsub]
      exact dvd_sub hdvd (dvd_refl _)
  have hL : L.det = 1 := by simp [L, Matrix.det_fin_two]
  have hR : R.det = 1 := by simp [R, Matrix.det_fin_two]
  have hLUR : L * U * R = ![![1, 0], ![0, (p : GaussianInt)]] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [L, U, R, Matrix.mul_apply, Fin.sum_univ_two]
  have hU_det : U.det = (p : GaussianInt) := by
    simp [U, Matrix.det_fin_two]
  have hp_val : padicValNat p (Zsqrtd.norm U.det).natAbs = 2 := by
    haveI : Fact p.Prime := ⟨hp⟩
    rw [hU_det]
    have h1 : (Zsqrtd.norm (p : GaussianInt)).natAbs = p ^ 2 := by
      have h2 : Zsqrtd.norm (p : GaussianInt) = ((p ^ 2 : ℕ) : ℤ) := by
        change (p : ℤ) * (p : ℤ) - (-1) * (0 * 0) = ((p ^ 2 : ℕ) : ℤ); push_cast; ring
      rw [h2, Int.natAbs_natCast]
    rw [h1, padicValNat.prime_pow]
  have hunit_modq : IsUnit ((p : ZMod q)) :=
    (ZMod.isUnit_iff_coprime p q).mpr hcop_pq
  exact ⟨hunit, hL, hR, hLUR, hp_val, hunit_modq⟩

/-- **Rectangular Bost–Arakelov–Hadamard Minor Slope Inequality on `ℤ[i]`**:
Let `U : Matrix (Fin m) (Fin n) GaussianInt` be a rectangular Gaussian-integer shtuka operator,
`α ∈ ℤ[i]` a split Gaussian prime of odd prime norm `q = N(α)` (`q ≠ 2`), and `r ≥ 1` an
`𝔽_q`-residue rank lower bound witnessed by an `r × r` submatrix `U_{rIdx, cIdx}` whose reduction
in `GaussianInt ⧸ Ideal.span {α} ≅ ZMod q` has nonzero determinant.
If across a finite set `S` of primes, coprime-to-`p` row basis-change detectors
`L p : Matrix (Fin m) (Fin m) GaussianInt` expose row divisibilities
`(p : GaussianInt) ^ (e p a) ∣ (L p * U) a b` with `E p ≤ ∑ a ∈ J, e p a` on every `r`-subset
`J ⊆ Fin m`, and every selected row has Euclidean norm `√(∑_{k < r} ‖U_{rIdx u, cIdx k}‖^2) ≤ H_row`
(`0 < H_row`), then:
1. `α ∤ (U.submatrix rIdx cIdx).det` and `(U.submatrix rIdx cIdx).det ≠ 0` in `ℤ[i]`;
2. `∑_{p ∈ S} ((E p : ℝ) / (r : ℝ)) * log p ≤ (1 / (r : ℝ)) * log ‖((U.submatrix rIdx cIdx).det : ℂ)‖ ≤ log H_row`. -/
theorem rectangular_arakelov_minor_slope_bound {m n r : ℕ} (hr : 1 ≤ r)
    (U : Matrix (Fin m) (Fin n) GaussianInt)
    {α : GaussianInt} (rIdx : Fin r → Fin m) (cIdx : Fin r → Fin n)
    (hmod_det :
      ((U.submatrix rIdx cIdx).map
        (Ideal.Quotient.mk (Ideal.span ({α} : Set GaussianInt)))).det ≠ 0)
    (S : Finset ℕ) (hprimes : ∀ p ∈ S, Nat.Prime p)
    (L : ℕ → Matrix (Fin m) (Fin m) GaussianInt)
    (e : ℕ → Fin m → ℕ) (E : ℕ → ℕ)
    (hcopL : ∀ p ∈ S, Nat.Coprime p (Zsqrtd.norm (L p).det).natAbs)
    (hdetect : ∀ p ∈ S, ∀ a : Fin m, ∀ b : Fin n,
      (p : GaussianInt) ^ (e p a) ∣ ((L p) * U) a b)
    (hmin_sum : ∀ p ∈ S, ∀ J : Finset (Fin m), J.card = r → E p ≤ ∑ a ∈ J, e p a)
    {H_row : ℝ} (hH_pos : 0 < H_row)
    (hrow_le : ∀ u : Fin r,
      (∑ v : Fin r, ‖((U (rIdx u) (cIdx v) : GaussianInt) : ℂ)‖ ^ 2) ≤ H_row ^ 2) :
    let Δ : GaussianInt := (U.submatrix rIdx cIdx).det
    ¬(α ∣ Δ) ∧ Δ ≠ 0 ∧
      ∑ p ∈ S, ((E p : ℝ) / (r : ℝ)) * Real.log (p : ℝ) ≤
        (1 / (r : ℝ)) * Real.log ‖(Δ : ℂ)‖ ∧
      (1 / (r : ℝ)) * Real.log ‖(Δ : ℂ)‖ ≤ Real.log H_row := by
  intro Δ
  let mkQ := Ideal.Quotient.mk (Ideal.span ({α} : Set GaussianInt))
  have hmap_det : ((U.submatrix rIdx cIdx).map mkQ).det = mkQ Δ :=
    (RingHom.map_det mkQ (U.submatrix rIdx cIdx)).symm
  have hnot_dvd_α : ¬(α ∣ Δ) := by
    intro hdvd
    apply hmod_det
    rw [hmap_det, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hdvd
  have hΔ_ne0 : Δ ≠ 0 := fun h0 => hnot_dvd_α (h0 ▸ dvd_zero α)
  have hΔ_norm_pos : 0 < Zsqrtd.norm Δ := by
    have hneq : Zsqrtd.norm Δ = Δ.re ^ 2 + Δ.im ^ 2 := by simp only [Zsqrtd.norm]; ring
    rw [hneq]
    by_contra hle
    have hre0 : Δ.re ^ 2 = 0 := by nlinarith [sq_nonneg Δ.re, sq_nonneg Δ.im]
    have him0 : Δ.im ^ 2 = 0 := by nlinarith [sq_nonneg Δ.re, sq_nonneg Δ.im]
    apply hΔ_ne0
    ext
    · exact eq_zero_of_pow_eq_zero hre0
    · exact eq_zero_of_pow_eq_zero him0
  have hΔ_natAbs_ne0 : (Zsqrtd.norm Δ).natAbs ≠ 0 :=
    (Int.natAbs_pos.mpr hΔ_norm_pos.ne').ne'
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  -- Cauchy–Binet divisibility at each `p ∈ S`
  have hval_p : ∀ p ∈ S, 2 * E p ≤ padicValNat p (Zsqrtd.norm Δ).natAbs := by
    intro p hp
    have hp_prime : Nat.Prime p := hprimes p hp
    haveI : Fact p.Prime := ⟨hp_prime⟩
    let Q : Matrix (Fin m) (Fin n) GaussianInt :=
      Matrix.of fun a b => Classical.choose (hdetect p hp a b)
    have hLU : (L p) * U =
        Matrix.diagonal (fun a : Fin m => (p : GaussianInt) ^ (e p a)) * Q := by
      apply Matrix.ext
      intro a b
      rw [Matrix.diagonal_mul]
      exact Classical.choose_spec (hdetect p hp a b)
    have hadj_U : (L p).det • U =
        (L p).adjugate * Matrix.diagonal (fun a : Fin m => (p : GaussianInt) ^ (e p a)) * Q := by
      calc (L p).det • U
          = ((L p).adjugate * (L p)) * U := by
              rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
        _ = (L p).adjugate * ((L p) * U) := Matrix.mul_assoc _ _ _
        _ = (L p).adjugate * Matrix.diagonal (fun a : Fin m => (p : GaussianInt) ^ (e p a)) * Q := by
              rw [hLU, Matrix.mul_assoc]
    let A_sub : Matrix (Fin r) (Fin m) GaussianInt := (L p).adjugate.submatrix rIdx id
    let B_sub : Matrix (Fin m) (Fin r) GaussianInt := Q.submatrix id cIdx
    have hsub_eq : (L p).det • (U.submatrix rIdx cIdx) =
        A_sub * Matrix.diagonal (fun a : Fin m => (p : GaussianInt) ^ (e p a)) * B_sub := by
      apply Matrix.ext
      intro u v
      have h1 := congrFun (congrFun hadj_U (rIdx u)) (cIdx v)
      simpa only [Matrix.submatrix_apply, Matrix.smul_apply, A_sub, B_sub, Matrix.mul_assoc,
        Matrix.mul_apply, id_eq] using h1
    have hdet_sub : ((L p).det) ^ r * Δ =
        (A_sub * Matrix.diagonal (fun a : Fin m => (p : GaussianInt) ^ (e p a)) * B_sub).det := by
      have h1 := congrArg Matrix.det hsub_eq
      rwa [Matrix.det_smul, Fintype.card_fin] at h1
    have hcb : (p : GaussianInt) ^ (E p) ∣ ((L p).det) ^ r * Δ := by
      rw [hdet_sub]
      refine cauchy_binet_diagonal_minor_divisibility A_sub _ B_sub _ fun J hJ => ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_dvd_pow (p : GaussianInt) (hmin_sum p hp J hJ)
    rcases hcb with ⟨W_q, hWq⟩
    have hnorm_eq := congrArg (fun z : GaussianInt => (Zsqrtd.norm z).natAbs) hWq
    have hp_pow_norm : (Zsqrtd.norm ((p : GaussianInt) ^ (E p))).natAbs = p ^ (2 * E p) := by
      induction (E p) with
      | zero => simp [Zsqrtd.norm]
      | succ k ih =>
          rw [pow_succ, Zsqrtd.norm_mul, Int.natAbs_mul, ih]
          have hp2 : (Zsqrtd.norm (p : GaussianInt)).natAbs = p ^ 2 := by
            have h2 : Zsqrtd.norm (p : GaussianInt) = ((p ^ 2 : ℕ) : ℤ) := by
              change (p : ℤ) * (p : ℤ) - (-1) * (0 * 0) = ((p ^ 2 : ℕ) : ℤ); push_cast; ring
            rw [h2, Int.natAbs_natCast]
          rw [hp2, Nat.mul_add, mul_one, pow_add]
    have hL_pow_norm_all : ∀ k : ℕ,
        (Zsqrtd.norm (((L p).det) ^ k)).natAbs = ((Zsqrtd.norm (L p).det).natAbs) ^ k := by
      intro k
      induction k with
      | zero => simp [Zsqrtd.norm]
      | succ s ih => rw [pow_succ, Zsqrtd.norm_mul, Int.natAbs_mul, ih, pow_succ]
    have hL_pow_norm :
        (Zsqrtd.norm (((L p).det) ^ r)).natAbs = ((Zsqrtd.norm (L p).det).natAbs) ^ r :=
      hL_pow_norm_all r
    simp only [Zsqrtd.norm_mul, Int.natAbs_mul, hp_pow_norm, hL_pow_norm] at hnorm_eq
    have hdvd_prod : p ^ (2 * E p) ∣ ((Zsqrtd.norm (L p).det).natAbs) ^ r * (Zsqrtd.norm Δ).natAbs :=
      ⟨(Zsqrtd.norm W_q).natAbs, hnorm_eq⟩
    have hcop_pow : Nat.Coprime (p ^ (2 * E p)) (((Zsqrtd.norm (L p).det).natAbs) ^ r) :=
      ((hcopL p hp).pow_right r).pow_left (2 * E p)
    exact (padicValNat_dvd_iff_le hΔ_natAbs_ne0).mp (hcop_pow.dvd_of_dvd_mul_left hdvd_prod)
  have hadelic := intrinsic_gaussianInt_valuation_sum_le_two_log_norm S hΔ_ne0 hprimes
  have hsum_le :
      2 * (∑ p ∈ S, (E p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ S, (padicValNat p (Zsqrtd.norm Δ).natAbs : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (hprimes p hp).one_lt.le)
    have hv : 2 * (E p : ℝ) ≤ (padicValNat p (Zsqrtd.norm Δ).natAbs : ℝ) := by
      exact_mod_cast hval_p p hp
    calc 2 * ((E p : ℝ) * Real.log (p : ℝ))
        = (2 * (E p : ℝ)) * Real.log (p : ℝ) := by ring
      _ ≤ (padicValNat p (Zsqrtd.norm Δ).natAbs : ℝ) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hv hlog_nn
  have hslope_le :
      ∑ p ∈ S, ((E p : ℝ) / (r : ℝ)) * Real.log (p : ℝ) ≤
        (1 / (r : ℝ)) * Real.log ‖(Δ : ℂ)‖ := by
    have h1 : ∑ p ∈ S, (E p : ℝ) * Real.log (p : ℝ) ≤ Real.log ‖(Δ : ℂ)‖ := by linarith
    have hdiv := div_le_div_of_nonneg_right h1 hr_pos.le
    have hrew : (∑ p ∈ S, (E p : ℝ) * Real.log (p : ℝ)) / (r : ℝ) =
        ∑ p ∈ S, ((E p : ℝ) / (r : ℝ)) * Real.log (p : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hrew] at hdiv
    simpa [one_div, div_eq_inv_mul] using hdiv
  -- Hadamard archimedean bound on `(U.submatrix rIdx cIdx).map GaussianInt.toComplex`
  let U_sub_C : Matrix (Fin r) (Fin r) ℂ := (U.submatrix rIdx cIdx).map GaussianInt.toComplex
  have hdet_C : U_sub_C.det = (Δ : ℂ) :=
    (RingHom.map_det GaussianInt.toComplex (U.submatrix rIdx cIdx)).symm
  have hhad := complex_hadamard_det_sq_le_prod_row_l2 U_sub_C
  rw [hdet_C] at hhad
  have hprod_le : (∏ u : Fin r, ∑ v : Fin r, ‖U_sub_C u v‖ ^ 2) ≤ (H_row ^ 2) ^ r := by
    calc (∏ u : Fin r, ∑ v : Fin r, ‖U_sub_C u v‖ ^ 2)
        ≤ ∏ _u : Fin r, (H_row ^ 2) :=
          Finset.prod_le_prod (fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _)
            (fun u _ => hrow_le u)
      _ = (H_row ^ 2) ^ r := by simp [Finset.prod_const]
  have hΔ_C_pos : 0 < ‖(Δ : ℂ)‖ := norm_pos_iff.mpr (by
    intro h0
    apply hΔ_ne0
    exact GaussianInt.toComplex_injective (by simpa using h0))
  have hnorm_le_pow : ‖(Δ : ℂ)‖ ≤ H_row ^ r := by
    have hsq : ‖(Δ : ℂ)‖ ^ 2 ≤ (H_row ^ r) ^ 2 := by
      calc ‖(Δ : ℂ)‖ ^ 2 ≤ (H_row ^ 2) ^ r := hhad.trans hprod_le
        _ = (H_row ^ r) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (pow_nonneg hH_pos.le r) hsq
  have hlog_le : (1 / (r : ℝ)) * Real.log ‖(Δ : ℂ)‖ ≤ Real.log H_row := by
    have h1 := Real.log_le_log hΔ_C_pos hnorm_le_pow
    rw [Real.log_pow] at h1
    rw [one_div, inv_mul_le_iff₀ hr_pos]
    linarith
  exact ⟨hnot_dvd_α, hΔ_ne0, hslope_le, hlog_le⟩

/-! ## Section 3. Submodular Support Split, Closed-Form Aperture & Reflection Integrals, & Hall Matchings -/

/-- **Exact Pointwise Submodular Convex-Hull Support Identity**:
For any base holding support `hU : ℝ` and two child wall supports `hA, hB : ℝ`,
`max hU hA + max hU hB - hU - max hU (max hA hB) = max (min hA hB - hU) 0`. -/
theorem submodular_support_split_identity (hU hA hB : ℝ) :
    max hU hA + max hU hB - hU - max hU (max hA hB) = max (min hA hB - hU) 0 := by
  rcases le_total hA hB with hAB | hBA
  · rw [min_eq_left hAB, max_eq_right hAB]
    rcases le_total hU hA with hUA | hAU
    · rw [max_eq_right hUA, max_eq_right (hUA.trans hAB), max_eq_left (sub_nonneg.mpr hUA)]
      ring
    · rw [max_eq_left hAU, max_eq_right (sub_nonpos.mpr hAU)]
      ring
  · rw [min_eq_right hBA, max_eq_left hBA]
    rcases le_total hU hB with hUB | hBU
    · rw [max_eq_right hUB, max_eq_right (hUB.trans hBA), max_eq_left (sub_nonneg.mpr hUB)]
      ring
    · rw [max_eq_left hBU, max_eq_right (sub_nonpos.mpr hBU)]
      ring

/-- **Exact Fan-Split Quadrant Angular Overlap Integral & `2 D₀^2 / L` Wall Bound**:
For any wall height `D₀ > 0` and wall distance `L > 0`, the unit-circle quadrant overlap integral
`∫ φ in 0..(π / 2), max (2 D₀ cos φ - L sin φ) 0` evaluates in closed form to
`√(L^2 + 4 D₀^2) - L` and is bounded above by `2 D₀^2 / L`. -/
theorem fan_split_quadrant_overlap_exact_and_bound {D₀ L : ℝ} (hD : 0 < D₀) (hL : 0 < L) :
    (∫ φ in (0 : ℝ)..(Real.pi / 2), max (2 * D₀ * Real.cos φ - L * Real.sin φ) 0) =
      Real.sqrt (L ^ 2 + 4 * D₀ ^ 2) - L ∧
    Real.sqrt (L ^ 2 + 4 * D₀ ^ 2) - L ≤ 2 * D₀ ^ 2 / L := by
  let φ₀ : ℝ := Real.arctan (2 * D₀ / L)
  have hφ₀_pos : 0 < φ₀ := Real.arctan_pos.mpr (by positivity)
  have hφ₀_lt : φ₀ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hrad_pos : 0 < L ^ 2 + 4 * D₀ ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (L ^ 2 + 4 * D₀ ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have h1_add_sq : 1 + (2 * D₀ / L) ^ 2 = (L ^ 2 + 4 * D₀ ^ 2) / L ^ 2 := by
    field_simp [hL.ne']; ring
  have hsqrt_ratio : Real.sqrt (1 + (2 * D₀ / L) ^ 2) =
      Real.sqrt (L ^ 2 + 4 * D₀ ^ 2) / L := by
    rw [h1_add_sq, Real.sqrt_div hrad_pos.le, Real.sqrt_sq hL.le]
  have hcos_φ₀ : Real.cos φ₀ = L / Real.sqrt (L ^ 2 + 4 * D₀ ^ 2) := by
    dsimp [φ₀]
    rw [Real.cos_arctan, hsqrt_ratio, one_div_div]
  have hsin_φ₀ : Real.sin φ₀ = 2 * D₀ / Real.sqrt (L ^ 2 + 4 * D₀ ^ 2) := by
    dsimp [φ₀]
    rw [Real.sin_arctan, hsqrt_ratio]
    field_simp [hL.ne', hsqrt_pos.ne']
  have hzero_at_φ₀ : 2 * D₀ * Real.cos φ₀ - L * Real.sin φ₀ = 0 := by
    rw [hcos_φ₀, hsin_φ₀]
    field_simp [hsqrt_pos.ne']
    ring
  have hcont : Continuous (fun φ : ℝ => max (2 * D₀ * Real.cos φ - L * Real.sin φ) 0) :=
    ((continuous_const.mul Real.continuous_cos).sub
      (continuous_const.mul Real.continuous_sin)).max continuous_const
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := φ₀) (c := Real.pi / 2)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 φ₀)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) φ₀ (Real.pi / 2))
  have hint_left :
      (∫ φ in (0 : ℝ)..φ₀, max (2 * D₀ * Real.cos φ - L * Real.sin φ) 0) =
        Real.sqrt (L ^ 2 + 4 * D₀ ^ 2) - L := by
    have hcongr : Set.EqOn (fun φ : ℝ => max (2 * D₀ * Real.cos φ - L * Real.sin φ) 0)
        (fun φ : ℝ => 2 * D₀ * Real.cos φ - L * Real.sin φ) (Set.uIcc 0 φ₀) := by
      intro φ hφ
      rw [Set.uIcc_of_le hφ₀_pos.le] at hφ
      have hcos_ge : Real.cos φ₀ ≤ Real.cos φ :=
        Real.cos_le_cos_of_nonneg_of_le_pi hφ.1 (hφ₀_lt.le.trans (by linarith [Real.pi_pos])) hφ.2
      have hsin_le : Real.sin φ ≤ Real.sin φ₀ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hφ.1]) hφ₀_lt.le hφ.2
      refine max_eq_left ?_
      nlinarith [hzero_at_φ₀]
    rw [intervalIntegral.integral_congr hcongr]
    let F_anti : ℝ → ℝ := fun φ => 2 * D₀ * Real.sin φ + L * Real.cos φ
    have hderiv : ∀ φ ∈ Set.uIcc 0 φ₀,
        HasDerivAt F_anti (2 * D₀ * Real.cos φ - L * Real.sin φ) φ := by
      intro φ _
      have h1 := (Real.hasDerivAt_sin φ).const_mul (2 * D₀)
      have h2 := (Real.hasDerivAt_cos φ).const_mul L
      convert h1.add h2 using 1
      ring
    have hint_F := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.mul Real.continuous_cos).sub
        (continuous_const.mul Real.continuous_sin)).intervalIntegrable
          (μ := MeasureTheory.volume) 0 φ₀)
    rw [hint_F]
    dsimp [F_anti]
    rw [Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_add, hsin_φ₀, hcos_φ₀]
    have hsq : Real.sqrt (L ^ 2 + 4 * D₀ ^ 2) * Real.sqrt (L ^ 2 + 4 * D₀ ^ 2) =
        L ^ 2 + 4 * D₀ ^ 2 := Real.mul_self_sqrt hrad_pos.le
    have hnum : 2 * D₀ * (2 * D₀ / Real.sqrt (L ^ 2 + 4 * D₀ ^ 2)) +
        L * (L / Real.sqrt (L ^ 2 + 4 * D₀ ^ 2)) = Real.sqrt (L ^ 2 + 4 * D₀ ^ 2) := by
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hsqrt_pos.ne']
      linarith [hsq]
    linarith [hnum]
  have hint_right :
      (∫ φ in φ₀..(Real.pi / 2), max (2 * D₀ * Real.cos φ - L * Real.sin φ) 0) = 0 := by
    have hcongr0 : Set.EqOn (fun φ : ℝ => max (2 * D₀ * Real.cos φ - L * Real.sin φ) 0)
        (fun _ : ℝ => (0 : ℝ)) (Set.uIcc φ₀ (Real.pi / 2)) := by
      intro φ hφ
      rw [Set.uIcc_of_le hφ₀_lt.le] at hφ
      have hcos_le : Real.cos φ ≤ Real.cos φ₀ :=
        Real.cos_le_cos_of_nonneg_of_le_pi hφ₀_pos.le (by linarith [Real.pi_pos, hφ.2]) hφ.1
      have hsin_ge : Real.sin φ₀ ≤ Real.sin φ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hφ₀_pos]) hφ.2 hφ.1
      refine max_eq_right ?_
      nlinarith [hzero_at_φ₀]
    rw [intervalIntegral.integral_congr hcongr0, intervalIntegral.integral_zero]
  have hupper : Real.sqrt (L ^ 2 + 4 * D₀ ^ 2) - L ≤ 2 * D₀ ^ 2 / L := by
    have hsq_le : L ^ 2 + 4 * D₀ ^ 2 ≤ (L + 2 * D₀ ^ 2 / L) ^ 2 := by
      have hexp : (L + 2 * D₀ ^ 2 / L) ^ 2 = L ^ 2 + 4 * D₀ ^ 2 + (2 * D₀ ^ 2 / L) ^ 2 := by
        field_simp [hL.ne']; ring
      nlinarith [sq_nonneg (2 * D₀ ^ 2 / L)]
    have hsqrt_le : Real.sqrt (L ^ 2 + 4 * D₀ ^ 2) ≤ L + 2 * D₀ ^ 2 / L := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ L + 2 * D₀ ^ 2 / L)]
      exact Real.sqrt_le_sqrt hsq_le
    linarith
  exact ⟨by rw [← hsplit, hint_left, hint_right, add_zero], hupper⟩

/-- The exact CM carry-tower aperture constant
`Δ = (1 / 2) * (3 / √10 - 2 / √5) = (1 / 2) ∫_2^3 ((1 + t^2) √(1 + t^2))⁻¹ dt > 1 / 38`. -/
def cmApertureDelta : ℝ :=
  (1 / 2 : ℝ) * (3 / Real.sqrt 10 - 2 / Real.sqrt 5)

/-- **Closed-Form CM Aperture Integral & Strict Rational Lower Bound (`1 / 38 < Δ`)**:
Evaluates `(1 / 2) ∫_2^3 ((1 + t^2) * √(1 + t^2))⁻¹ dt = cmApertureDelta` and proves
`1 / 38 < cmApertureDelta` (`0 < cmApertureDelta`). -/
theorem cmApertureDelta_integral_and_lower_bound :
    (1 / 2 : ℝ) * (∫ t in (2 : ℝ)..3, 1 / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) =
      cmApertureDelta ∧
    (1 / 38 : ℝ) < cmApertureDelta ∧ 0 < cmApertureDelta := by
  let F : ℝ → ℝ := fun t => t / Real.sqrt (1 + t ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) 3,
      HasDerivAt F (1 / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) t := by
    intro t _
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hsqrt_ne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hd_poly : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t) using 1
      norm_num
    have hd_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2))
        (t / Real.sqrt (1 + t ^ 2)) t := by
      convert hd_poly.sqrt hpos.ne' using 1
      field_simp [hsqrt_ne]
    convert (hasDerivAt_id' t).div hd_sqrt hsqrt_ne using 1
    have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hpos.le
    field_simp [hpos.ne', hsqrt_ne]
    rw [hsq]; ring
  have hcont : ContinuousOn (fun t : ℝ => 1 / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2)))
      (Set.uIcc (2 : ℝ) 3) := by
    intro t _
    have hpos : 0 < 1 + t ^ 2 := by positivity
    exact (continuousAt_const.div
      ((continuousAt_const.add (continuousAt_id.pow 2)).mul
        ((continuousAt_const.add (continuousAt_id.pow 2)).sqrt))
      (mul_pos hpos (Real.sqrt_pos.mpr hpos)).ne').continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (μ := MeasureTheory.volume))
  have heval : (1 / 2 : ℝ) * (F 3 - F 2) = cmApertureDelta := by
    dsimp [F, cmApertureDelta]
    norm_num
  have hsqrt10_lt : Real.sqrt 10 < 19 / 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 6)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5_gt : (38 / 17 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 38 / 17)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h10_gt : (18 / 19 : ℝ) < 3 / Real.sqrt 10 := by
    have h1 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3)
      (Real.sqrt_pos.mpr (by norm_num)) hsqrt10_lt
    norm_num at h1
    exact h1
  have h5_lt : 2 / Real.sqrt 5 < 17 / 19 := by
    have h1 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 38 / 17) hsqrt5_gt
    norm_num at h1
    exact h1
  have hgt_38 : (1 / 38 : ℝ) < cmApertureDelta := by
    dsimp [cmApertureDelta]
    linarith
  exact ⟨by rw [hint]; exact heval, hgt_38, by linarith⟩

/-- **Unfolded-Strip Mirror Reflection Integral & `1 / (2 T)` Tail Bound**:
For every cutoff `T ≥ 1`,
1. `(1 / 2) ∫_1^T (u - 1) / ((1 + u^2) * √(1 + u^2)) du = (1 / 2)(√2 - (T + 1) / √(T^2 + 1))`;
2. The tail loss from the full cone value `(√2 - 1) / 2` satisfies
   `0 ≤ (1 / 2) * ((T + 1) / √(T^2 + 1) - 1) ≤ 1 / (2 * T)`. -/
theorem unfoldedReflection_mirror_integral_and_tail_bound {T : ℝ} (hT : 1 ≤ T) :
    (1 / 2 : ℝ) * (∫ u in (1 : ℝ)..T, (u - 1) / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))) =
      (1 / 2 : ℝ) * (Real.sqrt 2 - (T + 1) / Real.sqrt (T ^ 2 + 1)) ∧
    0 ≤ (1 / 2 : ℝ) * ((T + 1) / Real.sqrt (T ^ 2 + 1) - 1) ∧
    (1 / 2 : ℝ) * ((T + 1) / Real.sqrt (T ^ 2 + 1) - 1) ≤ 1 / (2 * T) := by
  let G : ℝ → ℝ := fun u => -(u + 1) / Real.sqrt (1 + u ^ 2)
  have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) T,
      HasDerivAt G ((u - 1) / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))) u := by
    intro u _
    have hpos : 0 < 1 + u ^ 2 := by positivity
    have hsqrt_ne : Real.sqrt (1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hd_num : HasDerivAt (fun x : ℝ => -(x + 1)) (-1) u := by
      simpa only [add_zero] using ((hasDerivAt_id' u).add (hasDerivAt_const u (1 : ℝ))).neg
    have hd_poly : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u := by
      convert (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow 2 u) using 1
      norm_num
    have hd_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2))
        (u / Real.sqrt (1 + u ^ 2)) u := by
      convert hd_poly.sqrt hpos.ne' using 1
      field_simp [hsqrt_ne]
    convert hd_num.div hd_sqrt hsqrt_ne using 1
    have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hpos.le
    field_simp [hpos.ne', hsqrt_ne]
    rw [hsq]; ring
  have hcont : ContinuousOn (fun u : ℝ => (u - 1) / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)))
      (Set.uIcc (1 : ℝ) T) := by
    intro u _
    have hpos : 0 < 1 + u ^ 2 := by positivity
    exact ((continuousAt_id.sub continuousAt_const).div
      ((continuousAt_const.add (continuousAt_id.pow 2)).mul
        ((continuousAt_const.add (continuousAt_id.pow 2)).sqrt))
      (mul_pos hpos (Real.sqrt_pos.mpr hpos)).ne').continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (μ := MeasureTheory.volume))
  have hG1 : G 1 = -Real.sqrt 2 := by
    dsimp [G]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    norm_num
    field_simp [hne2]
    linarith [hsq2]
  have hGT : G T = -(T + 1) / Real.sqrt (T ^ 2 + 1) := by
    dsimp [G]; rw [add_comm 1 (T ^ 2)]
  have heval : (1 / 2 : ℝ) * (G T - G 1) =
      (1 / 2 : ℝ) * (Real.sqrt 2 - (T + 1) / Real.sqrt (T ^ 2 + 1)) := by
    rw [hGT, hG1]; ring
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hradT : 0 < T ^ 2 + 1 := by positivity
  have hsqrtT_pos : 0 < Real.sqrt (T ^ 2 + 1) := Real.sqrt_pos.mpr hradT
  have hlow : 1 ≤ (T + 1) / Real.sqrt (T ^ 2 + 1) := by
    rw [one_le_div hsqrtT_pos]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ T + 1)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hhigh : (T + 1) / Real.sqrt (T ^ 2 + 1) ≤ 1 + 1 / T := by
    rw [div_le_iff₀ hsqrtT_pos]
    have h1 : 0 ≤ (1 + 1 / T) * Real.sqrt (T ^ 2 + 1) := by positivity
    rw [← Real.sqrt_sq (by positivity : 0 ≤ T + 1), ← Real.sqrt_sq h1]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt hradT.le]
    have hexp : (1 + 1 / T) ^ 2 * (T ^ 2 + 1) = (T + 1) ^ 2 + (1 + 1 / T) ^ 2 := by
      field_simp [hT_pos.ne']
    rw [hexp]
    have hnn : 0 ≤ (1 + 1 / T) ^ 2 := sq_nonneg _
    linarith
  refine ⟨by rw [hint]; exact heval, by linarith, ?_⟩
  have hhalf : 1 / (2 * T) = (1 / 2 : ℝ) * (1 / T) := by ring
  linarith

/-- **Hall's Regular Bipartite Bijection Theorem**:
Let `rel : α → β → Prop` be a decidable bipartite relation between finite types `α, β` that is
regular of positive degree `k ≥ 1` on both sides (`∀ a, #{b | rel a b} = k` and
`∀ b, #{a | rel a b} = k`). Then `Fintype.card α = Fintype.card β` and there exists a bijection
`σ : α ≃ β` satisfying `∀ a : α, rel a (σ a)`. -/
theorem regular_bipartite_exists_bijection {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (rel : α → β → Prop) [∀ a b, Decidable (rel a b)]
    {k : ℕ} (hk : 1 ≤ k)
    (hleft : ∀ a : α, (Finset.univ.filter (fun b : β => rel a b)).card = k)
    (hright : ∀ b : β, (Finset.univ.filter (fun a : α => rel a b)).card = k) :
    Fintype.card α = Fintype.card β ∧ ∃ σ : α ≃ β, ∀ a : α, rel a (σ a) := by
  let t : α → Finset β := fun a => Finset.univ.filter (fun b => rel a b)
  let tRev : β → Finset α := fun b => Finset.univ.filter (fun a => rel a b)
  have htotal : k * Fintype.card α = k * Fintype.card β := by
    have h1 : (∑ a : α, (t a).card) = k * Fintype.card α := by
      simp only [t, hleft, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have h2 : (∑ b : β, (tRev b).card) = k * Fintype.card β := by
      simp only [tRev, hright, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have hdouble : (∑ a : α, (t a).card) = ∑ b : β, (tRev b).card := by
      simp only [t, tRev, Finset.card_filter]
      exact Finset.sum_comm
    linarith
  have hcard_eq : Fintype.card α = Fintype.card β :=
    Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le Nat.zero_lt_one hk) htotal
  have hhall : ∀ s : Finset α, s.card ≤ (s.biUnion t).card := by
    intro s
    have hsum_s : k * s.card = ∑ a ∈ s, (t a).card := by
      simp only [t, hleft, Finset.sum_const, smul_eq_mul, mul_comm]
    have hle_biUnion : (∑ a ∈ s, (t a).card) ≤ k * (s.biUnion t).card := by
      have hswap : (∑ a ∈ s, (t a).card) =
          ∑ b ∈ s.biUnion t, (s.filter (fun a => rel a b)).card := by
        calc (∑ a ∈ s, (t a).card)
            = ∑ a ∈ s, ∑ b ∈ s.biUnion t, (if rel a b then 1 else 0) := by
                refine Finset.sum_congr rfl fun a ha => ?_
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                  smul_eq_mul, mul_one]
                congr 1
                ext b
                simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
                exact ⟨fun h => ⟨⟨a, ha, h⟩, h⟩, fun h => h.2⟩
          _ = ∑ b ∈ s.biUnion t, ∑ a ∈ s, (if rel a b then 1 else 0) := Finset.sum_comm
          _ = ∑ b ∈ s.biUnion t, (s.filter (fun a => rel a b)).card := by
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.card_filter]
      rw [hswap]
      calc (∑ b ∈ s.biUnion t, (s.filter (fun a => rel a b)).card)
          ≤ ∑ _b ∈ s.biUnion t, k := by
              refine Finset.sum_le_sum fun b _ => ?_
              rw [← hright b]
              exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))
        _ = k * (s.biUnion t).card := by
              simp only [Finset.sum_const, smul_eq_mul, mul_comm]
    exact Nat.le_of_mul_le_mul_left (by omega) (lt_of_lt_of_le Nat.zero_lt_one hk)
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩
  refine ⟨hcard_eq, ⟨Equiv.ofBijective f hf_bij, fun a => ?_⟩⟩
  exact (Finset.mem_filter.mp (hfmem a)).2

/-- Subtype of full-row-rank `d × L` matrices over a field `𝔽`
(`Function.Surjective A.mulVecLin`). -/
def FullRowRankMatrix (d L : ℕ) (𝔽 : Type*) [Field 𝔽] : Type _ :=
  {A : Matrix (Fin d) (Fin L) 𝔽 // Function.Surjective A.mulVecLin}

/-- **Full-Row-Rank Bilinear Outer-Product Bijection Theorem**:
Over any finite field `𝔽`, whenever `1 ≤ d` and `2 * d ≤ L`, for every vector `v : Fin d → 𝔽`
(including `v = 0`) there exists a bijection
`σ_v : FullRowRankMatrix d L 𝔽 ≃ FullRowRankMatrix d L 𝔽` satisfying
`A.1 * (σ_v A).1ᵀ = Matrix.of (fun i j => v i * v j)` for every full-row-rank matrix `A`. -/
theorem fullRowRank_outerProduct_bijection {d L : ℕ} (_hd : 1 ≤ d) (hL : 2 * d ≤ L)
    (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] (v : Fin d → 𝔽) :
    Nonempty (FullRowRankMatrix d L 𝔽) ∧
      ∃ σ : FullRowRankMatrix d L 𝔽 ≃ FullRowRankMatrix d L 𝔽,
        ∀ A : FullRowRankMatrix d L 𝔽,
          A.1 * (σ A).1.transpose = Matrix.of (fun i j : Fin d => v i * v j) := by
  classical
  letI : Fintype (FullRowRankMatrix d L 𝔽) := Subtype.fintype _
  let V_out : Matrix (Fin d) (Fin d) 𝔽 := Matrix.of fun i j => v i * v j
  -- Canonical full-row-rank witnesses `A₀ = [I_d, 0, 0]` and `B₀ = [v vᵀ, I_d, 0]`
  let A₀_mat : Matrix (Fin d) (Fin L) 𝔽 :=
    Matrix.of fun i j => if (j : ℕ) = (i : ℕ) then 1 else 0
  have hA₀_surj : Function.Surjective A₀_mat.mulVecLin := by
    intro w
    refine ⟨fun j => if h : (j : ℕ) < d then w ⟨(j : ℕ), h⟩ else 0, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A₀_mat, Matrix.of_apply]
    have hi_lt_L : (i : ℕ) < L := lt_of_lt_of_le i.isLt (by omega)
    let j_i : Fin L := ⟨(i : ℕ), hi_lt_L⟩
    rw [Finset.sum_eq_single j_i]
    · simp [j_i, i.isLt]
    · intro j _ hj_ne
      have hval_ne : (j : ℕ) ≠ (i : ℕ) := fun h => hj_ne (Fin.ext h)
      simp [hval_ne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j_i))
  let A₀ : FullRowRankMatrix d L 𝔽 := ⟨A₀_mat, hA₀_surj⟩
  let B₀_mat : Matrix (Fin d) (Fin L) 𝔽 :=
    Matrix.of fun i j =>
      if h : (j : ℕ) < d then v i * v ⟨(j : ℕ), h⟩
      else if (j : ℕ) = d + (i : ℕ) then 1 else 0
  have hB₀_surj : Function.Surjective B₀_mat.mulVecLin := by
    intro w
    refine ⟨fun j =>
      if h : d ≤ (j : ℕ) ∧ (j : ℕ) < 2 * d then w ⟨(j : ℕ) - d, by omega⟩ else 0, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, B₀_mat, Matrix.of_apply]
    let j_di : Fin L := ⟨d + (i : ℕ), by omega⟩
    rw [Finset.sum_eq_single j_di]
    · have hnot_lt : ¬((j_di : ℕ) < d) := by dsimp [j_di]; omega
      have hband : d ≤ (j_di : ℕ) ∧ (j_di : ℕ) < 2 * d := by dsimp [j_di]; omega
      simp [j_di, hnot_lt, hband]
    · intro j _ hj_ne
      by_cases hj_lt : (j : ℕ) < d
      · have hnot_band : ¬(d ≤ (j : ℕ) ∧ (j : ℕ) < 2 * d) := by omega
        simp [hj_lt, hnot_band]
      · have hval_ne : (j : ℕ) ≠ d + (i : ℕ) := fun h => hj_ne (Fin.ext h)
        simp [hj_lt, hval_ne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j_di))
  let B₀ : FullRowRankMatrix d L 𝔽 := ⟨B₀_mat, hB₀_surj⟩
  have hA₀B₀ : A₀.1 * B₀.1.transpose = V_out := by
    ext i k
    simp only [A₀, B₀, A₀_mat, B₀_mat, V_out, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply]
    let j_i : Fin L := ⟨(i : ℕ), by omega⟩
    rw [Finset.sum_eq_single j_i]
    · simp [j_i, i.isLt, mul_comm]
    · intro j _ hj_ne
      have hval_ne : (j : ℕ) ≠ (i : ℕ) := fun h => hj_ne (Fin.ext h)
      simp [hval_ne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j_i))
  -- Transitivity of `GL_L(𝔽)` on `FullRowRankMatrix d L 𝔽`: every `A` satisfies `A.1 * G = A₀.1`
  have hGL_trans : ∀ A : FullRowRankMatrix d L 𝔽,
      ∃ G : (Matrix (Fin L) (Fin L) 𝔽)ˣ, A.1 * (G : Matrix (Fin L) (Fin L) 𝔽) = A₀.1 := by
    intro A
    let u : Fin d → (Fin L → 𝔽) :=
      fun i => Classical.choose (A.2 (Pi.single i 1))
    have hu_spec : ∀ i : Fin d, A.1.mulVecLin (u i) = Pi.single i 1 :=
      fun i => Classical.choose_spec (A.2 (Pi.single i 1))
    let K : Submodule 𝔽 (Fin L → 𝔽) := LinearMap.ker A.1.mulVecLin
    have hdL : d ≤ L := by omega
    have hK_dim : Module.finrank 𝔽 K = L - d := by
      have hrn := LinearMap.finrank_range_add_finrank_ker A.1.mulVecLin
      have hrange_top : LinearMap.range A.1.mulVecLin = ⊤ :=
        LinearMap.range_eq_top.mpr A.2
      rw [hrange_top, finrank_top, Module.finrank_pi, Module.finrank_pi,
        Fintype.card_fin, Fintype.card_fin] at hrn
      change d + Module.finrank 𝔽 K = L at hrn
      omega
    let bK : Module.Basis (Fin (Module.finrank 𝔽 K)) 𝔽 K := Module.finBasis 𝔽 K
    have hc_sub_lt : ∀ {c : Fin L}, ¬((c : ℕ) < d) → (c : ℕ) - d < Module.finrank 𝔽 K := by
      intro c hc; rw [hK_dim]; have := c.isLt; omega
    let G_mat : Matrix (Fin L) (Fin L) 𝔽 :=
      Matrix.of fun r c =>
        if h : (c : ℕ) < d then u ⟨(c : ℕ), h⟩ r
        else (bK ⟨(c : ℕ) - d, hc_sub_lt h⟩ : Fin L → 𝔽) r
    have hAG : A.1 * G_mat = A₀.1 := by
      ext i c
      by_cases hc : (c : ℕ) < d
      · have hcol : (fun r => G_mat r c) = u ⟨(c : ℕ), hc⟩ := by
          ext r; simp [G_mat, hc]
        have hmul : (A.1 * G_mat) i c = (A.1.mulVecLin (u ⟨(c : ℕ), hc⟩)) i := by
          simp only [Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ← hcol]
        rw [hmul, hu_spec ⟨(c : ℕ), hc⟩]
        simp only [A₀, A₀_mat, Matrix.of_apply, Pi.single_apply]
        by_cases hci : (c : ℕ) = (i : ℕ)
        · have heq_fin : i = (⟨(c : ℕ), hc⟩ : Fin d) := Fin.ext hci.symm
          rw [if_pos heq_fin, if_pos hci]
        · have hne_fin : i ≠ (⟨(c : ℕ), hc⟩ : Fin d) := fun h => hci (congrArg Fin.val h).symm
          rw [if_neg hne_fin, if_neg hci]
      · have hcol : (fun r => G_mat r c) = (bK ⟨(c : ℕ) - d, hc_sub_lt hc⟩ : Fin L → 𝔽) := by
          ext r; simp [G_mat, hc]
        have hmul : (A.1 * G_mat) i c =
            (A.1.mulVecLin (bK ⟨(c : ℕ) - d, hc_sub_lt hc⟩ : Fin L → 𝔽)) i := by
          simp only [Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ← hcol]
        have hker : A.1.mulVecLin (bK ⟨(c : ℕ) - d, hc_sub_lt hc⟩ : Fin L → 𝔽) = 0 :=
          (bK ⟨(c : ℕ) - d, hc_sub_lt hc⟩).2
        rw [hmul, hker]
        have hci : (c : ℕ) ≠ (i : ℕ) := by have := i.isLt; omega
        simp [A₀, A₀_mat, hci]
    have hG_inj : Function.Injective G_mat.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have hAx0 : A₀.1.mulVecLin x = 0 := by
        rw [← hAG, Matrix.mulVecLin_mul, LinearMap.comp_apply, hx, map_zero]
      have hx_first : ∀ c : Fin L, (c : ℕ) < d → x c = 0 := by
        intro c hc
        have hi := congrFun hAx0 ⟨(c : ℕ), hc⟩
        simp only [Pi.zero_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
          A₀, A₀_mat, Matrix.of_apply] at hi
        rw [Finset.sum_eq_single c] at hi
        · simpa using hi
        · intro c' _ hc'_ne
          have hne : (c' : ℕ) ≠ (c : ℕ) := fun h => hc'_ne (Fin.ext h)
          simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ c))
      have hm_add_lt : ∀ m : Fin (Module.finrank 𝔽 K), d + (m : ℕ) < L := by
        intro m
        have hm : (m : ℕ) < L - d := lt_of_lt_of_eq m.isLt hK_dim
        omega
      let coeffK : Fin (Module.finrank 𝔽 K) → 𝔽 :=
        fun m => x ⟨d + (m : ℕ), hm_add_lt m⟩
      let embK : Fin (Module.finrank 𝔽 K) → Fin L :=
        fun m => ⟨d + (m : ℕ), hm_add_lt m⟩
      have hembK_inj : Function.Injective embK := fun m₁ m₂ h =>
        Fin.ext (by have := congrArg Fin.val h; dsimp [embK] at this; omega)
      have himg_eq : Finset.univ.image embK = Finset.univ.filter (fun c : Fin L => d ≤ (c : ℕ)) := by
        ext c
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, embK]
        constructor
        · rintro ⟨m, hmc⟩
          have hval : d + (m : ℕ) = (c : ℕ) := congrArg Fin.val hmc
          omega
        · intro hdc
          have hc_not_lt : ¬((c : ℕ) < d) := not_lt.mpr hdc
          refine ⟨⟨(c : ℕ) - d, hc_sub_lt hc_not_lt⟩, Fin.ext (by dsimp; omega)⟩
      have hsum_bK : (∑ m : Fin (Module.finrank 𝔽 K), coeffK m • bK m) = 0 := by
        apply Subtype.ext
        ext r
        have hxr := congrFun hx r
        simp only [Pi.zero_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hxr
        have hsub_sum :
            (∑ c : Fin L, G_mat r c * x c) =
              ∑ c ∈ Finset.univ.filter (fun c : Fin L => d ≤ (c : ℕ)), G_mat r c * x c := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hnot => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
          rw [hx_first c hnot, mul_zero]
        rw [hsub_sum, ← himg_eq, Finset.sum_image (fun _ _ _ _ h => hembK_inj h)] at hxr
        have hcoe : ∀ (S : Finset (Fin (Module.finrank 𝔽 K))),
            ((∑ m ∈ S, coeffK m • bK m : K) : Fin L → 𝔽) r =
              ∑ m ∈ S, (bK m : Fin L → 𝔽) r * coeffK m := by
          intro S
          induction S using Finset.cons_induction with
          | empty => rfl
          | cons m S hm ih =>
              rw [Finset.sum_cons, Finset.sum_cons, Submodule.coe_add, Pi.add_apply, ih,
                SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        change ((∑ m : Fin (Module.finrank 𝔽 K), coeffK m • bK m : K) : Fin L → 𝔽) r = 0
        rw [hcoe Finset.univ, ← hxr]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hnot_lt : ¬((embK m : ℕ) < d) := by dsimp [embK]; omega
        have hm_eq : (⟨(embK m : ℕ) - d, hc_sub_lt hnot_lt⟩ : Fin (Module.finrank 𝔽 K)) = m :=
          Fin.ext (by dsimp [embK]; omega)
        simp only [G_mat, Matrix.of_apply, hnot_lt, ↓reduceDIte, hm_eq, coeffK, embK]
      have hcoeff0 : ∀ m : Fin (Module.finrank 𝔽 K), coeffK m = 0 :=
        Fintype.linearIndependent_iff.mp bK.linearIndependent coeffK hsum_bK
      ext c
      by_cases hc : (c : ℕ) < d
      · exact hx_first c hc
      · let m_c : Fin (Module.finrank 𝔽 K) := ⟨(c : ℕ) - d, hc_sub_lt hc⟩
        have hc_eq : embK m_c = c := Fin.ext (by dsimp [embK, m_c]; omega)
        have h0 := hcoeff0 m_c
        dsimp [coeffK] at h0
        simpa [embK, hc_eq] using h0
    have hG_bij : Function.Bijective G_mat.mulVecLin :=
      (Fintype.bijective_iff_injective_and_card G_mat.mulVecLin).mpr ⟨hG_inj, rfl⟩
    let v_inv : Fin L → (Fin L → 𝔽) :=
      fun c => Classical.choose (hG_bij.2 (Pi.single c 1))
    have hv_inv : ∀ c : Fin L, G_mat.mulVecLin (v_inv c) = Pi.single c 1 :=
      fun c => Classical.choose_spec (hG_bij.2 (Pi.single c 1))
    let G_inv : Matrix (Fin L) (Fin L) 𝔽 := Matrix.of fun r c => v_inv c r
    have hmul_right : G_mat * G_inv = 1 := by
      ext r c
      have h1 := congrFun (hv_inv c) r
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, G_inv, Matrix.of_apply,
        Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
    have hmul_left : G_inv * G_mat = 1 := by
      have hmulVec_id : ∀ x : Fin L → 𝔽, (G_inv * G_mat).mulVecLin x = x := by
        intro x
        apply hG_inj
        rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, ← Matrix.mul_assoc, hmul_right,
          Matrix.one_mul]
      ext r c
      have h1 := congrFun (hmulVec_id (Pi.single c 1)) r
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
      simpa only [Matrix.one_apply, eq_comm] using h1
    exact ⟨⟨G_mat, G_inv, hmul_right, hmul_left⟩, hAG⟩
  -- Every `A` has the same positive neighbor count `k₀ ≥ 1` as `A₀`, and symmetry gives right regularity
  let rel : FullRowRankMatrix d L 𝔽 → FullRowRankMatrix d L 𝔽 → Prop :=
    fun A B => A.1 * B.1.transpose = V_out
  let k₀ : ℕ := (Finset.univ.filter (fun B : FullRowRankMatrix d L 𝔽 => rel A₀ B)).card
  have hk₀_pos : 1 ≤ k₀ :=
    Finset.card_pos.mpr ⟨B₀, Finset.mem_filter.mpr ⟨Finset.mem_univ B₀, hA₀B₀⟩⟩
  have hmul_surj_transpose : ∀ (B : FullRowRankMatrix d L 𝔽) (H : (Matrix (Fin L) (Fin L) 𝔽)ˣ),
      Function.Surjective (B.1 * (H : Matrix (Fin L) (Fin L) 𝔽).transpose).mulVecLin := by
    intro B H w
    obtain ⟨y, hy⟩ := B.2 w
    refine ⟨((↑(H⁻¹) : Matrix (Fin L) (Fin L) 𝔽).transpose).mulVecLin y, ?_⟩
    have htr_inv : (H : Matrix (Fin L) (Fin L) 𝔽).transpose *
        (↑(H⁻¹) : Matrix (Fin L) (Fin L) 𝔽).transpose = 1 := by
      rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, Matrix.mul_assoc,
      htr_inv, Matrix.mul_one, hy]
  have hleft_reg : ∀ A : FullRowRankMatrix d L 𝔽,
      (Finset.univ.filter (fun B => rel A B)).card = k₀ := by
    intro A
    obtain ⟨G, hAG⟩ := hGL_trans A
    let toF : FullRowRankMatrix d L 𝔽 → FullRowRankMatrix d L 𝔽 :=
      fun B => ⟨B.1 * (G : Matrix (Fin L) (Fin L) 𝔽).transpose, hmul_surj_transpose B G⟩
    let invF : FullRowRankMatrix d L 𝔽 → FullRowRankMatrix d L 𝔽 :=
      fun B' => ⟨B'.1 * (↑(G⁻¹) : Matrix (Fin L) (Fin L) 𝔽).transpose,
        hmul_surj_transpose B' (G⁻¹)⟩
    have hleft_inv : ∀ B, invF (toF B) = B := by
      intro B
      apply Subtype.ext
      simp only [toF, invF, Matrix.mul_assoc, ← Matrix.transpose_mul, Units.inv_mul,
        Matrix.transpose_one, Matrix.mul_one]
    have hrel_iff : ∀ B, rel A (toF B) ↔ rel A₀ B := by
      intro B
      dsimp [rel, toF]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc, hAG]
    symm
    refine Finset.card_bij (fun B _ => toF B)
      (fun B hB => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hrel_iff B).mpr (Finset.mem_filter.mp hB).2⟩)
      (fun B₁ B₂ _ _ h => by have := congrArg invF h; simpa [hleft_inv] using this)
      (fun B' hB' => ?_)
    refine ⟨invF B', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hto_inv : toF (invF B') = B' := by
        apply Subtype.ext
        simp only [toF, invF, Matrix.mul_assoc, ← Matrix.transpose_mul, Units.mul_inv,
          Matrix.transpose_one, Matrix.mul_one]
      rw [← hrel_iff (invF B'), hto_inv]
      exact (Finset.mem_filter.mp hB').2
    · apply Subtype.ext
      simp only [toF, invF, Matrix.mul_assoc, ← Matrix.transpose_mul, Units.mul_inv,
        Matrix.transpose_one, Matrix.mul_one]
  have hrel_symm : ∀ A B : FullRowRankMatrix d L 𝔽, rel A B ↔ rel B A := by
    intro A B
    have hV_symm : V_out.transpose = V_out := by
      ext i j; simp [V_out, mul_comm]
    constructor <;> intro h
    · have ht := congrArg Matrix.transpose h
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, hV_symm] at ht
    · have ht := congrArg Matrix.transpose h
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, hV_symm] at ht
  have hright_reg : ∀ B : FullRowRankMatrix d L 𝔽,
      (Finset.univ.filter (fun A => rel A B)).card = k₀ := by
    intro B
    have hfilt : Finset.univ.filter (fun A => rel A B) =
        Finset.univ.filter (fun A => rel B A) := by
      ext A; simp [hrel_symm]
    rw [hfilt, hleft_reg B]
  rcases regular_bipartite_exists_bijection rel hk₀_pos hleft_reg hright_reg with ⟨_, σ, hσ⟩
  exact ⟨⟨A₀⟩, σ, hσ⟩

/-! ## Section 4. Convex Carry Extrapolation, `ℤ[i]` Carry Box Entropy, & Three-Stage Frobenius Cascade -/

/-- **Convex Carry Extrapolation & Balanced `τ = R^(-1/2)` Error Decay**:
1. Let `D : ℝ → ℝ` be convex on `[0, 1]` with `D 0 = 0`, `0 < τ ≤ 1`, and
   `n * (τ * Δ * log q - ε) ≤ D τ`. Then `n * (Δ * log q - ε / τ) ≤ D 1`, and for any auxiliary
   carry increments `0 ≤ a₀` and `a₁ ≤ n * τ * I_F * log q`,
   `n * (Δ * log q - ε / τ - τ * I_F * log q) ≤ D 1 + a₀ - a₁`.
2. Choosing `τ = 1 / √R` (`0 < R`, `1 ≤ R`) with `ε ≤ C_err / R` (`0 ≤ C_err`, `0 ≤ I_F`, `1 ≤ q`)
   bounds the combined per-digit carry loss `ε / τ + τ * I_F * log q` by
   `(C_err + I_F * log q) / √R`. -/
theorem convex_carry_extrapolation_lower_bound :
    (∀ {D : ℝ → ℝ}, ConvexOn ℝ (Set.Icc (0 : ℝ) 1) D → D 0 = 0 →
      ∀ {τ n Δ log_q ε a₀ a₁ I_F : ℝ},
        0 < τ → τ ≤ 1 →
        n * (τ * Δ * log_q - ε) ≤ D τ →
        0 ≤ a₀ → a₁ ≤ n * τ * I_F * log_q →
        n * (Δ * log_q - ε / τ) ≤ D 1 ∧
          n * (Δ * log_q - ε / τ - τ * I_F * log_q) ≤ D 1 + a₀ - a₁) ∧
    (∀ {R C_err I_F log_q ε : ℝ},
      1 ≤ R → 0 ≤ C_err → 0 ≤ I_F → 0 ≤ log_q → ε ≤ C_err / R →
      let τ : ℝ := 1 / Real.sqrt R
      ε / τ + τ * I_F * log_q ≤ (C_err + I_F * log_q) / Real.sqrt R) := by
  constructor
  · intro D hconv hD0 τ n Δ log_q ε a₀ a₁ I_F hτ_pos hτ_le1 hlow_τ ha₀ ha₁
    have hsec : D τ ≤ τ * D 1 := by
      have hcomb := hconv.2 (Set.left_mem_Icc.mpr zero_le_one)
        (Set.right_mem_Icc.mpr zero_le_one) (sub_nonneg.mpr hτ_le1) hτ_pos.le (by ring)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hD0] at hcomb
      exact hcomb
    have hD1 : n * (Δ * log_q - ε / τ) ≤ D 1 := by
      have h1 : n * (τ * Δ * log_q - ε) ≤ τ * D 1 := hlow_τ.trans hsec
      have hdiv := (div_le_div_iff_of_pos_right hτ_pos).mpr h1
      have hleft : n * (τ * Δ * log_q - ε) / τ = n * (Δ * log_q - ε / τ) := by
        field_simp [hτ_pos.ne']
      have hright : τ * D 1 / τ = D 1 := mul_div_cancel_left₀ (D 1) hτ_pos.ne'
      linarith
    refine ⟨hD1, ?_⟩
    linarith
  · intro R C_err I_F log_q ε hR1 _ _ _ hε τ
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
    have hτ_pos : 0 < τ := by dsimp [τ]; positivity
    have hdiv_le : ε / τ ≤ C_err / Real.sqrt R := by
      calc ε / τ ≤ (C_err / R) / (1 / Real.sqrt R) :=
            div_le_div_of_nonneg_right hε hτ_pos.le
        _ = C_err * Real.sqrt R / R := by field_simp [hR_pos.ne', hsqrt_pos.ne']
        _ = C_err / Real.sqrt R := by
            have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR_pos.le
            rw [div_eq_div_iff hR_pos.ne' hsqrt_pos.ne']
            nlinarith [hsq]
    have hmul_eq : τ * I_F * log_q = (I_F * log_q) / Real.sqrt R := by
      dsimp [τ]; ring
    linarith [show C_err / Real.sqrt R + (I_F * log_q) / Real.sqrt R =
      (C_err + I_F * log_q) / Real.sqrt R by ring]

/-- **Gaussian-Integer Euclidean Norm-Ball Lattice-Point Count & Box Entropy Bound**:
For any `R_rad ≥ 0`, every `z ∈ ℤ[i]` with `‖(z : ℂ)‖ ≤ R_rad` belongs to the explicit finite
lattice box `gaussianIntNormBox R_rad` of cardinality `(2 * ⌊R_rad⌋₊ + 1)^2`, whose logarithmic
cardinality satisfies `Real.log (card : ℝ) ≤ 2 * Real.log (2 * R_rad + 1)`. -/
def gaussianIntNormBox (R_rad : ℝ) : Finset GaussianInt :=
  let B : ℤ := (⌊R_rad⌋₊ : ℤ)
  ((Finset.Icc (-B) B) ×ˢ (Finset.Icc (-B) B)).map
    ⟨fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt),
      fun ⟨_, _⟩ ⟨_, _⟩ h => Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)⟩

theorem gaussianInt_norm_ball_card_le {R_rad : ℝ} (hR : 0 ≤ R_rad) :
    (∀ z : GaussianInt, ‖(z : ℂ)‖ ≤ R_rad → z ∈ gaussianIntNormBox R_rad) ∧
    (gaussianIntNormBox R_rad).card = (2 * ⌊R_rad⌋₊ + 1) ^ 2 ∧
    Real.log ((gaussianIntNormBox R_rad).card : ℝ) ≤ 2 * Real.log (2 * R_rad + 1) := by
  have hmem : ∀ z : GaussianInt, ‖(z : ℂ)‖ ≤ R_rad → z ∈ gaussianIntNormBox R_rad := by
    intro z hz
    have hnorm_sq : (z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2 ≤ R_rad ^ 2 := by
      have h1 : ‖(z : ℂ)‖ ^ 2 ≤ R_rad ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hz 2
      have h2 : ‖(z : ℂ)‖ ^ 2 = (z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
        ring
      linarith
    have hre_abs : |z.re| ≤ (⌊R_rad⌋₊ : ℤ) := by
      have hre_R : |(z.re : ℝ)| ≤ R_rad := by
        have hsq : |(z.re : ℝ)| ^ 2 ≤ R_rad ^ 2 := by
          rw [sq_abs]; nlinarith [sq_nonneg (z.im : ℝ)]
        exact le_of_pow_le_pow_left₀ two_ne_zero hR hsq
      have hnat : z.re.natAbs ≤ ⌊R_rad⌋₊ :=
        Nat.le_floor (by simpa [Nat.cast_natAbs] using hre_R)
      have habs_eq : |z.re| = (z.re.natAbs : ℤ) := Int.abs_eq_natAbs z.re
      rw [habs_eq]
      exact_mod_cast hnat
    have him_abs : |z.im| ≤ (⌊R_rad⌋₊ : ℤ) := by
      have him_R : |(z.im : ℝ)| ≤ R_rad := by
        have hsq : |(z.im : ℝ)| ^ 2 ≤ R_rad ^ 2 := by
          rw [sq_abs]; nlinarith [sq_nonneg (z.re : ℝ)]
        exact le_of_pow_le_pow_left₀ two_ne_zero hR hsq
      have hnat : z.im.natAbs ≤ ⌊R_rad⌋₊ :=
        Nat.le_floor (by simpa [Nat.cast_natAbs] using him_R)
      have habs_eq : |z.im| = (z.im.natAbs : ℤ) := Int.abs_eq_natAbs z.im
      rw [habs_eq]
      exact_mod_cast hnat
    rcases abs_le.mp hre_abs with ⟨hre_low, hre_high⟩
    rcases abs_le.mp him_abs with ⟨him_low, him_high⟩
    simp only [gaussianIntNormBox, Finset.mem_map, Finset.mem_product, Finset.mem_Icc]
    exact ⟨(z.re, z.im), ⟨⟨hre_low, hre_high⟩, ⟨him_low, him_high⟩⟩, by ext <;> rfl⟩
  have hcard : (gaussianIntNormBox R_rad).card = (2 * ⌊R_rad⌋₊ + 1) ^ 2 := by
    simp only [gaussianIntNormBox, Finset.card_map, Finset.card_product, Int.card_Icc]
    have h1 : (((⌊R_rad⌋₊ : ℤ) + 1 - -(⌊R_rad⌋₊ : ℤ)).toNat) = 2 * ⌊R_rad⌋₊ + 1 := by omega
    rw [h1, sq]
  have hlog_le : Real.log ((gaussianIntNormBox R_rad).card : ℝ) ≤
      2 * Real.log (2 * R_rad + 1) := by
    rw [hcard]
    have hpos1 : (0 : ℝ) < ((2 * ⌊R_rad⌋₊ + 1 : ℕ) : ℝ) := by positivity
    have hle_R : ((2 * ⌊R_rad⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * R_rad + 1 := by
      have hfl : (⌊R_rad⌋₊ : ℝ) ≤ R_rad := Nat.floor_le hR
      push_cast; linarith
    have h1 : (((2 * ⌊R_rad⌋₊ + 1) ^ 2 : ℕ) : ℝ) = ((2 * ⌊R_rad⌋₊ + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
      push_cast; ring
    rw [h1, Real.log_pow]
    have h2 := Real.log_le_log hpos1 hle_R
    have htwo : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [htwo]
    linarith
  exact ⟨hmem, hcard, hlog_le⟩

/-- **Exact Three-Share CM Algebraic-Integer Carry Norm & Box Entropy Theorem**:
Let `α ∈ ℤ[i]` have norm `q = N(α) ≥ 1`, let `w = y - ∑_{j ∈ Ico m N} z_j ∈ ℤ[i]`, and let
`U₁, U₂, U₃ ∈ ℤ[i]` be balanced mod-`α^N` lifts (`‖(U_i : ℂ)‖ ≤ (√q)^N / √2`) satisfying
`w - U₁ - U₂ - U₃ = α^N * C` for an algebraic-integer carry `C ∈ ℤ[i]`. Then:
1. `‖(C : ℂ)‖ ≤ 3 / √2 + (‖(y : ℂ)‖ + ∑_{j ∈ Ico m N} ‖(z_j : ℂ)‖) / (√q)^N`;
2. `C ∈ gaussianIntNormBox R_carry` with
   `Real.log ((gaussianIntNormBox R_carry).card : ℝ) ≤ 2 * Real.log (2 * R_carry + 1)`. -/
theorem threeShare_cmCarry_norm_and_box_entropy
    {α : GaussianInt} {q : ℕ} (hq : 1 ≤ q) (hnorm : Zsqrtd.norm α = (q : ℤ))
    {m N : ℕ} (y : GaussianInt) (z : ℕ → GaussianInt)
    (U₁ U₂ U₃ C : GaussianInt)
    (hU₁ : ‖(U₁ : ℂ)‖ ≤ (Real.sqrt (q : ℝ)) ^ N / Real.sqrt 2)
    (hU₂ : ‖(U₂ : ℂ)‖ ≤ (Real.sqrt (q : ℝ)) ^ N / Real.sqrt 2)
    (hU₃ : ‖(U₃ : ℂ)‖ ≤ (Real.sqrt (q : ℝ)) ^ N / Real.sqrt 2)
    (hcarry : (y - ∑ j ∈ Finset.Ico m N, z j) - U₁ - U₂ - U₃ = α ^ N * C) :
    let R_carry : ℝ :=
      3 / Real.sqrt 2 +
        (‖(y : ℂ)‖ + ∑ j ∈ Finset.Ico m N, ‖(z j : ℂ)‖) / (Real.sqrt (q : ℝ)) ^ N
    ‖(C : ℂ)‖ ≤ R_carry ∧
      C ∈ gaussianIntNormBox R_carry ∧
      Real.log ((gaussianIntNormBox R_carry).card : ℝ) ≤ 2 * Real.log (2 * R_carry + 1) := by
  intro R_carry
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq)
  have hsqrt_q_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hpow_pos : 0 < (Real.sqrt (q : ℝ)) ^ N := pow_pos hsqrt_q_pos N
  have hα_norm : ‖(α : ℂ)‖ = Real.sqrt (q : ℝ) := by
    have hsq : ‖(α : ℂ)‖ ^ 2 = (q : ℝ) := by
      have h1 : Zsqrtd.norm α = α.re ^ 2 + α.im ^ 2 := by simp only [Zsqrtd.norm]; ring
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        ← GaussianInt.intCast_re, ← GaussianInt.intCast_im, ← sq, ← sq]
      have h2 : (α.re : ℝ) ^ 2 + (α.im : ℝ) ^ 2 = (Zsqrtd.norm α : ℝ) := by
        rw [h1]; push_cast; ring
      rw [h2, hnorm]; norm_cast
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hαN_C : (Real.sqrt (q : ℝ)) ^ N * ‖(C : ℂ)‖ =
      ‖(((y - ∑ j ∈ Finset.Ico m N, z j) - U₁ - U₂ - U₃ : GaussianInt) : ℂ)‖ := by
    have hcast := congrArg (fun x : GaussianInt => ‖(x : ℂ)‖) hcarry
    change ‖((GaussianInt.toComplex) _)‖ = ‖(GaussianInt.toComplex (α ^ N * C))‖ at hcast
    rw [map_mul, map_pow, norm_mul, norm_pow, hα_norm] at hcast
    exact hcast.symm
  have htri :
      ‖(((y - ∑ j ∈ Finset.Ico m N, z j) - U₁ - U₂ - U₃ : GaussianInt) : ℂ)‖ ≤
        ‖(y : ℂ)‖ + (∑ j ∈ Finset.Ico m N, ‖(z j : ℂ)‖) +
          3 * ((Real.sqrt (q : ℝ)) ^ N / Real.sqrt 2) := by
    change ‖(GaussianInt.toComplex ((y - ∑ j ∈ Finset.Ico m N, z j) - U₁ - U₂ - U₃))‖ ≤ _
    simp only [map_sub, map_sum]
    have h1 := norm_sub_le ((((y : ℂ) - ∑ j ∈ Finset.Ico m N, (z j : ℂ)) - (U₁ : ℂ)) - (U₂ : ℂ)) (U₃ : ℂ)
    have h2 := norm_sub_le (((y : ℂ) - ∑ j ∈ Finset.Ico m N, (z j : ℂ)) - (U₁ : ℂ)) (U₂ : ℂ)
    have h3 := norm_sub_le ((y : ℂ) - ∑ j ∈ Finset.Ico m N, (z j : ℂ)) (U₁ : ℂ)
    have h4 := norm_sub_le (y : ℂ) (∑ j ∈ Finset.Ico m N, (z j : ℂ))
    have h5 := norm_sum_le (Finset.Ico m N) (fun j => (z j : ℂ))
    linarith
  have hC_le : ‖(C : ℂ)‖ ≤ R_carry := by
    have h1 : (Real.sqrt (q : ℝ)) ^ N * ‖(C : ℂ)‖ ≤
        ‖(y : ℂ)‖ + (∑ j ∈ Finset.Ico m N, ‖(z j : ℂ)‖) +
          3 * ((Real.sqrt (q : ℝ)) ^ N / Real.sqrt 2) := by
      linarith [hαN_C, htri]
    have hdiv := (le_div_iff₀' hpow_pos).mpr h1
    have hrew : (‖(y : ℂ)‖ + (∑ j ∈ Finset.Ico m N, ‖(z j : ℂ)‖) +
        3 * ((Real.sqrt (q : ℝ)) ^ N / Real.sqrt 2)) / (Real.sqrt (q : ℝ)) ^ N = R_carry := by
      dsimp [R_carry]
      field_simp [hpow_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      ring
    rwa [hrew] at hdiv
  have hR_nn : 0 ≤ R_carry := (norm_nonneg _).trans hC_le
  rcases gaussianInt_norm_ball_card_le hR_nn with ⟨hmem, _, hlog⟩
  exact ⟨hC_le, hmem C hC_le, hlog⟩

/-- **Three-Stage Frobenius Scale-Cascade Exponential Decay Theorem**:
Formalizes the three-stage high-scale-to-full-circle Frobenius cascade:
1. At Stage 3 (`m ≥ 2`, `0 < κ`, `12 / κ ≤ C₀`), a surplus `r₃ ≥ (κ * C₀ / 2) * log m` satisfies
   `Real.exp (- (r₃ / 2)) ≤ (m : ℝ) ^ (-3 : ℝ)` and `3 * log m ≤ r₃`;
2. Even across `B₃ ≤ C₃ * (m : ℝ) ^ 2` Stage-3 batches (`0 ≤ C₃`), the Stage-3 exponential batch
   cost `B₃ * Real.exp (- (r₃ / 2)) / r₃` is bounded above by `C₃ / (3 * (m : ℝ) * log m)`. -/
theorem threeStage_frobenius_cascade_bound {m : ℕ} (hm : 2 ≤ m)
    {κ C₀ r₃ B₃ C₃ : ℝ} (hκ : 0 < κ) (hC₀ : 12 / κ ≤ C₀)
    (hr₃ : (κ * C₀ / 2) * Real.log (m : ℝ) ≤ r₃)
    (hC₃ : 0 ≤ C₃) (hB₃ : B₃ ≤ C₃ * (m : ℝ) ^ 2) :
    3 * Real.log (m : ℝ) ≤ r₃ / 2 ∧
      Real.exp (-(r₃ / 2)) ≤ (m : ℝ) ^ (-3 : ℝ) ∧
      B₃ * Real.exp (-(r₃ / 2)) / r₃ ≤ C₃ / (3 * (m : ℝ) * Real.log (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hm)
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hm)
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
  have hκC₀ : 12 ≤ κ * C₀ := by
    have h1 := (div_le_iff₀' hκ).mp hC₀
    linarith
  have hr₃_half : 3 * Real.log (m : ℝ) ≤ r₃ / 2 := by
    have h1 : 6 * Real.log (m : ℝ) ≤ (κ * C₀ / 2) * Real.log (m : ℝ) := by
      nlinarith [hlog_pos, hκC₀]
    linarith
  have hr₃_pos : 0 < r₃ := by linarith [mul_pos (by norm_num : (0 : ℝ) < 3) hlog_pos]
  have hexp_le : Real.exp (-(r₃ / 2)) ≤ (m : ℝ) ^ (-3 : ℝ) := by
    have h1 : -(r₃ / 2) ≤ -3 * Real.log (m : ℝ) := by linarith
    have h2 := Real.exp_le_exp.mpr h1
    have h3 : Real.exp (-3 * Real.log (m : ℝ)) = (m : ℝ) ^ (-3 : ℝ) := by
      rw [Real.rpow_def_of_pos hm_pos, mul_comm]
    rwa [h3] at h2
  have hstage3 : B₃ * Real.exp (-(r₃ / 2)) / r₃ ≤ C₃ / (3 * (m : ℝ) * Real.log (m : ℝ)) := by
    have hnum_le : B₃ * Real.exp (-(r₃ / 2)) ≤ C₃ * (m : ℝ) ^ (-1 : ℝ) := by
      have hm_pow : (m : ℝ) ^ 2 * (m : ℝ) ^ (-3 : ℝ) = (m : ℝ) ^ (-1 : ℝ) := by
        rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_add hm_pos]
        norm_num
      by_cases hB_nn : 0 ≤ B₃
      · calc B₃ * Real.exp (-(r₃ / 2))
            ≤ (C₃ * (m : ℝ) ^ 2) * (m : ℝ) ^ (-3 : ℝ) :=
              mul_le_mul hB₃ hexp_le (Real.exp_pos _).le (by positivity)
          _ = C₃ * ((m : ℝ) ^ 2 * (m : ℝ) ^ (-3 : ℝ)) := by ring
          _ = C₃ * (m : ℝ) ^ (-1 : ℝ) := by rw [hm_pow]
      · have hneg : B₃ * Real.exp (-(r₃ / 2)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hB_nn) (Real.exp_pos _).le
        exact hneg.trans (by positivity)
    have hden_ge : 6 * Real.log (m : ℝ) ≤ r₃ := by linarith
    have hden_ge3 : 3 * Real.log (m : ℝ) ≤ r₃ := by linarith
    calc B₃ * Real.exp (-(r₃ / 2)) / r₃
        ≤ (C₃ * (m : ℝ) ^ (-1 : ℝ)) / r₃ :=
          div_le_div_of_nonneg_right hnum_le hr₃_pos.le
      _ ≤ (C₃ * (m : ℝ) ^ (-1 : ℝ)) / (3 * Real.log (m : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge3
      _ = C₃ / (3 * (m : ℝ) * Real.log (m : ℝ)) := by
          rw [Real.rpow_neg_one]
          field_simp [hm_pos.ne', hlog_pos.ne']
  exact ⟨hr₃_half, hexp_le, hstage3⟩

/-! ## Section 5. Concrete Digit-Circuit Producer for `CMShtukaCarryTowerRealization` & RH Reducers -/

/-- **Concrete CM Digit-Circuit & Three-Share Carry-Tower Package on `(W, u)`**:
Replaces abstract `Delta_slope` and `log_C_card` record fields with our unconditionally proved
`cmApertureDelta = (1 / 2)(3 / √10 - 2 / √5) > 1 / 38`, balanced carry-extrapolation precisions
`R_prec j ≥ 1` (`τ_j = 1 / √(R_prec j)`), explicit Gaussian-integer carry box radius `R_carry ≥ 0`
(`log_C_card = 2 * log (2 * R_carry + 1)`), and three-stage Frobenius cascade upper error
`η_cascade`. -/
structure CMDigitCircuitTowerData (W : ScaleCalibratedCMShtukaWindow) (u : ℕ) where
  n_outputs : ℕ
  n_outputs_pos : 1 ≤ n_outputs
  A_digits : ℕ
  N_cutoff : ℕ
  cutoff_gt_mult : W.q ^ u < N_cutoff
  I_F : ℝ
  I_F_ge_aperture : cmApertureDelta ≤ I_F
  R_carry : ℝ
  R_carry_nonneg : 0 ≤ R_carry
  R_prec : ℕ → ℝ
  R_prec_ge_one : ∀ j ∈ Finset.Ico (W.q ^ u) N_cutoff, 1 ≤ R_prec j
  C_digit_err : ℝ
  C_digit_err_nonneg : 0 ≤ C_digit_err
  P_base : ℝ
  B_share : ℝ
  H_tot : ℝ
  J_tot : ℝ
  H_single : ℕ → ℝ
  J_single : ℕ → ℝ
  B_shift : ℕ → ℝ
  η_cascade : ℝ
  single_level_bound :
    ∀ j ∈ Finset.Ico (W.q ^ u) N_cutoff,
      H_single j + B_shift j - (n_outputs : ℝ) * (C_digit_err / R_prec j) ≤ J_single j
  carry_box_upper :
    H_tot ≤
      (∑ j ∈ Finset.Ico (W.q ^ u) N_cutoff, H_single j) + P_base + B_share +
        (n_outputs : ℝ) *
          ((N_cutoff : ℝ) * I_F * Real.log (W.q : ℝ) + 2 * Real.log (2 * R_carry + 1))
  aperture_residue_lower :
    (∑ j ∈ Finset.Ico (W.q ^ u) N_cutoff, J_single j) + P_base + B_share +
      (n_outputs : ℝ) *
        ((N_cutoff : ℝ) * cmApertureDelta * Real.log (W.q : ℝ) +
          (1 / 100 : ℝ) * (A_digits : ℝ) * cmApertureDelta * Real.log (W.q : ℝ) -
          ∑ j ∈ Finset.Ico (W.q ^ u) N_cutoff,
            ((C_digit_err + I_F * Real.log (W.q : ℝ)) / Real.sqrt (R_prec j))) ≤ J_tot
  frobenius_cascade_upper :
    (J_tot - H_tot - ∑ j ∈ Finset.Ico (W.q ^ u) N_cutoff, B_shift j) / (n_outputs : ℝ) ≤
      η_cascade
  aperture_gain_dominates :
    (N_cutoff : ℝ) * (I_F - cmApertureDelta) * Real.log (W.q : ℝ) +
      2 * Real.log (2 * R_carry + 1) +
      (∑ j ∈ Finset.Ico (W.q ^ u) N_cutoff,
        (C_digit_err / R_prec j +
          (C_digit_err + I_F * Real.log (W.q : ℝ)) / Real.sqrt (R_prec j))) +
      η_cascade <
        (1 / 100 : ℝ) * (A_digits : ℝ) * cmApertureDelta * Real.log (W.q : ℝ)

/-- **Concrete Digit-Circuit Producer for `CMShtukaCarryTowerRealization`**:
Every `D : CMDigitCircuitTowerData W u` canonically constructs a
`CMShtukaCarryTowerRealization W.toAllOdd` (absorbing the aperture taper
`N_cutoff * (I_F - cmApertureDelta) * log q` into the concrete carry-box allowance). -/
def cmDigitCircuitTower_produces_carryTowerRealization
    {W : ScaleCalibratedCMShtukaWindow} {u : ℕ} (D : CMDigitCircuitTowerData W u) :
    CMShtukaCarryTowerRealization W.toAllOdd where
  levels := Finset.Ico (W.q ^ u) D.N_cutoff
  n_norm := (D.n_outputs : ℝ)
  n_norm_pos := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one D.n_outputs_pos)
  P_base := D.P_base
  B_share := D.B_share
  N_len := (D.N_cutoff : ℝ)
  Delta_slope := cmApertureDelta
  Delta_slope_pos := cmApertureDelta_integral_and_lower_bound.2.2
  log_C_card :=
    (D.N_cutoff : ℝ) * (D.I_F - cmApertureDelta) * Real.log (W.q : ℝ) +
      2 * Real.log (2 * D.R_carry + 1)
  v_mult := 1 / 100
  A_digits := (D.A_digits : ℝ)
  η_adelic := D.η_cascade
  H_tot := D.H_tot
  J_tot := D.J_tot
  H_single := D.H_single
  J_single := D.J_single
  B_shift := D.B_shift
  b_err := fun j => D.C_digit_err / D.R_prec j
  eps_err := fun j => D.C_digit_err / Real.sqrt (D.R_prec j)
  tau_err := fun j => (D.I_F * Real.log (W.q : ℝ)) / Real.sqrt (D.R_prec j)
  single_level_shift := D.single_level_bound
  carry_upper_bound := by
    have h := D.carry_box_upper
    have hq_eq : (W.toAllOdd.q : ℝ) = (W.q : ℝ) := rfl
    rw [hq_eq]
    linarith [show (D.n_outputs : ℝ) *
        ((D.N_cutoff : ℝ) * cmApertureDelta * Real.log (W.q : ℝ) +
          ((D.N_cutoff : ℝ) * (D.I_F - cmApertureDelta) * Real.log (W.q : ℝ) +
            2 * Real.log (2 * D.R_carry + 1))) =
      (D.n_outputs : ℝ) *
        ((D.N_cutoff : ℝ) * D.I_F * Real.log (W.q : ℝ) + 2 * Real.log (2 * D.R_carry + 1)) by ring]
  window_residue_lower_bound := by
    have h := D.aperture_residue_lower
    have hq_eq : (W.toAllOdd.q : ℝ) = (W.q : ℝ) := rfl
    rw [hq_eq]
    have hsum_eq :
        (∑ j ∈ Finset.Ico (W.q ^ u) D.N_cutoff,
          (D.C_digit_err / Real.sqrt (D.R_prec j) +
            (D.I_F * Real.log (W.q : ℝ)) / Real.sqrt (D.R_prec j))) =
        ∑ j ∈ Finset.Ico (W.q ^ u) D.N_cutoff,
          ((D.C_digit_err + D.I_F * Real.log (W.q : ℝ)) / Real.sqrt (D.R_prec j)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rwa [hsum_eq]
  adelic_product_upper_bound := D.frobenius_cascade_upper
  extra_digit_surplus_dominates := by
    have h := D.aperture_gain_dominates
    have hq_eq : (W.toAllOdd.q : ℝ) = (W.q : ℝ) := rfl
    rw [hq_eq]
    have hsum_eq :
        (∑ j ∈ Finset.Ico (W.q ^ u) D.N_cutoff,
          (D.C_digit_err / D.R_prec j +
            D.C_digit_err / Real.sqrt (D.R_prec j) +
            (D.I_F * Real.log (W.q : ℝ)) / Real.sqrt (D.R_prec j))) =
        ∑ j ∈ Finset.Ico (W.q ^ u) D.N_cutoff,
          (D.C_digit_err / D.R_prec j +
            (D.C_digit_err + D.I_F * Real.log (W.q : ℝ)) / Real.sqrt (D.R_prec j)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rwa [hsum_eq]

/-- **Concrete CM Digit-Circuit Contradiction**:
No `ScaleCalibratedCMShtukaWindow` can support `CMDigitCircuitTowerData W u`. -/
theorem cmDigitCircuitTower_contradiction
    {W : ScaleCalibratedCMShtukaWindow} {u : ℕ} (D : CMDigitCircuitTowerData W u) : False :=
  assembled_cm_shtuka_functional_contradiction W.toAllOdd
    (cmDigitCircuitTower_produces_carryTowerRealization D)

/-- **Single-Hypothesis Concrete Digit-Circuit Reducer for Coupled `ζ`-RH ∧ `β`-GRH**:
Combines our unconditionally proved Input 1 (`not_RH_forces_asymptotic_splitPrime_cmShell_family`)
with `cmDigitCircuitTower_contradiction`. -/
theorem single_hypothesis_cmDigitCircuit_implies_RH_and_betaGRH
    (h_circuit :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ : ℕ) (R₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            R₀ ≤ ((W.q ^ u : ℕ) : ℝ) * W.margin →
            Nonempty (CMDigitCircuitTowerData W u)) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH := by
  refine single_hypothesis_cm_carryTower_implies_RH_and_betaGRH fun {ε} hε_pos hε_lt => ?_
  rcases h_circuit hε_pos hε_lt with ⟨q₀, R₀, hdata⟩
  refine ⟨q₀, R₀, fun W u hu hq hscale hlt_p hsurp => ?_⟩
  rcases hdata W u hu hq hscale hlt_p hsurp with ⟨D⟩
  exact ⟨cmDigitCircuitTower_produces_carryTowerRealization D⟩

/-- **Single-Hypothesis Concrete Digit-Circuit Reducer for Standalone `IntrinsicBetaCompletedRH` (`β`-GRH)**:
Closes standalone `β`-GRH from pure split-prime (`p % 4 = 1`) `CMDigitCircuitTowerData` with zero
class mixing and zero `h_beta_shell_extract` hypothesis. -/
theorem single_hypothesis_cmDigitCircuit_implies_standalone_betaGRH
    (h_circuit :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ : ℕ) (R₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            R₀ ≤ ((W.q ^ u : ℕ) : ℝ) * W.margin →
            Nonempty (CMDigitCircuitTowerData W u)) :
    IntrinsicBetaCompletedRH := by
  refine single_hypothesis_cm_carryTower_implies_standalone_betaGRH fun {ε} hε_pos hε_lt => ?_
  rcases h_circuit hε_pos hε_lt with ⟨q₀, R₀, hdata⟩
  refine ⟨q₀, R₀, fun W u hu hq hscale hlt_p hsurp => ?_⟩
  rcases hdata W u hu hq hscale hlt_p hsurp with ⟨D⟩
  exact ⟨cmDigitCircuitTower_produces_carryTowerRealization D⟩

/-- **Single-Hypothesis Concrete Digit-Circuit Reducer for Standalone `RiemannHypothesis` (`ζ`-RH)**:
Closes standalone `ζ`-RH from pure split-prime (`p % 4 = 1`) `CMDigitCircuitTowerData`. -/
theorem single_hypothesis_cmDigitCircuit_implies_standalone_zetaRH
    (h_circuit :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ : ℕ) (R₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            R₀ ≤ ((W.q ^ u : ℕ) : ℝ) * W.margin →
            Nonempty (CMDigitCircuitTowerData W u)) :
    RiemannHypothesis := by
  refine single_hypothesis_cm_carryTower_implies_standalone_zetaRH fun {ε} hε_pos hε_lt => ?_
  rcases h_circuit hε_pos hε_lt with ⟨q₀, R₀, hdata⟩
  refine ⟨q₀, R₀, fun W u hu hq hscale hlt_p hsurp => ?_⟩
  rcases hdata W u hu hq hscale hlt_p hsurp with ⟨D⟩
  exact ⟨cmDigitCircuitTower_produces_carryTowerRealization D⟩

end
end F1.ThetaLinkModel
