import ShtukaMultiplicity.CrossPrimeArtinHasseArakelovDegree_candidate

/-!
# Mod-`α` Arakelov Reduction Comparison (`0 ≤ J_q ≤ H_q`), Multi-Prime & `α^k`-Tower Filtration, and Cross-Characteristic GRH Transfer

> **STATUS: ACTIVE FRONTIER (Direction C / Track I Input 2 — Unconditional Mod-`α` Reduction & Five-Law Cross-Characteristic Shtuka Transfer)**

In `FilteredShtukaDegreeCovolume_candidate.lean` and `CrossPrimeArtinHasseArakelovDegree_candidate.lean`,
Track I Input 2 was equipped with two concrete four-law filtered degree functionals:
- Characteristic-`0` Euclidean Arakelov lattice degree `euclideanArakelovDegree` (`H`-side) on
  nonsingular `ℤ[i]` row lattices;
- Characteristic-`q` `𝔽_q`-subspace codimension degree `codimFilteredDegree` (`J`-side) on
  `𝔽_q ≅ ℤ[i] / (α)` subspaces.

This module proves the **unconditional mod-`α` reduction comparison theorem (`0 ≤ J_q ≤ H_q`)**
linking the `𝔽_q = ℤ[i] / (α)` reduction row-space codimension of any nonsingular `ℤ[i]` row
lattice `M : Matrix (Fin r) (Fin L) GaussianInt` directly to its characteristic-`0` Euclidean
Arakelov degree, together with its conjugate-pair `(α, ᾱ)` split-prime doubling, multi-prime
adelic product filtration, iterative `α^k`-tower filtration, concrete `(α₅ = 2 + i, q = 5)`
tightness benchmarks, and end-to-end Track I GRH reductions:

1. **Mod-`α` & Conjugate Mod-`ᾱ` Field Reductions, Kernel-First Basis Extension, & CRT Unimodular
   Row Factorization (Section 1)**:
   - Constructs canonical surjective ring homomorphisms `cmModAlphaRingHom` (`φ_α : ℤ[i] →+* ZMod q`,
     kernel `(α)`) and `cmModStarAlphaRingHom` (`ψ_ᾱ : ℤ[i] →+* ZMod q`, kernel `(star α)`) from
     `cmResidueTowerRingEquiv` at `j = 1`, proving the mod-`q` norm factorization
     `((Zsqrtd.norm z : ℤ) : ZMod q) = φ_α z * ψ_ᾱ z` and automatic norm coprimality
     `Nat.Coprime q (Zsqrtd.norm z).natAbs` whenever `φ_α z ≠ 0` and `ψ_ᾱ z ≠ 0`.
   - Proves `row_count_le_col_count_of_gram_det_pos`: `0 < ((M * Mᴴ).det).re → r ≤ L`.
   - Proves `cmModAlpha_crt_row_factorization`: using `Submodule.exists_isCompl` over `ZMod q` and
     Bézout coprimality `IsCoprime α (star α)`, constructs for every `M : Matrix (Fin r) (Fin L) ℤ[i]`
     a CRT-lifted row transformation `U ∈ M_r(ℤ[i])` with `Nat.Coprime q |N(U.det)|`, `U ≡ 1 (mod ᾱ)`,
     and `U * M = diag(α, …, α, 1, …, 1) * M'` (`r - ρ_α(M)` factors of `α`), while preserving the
     conjugate mod-`ᾱ` row span identically (`cmModStarAlphaRowSpan M' = cmModStarAlphaRowSpan M`).

2. **Exact Mod-`α` Reduction Comparison (`0 ≤ J_q ≤ H_q`), Conjugate-Pair Split-Prime Doubling, &
   Multi-Prime / `α^k`-Tower Bost–Arakelov Filtration (Section 2)**:
   - Proves `modAlpha_reduction_divisibility_and_degree_comparison`: for every nonsingular
     `M : Matrix (Fin r) (Fin L) ℤ[i]`, `q ^ (r - ρ_α(M)) ∣ gaussianIntGramDetNat M`,
     `euclideanArakelovDegree M ≤ -((r - ρ_α(M)) / 2) * log q` (with equality iff
     `gaussianIntGramDetNat M = q ^ (r - ρ_α(M))`), and on the codimension-augmented pair
     `(charZeroArakelovDeficitH q M, modAlphaCodimDeficitJ hq hq2 hnorm M)`:
     `0 ≤ J_q(M) ≤ H_q(M)` with exact gap `(1 / 2) * log (gaussianIntGramDetNat M / q^(r - ρ_α(M)))`.
   - Proves `splitPrime_conjugatePair_reduction_doubling`: simultaneous divisibility
     `q ^ ((r - ρ_α(M)) + (r - ρ_ᾱ(M))) ∣ gaussianIntGramDetNat M`, together with `X`-axis
     conjugate-symmetry identification `ρ_ᾱ(M) = ρ_α(M.map star)`, doubling the valuation to
     `q ^ (2 * (r - ρ_α(M)))` whenever `M` is real / conjugate-invariant.
   - Proves `adelic_multiPrime_modAlpha_and_inert_reduction_bound` across arbitrary disjoint sets
     of split primes (with `(α_p, ᾱ_p)` conjugate pairs) and inert/rational primes, and
     `modAlpha_tower_filtration_slope_bound` across arbitrary `k`-step `α^k` filtration towers.

3. **Complete Five-Law Paired `(H_q, J_q)` System & Cross-Characteristic Operator Transfer (Section 3)**:
   - Proves `paired_codimAugmented_arakelov_five_laws` unifying all five structural laws on
     `(H_q, J_q)` (nonpositivity & normalization, direct-sum additivity on both `H_q` and `J_q`,
     zero-`log 2`-loss coordinate-cut submodularity on both `H_q` and `J_q`, equidimensional
     multi-prime saturated image gain at dimension-independent Schur charge, and `0 ≤ J_q ≤ H_q`),
     yielding the cross-characteristic adelic transfer inequality
     `J_q(M_sat) + (1 / 2) * ∑_{p ∈ S} e_p * log p ≤ H_q(M) + (r / 2) * log (R_max * C_max)`.
   - Proves `modAlphaReduction_discharges_canonical_cascade_and_saturated_level` showing directly
     how `J_q(M_tot) ≤ H_q(M_tot)` discharges `frobenius_cascade_upper` in
     `CanonicalCMShtukaFunctionalPair` with `η_cascade = 0` whenever `0 ≤ ∑_j B_shift j`.

4. **Concrete `(α₅ = 2 + i, q = 5)` Tightness & Shell-Separation Benchmarks (Section 4)**:
   - Verifies explicit formula `φ_{2 + i} ⟨a, b⟩ = a + 3 * b ∈ ZMod 5` and checks three concrete
     `2 × 2` `ℤ[i]` lattices: unimodular `I_2` (`0 = J_5 = H_5`), pure `α₅`-drop `diag(2 + i, 1)`
     (`0 < J_5 = (1 / 2) log 5 = H_5`), and Frobenius shell prime `ℓ = 13` lattice
     `diag(3 + 2 i, 1)` (`0 = J_5 < (1 / 2) log 13 = H_5`, made tight by the `ℓ = 13` transfer term).

5. **End-to-End Track I GRH Reducers via Mod-`α` Saturated Shtuka Realization (Section 5)**:
   - Defines `ModAlphaSaturatedShtukaWindowWitness W m`, proves `modAlphaSaturatedShtuka_window_contradiction`
     whenever `overhead < m * W.margin`, and proves vacuity-immune single-hypothesis reducers for
     coupled `RiemannHypothesis ∧ IntrinsicBetaCompletedRH`, standalone `IntrinsicBetaCompletedRH`,
     and standalone `RiemannHypothesis`.
-/

namespace F1.ThetaLinkModel

noncomputable section

open Complex Matrix Finset

/-! ## Section 1. Mod-`α` & Mod-`ᾱ` Field Reductions, Kernel-First Basis Extension, & CRT Row Factorization -/

private def zmodEqRingEquiv {a b : ℕ} (h : a = b) : ZMod a ≃+* ZMod b := by
  subst h
  exact RingEquiv.refl (ZMod a)

/-- Canonical surjective mod-`α` field reduction homomorphism `φ_α : ℤ[i] →+* ZMod q` for any
split Gaussian prime `α ∈ ℤ[i]` of odd prime norm `q = N(α)` (`q ≠ 2`). -/
def cmModAlphaRingHom {α : GaussianInt} {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hnorm : Zsqrtd.norm α = (q : ℤ)) :
    GaussianInt →+* ZMod q :=
  (zmodEqRingEquiv (pow_one q)).toRingHom.comp
    ((cmResidueTowerRingEquiv hq hq2 hnorm 1).symm.toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span ({α ^ 1} : Set GaussianInt))))

/-- Conjugate mod-`ᾱ` field reduction homomorphism `ψ_ᾱ = φ_α ∘ star : ℤ[i] →+* ZMod q`,
whose kernel is `Ideal.span {star α}`. -/
def cmModStarAlphaRingHom {α : GaussianInt} {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hnorm : Zsqrtd.norm α = (q : ℤ)) :
    GaussianInt →+* ZMod q :=
  (cmModAlphaRingHom hq hq2 hnorm).comp (starRingEnd GaussianInt)

/-- **Kernel, Section, Mod-`q` Norm Factorization, & Coprimality Properties of `(φ_α, ψ_ᾱ)`**:
For any split Gaussian prime `α ∈ ℤ[i]` of odd prime norm `q = N(α)` (`q ≠ 2`):
1. `φ_α z = 0 ↔ α ∣ z` and `ψ_ᾱ z = 0 ↔ star α ∣ z`;
2. `φ_α (y.val : GaussianInt) = y` and `ψ_ᾱ (y.val : GaussianInt) = y` for every `y : ZMod q`;
3. `((Zsqrtd.norm z : ℤ) : ZMod q) = φ_α z * ψ_ᾱ z` for every `z : GaussianInt`;
4. `ψ_ᾱ α ≠ 0` and `φ_α (star α) ≠ 0` in `ZMod q`;
5. Whenever `φ_α z ≠ 0` and `ψ_ᾱ z ≠ 0`, `Nat.Coprime q (Zsqrtd.norm z).natAbs`. -/
theorem cmModAlphaRingHom_properties {α : GaussianInt} {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hnorm : Zsqrtd.norm α = (q : ℤ)) :
    let φ := cmModAlphaRingHom hq hq2 hnorm
    let ψ := cmModStarAlphaRingHom hq hq2 hnorm
    (∀ z : GaussianInt, (φ z = 0 ↔ α ∣ z) ∧ (ψ z = 0 ↔ star α ∣ z)) ∧
    (∀ y : ZMod q, φ (y.val : GaussianInt) = y ∧ ψ (y.val : GaussianInt) = y) ∧
    (∀ z : GaussianInt, ((Zsqrtd.norm z : ℤ) : ZMod q) = φ z * ψ z) ∧
    (ψ α ≠ 0 ∧ φ (star α) ≠ 0) ∧
    (∀ z : GaussianInt, φ z ≠ 0 → ψ z ≠ 0 → Nat.Coprime q (Zsqrtd.norm z).natAbs) := by
  haveI : Fact q.Prime := ⟨hq⟩
  intro φ ψ
  have hker_φ : ∀ z : GaussianInt, φ z = 0 ↔ α ∣ z := by
    intro z
    let e1 := zmodEqRingEquiv (pow_one q)
    let e2 := (cmResidueTowerRingEquiv hq hq2 hnorm 1).symm
    change e1 (e2 (Ideal.Quotient.mk (Ideal.span ({α ^ 1} : Set GaussianInt)) z)) = 0 ↔ α ∣ z
    have h1 :
        e1 (e2 (Ideal.Quotient.mk (Ideal.span ({α ^ 1} : Set GaussianInt)) z)) = 0 ↔
          Ideal.Quotient.mk (Ideal.span ({α ^ 1} : Set GaussianInt)) z = 0 := by
      refine ⟨fun h => ?_, fun h => by rw [h, map_zero, map_zero]⟩
      apply e2.injective
      apply e1.injective
      simpa using h
    rw [h1, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one]
  have hstar_def : ∀ z : GaussianInt, (starRingEnd GaussianInt) z = star z := fun _ => rfl
  have hker_ψ : ∀ z : GaussianInt, ψ z = 0 ↔ star α ∣ z := by
    intro z
    change φ (star z) = 0 ↔ star α ∣ z
    rw [hker_φ]
    refine ⟨fun ⟨w, hw⟩ => ⟨star w, ?_⟩, fun ⟨w, hw⟩ => ⟨star w, ?_⟩⟩
    · have hs := congrArg star hw
      simpa [StarMul.star_mul, mul_comm] using hs
    · have hs := congrArg star hw
      simpa [StarMul.star_mul, mul_comm] using hs
  have hsec : ∀ y : ZMod q, φ (y.val : GaussianInt) = y ∧ ψ (y.val : GaussianInt) = y := by
    intro y
    refine ⟨?_, ?_⟩
    · rw [map_natCast, ZMod.natCast_zmod_val]
    · rw [map_natCast, ZMod.natCast_zmod_val]
  have hnorm_mod : ∀ z : GaussianInt, ((Zsqrtd.norm z : ℤ) : ZMod q) = φ z * ψ z := by
    intro z
    have hmul : ((Zsqrtd.norm z : ℤ) : GaussianInt) = z * star z := by
      ext
      · simp [Zsqrtd.norm, star]
      · simp [Zsqrtd.norm, star]; ring
    have hmap := congrArg φ hmul
    rw [map_intCast, map_mul] at hmap
    exact hmap
  have hψ_α_ne : ψ α ≠ 0 := by
    intro h0
    have hdvd : star α ∣ α := (hker_ψ α).mp h0
    rcases (isCoprime_cmSplitPrime_star hq hq2 hnorm).1 with ⟨a, b, hbez⟩
    have hdvd1 : star α ∣ (1 : GaussianInt) := by
      rw [← hbez]
      exact dvd_add (dvd_mul_of_dvd_right hdvd a) (dvd_mul_left (star α) b)
    rcases hdvd1 with ⟨u, hu⟩
    have hnorm1 := congrArg Zsqrtd.norm hu
    have hstar_norm : Zsqrtd.norm (star α) = (q : ℤ) := by
      have h1 : α.re * α.re - (-1) * α.im * α.im = (q : ℤ) := hnorm
      simp only [Zsqrtd.norm, star]
      linarith
    rw [Zsqrtd.norm_one, Zsqrtd.norm_mul, hstar_norm] at hnorm1
    have hu_nn : 0 ≤ Zsqrtd.norm u := by
      simp only [Zsqrtd.norm]; nlinarith [sq_nonneg u.re, sq_nonneg u.im]
    have hq_ge2 : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.two_le
    by_cases hu0 : Zsqrtd.norm u = 0
    · rw [hu0, mul_zero] at hnorm1
      norm_num at hnorm1
    · have hu1 : (1 : ℤ) ≤ Zsqrtd.norm u := by omega
      have hprod_ge2 : (2 : ℤ) ≤ (q : ℤ) * Zsqrtd.norm u := by
        nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (q : ℤ) - 2)
          (by linarith : (0 : ℤ) ≤ Zsqrtd.norm u - 1)]
      linarith
  have hφ_star_ne : φ (star α) ≠ 0 := hψ_α_ne
  have hcop_norm :
      ∀ z : GaussianInt, φ z ≠ 0 → ψ z ≠ 0 → Nat.Coprime q (Zsqrtd.norm z).natAbs := by
    intro z h1 h2
    have hprod_ne : φ z * ψ z ≠ 0 := mul_ne_zero h1 h2
    rw [← hnorm_mod z] at hprod_ne
    have hnorm_nn : 0 ≤ Zsqrtd.norm z := by
      simp only [Zsqrtd.norm]; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have hnat_eq : ((Zsqrtd.norm z).natAbs : ℤ) = Zsqrtd.norm z :=
      Int.natAbs_of_nonneg hnorm_nn
    rw [← hnat_eq, Int.cast_natCast] at hprod_ne
    have hnot_dvd : ¬(q ∣ (Zsqrtd.norm z).natAbs) := by
      intro hd
      exact hprod_ne ((ZMod.natCast_eq_zero_iff _ q).mpr hd)
    exact hq.coprime_iff_not_dvd.mpr hnot_dvd
  exact ⟨fun z => ⟨hker_φ z, hker_ψ z⟩, hsec, hnorm_mod, ⟨hψ_α_ne, hφ_star_ne⟩, hcop_norm⟩

/-- **Characteristic-`0` Row-Dimension Inequality from Gram Positivity**:
Whenever `M : Matrix (Fin r) (Fin L) ℂ` has `0 < ((M * Mᴴ).det).re`, its row count satisfies
`r ≤ L`. -/
theorem row_count_le_col_count_of_gram_det_pos {r L : ℕ}
    (M : Matrix (Fin r) (Fin L) ℂ)
    (hpos : 0 < ((M * M.conjTranspose).det).re) : r ≤ L := by
  by_contra hnot
  have hgt : L < r := Nat.lt_of_not_ge hnot
  let T : (Fin r → ℂ) →ₗ[ℂ] (Fin L → ℂ) := M.conjTranspose.mulVecLin
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hfin_r : Module.finrank ℂ (Fin r → ℂ) = r := by simp
  have hrange_le : Module.finrank ℂ (LinearMap.range T) ≤ L := by
    have h1 : Module.finrank ℂ (LinearMap.range T) ≤ Module.finrank ℂ (Fin L → ℂ) :=
      Submodule.finrank_le _
    simpa using h1
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker T) := by omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  have hex_ker : ∃ v ∈ LinearMap.ker T, v ≠ 0 := by
    by_contra hno
    push_neg at hno
    apply hker_ne
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨fun hx => hno x hx, fun hx => hx ▸ Submodule.zero_mem _⟩
  rcases hex_ker with ⟨v, hv_ker, hv_ne⟩
  have hMv0 : M.conjTranspose.mulVec v = 0 := LinearMap.mem_ker.mp hv_ker
  have hGMv0 : (M * M.conjTranspose).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, hMv0, Matrix.mulVec_zero]
  have hdet_ne : (M * M.conjTranspose).det ≠ 0 := by
    intro h0
    rw [h0] at hpos
    simp at hpos
  have hunit : IsUnit (M * M.conjTranspose).det := isUnit_iff_ne_zero.mpr hdet_ne
  have hv0 : v = 0 := by
    calc v
        = (1 : Matrix (Fin r) (Fin r) ℂ).mulVec v := (Matrix.one_mulVec v).symm
      _ = ((M * M.conjTranspose)⁻¹ * (M * M.conjTranspose)).mulVec v := by
            rw [Matrix.nonsing_inv_mul _ hunit]
      _ = (M * M.conjTranspose)⁻¹.mulVec ((M * M.conjTranspose).mulVec v) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hGMv0, Matrix.mulVec_zero]
  exact hv_ne hv0

/-- Row-span `𝔽`-subspace of a matrix `A : Matrix (Fin r) (Fin L) 𝔽` inside `Fin L → 𝔽`,
defined via `LinearMap.range A.transpose.mulVecLin`. -/
def matrixRowSpanSubmodule {𝔽 : Type*} [Field 𝔽] {r L : ℕ}
    (A : Matrix (Fin r) (Fin L) 𝔽) : Submodule 𝔽 (Fin L → 𝔽) :=
  LinearMap.range A.transpose.mulVecLin

lemma matrixRowSpanSubmodule_eq_span_rows {𝔽 : Type*} [Field 𝔽] {r L : ℕ}
    (A : Matrix (Fin r) (Fin L) 𝔽) :
    matrixRowSpanSubmodule A = Submodule.span 𝔽 (Set.range fun i : Fin r => A i) := by
  apply le_antisymm
  · rintro y ⟨v, rfl⟩
    have hy : A.transpose.mulVecLin v = ∑ i : Fin r, v i • A i := by
      ext l
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hy]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (v i) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro y ⟨i, rfl⟩
    refine ⟨Pi.single i (1 : 𝔽), ?_⟩
    ext l
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- Kernel-first invertible row transformation over any field `𝔽`: for any `A : Matrix (Fin r) (Fin L) 𝔽`,
with `ρ = finrank 𝔽 (matrixRowSpanSubmodule A)`, we have `ρ ≤ r`, `ρ ≤ L`, and there exists
`Ū : Matrix (Fin r) (Fin r) 𝔽` with `Ū.det ≠ 0` annihilating the first `r - ρ` rows of `Ū * A`. -/
theorem exists_field_kernelFirst_invertible_rowMatrix {𝔽 : Type*} [Field 𝔽] {r L : ℕ}
    (A : Matrix (Fin r) (Fin L) 𝔽) :
    let ρ : ℕ := Module.finrank 𝔽 (matrixRowSpanSubmodule A)
    ρ ≤ r ∧ ρ ≤ L ∧
      ∃ U_bar : Matrix (Fin r) (Fin r) 𝔽,
        U_bar.det ≠ 0 ∧
        ∀ (i : Fin r), i.1 < r - ρ → ∀ l : Fin L, (U_bar * A) i l = 0 := by
  classical
  intro ρ
  let T : (Fin r → 𝔽) →ₗ[𝔽] (Fin L → 𝔽) := A.transpose.mulVecLin
  let K : Submodule 𝔽 (Fin r → 𝔽) := LinearMap.ker T
  let d : ℕ := Module.finrank 𝔽 K
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hfin_r : Module.finrank 𝔽 (Fin r → 𝔽) = r := by simp
  have hρ_le_r : ρ ≤ r := by
    change Module.finrank 𝔽 (LinearMap.range T) ≤ r
    omega
  have hρ_le_L : ρ ≤ L := by
    have h1 : Module.finrank 𝔽 (matrixRowSpanSubmodule A) ≤ Module.finrank 𝔽 (Fin L → 𝔽) :=
      Submodule.finrank_le _
    simpa using h1
  have hd_eq : d = r - ρ := by
    change Module.finrank 𝔽 (LinearMap.ker T) = r - Module.finrank 𝔽 (LinearMap.range T)
    omega
  obtain ⟨Q, hKQ⟩ := Submodule.exists_isCompl K
  let eKQ : (↥K × ↥Q) ≃ₗ[𝔽] (Fin r → 𝔽) := K.prodEquivOfIsCompl Q hKQ
  let q_dim : ℕ := Module.finrank 𝔽 Q
  have hdq : d + q_dim = r := by
    have h1 := LinearEquiv.finrank_eq eKQ
    rw [Module.finrank_prod, hfin_r] at h1
    exact h1
  let bK : Module.Basis (Fin d) 𝔽 ↥K := Module.finBasis 𝔽 ↥K
  let bQ : Module.Basis (Fin q_dim) 𝔽 ↥Q := Module.finBasis 𝔽 ↥Q
  let eIdx : (Fin d ⊕ Fin q_dim) ≃ Fin r := finSumFinEquiv.trans (finCongr hdq)
  let bV : Module.Basis (Fin r) 𝔽 (Fin r → 𝔽) := ((bK.prod bQ).map eKQ).reindex eIdx
  let U_bar : Matrix (Fin r) (Fin r) 𝔽 := Matrix.of fun i k => bV i k
  let W_bar : Matrix (Fin r) (Fin r) 𝔽 :=
    Matrix.of fun k j => bV.repr (Pi.single k (1 : 𝔽)) j
  have hWU : W_bar * U_bar = 1 := by
    ext k m
    simp only [W_bar, U_bar, Matrix.mul_apply, Matrix.of_apply]
    have hsum := congrFun (bV.sum_repr (Pi.single k (1 : 𝔽))) m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum
    rw [hsum]
    by_cases hkm : k = m <;> simp [hkm, eq_comm, Matrix.one_apply, Pi.single_apply]
  have hdet_ne : U_bar.det ≠ 0 := by
    have h1 : W_bar.det * U_bar.det = 1 := by
      rw [← Matrix.det_mul, hWU, Matrix.det_one]
    exact right_ne_zero_of_mul_eq_one h1
  refine ⟨hρ_le_r, hρ_le_L, U_bar, hdet_ne, ?_⟩
  intro i hi l
  have hi_d : i.1 < d := by omega
  let j₀ : Fin d := ⟨i.1, hi_d⟩
  have heIdx : eIdx (Sum.inl j₀) = i := by
    apply Fin.ext
    simp [eIdx, j₀]
  have hsymm : eIdx.symm i = Sum.inl j₀ :=
    (Equiv.symm_apply_eq eIdx).mpr heIdx.symm
  have hbV_i : bV i = (bK j₀ : Fin r → 𝔽) := by
    dsimp [bV]
    rw [Module.Basis.reindex_apply, hsymm, Module.Basis.map_apply]
    have hprod_inl : (bK.prod bQ) (Sum.inl j₀) = (bK j₀, (0 : ↥Q)) := by
      ext <;> simp [Module.Basis.prod_apply]
    rw [hprod_inl]
    change (K.subtype.coprod Q.subtype) (bK j₀, (0 : ↥Q)) = (bK j₀ : Fin r → 𝔽)
    simp
  have hker_mem : bV i ∈ LinearMap.ker T := by
    rw [hbV_i]
    exact (bK j₀).2
  have hT0 : T (bV i) = 0 := LinearMap.mem_ker.mp hker_mem
  have hl0 := congrFun hT0 l
  simpa only [T, U_bar, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, mul_comm] using hl0

/-- Mod-`α` `𝔽_q`-row-span subspace of a Gaussian-integer matrix `M : Matrix (Fin r) (Fin L) ℤ[i]`. -/
def cmModAlphaRowSpan {α : GaussianInt} {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hnorm : Zsqrtd.norm α = (q : ℤ))
    {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt) :
    Submodule (ZMod q) (Fin L → ZMod q) :=
  letI : Fact q.Prime := ⟨hq⟩
  matrixRowSpanSubmodule (M.map (cmModAlphaRingHom hq hq2 hnorm))

/-- Conjugate mod-`ᾱ` `𝔽_q`-row-span subspace of `M : Matrix (Fin r) (Fin L) ℤ[i]`. -/
def cmModStarAlphaRowSpan {α : GaussianInt} {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hnorm : Zsqrtd.norm α = (q : ℤ))
    {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt) :
    Submodule (ZMod q) (Fin L → ZMod q) :=
  letI : Fact q.Prime := ⟨hq⟩
  matrixRowSpanSubmodule (M.map (cmModStarAlphaRingHom hq hq2 hnorm))

/-- Mod-`α` `𝔽_q`-rank `ρ_α(M) = finrank_{ZMod q} (cmModAlphaRowSpan M)`. -/
def cmModAlphaRank {α : GaussianInt} {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hnorm : Zsqrtd.norm α = (q : ℤ))
    {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt) : ℕ :=
  letI : Fact q.Prime := ⟨hq⟩
  Module.finrank (ZMod q) (cmModAlphaRowSpan hq hq2 hnorm M)

/-- Conjugate mod-`ᾱ` `𝔽_q`-rank `ρ_ᾱ(M) = finrank_{ZMod q} (cmModStarAlphaRowSpan M)`. -/
def cmModStarAlphaRank {α : GaussianInt} {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hnorm : Zsqrtd.norm α = (q : ℤ))
    {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt) : ℕ :=
  letI : Fact q.Prime := ⟨hq⟩
  Module.finrank (ZMod q) (cmModStarAlphaRowSpan hq hq2 hnorm M)

/-- **CRT Unimodular-Mod-`(α, ᾱ)` Row Factorization over `ℤ[i]`**:
For every split Gaussian prime `α ∈ ℤ[i]` of odd prime norm `q = N(α)` (`q ≠ 2`) and every
`M : Matrix (Fin r) (Fin L) GaussianInt`, letting `ρ = cmModAlphaRank hq hq2 hnorm M`:
1. `ρ ≤ r` and `ρ ≤ L`;
2. There exist `U : Matrix (Fin r) (Fin r) GaussianInt` and
   `M' : Matrix (Fin r) (Fin L) GaussianInt` such that:
   - `Nat.Coprime q (Zsqrtd.norm U.det).natAbs` (`U` is invertible mod `α` and `≡ 1` mod `ᾱ`),
   - `U * M = Matrix.diagonal (fun i : Fin r => if i.1 < r - ρ then α else 1) * M'`,
   - `cmModStarAlphaRowSpan hq hq2 hnorm M' = cmModStarAlphaRowSpan hq hq2 hnorm M`
     and `cmModStarAlphaRank hq hq2 hnorm M' = cmModStarAlphaRank hq hq2 hnorm M`. -/
theorem cmModAlpha_crt_row_factorization {α : GaussianInt} {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hnorm : Zsqrtd.norm α = (q : ℤ))
    {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt) :
    let ρ : ℕ := cmModAlphaRank hq hq2 hnorm M
    ρ ≤ r ∧ ρ ≤ L ∧
      ∃ (U : Matrix (Fin r) (Fin r) GaussianInt)
        (M' : Matrix (Fin r) (Fin L) GaussianInt),
        Nat.Coprime q (Zsqrtd.norm U.det).natAbs ∧
        U * M = Matrix.diagonal (fun i : Fin r => if i.1 < r - ρ then α else 1) * M' ∧
        cmModStarAlphaRowSpan hq hq2 hnorm M' = cmModStarAlphaRowSpan hq hq2 hnorm M ∧
        cmModStarAlphaRank hq hq2 hnorm M' = cmModStarAlphaRank hq hq2 hnorm M := by
  haveI : Fact q.Prime := ⟨hq⟩
  intro ρ
  let φ := cmModAlphaRingHom hq hq2 hnorm
  let ψ := cmModStarAlphaRingHom hq hq2 hnorm
  rcases cmModAlphaRingHom_properties hq hq2 hnorm with
    ⟨hker, hsec, _, ⟨hψ_α_ne, _⟩, hcop_crit⟩
  let M_bar : Matrix (Fin r) (Fin L) (ZMod q) := M.map φ
  rcases exists_field_kernelFirst_invertible_rowMatrix M_bar with
    ⟨hρ_le_r, hρ_le_L, U_bar, hU_bar_det, hU_bar_zero⟩
  -- CRT lift `U` of `(U_bar mod α, 1 mod star α)` via `a₁ * α + b₁ * star α = 1`
  rcases (isCoprime_cmSplitPrime_star hq hq2 hnorm).1 with ⟨a₁, b₁, hbez⟩
  let U₀ : Matrix (Fin r) (Fin r) GaussianInt :=
    Matrix.of fun i j => ((U_bar i j).val : GaussianInt)
  let U : Matrix (Fin r) (Fin r) GaussianInt :=
    (b₁ * star α) • U₀ + (a₁ * α) • (1 : Matrix (Fin r) (Fin r) GaussianInt)
  have hφ_α0 : φ α = 0 := (hker α).1.mpr (dvd_refl α)
  have hψ_star0 : ψ (star α) = 0 := (hker (star α)).2.mpr (dvd_refl (star α))
  have hφ_aα : φ (a₁ * α) = 0 := by rw [map_mul, hφ_α0, mul_zero]
  have hφ_bstar : φ (b₁ * star α) = 1 := by
    have h1 := congrArg φ hbez
    rw [map_add, hφ_aα, zero_add, map_one] at h1
    exact h1
  have hψ_bstar : ψ (b₁ * star α) = 0 := by rw [map_mul, hψ_star0, mul_zero]
  have hψ_aα : ψ (a₁ * α) = 1 := by
    have h1 := congrArg ψ hbez
    rw [map_add, hψ_bstar, add_zero, map_one] at h1
    exact h1
  have hU_map_φ : U.map φ = U_bar := by
    ext i j
    simp only [U, U₀, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, map_add, map_mul, hφ_bstar, hφ_aα, one_mul, zero_mul, add_zero]
    exact (hsec (U_bar i j)).1
  have hU_map_ψ : U.map ψ = 1 := by
    ext i j
    by_cases hij : i = j <;>
      simp [U, hij, Matrix.one_apply, map_add, map_mul, hψ_bstar, hψ_aα]
  have hφ_Udet : φ U.det ≠ 0 := by
    have h1 : φ U.det = (U.map φ).det := RingHom.map_det φ U
    rw [h1, hU_map_φ]
    exact hU_bar_det
  have hψ_Udet : ψ U.det ≠ 0 := by
    have h1 : ψ U.det = (U.map ψ).det := RingHom.map_det ψ U
    rw [h1, hU_map_ψ, Matrix.det_one]
    exact one_ne_zero
  have hU_cop : Nat.Coprime q (Zsqrtd.norm U.det).natAbs :=
    hcop_crit U.det hφ_Udet hψ_Udet
  -- Factor `α` from the first `r - ρ` rows of `U * M`
  have hrow_dvd : ∀ (i : Fin r), i.1 < r - ρ → ∀ l : Fin L, α ∣ (U * M) i l := by
    intro i hi l
    apply (hker ((U * M) i l)).1.mp
    have hmap_mul : φ ((U * M) i l) = ((U.map φ) * (M.map φ)) i l := by
      simp [Matrix.mul_apply, map_sum, map_mul]
    rw [hmap_mul, hU_map_φ]
    exact hU_bar_zero i hi l
  let M' : Matrix (Fin r) (Fin L) GaussianInt :=
    Matrix.of fun i l =>
      if hlt : i.1 < r - ρ then Classical.choose (hrow_dvd i hlt l) else (U * M) i l
  let D_α : Matrix (Fin r) (Fin r) GaussianInt :=
    Matrix.diagonal fun i : Fin r => if i.1 < r - ρ then α else 1
  have hfac : U * M = D_α * M' := by
    apply Matrix.ext
    intro i l
    dsimp [D_α, M']
    rw [Matrix.diagonal_mul, Matrix.of_apply]
    split_ifs with hlt
    · exact Classical.choose_spec (hrow_dvd i hlt l)
    · rw [one_mul]
  -- Mod-`star α`, `U` is `1` and `D_α` is invertible diagonal, so row spans coincide
  have hspan_ψ : cmModStarAlphaRowSpan hq hq2 hnorm M' = cmModStarAlphaRowSpan hq hq2 hnorm M := by
    change matrixRowSpanSubmodule (M'.map ψ) = matrixRowSpanSubmodule (M.map ψ)
    rw [matrixRowSpanSubmodule_eq_span_rows, matrixRowSpanSubmodule_eq_span_rows]
    have hrow_rel : ∀ i : Fin r,
        (M.map ψ) i = (if i.1 < r - ρ then ψ α else 1) • (M'.map ψ) i := by
      intro i
      ext l
      have h1 : ((U * M).map ψ) i l = ((D_α * M').map ψ) i l := by rw [hfac]
      have hlhs : ((U * M).map ψ) i l = (M.map ψ) i l := by
        have hm : (U * M).map ψ = (U.map ψ) * (M.map ψ) := by
          ext a b; simp [Matrix.mul_apply, map_sum, map_mul]
        rw [hm, hU_map_ψ, Matrix.one_mul]
      have hrhs : ((D_α * M').map ψ) i l =
          (if i.1 < r - ρ then ψ α else 1) * (M'.map ψ) i l := by
        change ψ ((D_α * M') i l) = (if i.1 < r - ρ then ψ α else 1) * ψ (M' i l)
        dsimp [D_α]
        rw [Matrix.diagonal_mul]
        split_ifs <;> simp
      rw [← hlhs, h1, hrhs]
      rfl
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro y ⟨i, rfl⟩
      dsimp only
      let c_i : ZMod q := if i.1 < r - ρ then ψ α else 1
      have hc_ne : c_i ≠ 0 := by
        dsimp [c_i]
        split_ifs
        · exact hψ_α_ne
        · exact one_ne_zero
      have hinv : (M'.map ψ) i = c_i⁻¹ • (M.map ψ) i := by
        rw [hrow_rel i, inv_smul_smul₀ hc_ne]
      rw [hinv]
      exact Submodule.smul_mem _ c_i⁻¹ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro y ⟨i, rfl⟩
      dsimp only
      rw [hrow_rel i]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hrank_ψ : cmModStarAlphaRank hq hq2 hnorm M' = cmModStarAlphaRank hq hq2 hnorm M := by
    unfold cmModStarAlphaRank
    rw [hspan_ψ]
  exact ⟨hρ_le_r, hρ_le_L, U, M', hU_cop, hfac, hspan_ψ, hrank_ψ⟩

/-! ## Section 2. Exact Mod-`α` Reduction Comparison (`0 ≤ J_q ≤ H_q`), Conjugate Doubling, & Filtrations -/

/-- Exact natural-number Hermitian Gram determinant `((M * Mᴴ).det.re).natAbs` of a
Gaussian-integer row matrix `M : Matrix (Fin r) (Fin L) GaussianInt`. -/
def gaussianIntGramDetNat {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt) : ℕ :=
  ((M * M.conjTranspose).det.re).natAbs

/-- **Exact Agreement Between `gaussianIntGramDetNat M` and Complex Gram Determinant**:
For every `M : Matrix (Fin r) (Fin L) GaussianInt`,
`((gaussianIntGramDetNat M : ℕ) : ℝ) = (((M_ℂ * M_ℂᴴ).det).re)`. -/
theorem gaussianIntGramDetNat_cast_eq_re {r L : ℕ}
    (M : Matrix (Fin r) (Fin L) GaussianInt) :
    ((gaussianIntGramDetNat M : ℕ) : ℝ) =
      ((((M.map GaussianInt.toComplex) *
        (M.map GaussianInt.toComplex).conjTranspose).det).re) ∧
    (0 < gaussianIntGramDetNat M ↔
      0 < ((((M.map GaussianInt.toComplex) *
        (M.map GaussianInt.toComplex).conjTranspose).det).re)) := by
  let M_C : Matrix (Fin r) (Fin L) ℂ := M.map GaussianInt.toComplex
  let G_Z : Matrix (Fin r) (Fin r) GaussianInt := M * M.conjTranspose
  have hconj_map : ∀ z : GaussianInt,
      GaussianInt.toComplex (star z) = star (GaussianInt.toComplex z) := fun z => by
    simpa only [Complex.star_def] using GaussianInt.toComplex_star z
  have hG_map : M_C * M_C.conjTranspose = G_Z.map GaussianInt.toComplex := by
    ext i j
    simp only [M_C, G_Z, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      map_sum, map_mul, hconj_map]
  have hdet_map : (M_C * M_C.conjTranspose).det = GaussianInt.toComplex G_Z.det := by
    rw [hG_map]
    exact (RingHom.map_det GaussianInt.toComplex G_Z).symm
  have hre_int : ((M_C * M_C.conjTranspose).det).re = (G_Z.det.re : ℝ) := by
    rw [hdet_map]
    exact (GaussianInt.intCast_re G_Z.det).symm
  rcases complex_rectangular_gram_hadamard_bound M_C with ⟨_, hnn_R, _⟩
  have hnn_Z : (0 : ℤ) ≤ G_Z.det.re := by
    have h1 : (0 : ℝ) ≤ (G_Z.det.re : ℝ) := hre_int ▸ hnn_R
    exact_mod_cast h1
  have hcast : ((gaussianIntGramDetNat M : ℕ) : ℝ) = ((M_C * M_C.conjTranspose).det).re := by
    rw [hre_int]
    unfold gaussianIntGramDetNat
    have h1 : (((G_Z.det.re).natAbs : ℕ) : ℤ) = G_Z.det.re := Int.natAbs_of_nonneg hnn_Z
    have h2 : (((G_Z.det.re).natAbs : ℕ) : ℝ) = (G_Z.det.re : ℝ) := by
      rw [← Int.cast_natCast, h1]
    exact h2
  refine ⟨hcast, ?_⟩
  rw [← hcast]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

private lemma gaussianIntGramDetNat_leftMul {r L : ℕ}
    (C : Matrix (Fin r) (Fin r) GaussianInt)
    (M : Matrix (Fin r) (Fin L) GaussianInt) :
    gaussianIntGramDetNat (C * M) =
      (Zsqrtd.norm C.det).natAbs * gaussianIntGramDetNat M := by
  let C_C : Matrix (Fin r) (Fin r) ℂ := C.map GaussianInt.toComplex
  let M_C : Matrix (Fin r) (Fin L) ℂ := M.map GaussianInt.toComplex
  have hCM_map : (C * M).map GaussianInt.toComplex = C_C * M_C := by
    ext i l
    simp [C_C, M_C, Matrix.mul_apply, map_sum, map_mul]
  have hC_det : C_C.det = GaussianInt.toComplex C.det :=
    (RingHom.map_det GaussianInt.toComplex C).symm
  have hnorm_C : ((Zsqrtd.norm C.det).natAbs : ℝ) = ‖C_C.det‖ ^ 2 := by
    rw [GaussianInt.natCast_natAbs_norm C.det, GaussianInt.intCast_real_norm C.det,
      ← hC_det, Complex.normSq_eq_norm_sq]
  rcases complex_rectangular_gram_hadamard_bound M_C with ⟨hM_real, _, _⟩
  have h1 : ((C_C * M_C) * (C_C * M_C).conjTranspose).det =
      (C_C.det * star C_C.det) * (M_C * M_C.conjTranspose).det := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc C_C,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    ring
  have h2 : C_C.det * star C_C.det = ((‖C_C.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hre :
      (((C_C * M_C) * (C_C * M_C).conjTranspose).det).re =
        ((Zsqrtd.norm C.det).natAbs : ℝ) * ((M_C * M_C.conjTranspose).det).re := by
    have hc :
        ((C_C * M_C) * (C_C * M_C).conjTranspose).det =
          ((((Zsqrtd.norm C.det).natAbs : ℝ) * ((M_C * M_C.conjTranspose).det).re : ℝ) : ℂ) := by
      calc ((C_C * M_C) * (C_C * M_C).conjTranspose).det
          = ((‖C_C.det‖ ^ 2 : ℝ) : ℂ) * (M_C * M_C.conjTranspose).det := by rw [h1, h2]
        _ = (((Zsqrtd.norm C.det).natAbs : ℝ) : ℂ) *
              (((M_C * M_C.conjTranspose).det).re : ℂ) := by
              rw [← hnorm_C]
              exact congrArg ((((Zsqrtd.norm C.det).natAbs : ℝ) : ℂ) * ·) hM_real
        _ = ((((Zsqrtd.norm C.det).natAbs : ℝ) *
              ((M_C * M_C.conjTranspose).det).re : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul]
    rw [hc, Complex.ofReal_re]
  have hR : ((gaussianIntGramDetNat (C * M) : ℕ) : ℝ) =
      (((Zsqrtd.norm C.det).natAbs * gaussianIntGramDetNat M : ℕ) : ℝ) := by
    rw [(gaussianIntGramDetNat_cast_eq_re (C * M)).1, hCM_map, hre,
      Nat.cast_mul, (gaussianIntGramDetNat_cast_eq_re M).1]
  exact_mod_cast hR

private lemma diagonal_prefix_det_norm {α : GaussianInt} {q : ℕ}
    (hnorm : Zsqrtd.norm α = (q : ℤ)) {r d : ℕ} (hd : d ≤ r) :
    (Zsqrtd.norm
      ((Matrix.diagonal fun i : Fin r => if i.1 < d then α else (1 : GaussianInt)).det)).natAbs =
      q ^ d := by
  rw [Matrix.det_diagonal]
  have hfilter :
      (∏ i : Fin r, (if i.1 < d then α else (1 : GaussianInt))) =
        α ^ ((Finset.univ.filter fun i : Fin r => i.1 < d).card) := by
    rw [← Finset.prod_filter]
    simp [Finset.prod_const]
  have hcard : (Finset.univ.filter fun i : Fin r => i.1 < d).card = d := by
    let e : Fin d ≃ {i : Fin r // i.1 < d} :=
      { toFun := fun j => ⟨⟨j.1, lt_of_lt_of_le j.2 hd⟩, j.2⟩
        invFun := fun i => ⟨i.1.1, i.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_subtype] at h1
    exact h1.symm
  rw [hfilter, hcard]
  have hpow_norm : ∀ k : ℕ, (Zsqrtd.norm (α ^ k)).natAbs = q ^ k := by
    intro k
    induction k with
    | zero => simp [Zsqrtd.norm]
    | succ k ih =>
        rw [pow_succ, Zsqrtd.norm_mul, Int.natAbs_mul, ih, hnorm, Int.natAbs_natCast, pow_succ]
  exact hpow_norm d

/-- Codimension-augmented characteristic-`0` filtered Arakelov degree at CM norm scale `q`:
`deg_{0, q}(M) = -((L - r) * (log q / 2)) + euclideanArakelovDegree M`. -/
def codimAugmentedArakelovDegree (q : ℕ) {r L : ℕ}
    (M : Matrix (Fin r) (Fin L) GaussianInt) : ℝ :=
  -(((L - r : ℕ) : ℝ) * (Real.log (q : ℝ) / 2)) + euclideanArakelovDegree M

/-- Nonnegative characteristic-`0` Euclidean Arakelov height-codimension deficit `H_q(M) = -deg_{0, q}(M)`. -/
def charZeroArakelovDeficitH (q : ℕ) {r L : ℕ}
    (M : Matrix (Fin r) (Fin L) GaussianInt) : ℝ :=
  -codimAugmentedArakelovDegree q M

/-- Nonnegative characteristic-`q` mod-`α` codimension deficit
`J_q(M) = -codimFilteredDegree (log q / 2) (cmModAlphaRowSpan M) = (L - ρ_α(M)) * (log q / 2)`. -/
def modAlphaCodimDeficitJ {α : GaussianInt} {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hnorm : Zsqrtd.norm α = (q : ℤ))
    {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt) : ℝ :=
  letI : Fact q.Prime := ⟨hq⟩
  (-codimFilteredDegree (Real.log (q : ℝ) / 2) (cmModAlphaRowSpan hq hq2 hnorm M))

private lemma modAlphaCodimDeficitJ_eq {α : GaussianInt} {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hnorm : Zsqrtd.norm α = (q : ℤ))
    {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt) :
    modAlphaCodimDeficitJ hq hq2 hnorm M =
      ((L : ℝ) - (cmModAlphaRank hq hq2 hnorm M : ℝ)) * (Real.log (q : ℝ) / 2) := by
  unfold modAlphaCodimDeficitJ codimFilteredDegree cmModAlphaRank
  simp only [Fintype.card_fin, neg_neg]

/-- **The Fundamental Mod-`α` Arakelov Reduction Comparison Theorem (`0 ≤ J_q(M) ≤ H_q(M)`)**:
For every split Gaussian prime `α ∈ ℤ[i]` of odd prime norm `q = N(α)` (`q ≠ 2`) and every
nonsingular Gaussian-integer row matrix `M : Matrix (Fin r) (Fin L) GaussianInt`
(`0 < (((M_ℂ * M_ℂᴴ).det).re)`):
1. `r ≤ L` and `cmModAlphaRank hq hq2 hnorm M ≤ r`;
2. **Exact Prime-Power Gram Divisibility**:
   `q ^ (r - cmModAlphaRank hq hq2 hnorm M) ∣ gaussianIntGramDetNat M`;
3. **Pure Lattice Degree Reduction Inequality & Tightness Criterion**:
   `euclideanArakelovDegree M ≤ -(((r - cmModAlphaRank hq hq2 hnorm M : ℕ) : ℝ) * (Real.log (q : ℝ) / 2))`,
   with equality **if and only if** `gaussianIntGramDetNat M = q ^ (r - cmModAlphaRank hq hq2 hnorm M)`;
4. **Full Codimension Reduction Comparison (`deg_{0, q} ≤ -J_q` & `0 ≤ J_q ≤ H_q`)**:
   `codimAugmentedArakelovDegree q M ≤ -modAlphaCodimDeficitJ hq hq2 hnorm M` and
   `0 ≤ modAlphaCodimDeficitJ hq hq2 hnorm M ≤ charZeroArakelovDeficitH q M`,
   with exact logarithmic gap
   `charZeroArakelovDeficitH q M - modAlphaCodimDeficitJ hq hq2 hnorm M =
     (1 / 2) * Real.log ((gaussianIntGramDetNat M : ℝ) / ((q ^ (r - cmModAlphaRank hq hq2 hnorm M) : ℕ) : ℝ))`. -/
theorem modAlpha_reduction_divisibility_and_degree_comparison {α : GaussianInt} {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hnorm : Zsqrtd.norm α = (q : ℤ))
    {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt)
    (hpos : 0 < ((((M.map GaussianInt.toComplex) *
      (M.map GaussianInt.toComplex).conjTranspose).det).re)) :
    let ρ : ℕ := cmModAlphaRank hq hq2 hnorm M
    (r ≤ L ∧ ρ ≤ r) ∧
    (q ^ (r - ρ) ∣ gaussianIntGramDetNat M) ∧
    (euclideanArakelovDegree M ≤ -(((r - ρ : ℕ) : ℝ) * (Real.log (q : ℝ) / 2)) ∧
      (euclideanArakelovDegree M = -(((r - ρ : ℕ) : ℝ) * (Real.log (q : ℝ) / 2)) ↔
        gaussianIntGramDetNat M = q ^ (r - ρ))) ∧
    (codimAugmentedArakelovDegree q M ≤ -modAlphaCodimDeficitJ hq hq2 hnorm M ∧
      0 ≤ modAlphaCodimDeficitJ hq hq2 hnorm M ∧
      modAlphaCodimDeficitJ hq hq2 hnorm M ≤ charZeroArakelovDeficitH q M ∧
      charZeroArakelovDeficitH q M - modAlphaCodimDeficitJ hq hq2 hnorm M =
        (1 / 2 : ℝ) *
          Real.log ((gaussianIntGramDetNat M : ℝ) / ((q ^ (r - ρ) : ℕ) : ℝ))) := by
  haveI : Fact q.Prime := ⟨hq⟩
  intro ρ
  have hr_le_L : r ≤ L := row_count_le_col_count_of_gram_det_pos (M.map GaussianInt.toComplex) hpos
  rcases cmModAlpha_crt_row_factorization hq hq2 hnorm M with
    ⟨hρ_le_r, _, U, M', hU_cop, hfac, _, _⟩
  have hgram_pos : 0 < gaussianIntGramDetNat M :=
    (gaussianIntGramDetNat_cast_eq_re M).2.mpr hpos
  have hgram_eq := congrArg gaussianIntGramDetNat hfac
  rw [gaussianIntGramDetNat_leftMul U M,
    gaussianIntGramDetNat_leftMul _ M',
    diagonal_prefix_det_norm hnorm (Nat.sub_le r ρ)] at hgram_eq
  have hdvd_mul : q ^ (r - ρ) ∣ (Zsqrtd.norm U.det).natAbs * gaussianIntGramDetNat M :=
    ⟨gaussianIntGramDetNat M', hgram_eq⟩
  have hdvd_gram : q ^ (r - ρ) ∣ gaussianIntGramDetNat M :=
    (hU_cop.pow_left (r - ρ)).dvd_of_dvd_mul_left hdvd_mul
  have hqpow_pos_nat : 0 < q ^ (r - ρ) := Nat.pow_pos hq.pos
  have hqpow_le_nat : q ^ (r - ρ) ≤ gaussianIntGramDetNat M :=
    Nat.le_of_dvd hgram_pos hdvd_gram
  have hqpow_pos_R : (0 : ℝ) < ((q ^ (r - ρ) : ℕ) : ℝ) := by exact_mod_cast hqpow_pos_nat
  have hqpow_le_R : ((q ^ (r - ρ) : ℕ) : ℝ) ≤ (gaussianIntGramDetNat M : ℝ) := by
    exact_mod_cast hqpow_le_nat
  have hgram_cast := (gaussianIntGramDetNat_cast_eq_re M).1
  have hlog_qpow : Real.log ((q ^ (r - ρ) : ℕ) : ℝ) = ((r - ρ : ℕ) : ℝ) * Real.log (q : ℝ) := by
    push_cast
    exact Real.log_pow (q : ℝ) (r - ρ)
  have hdeg_le :
      euclideanArakelovDegree M ≤ -(((r - ρ : ℕ) : ℝ) * (Real.log (q : ℝ) / 2)) := by
    have hlog := Real.log_le_log hqpow_pos_R hqpow_le_R
    rw [hlog_qpow, hgram_cast] at hlog
    unfold euclideanArakelovDegree
    linarith
  have hdeg_eq_iff :
      euclideanArakelovDegree M = -(((r - ρ : ℕ) : ℝ) * (Real.log (q : ℝ) / 2)) ↔
        gaussianIntGramDetNat M = q ^ (r - ρ) := by
    constructor
    · intro heq
      unfold euclideanArakelovDegree at heq
      rw [← hgram_cast] at heq
      have hlog_eq : Real.log (gaussianIntGramDetNat M : ℝ) = Real.log ((q ^ (r - ρ) : ℕ) : ℝ) := by
        rw [hlog_qpow]; linarith
      have hcast_eq : (gaussianIntGramDetNat M : ℝ) = ((q ^ (r - ρ) : ℕ) : ℝ) :=
        Real.log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast hgram_pos))
          (Set.mem_Ioi.mpr hqpow_pos_R) hlog_eq
      exact_mod_cast hcast_eq
    · intro hnat_eq
      unfold euclideanArakelovDegree
      rw [← hgram_cast, hnat_eq, hlog_qpow]
      ring
  -- Codimension identities
  have hJ_eq : modAlphaCodimDeficitJ hq hq2 hnorm M = ((L : ℝ) - (ρ : ℝ)) * (Real.log (q : ℝ) / 2) :=
    modAlphaCodimDeficitJ_eq hq hq2 hnorm M
  have hL_split : (L : ℝ) - (ρ : ℝ) = ((L - r : ℕ) : ℝ) + ((r - ρ : ℕ) : ℝ) := by
    have h1 : (L - r) + (r - ρ) = L - ρ := by omega
    have hρ_le_L : ρ ≤ L := le_trans hρ_le_r hr_le_L
    have h2 : ((L - ρ : ℕ) : ℝ) = (L : ℝ) - (ρ : ℝ) := Nat.cast_sub hρ_le_L
    have h3 : (((L - r) + (r - ρ) : ℕ) : ℝ) = ((L - r : ℕ) : ℝ) + ((r - ρ : ℕ) : ℝ) :=
      Nat.cast_add _ _
    linarith [congrArg (fun n : ℕ => (n : ℝ)) h1]
  have haug_le :
      codimAugmentedArakelovDegree q M ≤ -modAlphaCodimDeficitJ hq hq2 hnorm M := by
    unfold codimAugmentedArakelovDegree
    rw [hJ_eq, hL_split]
    linarith
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) / 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hq.pos)) zero_le_two
  have hJ_nn : 0 ≤ modAlphaCodimDeficitJ hq hq2 hnorm M := by
    rw [hJ_eq]
    have hρL : (ρ : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_trans hρ_le_r hr_le_L)
    exact mul_nonneg (by linarith) hlogq_nn
  have hJ_le_H : modAlphaCodimDeficitJ hq hq2 hnorm M ≤ charZeroArakelovDeficitH q M := by
    unfold charZeroArakelovDeficitH
    linarith [haug_le]
  have hgap :
      charZeroArakelovDeficitH q M - modAlphaCodimDeficitJ hq hq2 hnorm M =
        (1 / 2 : ℝ) *
          Real.log ((gaussianIntGramDetNat M : ℝ) / ((q ^ (r - ρ) : ℕ) : ℝ)) := by
    unfold charZeroArakelovDeficitH codimAugmentedArakelovDegree euclideanArakelovDegree
    rw [hJ_eq, hL_split, ← hgram_cast,
      Real.log_div (by exact_mod_cast hgram_pos.ne') hqpow_pos_R.ne', hlog_qpow]
    ring
  exact ⟨⟨hr_le_L, hρ_le_r⟩, hdvd_gram, ⟨hdeg_le, hdeg_eq_iff⟩,
    ⟨haug_le, hJ_nn, hJ_le_H, hgap⟩⟩

/-- **Conjugate-Pair `(α, ᾱ)` Split-Prime Reduction Doubling & `X`-Axis Symmetry**:
For every split Gaussian prime `α ∈ ℤ[i]` of odd prime norm `q = N(α)` (`q ≠ 2`) and every
nonsingular `M : Matrix (Fin r) (Fin L) GaussianInt`:
1. **Simultaneous Conjugate-Pair Divisibility**:
   `q ^ ((r - ρ_α(M)) + (r - ρ_ᾱ(M))) ∣ gaussianIntGramDetNat M` and
   `euclideanArakelovDegree M ≤
     -((((r - ρ_α(M)) + (r - ρ_ᾱ(M)) : ℕ) : ℝ) * (Real.log (q : ℝ) / 2))`;
2. **`X`-Axis Conjugate Rank Identification**:
   `cmModStarAlphaRank hq hq2 hnorm M =
     cmModAlphaRank hq hq2 hnorm (M.map (starRingEnd GaussianInt))`;
3. **Real / Conjugate-Invariant Doubling**:
   Whenever `M.map (starRingEnd GaussianInt) = M`, `ρ_ᾱ(M) = ρ_α(M)`, so
   `q ^ (2 * (r - ρ_α(M))) ∣ gaussianIntGramDetNat M` and
   `((r - ρ_α(M) : ℕ) : ℝ) * Real.log (q : ℝ) ≤ -euclideanArakelovDegree M`. -/
theorem splitPrime_conjugatePair_reduction_doubling {α : GaussianInt} {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hnorm : Zsqrtd.norm α = (q : ℤ))
    {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt)
    (hpos : 0 < ((((M.map GaussianInt.toComplex) *
      (M.map GaussianInt.toComplex).conjTranspose).det).re)) :
    let ρ₁ : ℕ := cmModAlphaRank hq hq2 hnorm M
    let ρ₂ : ℕ := cmModStarAlphaRank hq hq2 hnorm M
    (q ^ ((r - ρ₁) + (r - ρ₂)) ∣ gaussianIntGramDetNat M ∧
      euclideanArakelovDegree M ≤ -((((r - ρ₁) + (r - ρ₂) : ℕ) : ℝ) * (Real.log (q : ℝ) / 2))) ∧
    (ρ₂ = cmModAlphaRank hq hq2 hnorm (M.map (starRingEnd GaussianInt))) ∧
    (M.map (starRingEnd GaussianInt) = M →
      q ^ (2 * (r - ρ₁)) ∣ gaussianIntGramDetNat M ∧
        ((r - ρ₁ : ℕ) : ℝ) * Real.log (q : ℝ) ≤ -euclideanArakelovDegree M) := by
  haveI : Fact q.Prime := ⟨hq⟩
  intro ρ₁ ρ₂
  have hstar_id : ∀ B : Matrix (Fin r) (Fin L) GaussianInt,
      cmModStarAlphaRank hq hq2 hnorm B =
        cmModAlphaRank hq hq2 hnorm (B.map (starRingEnd GaussianInt)) := by
    intro B
    unfold cmModStarAlphaRank cmModAlphaRank cmModStarAlphaRowSpan cmModAlphaRowSpan
    have hmap_eq :
        B.map (cmModStarAlphaRingHom hq hq2 hnorm) =
          (B.map (starRingEnd GaussianInt)).map (cmModAlphaRingHom hq hq2 hnorm) := by
      ext i l
      rfl
    rw [hmap_eq]
  -- Step 1: factor at `α` to obtain `U₁ * M = D₁ * M₁` with `ρ_ᾱ(M₁) = ρ₂`
  rcases cmModAlpha_crt_row_factorization hq hq2 hnorm M with
    ⟨hρ₁_le, _, U₁, M₁, hU₁_cop, hfac₁, _, hrank_M₁⟩
  have hgram_pos : 0 < gaussianIntGramDetNat M :=
    (gaussianIntGramDetNat_cast_eq_re M).2.mpr hpos
  have hgram₁ := congrArg gaussianIntGramDetNat hfac₁
  rw [gaussianIntGramDetNat_leftMul U₁ M,
    gaussianIntGramDetNat_leftMul _ M₁,
    diagonal_prefix_det_norm hnorm (Nat.sub_le r ρ₁)] at hgram₁
  have hU₁_norm_pos : 0 < (Zsqrtd.norm U₁.det).natAbs := by
    by_contra h0
    have hz : (Zsqrtd.norm U₁.det).natAbs = 0 := by omega
    rw [hz] at hU₁_cop
    simp only [Nat.coprime_zero_right] at hU₁_cop
    exact hq.ne_one hU₁_cop
  have hM₁_gram_pos : 0 < gaussianIntGramDetNat M₁ := by
    have hlhs_pos : 0 < (Zsqrtd.norm U₁.det).natAbs * gaussianIntGramDetNat M :=
      Nat.mul_pos hU₁_norm_pos hgram_pos
    rw [hgram₁] at hlhs_pos
    exact Nat.pos_of_mul_pos_left hlhs_pos
  -- Step 2: apply `modAlpha_reduction` to `M₁.map star` (whose Gram det equals `M₁`'s!)
  let M₁_conj : Matrix (Fin r) (Fin L) GaussianInt := M₁.map (starRingEnd GaussianInt)
  have hconj_gram : gaussianIntGramDetNat M₁_conj = gaussianIntGramDetNat M₁ := by
    unfold gaussianIntGramDetNat
    have h1 : M₁_conj * M₁_conj.conjTranspose =
        (M₁ * M₁.conjTranspose).map (starRingEnd GaussianInt) := by
      apply Matrix.ext
      intro i j
      simp only [M₁_conj, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
        map_sum, map_mul]
      rfl
    have h2 : ((M₁ * M₁.conjTranspose).map (starRingEnd GaussianInt)).det =
        star (M₁ * M₁.conjTranspose).det := by
      simpa using (RingHom.map_det (starRingEnd GaussianInt) (M₁ * M₁.conjTranspose)).symm
    rw [h1, h2]
    rfl
  have hM₁_conj_pos :
      0 < ((((M₁_conj.map GaussianInt.toComplex) *
        (M₁_conj.map GaussianInt.toComplex).conjTranspose).det).re) :=
    (gaussianIntGramDetNat_cast_eq_re M₁_conj).2.mp (hconj_gram ▸ hM₁_gram_pos)
  have hdvd_M₁_conj :=
    (modAlpha_reduction_divisibility_and_degree_comparison hq hq2 hnorm M₁_conj hM₁_conj_pos).2.1
  rw [hconj_gram, ← hstar_id M₁, hrank_M₁] at hdvd_M₁_conj
  have hdvd_prod :
      q ^ ((r - ρ₁) + (r - ρ₂)) ∣ (Zsqrtd.norm U₁.det).natAbs * gaussianIntGramDetNat M := by
    rw [hgram₁, pow_add]
    exact Nat.mul_dvd_mul_left (q ^ (r - ρ₁)) hdvd_M₁_conj
  have hdvd_both : q ^ ((r - ρ₁) + (r - ρ₂)) ∣ gaussianIntGramDetNat M :=
    (hU₁_cop.pow_left _).dvd_of_dvd_mul_left hdvd_prod
  have hdeg_both :
      euclideanArakelovDegree M ≤
        -((((r - ρ₁) + (r - ρ₂) : ℕ) : ℝ) * (Real.log (q : ℝ) / 2)) := by
    have hle_nat : q ^ ((r - ρ₁) + (r - ρ₂)) ≤ gaussianIntGramDetNat M :=
      Nat.le_of_dvd hgram_pos hdvd_both
    have hq_pos_R : (0 : ℝ) < ((q ^ ((r - ρ₁) + (r - ρ₂)) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.pow_pos hq.pos : 0 < q ^ ((r - ρ₁) + (r - ρ₂)))
    have hle_R : ((q ^ ((r - ρ₁) + (r - ρ₂)) : ℕ) : ℝ) ≤ (gaussianIntGramDetNat M : ℝ) := by
      exact_mod_cast hle_nat
    have hlog := Real.log_le_log hq_pos_R hle_R
    have hpow_log :
        Real.log ((q ^ ((r - ρ₁) + (r - ρ₂)) : ℕ) : ℝ) =
          (((r - ρ₁) + (r - ρ₂) : ℕ) : ℝ) * Real.log (q : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    rw [hpow_log, (gaussianIntGramDetNat_cast_eq_re M).1] at hlog
    unfold euclideanArakelovDegree
    linarith
  refine ⟨⟨hdvd_both, hdeg_both⟩, hstar_id M, ?_⟩
  intro hreal
  have hρ_eq : ρ₂ = ρ₁ := by
    change cmModStarAlphaRank hq hq2 hnorm M = cmModAlphaRank hq hq2 hnorm M
    rw [hstar_id M, hreal]
  have h2_eq : (r - ρ₁) + (r - ρ₂) = 2 * (r - ρ₁) := by omega
  refine ⟨h2_eq ▸ hdvd_both, ?_⟩
  have hdeg2 := hdeg_both
  rw [h2_eq] at hdeg2
  have hcast2 : ((2 * (r - ρ₁) : ℕ) : ℝ) * (Real.log (q : ℝ) / 2) =
      ((r - ρ₁ : ℕ) : ℝ) * Real.log (q : ℝ) := by
    push_cast; ring
  linarith

private lemma prod_prime_pow_dvd_of_pairwise {S : Finset ℕ}
    (hprimes : ∀ p ∈ S, Nat.Prime p) (E : ℕ → ℕ) {G : ℕ}
    (hdvd : ∀ p ∈ S, p ^ (E p) ∣ G) :
    (∏ p ∈ S, p ^ (E p)) ∣ G := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp_not ih =>
      rw [Finset.prod_insert hp_not]
      have hp : Nat.Prime p := hprimes p (Finset.mem_insert_self p s)
      have hd_p : p ^ (E p) ∣ G := hdvd p (Finset.mem_insert_self p s)
      have hd_s : (∏ q ∈ s, q ^ (E q)) ∣ G :=
        ih (fun q hq => hprimes q (Finset.mem_insert_of_mem hq))
          (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
      have hcop : Nat.Coprime (p ^ (E p)) (∏ q ∈ s, q ^ (E q)) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq_pr : Nat.Prime q := hprimes q (Finset.mem_insert_of_mem hq)
        have hne : p ≠ q := fun heq => hp_not (heq ▸ hq)
        have hcop_pq : Nat.Coprime p q :=
          hp.coprime_iff_not_dvd.mpr fun hd =>
            hne ((hq_pr.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
        exact (hcop_pq.pow_left (E p)).pow_right (E q)
      exact hcop.mul_dvd_of_dvd_of_dvd hd_p hd_s

/-- **Global Multi-Prime Split `(α_p, ᾱ_p)` & Rational/Inert `(p)` Adelic Reduction Slope Theorem**:
Let `M : Matrix (Fin r) (Fin L) GaussianInt` be nonsingular (`0 < ((M_ℂ * M_ℂᴴ).det).re`).
Suppose `S_split` and `S_inert` are disjoint finite sets of primes such that:
- For each `p ∈ S_split`, `p` is an odd prime (`p ≠ 2`) with split Gaussian factor `α_p` of norm
  `Zsqrtd.norm (α_p p) = p`;
- For each `p ∈ S_inert`, `I_rows p : Finset (Fin r)` is a set of rows of `M` divisible entrywise
  by `(p : GaussianInt)` (`∀ i ∈ I_rows p, ∀ l : Fin L, (p : GaussianInt) ∣ M i l`).
Then:
1. `(∏_{p ∈ S_split} p ^ ((r - ρ_{α_p}(M)) + (r - ρ_{ᾱ_p}(M)))) *
      (∏_{p ∈ S_inert} p ^ (2 * (I_rows p).card)) ∣ gaussianIntGramDetNat M`;
2. `(1 / 2) * ∑_{p ∈ S_split} (((r - ρ_{α_p}(M)) + (r - ρ_{ᾱ_p}(M)) : ℕ) : ℝ) * log p +
      ∑_{p ∈ S_inert} ((I_rows p).card : ℝ) * log p ≤ -euclideanArakelovDegree M`. -/
theorem adelic_multiPrime_modAlpha_and_inert_reduction_bound
    {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt)
    (hpos : 0 < ((((M.map GaussianInt.toComplex) *
      (M.map GaussianInt.toComplex).conjTranspose).det).re))
    (S_split S_inert : Finset ℕ) (hdisj : Disjoint S_split S_inert)
    (α_p : ℕ → GaussianInt)
    (hsplit : ∀ p ∈ S_split,
      ∃ (_ : Nat.Prime p) (_ : p ≠ 2), Zsqrtd.norm (α_p p) = (p : ℤ))
    (I_rows : ℕ → Finset (Fin r))
    (hinert_pr : ∀ p ∈ S_inert, Nat.Prime p)
    (hinert_dvd : ∀ p ∈ S_inert, ∀ i ∈ I_rows p, ∀ l : Fin L, (p : GaussianInt) ∣ M i l)
    (E_split : ℕ → ℕ)
    (hE_split : ∀ (p : ℕ) (hp_mem : p ∈ S_split),
      let hp := (hsplit p hp_mem).choose
      let hp2 := (hsplit p hp_mem).choose_spec.choose
      let hn := (hsplit p hp_mem).choose_spec.choose_spec
      E_split p =
        (r - cmModAlphaRank hp hp2 hn M) + (r - cmModStarAlphaRank hp hp2 hn M)) :
    ((∏ p ∈ S_split, p ^ (E_split p)) *
      (∏ p ∈ S_inert, p ^ (2 * (I_rows p).card)) ∣ gaussianIntGramDetNat M) ∧
    ((1 / 2 : ℝ) * (∑ p ∈ S_split, (E_split p : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ S_inert, ((I_rows p).card : ℝ) * Real.log (p : ℝ)) ≤
        -euclideanArakelovDegree M) := by
  have hdvd_split : (∏ p ∈ S_split, p ^ (E_split p)) ∣ gaussianIntGramDetNat M := by
    refine prod_prime_pow_dvd_of_pairwise
      (fun p hp => (hsplit p hp).choose) E_split fun p hp_mem => ?_
    let hp := (hsplit p hp_mem).choose
    let hp2 := (hsplit p hp_mem).choose_spec.choose
    let hn := (hsplit p hp_mem).choose_spec.choose_spec
    rw [hE_split p hp_mem]
    exact (splitPrime_conjugatePair_reduction_doubling hp hp2 hn M hpos).1.1
  have hdvd_inert :
      (∏ p ∈ S_inert, p ^ (2 * (I_rows p).card)) ∣ gaussianIntGramDetNat M := by
    refine prod_prime_pow_dvd_of_pairwise hinert_pr
      (fun p => 2 * (I_rows p).card) fun p hp_mem => ?_
    classical
    let Q_mat : Matrix (Fin r) (Fin L) GaussianInt :=
      Matrix.of fun i l =>
        if hi : i ∈ I_rows p then Classical.choose (hinert_dvd p hp_mem i hi l) else M i l
    let D_p : Matrix (Fin r) (Fin r) GaussianInt :=
      Matrix.diagonal fun i : Fin r => if i ∈ I_rows p then (p : GaussianInt) else 1
    have hM_fac : M = D_p * Q_mat := by
      apply Matrix.ext
      intro i l
      dsimp [D_p, Q_mat]
      rw [Matrix.diagonal_mul, Matrix.of_apply]
      split_ifs with hi
      · exact Classical.choose_spec (hinert_dvd p hp_mem i hi l)
      · rw [one_mul]
    have hD_norm : (Zsqrtd.norm D_p.det).natAbs = p ^ (2 * (I_rows p).card) := by
      dsimp [D_p]
      rw [Matrix.det_diagonal]
      have hfilt :
          (∏ i : Fin r, (if i ∈ I_rows p then (p : GaussianInt) else 1)) =
            (p : GaussianInt) ^ (I_rows p).card := by
        have h1 : (Finset.univ.filter fun i : Fin r => i ∈ I_rows p) = I_rows p := by
          ext i; simp
        rw [← Finset.prod_filter, h1, Finset.prod_const]
      rw [hfilt]
      have hp_pow : ∀ k : ℕ, (Zsqrtd.norm ((p : GaussianInt) ^ k)).natAbs = p ^ (2 * k) := by
        intro k
        induction k with
        | zero => simp [Zsqrtd.norm]
        | succ k ih =>
            have hpn : Zsqrtd.norm (p : GaussianInt) = ((p ^ 2 : ℕ) : ℤ) := by
              change ((p : ℤ) : GaussianInt).re * ((p : ℤ) : GaussianInt).re -
                (-1) * ((p : ℤ) : GaussianInt).im * ((p : ℤ) : GaussianInt).im = _
              have hr : ((p : ℤ) : GaussianInt).re = (p : ℤ) := rfl
              have hi : ((p : ℤ) : GaussianInt).im = 0 := rfl
              rw [hr, hi]; push_cast; ring
            rw [pow_succ, Zsqrtd.norm_mul, Int.natAbs_mul, ih, hpn, Int.natAbs_natCast,
              Nat.mul_add, mul_one, pow_add]
      exact hp_pow (I_rows p).card
    have hg_eq := congrArg gaussianIntGramDetNat hM_fac
    rw [gaussianIntGramDetNat_leftMul D_p Q_mat, hD_norm] at hg_eq
    exact ⟨gaussianIntGramDetNat Q_mat, hg_eq⟩
  have hcop_sets :
      Nat.Coprime (∏ p ∈ S_split, p ^ (E_split p))
        (∏ q ∈ S_inert, q ^ (2 * (I_rows q).card)) := by
    refine Nat.Coprime.prod_left fun p hp_s => ?_
    refine Nat.Coprime.prod_right fun q hq_i => ?_
    have hp_pr : Nat.Prime p := (hsplit p hp_s).choose
    have hq_pr : Nat.Prime q := hinert_pr q hq_i
    have hne : p ≠ q := fun heq => Finset.disjoint_left.mp hdisj hp_s (heq ▸ hq_i)
    have hcop_pq : Nat.Coprime p q :=
      hp_pr.coprime_iff_not_dvd.mpr fun hd =>
        hne ((hq_pr.eq_one_or_self_of_dvd p hd).resolve_left hp_pr.ne_one)
    exact (hcop_pq.pow_left _).pow_right _
  have hdvd_tot :
      (∏ p ∈ S_split, p ^ (E_split p)) *
        (∏ p ∈ S_inert, p ^ (2 * (I_rows p).card)) ∣ gaussianIntGramDetNat M :=
    hcop_sets.mul_dvd_of_dvd_of_dvd hdvd_split hdvd_inert
  have hgram_pos : 0 < gaussianIntGramDetNat M :=
    (gaussianIntGramDetNat_cast_eq_re M).2.mpr hpos
  have hprod_pos_nat :
      0 < (∏ p ∈ S_split, p ^ (E_split p)) *
        (∏ p ∈ S_inert, p ^ (2 * (I_rows p).card)) :=
    Nat.mul_pos
      (Finset.prod_pos fun p hp => Nat.pow_pos (hsplit p hp).choose.pos)
      (Finset.prod_pos fun p hp => Nat.pow_pos (hinert_pr p hp).pos)
  have hle_R :
      (((∏ p ∈ S_split, p ^ (E_split p)) *
        (∏ p ∈ S_inert, p ^ (2 * (I_rows p).card)) : ℕ) : ℝ) ≤
        (gaussianIntGramDetNat M : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hgram_pos hdvd_tot
  have hlog := Real.log_le_log (by exact_mod_cast hprod_pos_nat) hle_R
  have hlog_lhs :
      Real.log (((∏ p ∈ S_split, p ^ (E_split p)) *
        (∏ p ∈ S_inert, p ^ (2 * (I_rows p).card)) : ℕ) : ℝ) =
        (∑ p ∈ S_split, (E_split p : ℝ) * Real.log (p : ℝ)) +
          2 * (∑ p ∈ S_inert, ((I_rows p).card : ℝ) * Real.log (p : ℝ)) := by
    have hne1 : ((∏ p ∈ S_split, p ^ (E_split p) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.prod_pos fun p hp => Nat.pow_pos (hsplit p hp).choose.pos).ne'
    have hne2 : ((∏ p ∈ S_inert, p ^ (2 * (I_rows p).card) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.prod_pos fun p hp => Nat.pow_pos (hinert_pr p hp).pos).ne'
    rw [Nat.cast_mul, Real.log_mul hne1 hne2]
    have hs1 :
        Real.log ((∏ p ∈ S_split, p ^ (E_split p) : ℕ) : ℝ) =
          ∑ p ∈ S_split, (E_split p : ℝ) * Real.log (p : ℝ) := by
      push_cast
      rw [Real.log_prod fun p hp =>
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (hsplit p hp).choose.ne_zero)]
      exact Finset.sum_congr rfl fun p _ => Real.log_pow _ _
    have hs2 :
        Real.log ((∏ p ∈ S_inert, p ^ (2 * (I_rows p).card) : ℕ) : ℝ) =
          2 * (∑ p ∈ S_inert, ((I_rows p).card : ℝ) * Real.log (p : ℝ)) := by
      push_cast
      rw [Real.log_prod fun p hp =>
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (hinert_pr p hp).ne_zero), Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [hs1, hs2]
  rw [hlog_lhs, (gaussianIntGramDetNat_cast_eq_re M).1] at hlog
  refine ⟨hdvd_tot, ?_⟩
  unfold euclideanArakelovDegree
  linarith

/-- **Iterative `k`-Step Mod-`α^k` Filtration Tower Slope Bound**:
For every split Gaussian prime `α ∈ ℤ[i]` of odd prime norm `q = N(α)` (`q ≠ 2`), every
nonsingular `M : Matrix (Fin r) (Fin L) GaussianInt`, and every filtration depth `k : ℕ`, there
exist a `k`-step saturated quotient chain `F : ℕ → Matrix (Fin r) (Fin L) GaussianInt` (`F 0 = M`)
and a coprime-to-`q` norm multiplier `c_mult : ℕ` (`Nat.Coprime q c_mult`) such that:
1. Every stage `F j` (`j ≤ k`) is nonsingular (`0 < ((F j_ℂ * F j_ℂᴴ).det).re`);
2. `c_mult * gaussianIntGramDetNat M =
      q ^ (∑ j ∈ Finset.range k, (r - cmModAlphaRank hq hq2 hnorm (F j))) *
        gaussianIntGramDetNat (F k)`;
3. `q ^ (∑ j ∈ Finset.range k, (r - cmModAlphaRank hq hq2 hnorm (F j))) ∣ gaussianIntGramDetNat M`;
4. `euclideanArakelovDegree M +
      (1 / 2) * (∑ j ∈ Finset.range k, ((r - cmModAlphaRank hq hq2 hnorm (F j) : ℕ) : ℝ)) * Real.log (q : ℝ) ≤ 0`. -/
theorem modAlpha_tower_filtration_slope_bound {α : GaussianInt} {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hnorm : Zsqrtd.norm α = (q : ℤ))
    {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt)
    (hpos : 0 < ((((M.map GaussianInt.toComplex) *
      (M.map GaussianInt.toComplex).conjTranspose).det).re))
    (k : ℕ) :
    ∃ (F : ℕ → Matrix (Fin r) (Fin L) GaussianInt) (c_mult : ℕ),
      F 0 = M ∧
      Nat.Coprime q c_mult ∧
      (∀ j ≤ k,
        0 < ((((F j).map GaussianInt.toComplex) *
          ((F j).map GaussianInt.toComplex).conjTranspose).det).re) ∧
      c_mult * gaussianIntGramDetNat M =
        q ^ (∑ j ∈ Finset.range k, (r - cmModAlphaRank hq hq2 hnorm (F j))) *
          gaussianIntGramDetNat (F k) ∧
      (q ^ (∑ j ∈ Finset.range k, (r - cmModAlphaRank hq hq2 hnorm (F j))) ∣
        gaussianIntGramDetNat M) ∧
      euclideanArakelovDegree M +
        (1 / 2 : ℝ) *
          (∑ j ∈ Finset.range k,
            ((r - cmModAlphaRank hq hq2 hnorm (F j) : ℕ) : ℝ)) *
          Real.log (q : ℝ) ≤ 0 := by
  have hM_gram_pos : 0 < gaussianIntGramDetNat M :=
    (gaussianIntGramDetNat_cast_eq_re M).2.mpr hpos
  induction k with
  | zero =>
      refine ⟨fun _ => M, 1, rfl, Nat.coprime_one_right q, fun _ _ => hpos, ?_, by simp, ?_⟩
      · simp
      · simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul, add_zero]
        exact (gaussianInt_gram_det_re_ge_one_of_pos M hpos).2
  | succ k ih =>
      rcases ih with ⟨F, c_mult, hF0, hc_cop, hF_pos, hc_eq, _, _⟩
      have hk_pos := hF_pos k (Nat.le_refl k)
      rcases cmModAlpha_crt_row_factorization hq hq2 hnorm (F k) with
        ⟨_, _, U_k, M_next, hUk_cop, hfac_k, _, _⟩
      let ρ_k : ℕ := cmModAlphaRank hq hq2 hnorm (F k)
      have hFk_gram_pos : 0 < gaussianIntGramDetNat (F k) :=
        (gaussianIntGramDetNat_cast_eq_re (F k)).2.mpr hk_pos
      have hgram_k := congrArg gaussianIntGramDetNat hfac_k
      rw [gaussianIntGramDetNat_leftMul U_k (F k),
        gaussianIntGramDetNat_leftMul _ M_next,
        diagonal_prefix_det_norm hnorm (Nat.sub_le r ρ_k)] at hgram_k
      have hUk_norm_pos : 0 < (Zsqrtd.norm U_k.det).natAbs := by
        by_contra h0
        have hz : (Zsqrtd.norm U_k.det).natAbs = 0 := by omega
        rw [hz] at hUk_cop
        simp only [Nat.coprime_zero_right] at hUk_cop
        exact hq.ne_one hUk_cop
      have hnext_gram_pos : 0 < gaussianIntGramDetNat M_next := by
        have hlhs : 0 < (Zsqrtd.norm U_k.det).natAbs * gaussianIntGramDetNat (F k) :=
          Nat.mul_pos hUk_norm_pos hFk_gram_pos
        rw [hgram_k] at hlhs
        exact Nat.pos_of_mul_pos_left hlhs
      have hnext_pos :
          0 < ((((M_next.map GaussianInt.toComplex) *
            (M_next.map GaussianInt.toComplex).conjTranspose).det).re) :=
        (gaussianIntGramDetNat_cast_eq_re M_next).2.mp hnext_gram_pos
      let F' : ℕ → Matrix (Fin r) (Fin L) GaussianInt :=
        fun j => if j = k + 1 then M_next else F j
      let c' : ℕ := (Zsqrtd.norm U_k.det).natAbs * c_mult
      have hF'0 : F' 0 = M := by
        dsimp [F']
        exact hF0
      have hc'_cop : Nat.Coprime q c' := hUk_cop.mul_right hc_cop
      have hF'_pos : ∀ j ≤ k + 1,
          0 < ((((F' j).map GaussianInt.toComplex) *
            ((F' j).map GaussianInt.toComplex).conjTranspose).det).re := by
        intro j hj
        dsimp [F']
        split_ifs with hjk
        · exact hnext_pos
        · exact hF_pos j (by omega)
      have hsum_range :
          (∑ j ∈ Finset.range (k + 1), (r - cmModAlphaRank hq hq2 hnorm (F' j))) =
            (∑ j ∈ Finset.range k, (r - cmModAlphaRank hq hq2 hnorm (F j))) + (r - ρ_k) := by
        rw [Finset.sum_range_succ]
        have h1 :
            (∑ j ∈ Finset.range k, (r - cmModAlphaRank hq hq2 hnorm (F' j))) =
              ∑ j ∈ Finset.range k, (r - cmModAlphaRank hq hq2 hnorm (F j)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_lt : j < k := Finset.mem_range.mp hj
          have hj_ne : j ≠ k + 1 := by omega
          simp [F', hj_ne]
        have h2 : F' k = F k := by
          dsimp [F']
          exact if_neg (by omega)
        rw [h1, h2]
      have hF'_last : F' (k + 1) = M_next := by simp [F']
      have hc'_eq :
          c' * gaussianIntGramDetNat M =
            q ^ (∑ j ∈ Finset.range (k + 1), (r - cmModAlphaRank hq hq2 hnorm (F' j))) *
              gaussianIntGramDetNat (F' (k + 1)) := by
        rw [hsum_range, hF'_last, pow_add]
        calc c' * gaussianIntGramDetNat M
            = (Zsqrtd.norm U_k.det).natAbs * (c_mult * gaussianIntGramDetNat M) := by
                dsimp [c']; ring
          _ = (Zsqrtd.norm U_k.det).natAbs *
                (q ^ (∑ j ∈ Finset.range k, (r - cmModAlphaRank hq hq2 hnorm (F j))) *
                  gaussianIntGramDetNat (F k)) := by
                rw [hc_eq]
          _ = q ^ (∑ j ∈ Finset.range k, (r - cmModAlphaRank hq hq2 hnorm (F j))) *
                ((Zsqrtd.norm U_k.det).natAbs * gaussianIntGramDetNat (F k)) := by
                ring
          _ = q ^ (∑ j ∈ Finset.range k, (r - cmModAlphaRank hq hq2 hnorm (F j))) *
                (q ^ (r - ρ_k) * gaussianIntGramDetNat M_next) := by
                rw [hgram_k]
          _ = (q ^ (∑ j ∈ Finset.range k, (r - cmModAlphaRank hq hq2 hnorm (F j))) *
                q ^ (r - ρ_k)) * gaussianIntGramDetNat M_next := by
                ring
      let E_next : ℕ := ∑ j ∈ Finset.range (k + 1), (r - cmModAlphaRank hq hq2 hnorm (F' j))
      have hdvd_next : q ^ E_next ∣ gaussianIntGramDetNat M :=
        (hc'_cop.pow_left E_next).dvd_of_dvd_mul_left ⟨gaussianIntGramDetNat (F' (k + 1)), hc'_eq⟩
      have hdeg_next :
          euclideanArakelovDegree M +
            (1 / 2 : ℝ) *
              (∑ j ∈ Finset.range (k + 1),
                ((r - cmModAlphaRank hq hq2 hnorm (F' j) : ℕ) : ℝ)) *
              Real.log (q : ℝ) ≤ 0 := by
        have hle_nat : q ^ E_next ≤ gaussianIntGramDetNat M :=
          Nat.le_of_dvd hM_gram_pos hdvd_next
        have hq_pos_R : (0 : ℝ) < ((q ^ E_next : ℕ) : ℝ) := by
          exact_mod_cast (Nat.pow_pos hq.pos : 0 < q ^ E_next)
        have hle_R : ((q ^ E_next : ℕ) : ℝ) ≤ (gaussianIntGramDetNat M : ℝ) := by
          exact_mod_cast hle_nat
        have hlog := Real.log_le_log hq_pos_R hle_R
        have hpow_log :
            Real.log ((q ^ E_next : ℕ) : ℝ) = (E_next : ℝ) * Real.log (q : ℝ) := by
          push_cast; exact Real.log_pow _ _
        have hE_cast :
            (E_next : ℝ) =
              ∑ j ∈ Finset.range (k + 1),
                ((r - cmModAlphaRank hq hq2 hnorm (F' j) : ℕ) : ℝ) := by
          dsimp [E_next]; push_cast; rfl
        rw [hpow_log, hE_cast, (gaussianIntGramDetNat_cast_eq_re M).1] at hlog
        unfold euclideanArakelovDegree
        linarith
      exact ⟨F', c', hF'0, hc'_cop, hF'_pos, hc'_eq, hdvd_next, hdeg_next⟩

/-! ## Section 3. Complete Five-Law Paired `(H_q, J_q)` System & Cross-Characteristic Transfer -/

/-- Field-level upper-block and direct-sum row-rank relations for `matrixRowSpanSubmodule`:
For `A₁ : Matrix (Fin r₁) (Fin L₁) 𝔽`, `B₁ : Matrix (Fin r₁) (Fin L₂) 𝔽`,
`B₂ : Matrix (Fin r₂) (Fin L₂) 𝔽` and
`M_re = (Matrix.fromBlocks A₁ B₁ 0 B₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm`:
1. `finrank (rowSpan A₁) + finrank (rowSpan B₂) ≤ finrank (rowSpan M_re)`;
2. When `B₁ = 0` (direct sum), `finrank (rowSpan M_re) = finrank (rowSpan A₁) + finrank (rowSpan B₂)`;
3. When `finrank (rowSpan A₁) = r₁` (full left row rank),
   `finrank (rowSpan M_re) = finrank (rowSpan A₁) + finrank (rowSpan B₂)`. -/
theorem matrixRowSpan_upperBlock_and_directSum_finrank
    {𝔽 : Type*} [Field 𝔽] {r₁ r₂ L₁ L₂ : ℕ}
    (A₁ : Matrix (Fin r₁) (Fin L₁) 𝔽)
    (B₁ : Matrix (Fin r₁) (Fin L₂) 𝔽)
    (B₂ : Matrix (Fin r₂) (Fin L₂) 𝔽) :
    let M_re : Matrix (Fin (r₁ + r₂)) (Fin (L₁ + L₂)) 𝔽 :=
      (Matrix.fromBlocks A₁ B₁ 0 B₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    (Module.finrank 𝔽 (matrixRowSpanSubmodule A₁) +
        Module.finrank 𝔽 (matrixRowSpanSubmodule B₂) ≤
      Module.finrank 𝔽 (matrixRowSpanSubmodule M_re)) ∧
    (B₁ = 0 →
      Module.finrank 𝔽 (matrixRowSpanSubmodule M_re) =
        Module.finrank 𝔽 (matrixRowSpanSubmodule A₁) +
          Module.finrank 𝔽 (matrixRowSpanSubmodule B₂)) ∧
    (Module.finrank 𝔽 (matrixRowSpanSubmodule A₁) = r₁ →
      Module.finrank 𝔽 (matrixRowSpanSubmodule M_re) =
        Module.finrank 𝔽 (matrixRowSpanSubmodule A₁) +
          Module.finrank 𝔽 (matrixRowSpanSubmodule B₂)) := by
  intro M_re
  let M_blk : Matrix (Fin r₁ ⊕ Fin r₂) (Fin L₁ ⊕ Fin L₂) 𝔽 :=
    Matrix.fromBlocks A₁ B₁ 0 B₂
  let S_blk : Submodule 𝔽 ((Fin L₁ ⊕ Fin L₂) → 𝔽) :=
    LinearMap.range M_blk.transpose.mulVecLin
  -- Step 1: Equidimensional reindexing invariance `finrank (rowSpan M_re) = finrank S_blk`
  let eCol : ((Fin L₁ ⊕ Fin L₂) → 𝔽) ≃ₗ[𝔽] (Fin (L₁ + L₂) → 𝔽) :=
    { toFun := fun f j => f (finSumFinEquiv.symm j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g s => g (finSumFinEquiv s)
      left_inv := fun f => by ext s; simp
      right_inv := fun g => by ext j; simp }
  have hmap_S : matrixRowSpanSubmodule M_re = S_blk.map eCol.toLinearMap := by
    ext y
    simp only [matrixRowSpanSubmodule, S_blk, LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨M_blk.transpose.mulVecLin (fun s => w (finSumFinEquiv s)), ⟨_, rfl⟩, ?_⟩
      ext j
      dsimp [eCol, M_re, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      have hcomp :=
        finSumFinEquiv.symm.sum_comp
          (fun s : Fin r₁ ⊕ Fin r₂ =>
            M_blk s (finSumFinEquiv.symm j) * w (finSumFinEquiv s))
      simp only [Equiv.apply_symm_apply] at hcomp
      exact hcomp.symm
    · rintro ⟨z, ⟨u, rfl⟩, rfl⟩
      refine ⟨fun i => u (finSumFinEquiv.symm i), ?_⟩
      ext j
      dsimp [eCol, M_re, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      exact finSumFinEquiv.symm.sum_comp
        (fun s : Fin r₁ ⊕ Fin r₂ => M_blk s (finSumFinEquiv.symm j) * u s)
  have hcard_eq : Fintype.card (Fin (L₁ + L₂)) = Fintype.card (Fin L₁ ⊕ Fin L₂) := by
    simp [Fintype.card_sum]
  have hcodim_re :=
    (fqSubspace_codimension_filteredDegree_model.{_, 0, 0, 0, 0, 0} 𝔽 (zero_le_one : (0 : ℝ) ≤ 1)).2.1
      eCol.toLinearMap S_blk eCol.injective hcard_eq
  have hrank_re :
      Module.finrank 𝔽 (matrixRowSpanSubmodule M_re) = Module.finrank 𝔽 S_blk := by
    rw [hmap_S]
    unfold codimFilteredDegree at hcodim_re
    rw [hcard_eq] at hcodim_re
    have hR : (Module.finrank 𝔽 (S_blk.map eCol.toLinearMap) : ℝ) = (Module.finrank 𝔽 S_blk : ℝ) := by
      linarith
    exact_mod_cast hR
  -- Step 2: Grassmann coordinate cut on `S_blk`
  let π₁ : ((Fin L₁ ⊕ Fin L₂) → 𝔽) →ₗ[𝔽] (Fin L₁ → 𝔽) :=
    { toFun := fun f i => f (Sum.inl i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let inrExt : (Fin L₂ → 𝔽) →ₗ[𝔽] ((Fin L₁ ⊕ Fin L₂) → 𝔽) :=
    { toFun := fun g s => Sum.casesOn s (fun _ => 0) g
      map_add' := fun _ _ => by ext s; cases s <;> simp
      map_smul' := fun _ _ => by ext s; cases s <;> simp }
  have hgrass :=
    (fqSubspace_codimension_filteredDegree_model.{_, 0, 0, 0, 0, 0} 𝔽 (zero_le_one : (0 : ℝ) ≤ 1)).2.2 S_blk
  change codimFilteredDegree 1 (S_blk.comap inrExt) + codimFilteredDegree 1 (S_blk.map π₁) =
    codimFilteredDegree 1 S_blk at hgrass
  have hgrass_nat :
      Module.finrank 𝔽 S_blk =
        Module.finrank 𝔽 (S_blk.map π₁) + Module.finrank 𝔽 (S_blk.comap inrExt) := by
    unfold codimFilteredDegree at hgrass
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, mul_one] at hgrass
    have hR :
        (Module.finrank 𝔽 S_blk : ℝ) =
          (Module.finrank 𝔽 (S_blk.map π₁) : ℝ) + (Module.finrank 𝔽 (S_blk.comap inrExt) : ℝ) := by
      linarith
    exact_mod_cast hR
  -- Step 3: Explicit block formula for `M_blk.transpose.mulVec u`
  have hblk_eval : ∀ u : Fin r₁ ⊕ Fin r₂ → 𝔽,
      (∀ l₁ : Fin L₁,
        (M_blk.transpose.mulVec u) (Sum.inl l₁) =
          (A₁.transpose.mulVec (fun i => u (Sum.inl i))) l₁) ∧
      (∀ l₂ : Fin L₂,
        (M_blk.transpose.mulVec u) (Sum.inr l₂) =
          (B₁.transpose.mulVec (fun i => u (Sum.inl i))) l₂ +
            (B₂.transpose.mulVec (fun k => u (Sum.inr k))) l₂) := by
    intro u
    refine ⟨fun l₁ => ?_, fun l₂ => ?_⟩
    · simp [M_blk, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type]
    · simp [M_blk, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type]
  have hproj_eq : S_blk.map π₁ = matrixRowSpanSubmodule A₁ := by
    ext y
    simp only [Submodule.mem_map, S_blk, matrixRowSpanSubmodule, LinearMap.mem_range]
    constructor
    · rintro ⟨z, ⟨u, rfl⟩, rfl⟩
      refine ⟨fun i => u (Sum.inl i), ?_⟩
      ext l₁
      exact ((hblk_eval u).1 l₁).symm
    · rintro ⟨u₁, rfl⟩
      let u : Fin r₁ ⊕ Fin r₂ → 𝔽 := fun s => Sum.casesOn s u₁ (fun _ => 0)
      refine ⟨M_blk.transpose.mulVecLin u, ⟨u, rfl⟩, ?_⟩
      ext l₁
      change (M_blk.transpose.mulVec u) (Sum.inl l₁) = (A₁.transpose.mulVec u₁) l₁
      exact (hblk_eval u).1 l₁
  have hflat_ge : matrixRowSpanSubmodule B₂ ≤ S_blk.comap inrExt := by
    rintro g ⟨u₂, rfl⟩
    rw [Submodule.mem_comap]
    let u : Fin r₁ ⊕ Fin r₂ → 𝔽 := fun s => Sum.casesOn s (fun _ => 0) u₂
    refine ⟨u, ?_⟩
    ext s
    cases s with
    | inl l₁ =>
        change (M_blk.transpose.mulVec u) (Sum.inl l₁) = 0
        rw [(hblk_eval u).1 l₁]
        change (A₁.transpose.mulVec (0 : Fin r₁ → 𝔽)) l₁ = 0
        rw [Matrix.mulVec_zero]
        rfl
    | inr l₂ =>
        change (M_blk.transpose.mulVec u) (Sum.inr l₂) = (B₂.transpose.mulVec u₂) l₂
        rw [(hblk_eval u).2 l₂]
        change (B₁.transpose.mulVec (0 : Fin r₁ → 𝔽)) l₂ + (B₂.transpose.mulVec u₂) l₂ = _
        rw [Matrix.mulVec_zero, Pi.zero_apply, zero_add]
  have hle_tot :
      Module.finrank 𝔽 (matrixRowSpanSubmodule A₁) +
          Module.finrank 𝔽 (matrixRowSpanSubmodule B₂) ≤
        Module.finrank 𝔽 (matrixRowSpanSubmodule M_re) := by
    rw [hrank_re, hgrass_nat, hproj_eq]
    exact Nat.add_le_add_left (Submodule.finrank_mono hflat_ge) _
  refine ⟨hle_tot, ?_, ?_⟩
  · intro hB₁0
    have hflat_eq : S_blk.comap inrExt = matrixRowSpanSubmodule B₂ := by
      apply le_antisymm _ hflat_ge
      intro g hg
      rw [Submodule.mem_comap] at hg
      rcases hg with ⟨u, hu⟩
      refine ⟨fun k => u (Sum.inr k), ?_⟩
      ext l₂
      change (B₂.transpose.mulVec (fun k => u (Sum.inr k))) l₂ = g l₂
      have h2 := (hblk_eval u).2 l₂
      have hinr : (M_blk.transpose.mulVec u) (Sum.inr l₂) = g l₂ := congrFun hu (Sum.inr l₂)
      have hB₁_zero : (B₁.transpose.mulVec (fun i => u (Sum.inl i))) l₂ = 0 := by
        subst hB₁0
        simp [Matrix.mulVec, dotProduct]
      rw [hB₁_zero, zero_add] at h2
      exact h2.symm.trans hinr
    rw [hrank_re, hgrass_nat, hproj_eq, hflat_eq]
  · intro hfull_A₁
    have hker_A₁ : LinearMap.ker A₁.transpose.mulVecLin = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker A₁.transpose.mulVecLin
      change Module.finrank 𝔽 (matrixRowSpanSubmodule A₁) +
        Module.finrank 𝔽 (LinearMap.ker A₁.transpose.mulVecLin) =
        Module.finrank 𝔽 (Fin r₁ → 𝔽) at hrn
      rw [hfull_A₁, Module.finrank_pi, Fintype.card_fin] at hrn
      have hker0 : Module.finrank 𝔽 (LinearMap.ker A₁.transpose.mulVecLin) = 0 := by omega
      exact Submodule.finrank_eq_zero.mp hker0
    have hflat_eq : S_blk.comap inrExt = matrixRowSpanSubmodule B₂ := by
      apply le_antisymm _ hflat_ge
      intro g hg
      rw [Submodule.mem_comap] at hg
      rcases hg with ⟨u, hu⟩
      have hu₁_ker : (fun i => u (Sum.inl i)) ∈ LinearMap.ker A₁.transpose.mulVecLin := by
        rw [LinearMap.mem_ker]
        ext l₁
        have h1 := (hblk_eval u).1 l₁
        have hinl := congrFun hu (Sum.inl l₁)
        exact h1.symm.trans hinl
      rw [hker_A₁, Submodule.mem_bot] at hu₁_ker
      refine ⟨fun k => u (Sum.inr k), ?_⟩
      ext l₂
      change (B₂.transpose.mulVec (fun k => u (Sum.inr k))) l₂ = g l₂
      have h2 := (hblk_eval u).2 l₂
      have hinr : (M_blk.transpose.mulVec u) (Sum.inr l₂) = g l₂ := congrFun hu (Sum.inr l₂)
      rw [hu₁_ker, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at h2
      exact h2.symm.trans hinr
    rw [hrank_re, hgrass_nat, hproj_eq, hflat_eq]

/-- **The Five Structural Laws of the Paired `(H_q, J_q)` Codimension-Augmented Arakelov System
& Cross-Characteristic Adelic Transfer Theorem**:
For every split Gaussian prime `α ∈ ℤ[i]` of odd prime norm `q = N(α)` (`q ≠ 2`), the concrete
characteristic-`0` deficit `H_q = charZeroArakelovDeficitH q` and characteristic-`q` deficit
`J_q = modAlphaCodimDeficitJ hq hq2 hnorm` simultaneously obey:
1. **Nonnegativity & Identity Normalization**:
   `0 ≤ J_q(M)`, `0 ≤ H_q(M)` (when `M` is nonsingular), and `J_q(I_L) = 0 = H_q(I_L)`;
2. **Direct-Sum Additivity on Both `H_q` and `J_q`**:
   `H_q(M₁ ⊕ M₂) = H_q(M₁) + H_q(M₂)` (when `M₁, M₂` are nonsingular) and
   `J_q(M₁ ⊕ M₂) = J_q(M₁) + J_q(M₂)`;
3. **Zero-`log 2`-Loss Coordinate-Cut Submodularity on Both Sides**:
   On `M_cut = (fromBlocks A₁ B₁ 0 B₂)` reindexed to `Fin (r₁ + r₂) × Fin (L₁ + L₂)`,
   `H_q(A₁) + H_q(B₂) ≤ H_q(M_cut)` (when `A₁, B₂` are nonsingular) and
   `J_q(M_cut) ≤ J_q(A₁) + J_q(B₂)` (with exact equality `J_q(M_cut) = J_q(A₁) + J_q(B₂)`
   whenever `cmModAlphaRank hq hq2 hnorm A₁ = r₁`);
4. **Equidimensional Multi-Prime Saturated Image Gain (Dimension-Independent Schur Charge)**:
   When `M * gᵀ = C * M_sat` (`M, M_sat : Matrix (Fin r) (Fin L) ℤ[i]`, `g : Matrix (Fin L) (Fin L) ℤ[i]`),
   `H_q(M_sat) + (1 / 2) * ∑_{p ∈ S} (e p) * log p ≤ H_q(M) + (r / 2) * log (R_max * C_max)`;
5. **Mod-`α` Reduction Comparison (`0 ≤ J_q(M) ≤ H_q(M)`) & Cross-Characteristic Adelic Transfer**:
   `0 ≤ J_q(M) ≤ H_q(M)` on every nonsingular `M`, and chaining with Law 4 yields directly:
   `J_q(M_sat) + (1 / 2) * ∑_{p ∈ S} (e p) * log p ≤ H_q(M) + (r / 2) * log (R_max * C_max)`. -/
theorem paired_codimAugmented_arakelov_five_laws {α : GaussianInt} {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hnorm : Zsqrtd.norm α = (q : ℤ)) :
    let H_q := fun {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt) =>
      charZeroArakelovDeficitH q M
    let J_q := fun {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt) =>
      modAlphaCodimDeficitJ hq hq2 hnorm M
    ((∀ {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt),
        0 < ((((M.map GaussianInt.toComplex) *
          (M.map GaussianInt.toComplex).conjTranspose).det).re) →
        0 ≤ J_q M ∧ J_q M ≤ H_q M) ∧
      (∀ L : ℕ,
        J_q (1 : Matrix (Fin L) (Fin L) GaussianInt) = 0 ∧
        H_q (1 : Matrix (Fin L) (Fin L) GaussianInt) = 0)) ∧
    (∀ {r₁ r₂ L₁ L₂ : ℕ}
      (M₁ : Matrix (Fin r₁) (Fin L₁) GaussianInt)
      (M₂ : Matrix (Fin r₂) (Fin L₂) GaussianInt),
      0 < ((((M₁.map GaussianInt.toComplex) *
        (M₁.map GaussianInt.toComplex).conjTranspose).det).re) →
      0 < ((((M₂.map GaussianInt.toComplex) *
        (M₂.map GaussianInt.toComplex).conjTranspose).det).re) →
      let M₁₂ : Matrix (Fin (r₁ + r₂)) (Fin (L₁ + L₂)) GaussianInt :=
        (Matrix.fromBlocks M₁ 0 0 M₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
      H_q M₁₂ = H_q M₁ + H_q M₂ ∧ J_q M₁₂ = J_q M₁ + J_q M₂) ∧
    (∀ {r₁ r₂ L₁ L₂ : ℕ}
      (A₁ : Matrix (Fin r₁) (Fin L₁) GaussianInt)
      (B₁ : Matrix (Fin r₁) (Fin L₂) GaussianInt)
      (B₂ : Matrix (Fin r₂) (Fin L₂) GaussianInt),
      0 < ((((A₁.map GaussianInt.toComplex) *
        (A₁.map GaussianInt.toComplex).conjTranspose).det).re) →
      0 < ((((B₂.map GaussianInt.toComplex) *
        (B₂.map GaussianInt.toComplex).conjTranspose).det).re) →
      let M_cut : Matrix (Fin (r₁ + r₂)) (Fin (L₁ + L₂)) GaussianInt :=
        (Matrix.fromBlocks A₁ B₁ 0 B₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
      H_q A₁ + H_q B₂ ≤ H_q M_cut ∧
      J_q M_cut ≤ J_q A₁ + J_q B₂ ∧
      (cmModAlphaRank hq hq2 hnorm A₁ = r₁ → J_q M_cut = J_q A₁ + J_q B₂)) ∧
    (∀ {r L : ℕ}
      (M : Matrix (Fin r) (Fin L) GaussianInt)
      (g : Matrix (Fin L) (Fin L) GaussianInt)
      (C : Matrix (Fin r) (Fin r) GaussianInt)
      (M_sat : Matrix (Fin r) (Fin L) GaussianInt)
      {R_max C_max : ℝ},
      0 < ((((M.map GaussianInt.toComplex) *
        (M.map GaussianInt.toComplex).conjTranspose).det).re) →
      0 < ((((M_sat.map GaussianInt.toComplex) *
        (M_sat.map GaussianInt.toComplex).conjTranspose).det).re) →
      M * g.transpose = C * M_sat →
      C.det ≠ 0 →
      0 < R_max → 0 < C_max →
      (∀ i : Fin L, (∑ k : Fin L, ‖GaussianInt.toComplex (g k i)‖) ≤ R_max) →
      (∀ k : Fin L, (∑ i : Fin L, ‖GaussianInt.toComplex (g k i)‖) ≤ C_max) →
      ∀ (S : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ S, Nat.Prime p) →
        (∏ p ∈ S, p ^ (e p)) ∣ (Zsqrtd.norm C.det).natAbs →
        H_q M_sat + (1 / 2 : ℝ) * (∑ p ∈ S, (e p : ℝ) * Real.log (p : ℝ)) ≤
            H_q M + ((r : ℝ) / 2) * Real.log (R_max * C_max) ∧
        J_q M_sat + (1 / 2 : ℝ) * (∑ p ∈ S, (e p : ℝ) * Real.log (p : ℝ)) ≤
            H_q M + ((r : ℝ) / 2) * Real.log (R_max * C_max)) := by
  haveI : Fact q.Prime := ⟨hq⟩
  intro H_q J_q
  let φ := cmModAlphaRingHom hq hq2 hnorm
  have hlog_half_nn : 0 ≤ Real.log (q : ℝ) / 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hq.pos)) zero_le_two
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro r L M hpos
    rcases (modAlpha_reduction_divisibility_and_degree_comparison hq hq2 hnorm M hpos).2.2.2 with
      ⟨_, hJ_nn, hJ_le, _⟩
    exact ⟨hJ_nn, hJ_le⟩
  · intro L
    have hmap1 : (1 : Matrix (Fin L) (Fin L) GaussianInt).map φ =
        (1 : Matrix (Fin L) (Fin L) (ZMod q)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    have hspan_top :
        cmModAlphaRowSpan hq hq2 hnorm (1 : Matrix (Fin L) (Fin L) GaussianInt) = ⊤ := by
      unfold cmModAlphaRowSpan
      rw [hmap1]
      ext v
      simp only [matrixRowSpanSubmodule, LinearMap.mem_range, Submodule.mem_top, iff_true]
      exact ⟨v, by simp [Matrix.transpose_one]⟩
    have hJ1 : J_q (1 : Matrix (Fin L) (Fin L) GaussianInt) = 0 := by
      dsimp [J_q]
      rw [modAlphaCodimDeficitJ_eq]
      have hrank1 :
          cmModAlphaRank hq hq2 hnorm (1 : Matrix (Fin L) (Fin L) GaussianInt) = L := by
        unfold cmModAlphaRank
        rw [hspan_top, finrank_top, Module.finrank_pi, Fintype.card_fin]
      rw [hrank1, sub_self, zero_mul]
    have hmap1_C :
        (1 : Matrix (Fin L) (Fin L) GaussianInt).map GaussianInt.toComplex =
          (1 : Matrix (Fin L) (Fin L) ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    have hH1 : H_q (1 : Matrix (Fin L) (Fin L) GaussianInt) = 0 := by
      dsimp [H_q]
      unfold charZeroArakelovDeficitH codimAugmentedArakelovDegree euclideanArakelovDegree
      rw [Nat.sub_self, Nat.cast_zero, zero_mul, neg_zero, zero_add, hmap1_C,
        Matrix.conjTranspose_one, Matrix.mul_one, Matrix.det_one, Complex.one_re, Real.log_one,
        mul_zero, neg_zero]
    exact ⟨hJ1, hH1⟩
  · intro r₁ r₂ L₁ L₂ M₁ M₂ hpos₁ hpos₂ M₁₂
    have hr₁ : r₁ ≤ L₁ :=
      row_count_le_col_count_of_gram_det_pos (M₁.map GaussianInt.toComplex) hpos₁
    have hr₂ : r₂ ≤ L₂ :=
      row_count_le_col_count_of_gram_det_pos (M₂.map GaussianInt.toComplex) hpos₂
    have hdeg_add := euclideanArakelovDegree_four_laws.2.1 M₁ M₂ hpos₁ hpos₂
    dsimp only at hdeg_add
    have hsub_add : ((L₁ + L₂) - (r₁ + r₂) : ℕ) = (L₁ - r₁) + (L₂ - r₂) := by omega
    have hH_add : H_q M₁₂ = H_q M₁ + H_q M₂ := by
      dsimp [H_q, M₁₂]
      unfold charZeroArakelovDeficitH codimAugmentedArakelovDegree
      rw [hsub_add, Nat.cast_add, hdeg_add]
      ring
    have hmap_M₁₂ :
        M₁₂.map φ =
          (Matrix.fromBlocks (M₁.map φ) 0 0 (M₂.map φ)).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext i j
      dsimp [M₁₂]
      rcases finSumFinEquiv.symm i with i₁ | i₂ <;>
        rcases finSumFinEquiv.symm j with j₁ | j₂ <;> simp
    have hrank_add :
        cmModAlphaRank hq hq2 hnorm M₁₂ =
          cmModAlphaRank hq hq2 hnorm M₁ + cmModAlphaRank hq hq2 hnorm M₂ := by
      unfold cmModAlphaRank cmModAlphaRowSpan
      rw [hmap_M₁₂]
      exact (matrixRowSpan_upperBlock_and_directSum_finrank (M₁.map φ) 0 (M₂.map φ)).2.1 rfl
    have hJ_add : J_q M₁₂ = J_q M₁ + J_q M₂ := by
      dsimp [J_q]
      rw [modAlphaCodimDeficitJ_eq, modAlphaCodimDeficitJ_eq, modAlphaCodimDeficitJ_eq, hrank_add]
      push_cast
      ring
    exact ⟨hH_add, hJ_add⟩
  · intro r₁ r₂ L₁ L₂ A₁ B₁ B₂ hposA₁ hposB₂ M_cut
    have hr₁ : r₁ ≤ L₁ :=
      row_count_le_col_count_of_gram_det_pos (A₁.map GaussianInt.toComplex) hposA₁
    have hr₂ : r₂ ≤ L₂ :=
      row_count_le_col_count_of_gram_det_pos (B₂.map GaussianInt.toComplex) hposB₂
    have hdeg_cut := euclideanArakelovDegree_four_laws.2.2.1 A₁ B₁ B₂ hposA₁ hposB₂
    dsimp only at hdeg_cut
    have hsub_add : ((L₁ + L₂) - (r₁ + r₂) : ℕ) = (L₁ - r₁) + (L₂ - r₂) := by omega
    have hH_cut : H_q A₁ + H_q B₂ ≤ H_q M_cut := by
      dsimp [H_q, M_cut]
      unfold charZeroArakelovDeficitH codimAugmentedArakelovDegree
      rw [hsub_add, Nat.cast_add]
      linarith
    have hmap_cut :
        M_cut.map φ =
          (Matrix.fromBlocks (A₁.map φ) (B₁.map φ) 0 (B₂.map φ)).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext i j
      dsimp [M_cut]
      rcases finSumFinEquiv.symm i with i₁ | i₂ <;>
        rcases finSumFinEquiv.symm j with j₁ | j₂ <;> simp
    rcases matrixRowSpan_upperBlock_and_directSum_finrank (A₁.map φ) (B₁.map φ) (B₂.map φ) with
      ⟨hrank_ge, _, hrank_full⟩
    have hrank_cut_ge :
        cmModAlphaRank hq hq2 hnorm A₁ + cmModAlphaRank hq hq2 hnorm B₂ ≤
          cmModAlphaRank hq hq2 hnorm M_cut := by
      unfold cmModAlphaRank cmModAlphaRowSpan
      rw [hmap_cut]
      exact hrank_ge
    have hJ_cut_le : J_q M_cut ≤ J_q A₁ + J_q B₂ := by
      dsimp [J_q]
      rw [modAlphaCodimDeficitJ_eq, modAlphaCodimDeficitJ_eq, modAlphaCodimDeficitJ_eq]
      have hcast_ge :
          (cmModAlphaRank hq hq2 hnorm A₁ : ℝ) + (cmModAlphaRank hq hq2 hnorm B₂ : ℝ) ≤
            (cmModAlphaRank hq hq2 hnorm M_cut : ℝ) := by
        exact_mod_cast hrank_cut_ge
      have hdiff :
          ((L₁ + L₂ : ℕ) : ℝ) - (cmModAlphaRank hq hq2 hnorm M_cut : ℝ) ≤
            ((L₁ : ℝ) - (cmModAlphaRank hq hq2 hnorm A₁ : ℝ)) +
              ((L₂ : ℝ) - (cmModAlphaRank hq hq2 hnorm B₂ : ℝ)) := by
        push_cast; linarith
      have hm := mul_le_mul_of_nonneg_right hdiff hlog_half_nn
      linarith
    have hJ_cut_eq :
        cmModAlphaRank hq hq2 hnorm A₁ = r₁ → J_q M_cut = J_q A₁ + J_q B₂ := by
      intro hfull
      have hrank_eq :
          cmModAlphaRank hq hq2 hnorm M_cut =
            cmModAlphaRank hq hq2 hnorm A₁ + cmModAlphaRank hq hq2 hnorm B₂ := by
        unfold cmModAlphaRank cmModAlphaRowSpan at hfull ⊢
        rw [hmap_cut]
        exact hrank_full hfull
      dsimp [J_q]
      rw [modAlphaCodimDeficitJ_eq, modAlphaCodimDeficitJ_eq, modAlphaCodimDeficitJ_eq, hrank_eq]
      push_cast
      ring
    exact ⟨hH_cut, hJ_cut_le, hJ_cut_eq⟩
  · intro r L M g C M_sat R_max C_max hposM hposSat hfac hC_ne hR_pos hC_pos hcol hrow
      S e hprimes hdvd_norm
    have hlaw4 :=
      (euclideanArakelovDegree_four_laws.2.2.2 M g C M_sat hposM hposSat hfac hC_ne
        hR_pos hC_pos hcol hrow S e hprimes hdvd_norm).1
    have hH_sat :
        H_q M_sat + (1 / 2 : ℝ) * (∑ p ∈ S, (e p : ℝ) * Real.log (p : ℝ)) ≤
          H_q M + ((r : ℝ) / 2) * Real.log (R_max * C_max) := by
      dsimp [H_q]
      unfold charZeroArakelovDeficitH codimAugmentedArakelovDegree
      linarith
    have hJ_le_Hsat : J_q M_sat ≤ H_q M_sat :=
      (modAlpha_reduction_divisibility_and_degree_comparison hq hq2 hnorm M_sat hposSat).2.2.2.2.2.1
    exact ⟨hH_sat, by linarith⟩

/-- **Direct Discharge of `frobenius_cascade_upper` (`η_cascade = 0`) & Saturated Single-Level
Equality in `CanonicalCMShtukaFunctionalPair`**:
On any calibrated CM shtuka window `W`:
1. Setting `H_tot = charZeroArakelovDeficitH W.q M_tot` and `J_tot = modAlphaCodimDeficitJ ... M_tot`
   on any nonsingular total row lattice `M_tot` yields `J_tot ≤ H_tot`, so whenever
   `0 ≤ ∑ j ∈ Ico (W.q ^ u) (2 * (W.q ^ u)^2), B_shift j` and `1 ≤ n_outputs`,
   `(J_tot - H_tot - ∑ j, B_shift j) / n_outputs ≤ 0` (`frobenius_cascade_upper` holds with
   **zero** cascade error `η_cascade = 0`);
2. On any single digit level `M_j` whose Gram determinant is pure `W.q`-power saturated
   (`gaussianIntGramDetNat M_j = W.q ^ (r_j - ρ_{W.cmEndo}(M_j))`), `H_{W.q}(M_j) = J_{W.q}(M_j)`. -/
theorem modAlphaReduction_discharges_canonical_cascade_and_saturated_level
    (W : ScaleCalibratedCMShtukaWindow) :
    let hq2 : W.q ≠ 2 := by have := W.q_mod_four; omega
    (∀ {r_tot L_tot : ℕ} (M_tot : Matrix (Fin r_tot) (Fin L_tot) GaussianInt),
      0 < ((((M_tot.map GaussianInt.toComplex) *
        (M_tot.map GaussianInt.toComplex).conjTranspose).det).re) →
      ∀ {u n_outputs : ℕ} (B_shift : ℕ → ℝ),
        1 ≤ n_outputs →
        0 ≤ (∑ j ∈ Finset.Ico (W.q ^ u) (2 * (W.q ^ u) ^ 2), B_shift j) →
        (modAlphaCodimDeficitJ W.q_prime hq2 W.cmEndo_norm M_tot -
          charZeroArakelovDeficitH W.q M_tot -
          ∑ j ∈ Finset.Ico (W.q ^ u) (2 * (W.q ^ u) ^ 2), B_shift j) /
            (n_outputs : ℝ) ≤ 0) ∧
    (∀ {r_j L_j : ℕ} (M_j : Matrix (Fin r_j) (Fin L_j) GaussianInt),
      0 < ((((M_j.map GaussianInt.toComplex) *
        (M_j.map GaussianInt.toComplex).conjTranspose).det).re) →
      (charZeroArakelovDeficitH W.q M_j =
        modAlphaCodimDeficitJ W.q_prime hq2 W.cmEndo_norm M_j ↔
        gaussianIntGramDetNat M_j =
          W.q ^ (r_j - cmModAlphaRank W.q_prime hq2 W.cmEndo_norm M_j))) := by
  intro hq2
  refine ⟨?_, ?_⟩
  · intro r_tot L_tot M_tot hpos u n_outputs B_shift hn hB_nn
    have hJ_le_H :=
      (modAlpha_reduction_divisibility_and_degree_comparison
        W.q_prime hq2 W.cmEndo_norm M_tot hpos).2.2.2.2.2.1
    have hn_pos : (0 : ℝ) < (n_outputs : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hn_pos.le
  · intro r_j L_j M_j hpos
    rcases modAlpha_reduction_divisibility_and_degree_comparison
      W.q_prime hq2 W.cmEndo_norm M_j hpos with
      ⟨⟨hr_le, hρ_le⟩, _, ⟨_, hdeg_eq_iff⟩, _⟩
    rw [← hdeg_eq_iff]
    let ρ : ℕ := cmModAlphaRank W.q_prime hq2 W.cmEndo_norm M_j
    have hcodim_val :
        modAlphaCodimDeficitJ W.q_prime hq2 W.cmEndo_norm M_j =
          ((L_j : ℝ) - (ρ : ℝ)) * (Real.log (W.q : ℝ) / 2) :=
      modAlphaCodimDeficitJ_eq W.q_prime hq2 W.cmEndo_norm M_j
    have hL_split : (L_j : ℝ) - (ρ : ℝ) = ((L_j - r_j : ℕ) : ℝ) + ((r_j - ρ : ℕ) : ℝ) := by
      have h1 : (L_j - r_j) + (r_j - ρ) = L_j - ρ := by omega
      have h2 : ((L_j - ρ : ℕ) : ℝ) = (L_j : ℝ) - (ρ : ℝ) :=
        Nat.cast_sub (le_trans hρ_le hr_le)
      have h3 : (((L_j - r_j) + (r_j - ρ) : ℕ) : ℝ) =
          ((L_j - r_j : ℕ) : ℝ) + ((r_j - ρ : ℕ) : ℝ) := Nat.cast_add _ _
      linarith [congrArg (fun n : ℕ => (n : ℝ)) h1]
    unfold charZeroArakelovDeficitH codimAugmentedArakelovDegree
    rw [hcodim_val, hL_split]
    constructor <;> intro h <;> linarith

/-! ## Section 4. Concrete `(α₅ = 2 + i, q = 5)` Tightness & Shell-Separation Benchmarks -/

/-- **Worked `(α₅ = 2 + i, q = 5)` Mod-`α` Reduction & Shell-Separation Benchmarks**:
At the first split Gaussian prime `α₅ = 2 + i` (`N(2 + i) = 5`):
1. *Explicit mod-`(2 + i)` formula*: `φ_{2 + i} z = (z.re : ZMod 5) + (z.im : ZMod 5) * 3`
   (`2 + i ≡ 0 ⟹ i ≡ 3 mod 5`);
2. *Unimodular saturation (`0 = J_5 = H_5`)*: on `I_2 = ![![1, 0], ![0, 1]]`,
   `cmModAlphaRank = 2` and `J_5(I_2) = 0 = H_5(I_2)`;
3. *Positive mod-`α₅` rank-drop tightness (`0 < J_5 = H_5`)*: on
   `M_drop = ![![2 + i, 0], ![0, 1]]`, `gaussianIntGramDetNat M_drop = 5`,
   `cmModAlphaRank M_drop = 1`, and `J_5(M_drop) = Real.log 5 / 2 = H_5(M_drop) > 0`;
4. *Frobenius shell prime `ℓ = 13 > 5` separation (`0 = J_5 < H_5`)*: on
   `M_shell = ![![3 + 2 i, 0], ![0, 1]]`, `gaussianIntGramDetNat M_shell = 13`,
   `cmModAlphaRank M_shell = 2`, and `J_5(M_shell) = 0 < Real.log 13 / 2 = H_5(M_shell)`. -/
theorem concrete_alphaFive_modAlpha_reduction_benchmarks :
    let α₅ : GaussianInt := ⟨2, 1⟩
    let hq5 : Nat.Prime 5 := by decide
    let hq5_ne2 : (5 : ℕ) ≠ 2 := by decide
    let hnorm5 : Zsqrtd.norm α₅ = (5 : ℤ) := by decide
    let φ₅ := cmModAlphaRingHom hq5 hq5_ne2 hnorm5
    let M_drop : Matrix (Fin 2) (Fin 2) GaussianInt := ![![α₅, 0], ![0, 1]]
    let M_shell : Matrix (Fin 2) (Fin 2) GaussianInt := ![![⟨3, 2⟩, 0], ![0, 1]]
    (∀ z : GaussianInt, φ₅ z = (z.re : ZMod 5) + (z.im : ZMod 5) * (3 : ZMod 5)) ∧
    (cmModAlphaRank hq5 hq5_ne2 hnorm5 (1 : Matrix (Fin 2) (Fin 2) GaussianInt) = 2 ∧
      modAlphaCodimDeficitJ hq5 hq5_ne2 hnorm5 (1 : Matrix (Fin 2) (Fin 2) GaussianInt) = 0 ∧
      charZeroArakelovDeficitH 5 (1 : Matrix (Fin 2) (Fin 2) GaussianInt) = 0) ∧
    (gaussianIntGramDetNat M_drop = 5 ∧
      cmModAlphaRank hq5 hq5_ne2 hnorm5 M_drop = 1 ∧
      modAlphaCodimDeficitJ hq5 hq5_ne2 hnorm5 M_drop = Real.log 5 / 2 ∧
      charZeroArakelovDeficitH 5 M_drop = Real.log 5 / 2 ∧
      0 < modAlphaCodimDeficitJ hq5 hq5_ne2 hnorm5 M_drop) ∧
    (gaussianIntGramDetNat M_shell = 13 ∧
      cmModAlphaRank hq5 hq5_ne2 hnorm5 M_shell = 2 ∧
      modAlphaCodimDeficitJ hq5 hq5_ne2 hnorm5 M_shell = 0 ∧
      charZeroArakelovDeficitH 5 M_shell = Real.log 13 / 2 ∧
      modAlphaCodimDeficitJ hq5 hq5_ne2 hnorm5 M_shell < charZeroArakelovDeficitH 5 M_shell) := by
  intro α₅ hq5 hq5_ne2 hnorm5 φ₅ M_drop M_shell
  have h23 : (2 : ZMod 5) + (3 : ZMod 5) = 0 := by decide +revert
  have h32 : (3 : ZMod 5) + (2 : ZMod 5) * (3 : ZMod 5) = 4 := by decide +revert
  have h44 : (4 : ZMod 5) * (4 : ZMod 5) = 1 := by decide +revert
  haveI : Fact (Nat.Prime 5) := ⟨hq5⟩
  -- 1. Formula `φ₅ z = z.re + z.im * 3`
  have hφ₅_zero : φ₅ α₅ = 0 :=
    ((cmModAlphaRingHom_properties hq5 hq5_ne2 hnorm5).1 α₅).1.mpr (dvd_refl α₅)
  have hα₅_decomp : α₅ = (2 : GaussianInt) + ⟨0, 1⟩ := by ext <;> simp [α₅]
  have hφ₅_i : φ₅ ⟨0, 1⟩ = (3 : ZMod 5) := by
    have h1 := hφ₅_zero
    rw [hα₅_decomp, map_add, map_ofNat] at h1
    linear_combination h1 - h23
  have hφ₅_eval : ∀ z : GaussianInt,
      φ₅ z = (z.re : ZMod 5) + (z.im : ZMod 5) * (3 : ZMod 5) := by
    intro z
    have hz : z = (z.re : GaussianInt) + (z.im : GaussianInt) * ⟨0, 1⟩ := by
      ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_mul, map_intCast, map_intCast, hφ₅_i]
  -- 2. Identity matrix `I_2`
  rcases (paired_codimAugmented_arakelov_five_laws hq5 hq5_ne2 hnorm5).1.2 2 with ⟨hJ_I2, hH_I2⟩
  have hlog5_pos : 0 < Real.log (5 : ℝ) / 2 :=
    div_pos (Real.log_pos (by norm_num)) two_pos
  have hrank_I2 :
      cmModAlphaRank hq5 hq5_ne2 hnorm5 (1 : Matrix (Fin 2) (Fin 2) GaussianInt) = 2 := by
    have hmul0 : modAlphaCodimDeficitJ hq5 hq5_ne2 hnorm5 (1 : Matrix (Fin 2) (Fin 2) GaussianInt) = 0 :=
      hJ_I2
    rw [modAlphaCodimDeficitJ_eq] at hmul0
    rcases mul_eq_zero.mp hmul0 with hsub | hlog0
    · push_cast at hsub
      have hR :
          (cmModAlphaRank hq5 hq5_ne2 hnorm5 (1 : Matrix (Fin 2) (Fin 2) GaussianInt) : ℝ) = 2 := by
        linarith
      exact_mod_cast hR
    · exfalso; exact hlog5_pos.ne' hlog0
  -- 3. `M_drop = ![![2 + i, 0], ![0, 1]]`
  have hgram_drop : gaussianIntGramDetNat M_drop = 5 := by dsimp only [M_drop, α₅]; decide
  let A_drop : Matrix (Fin 2) (Fin 2) (ZMod 5) := ![![0, 0], ![0, 1]]
  have hmap_drop : M_drop.map φ₅ = A_drop := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M_drop, A_drop, α₅, hφ₅_eval, h23]
  have hrank_drop : cmModAlphaRank hq5 hq5_ne2 hnorm5 M_drop = 1 := by
    unfold cmModAlphaRank cmModAlphaRowSpan
    rw [hmap_drop]
    let S₁ := matrixRowSpanSubmodule A_drop
    let e₁ : ZMod 5 ≃ₗ[ZMod 5] ↥S₁ :=
      { toFun := fun c =>
          ⟨![0, c], by
            change ![0, c] ∈ LinearMap.range A_drop.transpose.mulVecLin
            refine ⟨![0, c], ?_⟩
            ext l
            fin_cases l <;> simp [A_drop, Matrix.vecMul, dotProduct]⟩
        map_add' := fun a b => by ext l; fin_cases l <;> simp
        map_smul' := fun r a => by ext l; fin_cases l <;> simp
        invFun := fun v => v.1 1
        left_inv := fun c => rfl
        right_inv := fun v => by
          rcases v with ⟨vec, ⟨u, rfl⟩⟩
          apply Subtype.ext
          ext l
          fin_cases l <;> simp [A_drop, Matrix.vecMul, dotProduct] }
    have h1 := LinearEquiv.finrank_eq e₁
    rw [Module.finrank_self (ZMod 5)] at h1
    exact h1.symm
  have hJ_drop : modAlphaCodimDeficitJ hq5 hq5_ne2 hnorm5 M_drop = Real.log 5 / 2 := by
    rw [modAlphaCodimDeficitJ_eq, hrank_drop]
    norm_num
  have hH_drop : charZeroArakelovDeficitH 5 M_drop = Real.log 5 / 2 := by
    unfold charZeroArakelovDeficitH codimAugmentedArakelovDegree euclideanArakelovDegree
    rw [← (gaussianIntGramDetNat_cast_eq_re M_drop).1, hgram_drop]
    norm_num
    ring
  -- 4. `M_shell = ![![3 + 2 i, 0], ![0, 1]]`
  have hgram_shell : gaussianIntGramDetNat M_shell = 13 := by dsimp only [M_shell]; decide
  let A_shell : Matrix (Fin 2) (Fin 2) (ZMod 5) := ![![4, 0], ![0, 1]]
  have hmap_shell : M_shell.map φ₅ = A_shell := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M_shell, A_shell, hφ₅_eval, h32]
  have hrank_shell : cmModAlphaRank hq5 hq5_ne2 hnorm5 M_shell = 2 := by
    unfold cmModAlphaRank cmModAlphaRowSpan
    rw [hmap_shell]
    have htop : matrixRowSpanSubmodule A_shell = ⊤ := by
      ext v
      simp only [matrixRowSpanSubmodule, LinearMap.mem_range, Submodule.mem_top, iff_true]
      refine ⟨![(4 : ZMod 5) * v 0, v 1], ?_⟩
      ext l
      fin_cases l
      · simp [A_shell, Matrix.vecMul, dotProduct]
        calc ((4 : ZMod 5) * v 0) * (4 : ZMod 5)
            = ((4 : ZMod 5) * (4 : ZMod 5)) * v 0 := by ring
          _ = v 0 := by rw [h44, one_mul]
      · simp [A_shell, Matrix.vecMul, dotProduct]
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hJ_shell : modAlphaCodimDeficitJ hq5 hq5_ne2 hnorm5 M_shell = 0 := by
    rw [modAlphaCodimDeficitJ_eq, hrank_shell]
    norm_num
  have hH_shell : charZeroArakelovDeficitH 5 M_shell = Real.log 13 / 2 := by
    unfold charZeroArakelovDeficitH codimAugmentedArakelovDegree euclideanArakelovDegree
    rw [← (gaussianIntGramDetNat_cast_eq_re M_shell).1, hgram_shell]
    norm_num
    ring
  have hlog13_pos : 0 < Real.log (13 : ℝ) / 2 :=
    div_pos (Real.log_pos (by norm_num)) two_pos
  exact ⟨hφ₅_eval, ⟨hrank_I2, hJ_I2, hH_I2⟩,
    ⟨hgram_drop, hrank_drop, hJ_drop, hH_drop, by rwa [hJ_drop]⟩,
    ⟨hgram_shell, hrank_shell, hJ_shell, hH_shell, by rw [hJ_shell, hH_shell]; exact hlog13_pos⟩⟩

/-! ## Section 5. End-to-End Track I GRH Reducers via Mod-`α` Saturated Shtuka Realization -/

/-- Mod-`W.cmEndo` `𝔽_{W.q}`-rank of a Gaussian-integer matrix on a calibrated CM shtuka shell `W`. -/
def windowModAlphaRank (W : ScaleCalibratedCMShtukaWindow) {r L : ℕ}
    (M : Matrix (Fin r) (Fin L) GaussianInt) : ℕ :=
  cmModAlphaRank W.q_prime (by have := W.q_mod_four; omega) W.cmEndo_norm M

/-- **Cross-Characteristic Mod-`α` Saturated Shtuka Witness on `(W, m)`**:
Packages a rectangular `r × L` Gaussian-integer source lattice `sourceMatrix` (`1 ≤ r`), an
`L' × L` shtuka evaluation/correspondence operator `correspondence` with Schur row/column `ℓ¹`
bounds `(R_max, C_max)`, and a Frobenius-shell saturation factorization
`sourceMatrix * correspondenceᵀ = factorMatrix * saturatedMatrix` achieving `2 r m · d_p` norm
divisibility across every `p ∈ W.primes`, with archimedean budget credited by the mod-`W.cmEndo`
reduction drop `(r - windowModAlphaRank W saturatedMatrix) * (log W.q / 2)`. -/
structure ModAlphaSaturatedShtukaWindowWitness
    (W : ScaleCalibratedCMShtukaWindow) (m : ℕ) where
  r : ℕ
  L : ℕ
  L' : ℕ
  r_pos : 1 ≤ r
  sourceMatrix : Matrix (Fin r) (Fin L) GaussianInt
  correspondence : Matrix (Fin L') (Fin L) GaussianInt
  factorMatrix : Matrix (Fin r) (Fin r) GaussianInt
  saturatedMatrix : Matrix (Fin r) (Fin L') GaussianInt
  R_max : ℝ
  C_max : ℝ
  R_max_pos : 0 < R_max
  C_max_pos : 0 < C_max
  source_gram_pos :
    0 < ((((sourceMatrix.map GaussianInt.toComplex) *
      (sourceMatrix.map GaussianInt.toComplex).conjTranspose).det).re)
  saturated_gram_pos :
    0 < ((((saturatedMatrix.map GaussianInt.toComplex) *
      (saturatedMatrix.map GaussianInt.toComplex).conjTranspose).det).re)
  factorization : sourceMatrix * correspondence.transpose = factorMatrix * saturatedMatrix
  factor_det_ne_zero : factorMatrix.det ≠ 0
  col_l1_bound :
    ∀ i : Fin L, (∑ k : Fin L', ‖GaussianInt.toComplex (correspondence k i)‖) ≤ R_max
  row_l1_bound :
    ∀ k : Fin L', (∑ i : Fin L, ‖GaussianInt.toComplex (correspondence k i)‖) ≤ C_max
  shellExponent : ℕ → ℕ
  shell_norm_dvd :
    (∏ p ∈ W.primes, p ^ (shellExponent p)) ∣ (Zsqrtd.norm factorMatrix.det).natAbs
  shell_slope_gain :
    ∀ p ∈ W.primes,
      2 * (r : ℝ) * (m : ℝ) * dworkSecondGhostSlope p ≤ (shellExponent p : ℝ)
  overhead : ℝ
  archimedean_modAlpha_budget :
    -euclideanArakelovDegree sourceMatrix +
      ((r : ℝ) / 2) * Real.log (R_max * C_max) -
      (((r - windowModAlphaRank W saturatedMatrix : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2)) ≤
      (r : ℝ) * ((m : ℝ) * (Real.log (W.q : ℝ) / 2) + overhead)

/-- **Cross-Characteristic Mod-`α` Saturated Shtuka Window Contradiction**:
Chaining `euclideanArakelovDegree_four_laws` (Law 4) with our mod-`W.cmEndo` reduction theorem
(`modAlpha_reduction_divisibility_and_degree_comparison`) yields `False` whenever
`D : ModAlphaSaturatedShtukaWindowWitness W m` satisfies `D.overhead < (m : ℝ) * W.margin`. -/
theorem modAlphaSaturatedShtuka_window_contradiction
    (W : ScaleCalibratedCMShtukaWindow) {m : ℕ}
    (D : ModAlphaSaturatedShtukaWindowWitness W m)
    (hover : D.overhead < (m : ℝ) * W.margin) : False := by
  have hprimes : ∀ p ∈ W.primes, Nat.Prime p := fun p hp => (W.primes_split_gt p hp).1
  have hq2 : W.q ≠ 2 := by have := W.q_mod_four; omega
  have hlaw4 :=
    (euclideanArakelovDegree_four_laws.2.2.2 D.sourceMatrix D.correspondence D.factorMatrix
      D.saturatedMatrix D.source_gram_pos D.saturated_gram_pos D.factorization
      D.factor_det_ne_zero D.R_max_pos D.C_max_pos D.col_l1_bound D.row_l1_bound
      W.primes D.shellExponent hprimes D.shell_norm_dvd).1
  have hmodα :=
    (modAlpha_reduction_divisibility_and_degree_comparison
      W.q_prime hq2 W.cmEndo_norm D.saturatedMatrix D.saturated_gram_pos).2.2.1.1
  change euclideanArakelovDegree D.saturatedMatrix ≤
    -(((D.r - windowModAlphaRank W D.saturatedMatrix : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2)) at hmodα
  have htransfer :
      (1 / 2 : ℝ) * (∑ p ∈ W.primes, (D.shellExponent p : ℝ) * Real.log (p : ℝ)) ≤
        (D.r : ℝ) * ((m : ℝ) * (Real.log (W.q : ℝ) / 2) + D.overhead) := by
    linarith [hlaw4, hmodα, D.archimedean_modAlpha_budget]
  have hgain :
      (D.r : ℝ) * (m : ℝ) * (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) ≤
        (1 / 2 : ℝ) * (∑ p ∈ W.primes, (D.shellExponent p : ℝ) * Real.log (p : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (hprimes p hp).one_lt.le)
    have hpt := mul_le_mul_of_nonneg_right (D.shell_slope_gain p hp) hlog_nn
    linarith
  have hexcess :
      (D.r : ℝ) * (m : ℝ) * (Real.log (W.q : ℝ) / 2 + W.margin) ≤
        (D.r : ℝ) * (m : ℝ) * (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) :=
    mul_le_mul_of_nonneg_left W.dworkWeightedSum_ge (by positivity)
  have hr_pos : (0 : ℝ) < (D.r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one D.r_pos)
  have hr_ineq : (D.r : ℝ) * ((m : ℝ) * W.margin) ≤ (D.r : ℝ) * D.overhead := by
    nlinarith
  have hle : (m : ℝ) * W.margin ≤ D.overhead := le_of_mul_le_mul_left hr_ineq hr_pos
  linarith

/-- **End-to-End Mod-`α` Saturated Shtuka Reducer for Coupled `RiemannHypothesis ∧ IntrinsicBetaCompletedRH`**:
Combines our unconditionally proved Input 1 (`not_RH_forces_asymptotic_splitPrime_cmShell_family`)
with the cross-characteristic mod-`α` transfer theorem (`modAlphaSaturatedShtuka_window_contradiction`)
to deduce `ζ`-RH ∧ `β`-GRH from bounded-overhead `ModAlphaSaturatedShtukaWindowWitness` construction. -/
theorem single_hypothesis_modAlphaSaturatedShtuka_implies_RH_and_betaGRH
    (h_shtuka :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ : ℕ) (B₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ D : ModAlphaSaturatedShtukaWindowWitness W (W.q ^ u), D.overhead ≤ B₀) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH := by
  by_contra hnot
  rcases not_RH_forces_asymptotic_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_shtuka hε_pos hε_lt with ⟨q₀, B₀, hdet⟩
  let R₀ : ℝ := max B₀ 0 + 1
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, hscale, hlt_p, hsurplus⟩
  rcases hdet W u hu hq hscale hlt_p with ⟨D, hD_le⟩
  have hover : D.overhead < ((W.q ^ u : ℕ) : ℝ) * W.margin := by
    have hB_lt : B₀ < R₀ := lt_of_le_of_lt (le_max_left B₀ 0) (by dsimp [R₀]; linarith)
    exact (hD_le.trans_lt hB_lt).trans_le hsurplus
  exact modAlphaSaturatedShtuka_window_contradiction W D hover

/-- **End-to-End Mod-`α` Saturated Shtuka Reducer for Standalone `IntrinsicBetaCompletedRH` (`β`-GRH)**:
Closes standalone `IntrinsicBetaCompletedRH` from the exact same pure split-prime (`p % 4 = 1`)
mod-`α` saturated shtuka witness family. -/
theorem single_hypothesis_modAlphaSaturatedShtuka_implies_standalone_betaGRH
    (h_shtuka :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ : ℕ) (B₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ D : ModAlphaSaturatedShtukaWindowWitness W (W.q ^ u), D.overhead ≤ B₀) :
    IntrinsicBetaCompletedRH := by
  by_contra hnot
  rcases not_betaGRH_forces_asymptotic_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_shtuka hε_pos hε_lt with ⟨q₀, B₀, hdet⟩
  let R₀ : ℝ := max B₀ 0 + 1
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, hscale, hlt_p, hsurplus⟩
  rcases hdet W u hu hq hscale hlt_p with ⟨D, hD_le⟩
  have hover : D.overhead < ((W.q ^ u : ℕ) : ℝ) * W.margin := by
    have hB_lt : B₀ < R₀ := lt_of_le_of_lt (le_max_left B₀ 0) (by dsimp [R₀]; linarith)
    exact (hD_le.trans_lt hB_lt).trans_le hsurplus
  exact modAlphaSaturatedShtuka_window_contradiction W D hover

/-- **End-to-End Mod-`α` Saturated Shtuka Reducer for Standalone `RiemannHypothesis` (`ζ`-RH)**:
Closes standalone `RiemannHypothesis` from the exact same pure split-prime (`p % 4 = 1`)
mod-`α` saturated shtuka witness family. -/
theorem single_hypothesis_modAlphaSaturatedShtuka_implies_standalone_zetaRH
    (h_shtuka :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ : ℕ) (B₀ : ℝ),
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ D : ModAlphaSaturatedShtukaWindowWitness W (W.q ^ u), D.overhead ≤ B₀) :
    RiemannHypothesis := by
  by_contra hnot
  rcases not_zetaRH_forces_asymptotic_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_shtuka hε_pos hε_lt with ⟨q₀, B₀, hdet⟩
  let R₀ : ℝ := max B₀ 0 + 1
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, hscale, hlt_p, hsurplus⟩
  rcases hdet W u hu hq hscale hlt_p with ⟨D, hD_le⟩
  have hover : D.overhead < ((W.q ^ u : ℕ) : ℝ) * W.margin := by
    have hB_lt : B₀ < R₀ := lt_of_le_of_lt (le_max_left B₀ 0) (by dsimp [R₀]; linarith)
    exact (hD_le.trans_lt hB_lt).trans_le hsurplus
  exact modAlphaSaturatedShtuka_window_contradiction W D hover

end
end F1.ThetaLinkModel
