import ShtukaMultiplicity.LambertConjugateGram_candidate
import ShtukaMultiplicity.LemniscatePrimePlacement_candidate
import ShtukaMultiplicity.CayleyTreeTwoLegShtuka_candidate
import ShtukaMultiplicity.NestedBlockRestriction_candidate
import ShtukaMultiplicity.DynamicDworkTensor_candidate
import ShtukaMultiplicity.GaussianDworkMultiplicity_candidate
import ShtukaMultiplicity.QuadraticCharDwork_candidate
import ShtukaMultiplicity.DedekindHurwitzComparator_candidate
import ShtukaMultiplicity.AdelicProductUpperBound_candidate

/-!
# Integrated Shtuka Multiplicity & Dedekind–Hurwitz Comparator Bridge

> **STATUS: NON-FRONTIER (Archived Pre-Pivot Bridge — 2026-12-14)**
> Historical umbrella file tying together the pre-pivot exploration (including the retired
> arithmetic-tensor and auxiliary-radix-`q` modules). See the active intrinsic shtuka /
> CM / `Λ`-ring frontier modules listed in `README.md`.

This umbrella module imports and ties together the nine Lean 4.27 candidate modules
(building directly on `F1`, `F1.ThetaLinkModel`, and Mathlib) formalizing lemniscate
prime placement, Cayley rooted-tree residues and two-leg shtuka counts, 3-point
block-restricted dynamic Dwork tensors, all-primes `ℤ[√-d]` character coverage,
adelic product-formula upper bounds, and the Dedekind–Hurwitz RH comparator:

1. `LambertConjugateGram_candidate`:
   Reciprocal organizing identity `comparison t * treeForward t = 1`, unique two-branch
   Lambert decoding of `log n` from `primeWeight n`, and strict `2 × 2` Hadamard Gram
   compression at every complex exponential fixed point `(α, conj α)`.

2. `LemniscatePrimePlacement_candidate`:
   Fixed-point collapse onto `(1, 0)` versus injective bottom-edge prime placement
   `primeEdgeU_strictMono`, Row 3 torus torsion primality and CM `ℤ[i]` split/inert
   characterization (`cm_endomorphism_splits_distinct_conjugates_iff`), and Row 4 comparison
   of `τ_p` against `[p]` at `P_p` (elliptic defect `(n - 1) • P_n`, doubling inward shift,
   split-prime conjugate excursion, `[3](u) ≡ u^9 (mod 3)`, `4k + 1` formal-log dichotomy,
   and the `2 * log p / (p^2 - 1)` inert height-`2` Dedekind weight cancellation).

3. `NestedBlockRestriction_candidate`:
   Unrestricted 2D collapse of `nestedPrimeMatrixFlat w₂ w₃` versus complete 3-point
   block-restricted separation (`w₂ = w₃`), and exact zero-sum product-formula cancellation
   on the static algebraic uniformizer matrix `M(-2, √(-3))`.

4. `DynamicDworkTensor_candidate`:
   Single global integer binomial translation tensor `binomTransTensor`, volume-preserving
   local diagonal scaling `D_1(π) * M(x) * D_2(π)` to the truncated Dwork exponential,
   Legendre digit-sum subdiagonal valuation `s_p(k) / (p - 1)`, universal `+1` Dwork
   splitting jump across all primes simultaneously, and the exact ERH slope `(p - 1) / p^2`.

5. `GaussianDworkMultiplicity_candidate`:
   CM conjugation-twisted Dwork degree-`p` jump on `ℤ[i]` across both split (`p ≡ 1 (mod 4)`)
   and inert (`p ≡ 3 (mod 4)`) primes (versus failure of untwisted Frobenius at `z = i`),
   auxiliary-prime `m = q^u`-th power digit masking with `q^(m + 2)` rank survival,
   slope-separated `m`-fold tag accumulation at `s = 1`, and high-digit idempotent
   Hasse-derivative vanishing `[Y^i] P_k(M + Y) = 0` for `1 ≤ i < k`.

6. `QuadraticCharDwork_candidate`:
   Generalized `ℤ[√-d]` twisted Dwork `+1` jump across all odd unramified primes, half-integer
   maximal order `ℤ[ω_k]` (`d = 4k - 1`) covering `p = 2` (split at `d = 7`, inert at `d = 3`),
   all-primes split and inert realizability, and Galois conjugacy-class projectors resolving
   the inert-prime von Mangoldt sign deficit.

7. `DedekindHurwitzComparator_candidate`:
   Self-contained pure-Mathlib Hurwitz zeta decomposition of `gaussianDedekindLFunction`
   (`ζ(0, s) * 4^(-s) (ζ(1/4, s) - ζ(3/4, s))`) and `quadraticDedekindLFunction χ`,
   logical equivalence between `GaussianDedekindRightStripFree` and
   `RiemannHypothesis ∧ BetaCompletedRH`, and the two-bound excess-per-lane comparator engine.
-/

namespace F1.ThetaLinkModel
noncomputable section

open F1.ExponentialCoverFlow

/-- End-to-end summary witness combining:
1. Two-branch Lambert decoding of `primeWeight p` (`0 < w_p < 1 < p * w_p`);
2. 2D collapse vs. 3-point block-restricted separation at `(w₂, w₃) = (log 2, log 3 / 2)`;
3. Zero-sum static algebraic cancellation vs. dynamic integer Dwork `+1` divisibility jump
   at every prime `p` and integer `x`;
4. CM conjugation-twisted degree-`p` Dwork divisibility on `ℤ[i]` for every odd prime `p`. -/
theorem shtuka_multiplicity_progression_summary
    (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (x : ℤ) (z : GaussianInt) :
    (0 < primeWeight p ∧ primeWeight p < 1 ∧ 1 < (p : ℝ) * primeWeight p ∧
      realTreeForward ((p : ℝ) * primeWeight p) = realTreeForward (primeWeight p)) ∧
    (IsTwoDimEquiv
        (nestedPrimeMatrixFlat (primeWeight 2) (primeWeight 3))
        (nestedPrimeMatrixFlat 1 1) ∧
      ¬ IsBlockRestrictedEquiv
        (nestedPrimeTensor (primeWeight 2) (primeWeight 3))
        (nestedPrimeTensor 1 1)) ∧
    (F1.finiteProductFormulaBalance (-Real.log ‖dworkAlgMinorComplex‖)
        ({2, 3} : Finset ℕ) dworkAlgValuationWeight ∧
      (p : ℤ) ∣ x ^ p + ((p - 1).factorial : ℤ) * x ∧
      padicValNat p (p - 1).factorial = 0) ∧
    ((p : GaussianInt) ∣
      (gaussianFrobTwist p z) ^ p + ((p - 1).factorial : GaussianInt) * z) ∧
    (primeEdgeU 2 < primeEdgeU p ∧
      1 < lemniscateDoubleU (primeEdgeU p) ∧
      lemniscateDoubleU (primeEdgeU p) < primeEdgeU p ∧
      Real.exp (-primeWeight p) = (p : ℝ) ^ (-((1 : ℝ) / ((p : ℝ) - 1)))) ∧
    (GaussianDedekindRightStripFree ↔ (RiemannHypothesis ∧ BetaCompletedRH)) := by
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp_ge2 (Ne.symm hp2)
  refine ⟨⟨primeWeight_pos hp_ge2, primeWeight_lt_one hp_ge2,
      one_lt_mul_primeWeight hp_ge2, realTreeForward_mul_primeWeight hp_ge2⟩,
    primeWeight_two_three_twoDim_collapse_yet_blockRestricted_distinct,
    ⟨dworkAlgMinor_productFormula_zero_surplus,
      (prime_dvd_pow_add_pred_factorial_mul p x).1,
      (prime_dvd_pow_add_pred_factorial_mul p x).2.2⟩,
    gaussian_twisted_dwork_jump p hp2 z,
    ⟨primeEdgeU_strictMono (le_refl 2) hp_gt2,
      (one_lt_lemniscateDoubleU_lt_self hp_ge2).1,
      (one_lt_lemniscateDoubleU_lt_self hp_ge2).2,
      (cayley_radius_and_idele_rescaling hp_ge2).1⟩,
    gaussianDedekindRightStripFree_iff_riemannHypothesis_and_betaCompletedRH⟩

end
end F1.ThetaLinkModel
