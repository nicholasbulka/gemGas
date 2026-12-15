# Intrinsic Shtuka, CM Period Tori & Borger `𝔽₁` (`Λ`-Ring) Multiplicity (Lean 4.27)

Placeholder-free Lean 4.27 (`_candidate.lean` standard) formalization of the intrinsic
Absolute Shtuka framework on `g(z) = e^z / z`, the unit-circle CM elliptic curves
(`v^2 = u^3 - u` at `λ = -1` and `v^2 = u^3 ± 1` at `λ = e^(±i π / 3)`), Cayley & Pólya rooted
trees, Borger `𝔽₁` (`Λ`-ring) Frobenius lifts, and the Dedekind–Hurwitz RH product-formula
slope comparator.

> **Architectural Pivot (2026-12-14)**:
> The active frontier uses **zero** arithmetic-tensor network vocabulary and **zero**
> external auxiliary-radix-`q` constructions. Earlier files framed in 3-point placed-tensor
> or radix-`q` digit terminology are explicitly marked **`NON-FRONTIER (Archived Pre-Pivot)`**
> in their headers and grouped separately below.

All modules live in `namespace F1.ThetaLinkModel` under `ShtukaMultiplicity/`, have **zero**
`BetaMinPath` dependencies, and import only `F1` / `F1.ThetaLinkModel` and `Mathlib`.

---

## A. Active Frontier Modules (Intrinsic Shtuka, CM Tori & `Λ`-Ring Multiplicity)

1. **`ShtukaMultiplicity/LambertConjugateGram_candidate.lean`** `[ACTIVE FRONTIER]`
   - `comparison_mul_treeForward`, `treeForward_eq_inv_comparison`: reciprocal identity
     `g(t) * F(t) = 1` on `ℂ \ {0}`.
   - `strictMonoOn_realTreeForward_Iic`, `strictAntiOn_realTreeForward_Ici`,
     `lambert_two_branch_decode`: unique two-branch Lambert decoding of `(w_n, n * w_n)`
     across the critical point `1`, recovering `n * w_n - w_n = log n`.
   - `conjugateGramVolume_pos_of_exp_fixed`,
     `conjugateGramVolume_lt_hadamardBound2_of_exp_fixed`: real-part cancellation and strict
     `2 × 2` Hadamard Gram compression at every complex exponential fixed point `(α, conj α)`.

2. **`ShtukaMultiplicity/LemniscatePrimePlacement_candidate.lean`** `[ACTIVE FRONTIER]`
   - `fixedPoint_collapses_to_twoTorsion`, `ellipticMul_at_twoTorsionPlus_odd`: why every
     exponential fixed point collapses to `(1, 0) ∈ E[2]` on `v^2 = u^3 - u`.
   - `primeEdge_preimage_pair`, `exp_one_lt_primeEdgeU`, `primeEdgeU_strictMono`,
     `primeEdgePoint_injective`: injective bottom-edge prime placement `P_n = (u_n, v_n)`
     via `a_n = log n / (n - 1)`.
   - `periodTorus_no_subgrid_iff_prime`, `cm_endomorphism_inert_iff`,
     `cm_endomorphism_splits_distinct_conjugates_iff`: Row 3 torus torsion primality and
     CM `ℤ[i]` split/inert characterization.
   - `ellipticMul_vs_tau_defect`, `two_nsmul_primeEdgePoint_abscissa`,
     `one_lt_lemniscateDoubleU_lt_self`, `split_prime_periodSquare_conjugate_excursion`,
     `lemniscate_triple_mod_three_eq_pow_nine`, `lemniscatic_formal_log_degree_dichotomy`,
     `primeWeight_vs_lemniscate_weightTwo`: Row 4 comparison of `τ_p` vs. `[p]` at `P_p`.

3. **`ShtukaMultiplicity/CayleyTreeTwoLegShtuka_candidate.lean`** `[ACTIVE FRONTIER]`
   - `powerLink_two_sends_fixedPoint_rail_to_neg_one_rail`,
     `integer_fourth_branch_unramified_away_from_two_iff`: why `λ = -1` (`v^2 = u^3 - u`)
     is forced by `p = 2` power-link closure, good reduction away from `2`, and oddness.
   - `cayleyTreeCount_quarter_mod_prime`, `cayleyTreeCount_half_mod_prime`,
     `cayleyTreeCoeff_ratio_eq_gauss_binomial`, `lemniscaticPointsInertEquiv`,
     `card_lemniscaticPoints_inert_prime`: universal Cayley tree power-residue and two-term
     trace congruences plus `#lemniscaticPoints p = p` for every inert prime `p ≡ 3 (mod 4)`.
   - `cayley_radius_and_idele_rescaling`, `cayley_treeSeries_padic_radius_bounds`:
     `exp(-a_p) = p^(-1 / (p - 1))` as the shared archimedean / `p`-adic radius of Cayley's
     Tree series, and projective idele rescaling `exp(p * a_p) = p * exp(a_p)`.
   - `twoLegShtukaSolutionsEquivQuotient`, `natCard_twoLegShtukaSolutions_split`,
     `natCard_twoLegShtukaSolutions_inert`, `irrational_edge_and_twoLeg_solutions_infinite_order`:
     two-leg shtuka `(O, P_p)` on `ℂ / ℤ[i]` with exact solution counts `|p + 1 - 2a|` (split)
     and `(p + 1)^2` (inert) and infinite-order recentring.

4. **`ShtukaMultiplicity/QuadraticCharDwork_candidate.lean`** `[ACTIVE FRONTIER]`
   - `quad_twisted_dwork_jump`, `quad_untwisted_inert_dwork_fails`: Galois-twisted degree-`p`
     Frobenius/Dwork `+1` divisibility across all odd unramified primes of `ℤ[√-d]` and
     necessity of conjugation at inert primes.
   - `HalfQuadInt`, `halfQuad_split_two_dwork_jump`, `halfQuad_inert_two_twisted_dwork_jump`,
     `every_prime_has_split_and_inert_quadratic_dwork`: maximal order
     `ℤ[(1 + √-(4k - 1)) / 2]` covering `p = 2` (split at `d = 7`, inert at `d = 3`,
     equianharmonic Eisenstein integers) so every prime `p ≥ 2` admits unramified split and
     inert realizations.
   - `galois_class_projector_decomposition`, `gaussian_split_inert_stream_reconstruction`,
     `inertTwistedGaussianVonMangoldt_prime_mod_four_three_pos`,
     `quadratic_real_zero_residue_sign_balance`: Galois conjugacy-class projectors resolving
     the inert-prime von Mangoldt sign deficit.

---

## B. Non-Frontier Modules (Archived Pre-Pivot Tensor & Auxiliary-Radix Explorations)

The following compiled modules remain in the repository as historical proof artifacts from the
pre-pivot exploration; they are **no longer active frontier**:

- **`ShtukaMultiplicity/NestedBlockRestriction_candidate.lean`** `[NON-FRONTIER]` —
  `4 × 4` 2D vs. 3-point block-restricted `LM(A ⊗ B)` separation and static `M_alg` zero-sum check.
- **`ShtukaMultiplicity/DynamicDworkTensor_candidate.lean`** `[NON-FRONTIER]` —
  tensor-framed binomial translation matrix and Dwork/Artin–Hasse subdiagonal valuation slope.
- **`ShtukaMultiplicity/GaussianDworkMultiplicity_candidate.lean`** `[NON-FRONTIER]` —
  auxiliary-prime radix-`q` digit carry (`erhDigitMaskEquiv`), momentum-tag splitting, and
  idempotent bit-filter Hasse vanishing.
- **`ShtukaMultiplicity/DedekindHurwitzComparator_candidate.lean`** `[PARTIALLY NON-FRONTIER]` —
  Sections 1–2 prove pure-Mathlib Hurwitz decompositions and right-strip RH equivalences for
  `ζ_ℚ(i) = ζ · β`; Section 3's radix-`q` / `lanes` tensor schedule is retired.
- **`ShtukaMultiplicity/AdelicProductUpperBound_candidate.lean`** `[PARTIALLY NON-FRONTIER]` —
  Sections 1–2 prove global `ℤ` and `ℤ[i]` product-formula valuation bounds; Section 3's
  `AdelicTransferredDigitConstructor` is retired.
- **`ShtukaMultiplicity/ShtukaMultiplicityBridge_candidate.lean`** `[NON-FRONTIER]` —
  pre-pivot umbrella bridge.
