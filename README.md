# Intrinsic Shtuka, CM Period Tori & Borger `𝔽₁` (`Λ`-Ring) Multiplicity (Lean 4.27)

see https://nicholasbulka.com/absolute-shtuka-candidate 


Placeholder-free Lean 4.27 (`_candidate.lean` standard) formalization of the intrinsic
Absolute Shtuka framework on `g(z) = e^z / z`, the unit-circle CM elliptic curves
(`v^2 = u^3 - u` at `λ = -1` and `v^2 = u^3 ± 1` at `λ = e^(±i π / 3)`), Cayley & Pólya rooted
trees, Borger `𝔽₁` (`Λ`-ring) Frobenius lifts, and the Dedekind–Hurwitz RH product-formula
slope comparator.

> **Architectural Pivot & Native CM-Radix Clarification (2026-12-14 / 2026-12-15)**:
> The active frontier uses **zero** arithmetic-tensor network vocabulary and **zero**
> external unmotivated radix gadgets; base scales `q = N(α)` enter exclusively when induced
> natively by a split Gaussian prime CM endomorphism `[α] : E → E` on `v^2 = u^3 - u`.
> Earlier files framed in 3-point placed-tensor or external digit-mask terminology are explicitly
> marked **`NON-FRONTIER (Archived Pre-Pivot)`** in their headers and grouped separately below.

All modules live in `namespace F1.ThetaLinkModel` under `ShtukaMultiplicity/` (with the standalone
pure-`Mathlib` Palomar / `Comparator` specification `RankTwoBSDCM17Spec_candidate.lean` and bridge
`RankTwoBSDCM17VettingBridge_candidate.lean` in `namespace RankTwoBSDCM17Vetting`), have **zero**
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

5. **`ShtukaMultiplicity/UnitCircleCMDichotomy_candidate.lean`** `[ACTIVE FRONTIER]`
   - `unitCircle_legendreJInvariant_eq_1728_iff`, `legendreJInvariant_eq_zero_iff`: unit-circle
     Legendre `j`-invariant dichotomy (`λ = -1` for `j = 1728` vs. `λ = e^(±i π / 3)` for `j = 0`).
   - `unitCircle_real_fiber_over_real_iff_neg_one`, `depressed_jZero_cubic_evicts_zero_leg`:
     unique real prime-point fiber selection of `λ = -1` over `e^(±i π / 3)` on `‖λ‖ = 1` for
     every `u > 1`, plus zero-leg eviction on rational depressed `j = 0` cubics `v^2 = u^3 ± 1`.
   - `lemniscate_periodSquare_beta_eq_gamma_quarter`,
     `equianharmonic_beta_third_eq_gamma_third`,
     `equianharmonic_beta_sixth_half_eq_gamma_third`: Chowla–Selberg Beta/Gamma period formulas
     expressing the lemniscatic square period `2 ϖ` via `Γ(1/4)^2 / √(2 π)` and equianharmonic
     hexagonal periods via `Γ(1/3)^3 / π`.
   - `equianharmonicPointsInertEquiv`, `card_equianharmonicPoints_inert_prime`,
     `lemniscate_and_equianharmonic_cover_all_primes`: `#equianharmonicPoints p = p` for every
     `p ≡ 2 (mod 3)` (including `p = 2`) and coprime all-primes good reduction (`gcd(64, 27) = 1`).

6. **`ShtukaMultiplicity/PolyaLambdaRingMultiplicity_candidate.lean`** `[ACTIVE FRONTIER]`
   - `logDerivPoly_expand`, `iterate_logDerivPoly_expand`, `polyaTreeCount`,
     `polyaTreeCount_first_seven`, `polyaTreeRat_otter_recurrence`,
     `wittGhostSum_prime_pow_sub`, `polyaGhostCount_prime_pow_dvd`,
     `polya_otter_radius_excludes_two_admits_odd_primes`: Borger `𝔽₁` (`Λ`-ring) plethystic lift
     of Lambert `W` to Pólya's unlabelled rooted trees (`[1, 1, 2, 4, 9, 20, 48]`), Adams `1/m`
     cancellation under `θ_X = X d/dX`, Gauss–Witt `p^r` ghost congruences, and Otter-radius
     exclusion of `p = 2` (`x_2 > 171 / 500 > ρ`) vs. inclusion of every odd prime `p ≥ 3`
     (`x_p ≤ x_3 < 81 / 250 < ρ`).
   - `pow_succ_dvd_pow_sub_pow`, `frobLift_pow_prime_dvd`,
     `gaussianLambdaPsi_lambdaRing_and_prime_pow_multiplicity`,
     `eisensteinLambdaPsi_repairs_two_and_ramifies_at_three`: universal Dieudonné–Dwork `p^r`
     lifting, commuting CM `Λ`-ring endomorphisms on `ℤ[i]` (`p^r` multiplicity across all odd
     primes; ramification obstruction at `p = 2`) and `ℤ[ω]` (`2^r` repair at `p = 2`;
     obstruction at `p = 3`).
   - `belyiBetaHomog_multiplicity`, `belyiBetaHomog_unit_bound`, `gaussian_belyiBetaHomog_prime_pow_dvd`,
     `det_confluentWronskianTwoTwo`, `pow_X_sub_C_dvd_of_hasseDeriv_eval_eq_zero`,
     `stepanov_bombieri_lemniscatic_twoLeg_multiplicity`: order-`m` Belyi–Beta `p^m` divisibility
     and `[0, 1]` archimedean bound, the `m^2` single-leg confluent Wronskian wall, and
     Stepanov–Bombieri two-leg multiplicity `m` (`1 ≤ m ≤ (p - 1) / 2`) across all non-`2`-torsion
     rational points of `v^2 = u^3 - u` over `𝔽_p`.
   - `intrinsicGaussianDedekindZeta_eq_hurwitz`,
     `intrinsicGaussianDedekindRightStripFree_iff`,
     `intrinsic_gaussianInt_valuation_sum_le_two_log_norm`,
     `arakelov_multiplicity_contradicts_primeWindowExcess`,
     `intrinsic_shtuka_arakelov_implies_riemannHypothesis_and_betaCompletedRH`: intrinsic
     Arakelov / Bost product-formula slope comparator for `ζ_ℚ(i)(s) = ζ(s) β(s)`.

7. **`ShtukaMultiplicity/AbsoluteShtukaJetTower_candidate.lean`** `[ACTIVE FRONTIER]`
   - `legSolution_frobenius_tower_lift`, `splitShtukaIterCount_eq`,
     `natCard_iterated_and_chained_twoLegShtukaSolutions`,
     `lemniscatic_shtuka_weil_ghost_prime_pow_dvd`: native two-leg Absolute Shtuka `m`-step
     Frobenius towers (`#E(𝔽_{p^m})`) vs. `m`-fold chained Hecke modifications (`(#E(𝔽_p))^m` and
     `(p + 1)^(2m)`), plus Dwork–Witt–Borger `p^r` ghost congruences across all odd primes.
   - `gaussianBuiumDeriv`, `mul_gaussianBuiumDeriv`,
     `gaussianBuiumDeriv_leibniz_cocycle_and_jet_tower`,
     `gaussianBuiumDeriv_eq_zero_iff_mem_F14`: Buium's CM `Λ`-ring `p`-derivation
     `δ_p(z) = (ψ_p(z) - z^p) / p` on `ℤ[i]` across all odd primes, its `ψ_p`-twisted Leibniz rule
     and homogeneous Witt cocycle, and its universal constant kernel `ker δ_p = {0, 1, -1, i, -i} = 𝔽_{1^4}`.
   - `siegel_hasse_multiPrime_auxiliary_jet`: global multi-prime Siegel–Hasse `p^m`-jet polynomial
     `F ∈ ℤ[X]` achieving `(∏_{p ∈ S} p^m) ∣ F(x_0)` and exhibiting the `m(m + 1) / 2` 1D
     Taylor–Hasse filtration cost.

8. **`ShtukaMultiplicity/GaussianDedekindExplicitOscillation_candidate.lean`** `[ACTIVE FRONTIER]`
   - `differentiableOn_mellin_Ioi_of_norm_le_rpow`: parametric complex analyticity of Mellin
     step-function integrals `∫_{t > 1} S(t) t^(-(s + 1)) dt` on `{s : ℂ | r < s.re}`.
   - `intrinsicBetaL_real_pos`, `riemannZeta_real_neg_on_Ioo`,
     `intrinsicGaussianDedekindZeta_real_neg_on_Ioo`,
     `intrinsicGaussianDedekindZeta_offLineZero_im_ne_zero`: **unconditional** strict real-interval
     signs `β(σ) > 0`, `ζ(σ) < 0`, `ζ_ℚ(i)(σ) < 0` on `(0, 1)`, ruling out real / Siegel zeros on
     `(0, 1)` and forcing `Im ρ₀ ≠ 0` at every hypothetical strip zero.
   - `gaussianVonMangoldt_nonneg_and_le`, `gaussianVonMangoldt_prime_dichotomy`,
     `LSeries_gaussianVonMangoldt_eq_neg_logDeriv`,
     `offLineZero_forces_gaussianChebyshev_oscillation`,
     `gaussianChebyshevPsi_sub_splitPrimeTheta_bounds`,
     `offLineZero_forces_firstPower_splitPrime_oscillation`: **unconditional** Chebyshev and pure
     first-power split-prime (`p ≡ 1 (mod 4)`) oscillation `|Θ_split(N) - N| > C · N^σ₁` from any
     hypothetical off-line zero of `ζ_ℚ(i)(s) = ζ(s) β(s)`.

9. **`ShtukaMultiplicity/ConjugateSimplexBelyiMultiplicity_candidate.lean`** `[ACTIVE FRONTIER]`
   - `dworkSecondGhostSlope`, `dwork_artinHasse_second_ghost_slope`: Artin–Hasse / Dwork
     second-Witt-ghost valuation slope `d_p = (p - 1) / p^2` across all residual Witt ghost levels
     `j ≥ 2` (`p ≥ 2`), with exact equality at `j = 2`.
   - `det_simplexVandermondeMatrix`, `det_conjugateSimplexMatrix`,
     `conjugateSimplex_all_odd_primes_dvd`: exact algebraic closed-form determinant
     `det E_M(u, v) = (-2 i)^(M(M+1)(M+2)/6) · ∏_{r < s} (u_s - u_r)^(M+1-s) · ∏_{r < s} (v_s - v_r)^(M+1-s)`
     for the `X`-axis conjugate-symmetric two-leg shtuka simplex matrix on `ℤ[i]`, together with
     simultaneous divisibility `(p : ℤ[i])^(∑_{(j, ℓ) ∈ Δ_M} (j / p + ℓ / p)) ∣ det E_M(u, v)`
     across **all odd primes `p`** (both split `p ≡ 1 (mod 4)` and inert `p ≡ 3 (mod 4)`).
   - `cmIsogeny_radix_power_share_rank_retention`: native CM-isogeny radix `q = N(α)` `m`-th power
     sharing (`m = q^u`, `y(v) = α^m v = w(v, c) + z(v, c)` with `z(v, c) = (α b)^m` and
     `α^(m + 1) ∣ (w(v, c) - α^m c)`) preserving nonzero order-`q` Vandermonde determinant in
     characteristic `0`.
   - `belyiBetaPoly_l1_le_three_pow`, `belyiBetaPoly_idempotent_hasseDeriv_filter`,
     `belyiBetaPoly_commuting_window_elimination`,
     `ordered_slope_window_one_slot_cancellation`: universal noncommutative-ring idempotent
     Hasse-derivative filter for our order-`m` Belyi–Beta shtuka polynomial `b_m(X) ∈ ℤ[X]`
     (`∑ |a_u| ≤ 3^(2m - 1)`, `b_m(M) = M`, `(D^(i) b_m)(M) = 0` for `1 ≤ i < m`, eliminating all
     low-multiplicity terms `W^1, ..., W^(m - 1)`), plus single-slot `[a, b]` alternating
     slope-window compression.

10. **`ShtukaMultiplicity/CalibratedShtukaRHComparator_candidate.lean`** `[ACTIVE FRONTIER]`
    - `unconditional_gaussianChebyshev_implies_RH`,
      `unconditional_splitPrime_chebyshev_implies_RH`,
      `not_RH_forces_nonreal_zero_and_splitPrime_oscillation`: **single-hypothesis pure arithmetic
      RH reduction** (`|splitPrimeTheta N - N| ≤ C_σ N^σ ⟹ RiemannHypothesis ∧ IntrinsicBetaCompletedRH`)
      with zero remaining complex-analytic hypotheses.
    - `unconstrained_logPrimeWindowExcess_inhabited`,
      `not_universal_unconstrained_arakelovMultiplicitySequence`,
      `CalibratedCMDworkPrimeWindow`,
      `calibratedCMDworkPrimeWindow_unweighted_sum_lower_bound`,
      `no_spurious_single_prime_window_at_five_thirteen`: vacuity audit of unconstrained
      `LogPrimeWindowExcess` and its calibrated CM-Dwork replacement locking prime weights to
      `d_p = (p - 1) / p^2` and logarithmic budget to `(log N(α)) / 2`.
    - `calibrated_cm_shtuka_rh_comparator`, `native_shtuka_multiplicity_toolkit_summary`:
      vacuity-free calibrated CM-Shtuka RH comparator and master toolkit summary.

11. **`ShtukaMultiplicity/DecoupledBetaZetaExplicit_candidate.lean`** `[ACTIVE FRONTIER]`
    - `gaussianVonMangoldt_eq_add_chi4VonMangoldt`, `gaussianChebyshevPsi_eq_classical_add_chi4`,
      `hurwitz_primeTheta_rail_identities`: exact Hurwitz prime-rail decomposition linking
      `classicalPrimeTheta` (`ϑ`), `splitMinusInertPrimeTheta` (`ϑ_χ₄`), `splitPrimeTheta` (`Θ_split`),
      and `inertPrimeTheta` (`ϑ_inert`).
    - `riemannHypothesis_iff_rightStripFree`, `intrinsicBetaCompletedRH_iff_rightStripFree`,
      `intrinsicBetaL_offLineZero_im_ne_zero`, `riemannZeta_offLineZero_im_ne_zero`: standalone
      right-half-strip equivalences and non-real zero theorems for `ζ`-RH and `β`-GRH separately.
    - `betaOffLineZero_forces_chi4Chebyshev_oscillation`,
      `betaOffLineZero_forces_splitMinusInert_prime_oscillation`,
      `unconditional_splitMinusInert_prime_implies_betaGRH`: **standalone `β`-GRH reduction**
      (`|ϑ_χ₄(N)| ≤ C_σ N^σ ⟹ IntrinsicBetaCompletedRH`, completely decoupled from `ζ(s)`, with no
      pole at `s = 1` and no main term `N`).
    - `zetaOffLineZero_forces_classicalChebyshev_oscillation`,
      `zetaOffLineZero_forces_primeTheta_oscillation`,
      `unconditional_primeTheta_implies_zetaRH`: **standalone `ζ`-RH reduction**
      (`|ϑ(N) - N| ≤ C_σ N^σ ⟹ RiemannHypothesis`).

12. **`ShtukaMultiplicity/CanonicalShtukaRoutes_candidate.lean`** `[ACTIVE FRONTIER]`
    - *Route A (CM Twist Rescaling & 2-Point Coset Ceiling)*:
      `cmTwistRescaling_isomorphism_and_adelic_balance`,
      `twoPoint_cmCoset_crossDiff_conservation_ceiling` (`V^2 = U^3 - α^(4m) U` isomorphism away
      from `q = N(α)` and exact 2-point cross-coset conservation ceiling).
    - *Route B (Unitary CM Theta–Fourier Intertwining & Quasi-Idempotent Denominator Cost)*:
      `cmDftMatrix_unitary_and_dilation_intertwining`,
      `belyiBetaHomog_quasiIdempotent_denominator_cost` (`F_N * T_u = T_{u⁻¹} * F_N` and exact
      `d^(2m - 2)` denominator cost for integer-cleared character projectors vs. `1` for integral
      idempotents).
    - *Route C (`μ_4 = (𝔽_{1^4})ˣ` Belyi Quotient & Global Bounded-`[0, 1]` Belyi–Beta CM Frobenius Lift)*:
      `lemniscatic_mu4_belyiQuotient_legs`, `belyiBetaPoly_sub_X_pow_dvd_by_prime`,
      `belyiBetaPoly_half_prime_add_one_frobenius_lift` (`b_{(p + 1) / 2}(X) ≡ X^p (mod p)` in
      `ℤ[X]`, computing `gaussianLambdaPsi p z` across **all** split and inert odd primes while
      mapping `[0, 1] → [0, 1]` on `ℝ` with `b_{(p + 1) / 2}(1 / 2) = 1 / 2`).
    - *Route D (Surviving Canonical Core)*:
      `twoShare_baseline_subtraction_card`, `cmTorsion_powerShare_cardinality_jump`
      (`q^(m + 1)` vs. `q^(m + 2)` power-sharing jump), `belyiBetaPoly_noncomm_fastSlow_elimination`
      (**unconditional noncommutative fast/slow Belyi–Beta elimination** with zero `Commute M W`
      hypothesis), `orderedSlope_threeWindow_uniqueness`, `orderedSlope_window_oneSlot_vanishing`
      (Atkinson–Spitzer decreasing 3-window slope factorization uniqueness and exact `(polInv M) B = 0`
      one-slot cancellation), and `ScaleCalibratedCMShtukaWindow` /
      `scaleCalibratedCMShtukaWindow_bounds` (single `q`-adic shell `X < p ≤ q X` calibration).

13. **`ShtukaMultiplicity/AssembledShtukaMultiplicity_candidate.lean`** `[ACTIVE FRONTIER]`
    - `cmBalancedModRep_bounds`, `cmAlphaPowModRep_bounds`: sharp unit-free `ℤ[i]` `α^j`-lattice
      rounding (`α^j ∣ x - r`, `2 · N(r) ≤ q^j`, `‖(r : ℂ)‖ ≤ (√q)^j / √2 ≤ (√q)^j`, eliminating
      positive unit-group slack `δ_z = 0` against `(log q) / 2`).
    - `cmAuxShiftPad`, `assembled_keepCorrection_dualModulus_dichotomy`: dual-modulus auxiliary-shift
      pad reveal (`α^r₀ ∣ L_A - A`) vs. mod-`p` unit recovery (`(p : ℤ[i]) ∣ β_p (L_A - A) - b` for
      `gcd(p, q) = 1`), Keep (`K.card < m`, `≥ m + 1` unperturbed slots) vs. Correction (`m ≤ K.card`,
      `(B / G)^m · G^(2m)` archimedean compression) multilinear partition across `2m` designated slots,
      and exact mod-`α^N` one-slot window annihilation `polInv M B_all = 0`.
    - `binomial_le_exp_mul_div_pow`, `legendre_fenchel_entropy_bound`,
      `AllOddScaleCalibratedCMShtukaWindow`, `allOddScaleCalibratedWindow_properties`,
      `no_spurious_inert_single_prime_window_at_five_seven`, `cmWindow_activation_exponential_decay`:
      Stirling binomial bound `(n.choose k : ℝ) ≤ (e n / k)^k`, Legendre–Fenchel duality
      `k log(e Df / k) ≤ R k + Df exp(-R)`, unified all-odd-primes (split + inert) CM shell window
      leveraging `b_{(p + 1) / 2}(X)`, and exponential activation decay
      `((m · W.margin) / 2) · k_bar ≤ U + Df · exp(-((m · W.margin) / 2))`.
    - `assembled_carry_sharing_surplus_lower_bound`, `CMShtukaCarryTowerRealization`,
      `assembled_cm_shtuka_functional_contradiction`, `assembled_cm_shtuka_implies_RH_and_betaGRH`,
      `assembled_cm_shtuka_implies_standalone_betaGRH`, `assembled_cm_shtuka_implies_standalone_zetaRH`:
      shared-carry `H`-vs.-`J` baseline cancellation isolating the extra-digit surplus
      `v_mult · A_digits · Delta_slope · log q`, plus coupled Dedekind and standalone `β`-GRH / `ζ`-RH
      reducers.

14. **`ShtukaMultiplicity/FrobeniusShellArakelov_candidate.lean`** `[ACTIVE FRONTIER]`
    - `allOddScaleCalibratedWindow_inhabited`, `not_universal_allOddScaleCalibrated_carryTower`,
      `exists_split_gaussianPrime_ge`: second-stage vacuity audit proving in ZFC that combining
      split (`p % 4 = 1`) and inert (`p % 4 = 3`) primes in one shell doubles Chebotarev density
      from `1 / 2` to `1` and exceeds `(log q) / 2` (`q = 5`, `scaleX = 6`,
      `primes = {7, 11, 13, 17, 19, 23, 29}`), paired with existence of split Gaussian prime CM
      endomorphisms `α ∈ ℤ[i]` of arbitrarily large rational prime norm `q = N(α) ≥ q₀` (`q % 4 = 1`).
    - `landau_mellin_nonneg_differentiableOn`: Landau's non-negative Mellin real-axis analytic
      propagation theorem on `(1, ∞)` via complex Taylor series and Tonelli's theorem.
    - `harmonicGaussianVonMangoldt`, `harmonicGaussianPsi`,
      `offLineZero_forces_positive_harmonic_qShell_excess`,
      `offLineZero_forces_positive_splitPrime_qShell_excess`, `AsymptoticSplitCMShellFamily`,
      `offLineZero_forces_asymptotic_splitPrime_cmShell_family`,
      `not_RH_forces_asymptotic_splitPrime_cmShell_family`,
      `not_betaGRH_forces_asymptotic_splitPrime_cmShell_family`,
      `not_zetaRH_forces_asymptotic_splitPrime_cmShell_family`: **unconditional discharge of Input 1
      (Scale-Shell Extraction)** via `(q^w - 1)` `dslope` double-pole cancellation at `w = 0` and
      no-Siegel-zero real-axis propagation, forcing `AsymptoticSplitCMShellFamily` (pure split primes
      `p % 4 = 1`, uniform sub-`√X` slack `q^u ≤ X^(1/2 - ε)`, `q ≥ q₀`, and `q^u · margin ≥ R₀`)
      from coupled `¬(ζ-RH ∧ β-GRH)`, standalone `¬β-GRH`, or standalone `¬ζ-RH`.
    - `splitPrime_subhalf_cancellation_refutes_asymptotic_cmShell_family`: **formal GRH-compatibility /
      non-vacuity certificate** proving via discrete Abel summation and the Mean Value Theorem that
      `|splitPrimeTheta N - N| ≤ C_σ N^σ` (`∀ σ ∈ (1 / 2, 1)`) implies `¬AsymptoticSplitCMShellFamily`.
    - `arakelov_localDetector_gram_slope_bound`, `ArakelovLocalDetectorWindowWitness`,
      `arakelov_localDetector_window_contradiction`,
      `single_hypothesis_cm_carryTower_implies_RH_and_betaGRH`,
      `single_hypothesis_cm_carryTower_implies_standalone_betaGRH`,
      `single_hypothesis_cm_carryTower_implies_standalone_zetaRH`,
      `single_hypothesis_arakelov_localDetector_implies_RH_and_betaGRH`: native Arakelov local-detector
      Gram-covolume slope inequality on `ℤ[i]^k` (`∑_{p ∈ S} (∑_i e(p, i)) log p ≤ log ‖(M.det : ℂ)‖ =
      (1 / 2) log (det(M_ℂᴴ M_ℂ)).re`) and **single-hypothesis, vacuity-immune** carry-tower and pure
      matrix-level reducers for coupled `ζ`-RH ∧ `β`-GRH, standalone `β`-GRH, and standalone `ζ`-RH.

15. **`ShtukaMultiplicity/ArakelovSubmodularCarry_candidate.lean`** `[ACTIVE FRONTIER]`
    - `isCoprime_cmSplitPrime_star`, `intCast_mem_cmPrimePowIdeal_iff`,
      `ramified_two_cmIdeal_inter_int_counterexample`, `cmResidueTowerRingEquiv`: explicit Bézout
      coprimality `IsCoprime (α^j) ((star α)^j)` in `ℤ[i]` for every split Gaussian prime `α` of odd
      prime norm `q = N(α)` (`q ≠ 2`), proving `(α^j) ∩ ℤ = q^j ℤ` (contrasted with the ramified
      failure at `q = 2, α = 1 + i, j = 2` where `(1 + i)^2 ∣ 2` while `4 ∤ 2`) and constructing the
      canonical ring isomorphism `ZMod (q ^ j) ≃+* (GaussianInt ⧸ Ideal.span {α ^ j})`.
    - `zeroSumShareCutMatrix`, `zeroSumShareCutMatrix_factorization_and_identity_minor`,
      `zeroSumShareCutMatrix_rank_eq_card_over_any_field`: characteristic-independent zero-sum share
      cut-rank `= Fintype.card G` over **every** field `𝔽` (covering both `ℚ(i)` in characteristic `0`
      and `𝔽_q` in characteristic `q ∣ |G| = q^N`), proving zero baseline reduction loss.
    - `complex_rectangular_gram_hadamard_bound`, `complex_hadamard_det_sq_le_prod_row_l2`,
      `cauchy_binet_diagonal_minor_divisibility`, `unit_entry_congruent_matrix_adelic_gap`,
      `rectangular_arakelov_minor_slope_bound`: rectangular `r × n` Hermitian Gram–Hadamard bound
      `0 ≤ ((M * Mᴴ).det).re ≤ ∏_{i < r} ∑_{j < n} ‖M i j‖^2` via `EuclideanSpace` orthogonal
      projection, multilinear Cauchy–Binet minor divisibility, unit-entry mod-`p` vs. `v_p = 2`
      unimodular detector witness, and the rectangular Bost–Arakelov–Hadamard minor slope bound on `ℤ[i]`.
    - `submodular_support_split_identity`, `fan_split_quadrant_overlap_exact_and_bound`,
      `cmApertureDelta`, `cmApertureDelta_integral_and_lower_bound`,
      `unfoldedReflection_mirror_integral_and_tail_bound`, `regular_bipartite_exists_bijection`,
      `FullRowRankMatrix`, `fullRowRank_outerProduct_bijection`: submodular support-split identity,
      closed-form fan-split (`√(L^2 + 4 D₀^2) - L ≤ 2 D₀^2 / L`), CM aperture
      (`(1 / 2)(3 / √10 - 2 / √5) > 1 / 38 > 0`), and unfolded mirror-reflection (`≤ 1 / (2 T)` tail)
      integrals, plus Hall's regular bipartite bijection theorem and `GL_L(𝔽)`-transitive full-row-rank
      bilinear outer-product bijections `A.1 * (σ_v A).1ᵀ = v vᵀ` (`1 ≤ d`, `2 d ≤ L`, including `v = 0`).
    - `convex_carry_extrapolation_lower_bound`, `gaussianIntNormBox`, `gaussianInt_norm_ball_card_le`,
      `threeShare_cmCarry_norm_and_box_entropy`, `threeStage_frobenius_cascade_bound`,
      `CMDigitCircuitTowerData`, `cmDigitCircuitTower_produces_carryTowerRealization`,
      `cmDigitCircuitTower_contradiction`, `single_hypothesis_cmDigitCircuit_implies_RH_and_betaGRH`,
      `single_hypothesis_cmDigitCircuit_implies_standalone_betaGRH`,
      `single_hypothesis_cmDigitCircuit_implies_standalone_zetaRH`: secant convex carry extrapolation
      `D(1) ≥ D(τ) / τ` with balanced `τ = R^(-1/2)` error decay, three-share `ℤ[i]` carry norm &
      `(2 ⌊R⌋₊ + 1)^2` box entropy bound, three-stage Frobenius cascade decay
      `B₃ exp(-r₃ / 2) / r₃ ≤ C₃ / (3 m log m)`, and concrete `CMDigitCircuitTowerData` single-hypothesis
      RH reducers.

16. **`ShtukaMultiplicity/RankTwoParallaxShtukaBSD_candidate.lean`** `[ACTIVE FRONTIER]`
    - `yunZhangOrbitalMatrix`, `yunZhangOrbitalMatrix_sub_one_sq_and_det`,
      `cmGaussian_cmEisenstein_parallax_identities`, `gaussToRankTwo`, `eisensteinToRankTwo`,
      `cm_rankTwo_pushforward_norm_and_trace`, `cmParallaxBasisEquiv`,
      `rankTwoFrobeniusMat_bsd_and_parallax_properties`, `mat2_conj_invariance`: concrete **Rank-2
      Absolute Shtuka** pushing both unit-circle CM tori (`J_4` at `j = 1728` and `Ω_3` at `j = 0`)
      into `M_2(ℤ)` as an exact unimodular `ℤ`-basis decomposing companion Frobenius matrices
      `Φ_{E, p} = (p - 1)(I_2 - T) + J_4 + a_p(Ω_3 - J_4)` alongside `GL_2`-conjugation invariance of
      `tr`, `det`, and `det(I_2 - Φ)`.
    - `no_real_mat2_anticommutes_cmGaussian_sq_neg_pos`, `quatReducedNorm`,
      `quatReducedNorm_coe_and_mul`, `supersingular_cm_quaternion_orders_and_hurwitz`: definite
      quaternion no-go in `M_2(ℝ)` (`M J_4 = -J_4 M ⟹ M^2 = (x^2 + y^2) I_2 ≠ -p I_2`) and exact
      rank-`4` supersingular quaternion-order carriers `ℍ[ℤ, -1, -p]` (`E_lem`, `p ≡ 3 mod 4`) and
      Bourbaki's `ℍ[ℤ, -1, 1, -p]` (`E_eq^min`, `p ≡ 2 mod 3` including `p = 2`), bound directly to
      `Fintype.card (lemniscaticPoints p) + 1` and `Fintype.card (equianharmonicPoints p) + 1` via
      `nrd(φ - 1) = p + 1`, plus Hurwitz unit synthesis inside `ℍ[ℚ, -1, -1]` (`B_{2, ∞}`).
    - `conductor12_biquadratic_parallax_orthogonality`, `biquadratic_euler_factor_product`,
      `intrinsicChi3Dirichlet`, `intrinsicChi12Dirichlet`, `conductor12_dirichlet_LFunctions_entire`,
      `cauchy_binet_two_wedge_det`: conductor-`12` biquadratic character orthogonality, entire
      analytic continuation (`Differentiable ℂ`) of Mathlib `DirichletCharacter.LFunction`s for `χ_3`
      and `χ_12`, `ℚ(ζ_12)` Euler factor product, and 2D Cauchy–Binet / Clifford bivector wedge-Gram
      identity.
    - `balancedLegDivisor`, `multiLegSignedShtuka_invariance_count_and_pushforward`,
      `yunZhangFlipOp_iter_eigenvalue`: balanced `r`-leg signed shtukas (`∑ μ_i = 0`), rank-2
      pushforward, and Yun–Zhang's `r`-leg sheet-flip eigenvalue `(d - 2|S|)^r`.
    - `eisensteinAnnihilator`, `eisensteinIdeal_annihilation_and_bezout_recovery`: integral
      Eisenstein-ideal annihilation and two-prime Bézout cuspidal recovery eliminating accidental
      single-prime mod-`ℓ` division traps.
    - `eisensteinLambdaPsi_all_primes_ne_three_prime_pow_dvd`, `eisensteinBuiumDeriv`,
      `eisensteinBuiumDeriv_properties_and_constant_locus`,
      `biquadratic_elliptic_buium_first_jet_equations`, `ratBuiumDeriv`, `ratBuiumDeriv_p_integral`,
      `weierstrass_ratBuiumDeriv_first_jet_equation`, `curve389a1_bezout_and_rational_jet_benchmark`:
      all-primes CM Buium `1`-jet equations `J^1(E_lem)` and `J^1(E_eq^min)` upgraded to localized
      `ℤ_(p)` Buium `1`-jets on arbitrary rational points `(x, y) ∈ E(ℚ)` of any `WeierstrassCurve ℚ`,
      plus explicit `WeierstrassCurve` verification on `389a1` (`#E(𝔽_2) = 5`, `#E(𝔽_3) = 6`, Bézout
      `(-1)·5 + 1·6 = 1`, and rational jets on `P_1 = (-1, 1)`, `P_2 = (0, -1)`, `2 P_1 = (10/9, -35/27)`).
    - `hasseDeriv_baseChange_parallax_isolation`, `hasseDeriv_baseChange_nonvanishing_iff`,
      `bilinearGramMatrix_isUnit_det_implies_linearIndependent`: all-order Hasse-derivative
      base-change Taylor isolation and height-Gram rank-`r` linear independence.

17. **`ShtukaMultiplicity/BiquadraticParallaxMultiLegShtuka_candidate.lean`** `[ACTIVE FRONTIER]`
    - `biquadCharacters_mul`, `biquadProjector_orthogonality_and_mod12_partition`,
      `biquadCharacters_eq_legendreSym`, `twoCurve_ordinary_supersingular_mod12_parallax`:
      conductor-`12` biquadratic character projectors, quadratic-reciprocity identifications
      `(-1/p) = χ_4(p)`, `(-3/p) = χ_3(p)`, `(3/p) = χ_12(p)`, and ordinary `↔` supersingular
      mod-`12` prime toggle (including real `ℚ(√3)` splitting at `p ≡ 11 mod 12`).
    - `eisensteinLambdaPsi_all_unramified_prime_pow_dvd`,
      `eisensteinCMBuiumDeriv_leibniz_cocycle_and_jet_tower`,
      `eisensteinCMBuiumDeriv_constant_locus`, `all_primes_specZ_cm_buium_parallax`:
      Eisenstein `p^r` `Λ`-ring lifting and Buium `p`-derivation across all `p ≠ 3` (with `W(𝔽_4)`
      Teichmüller locus `{0} ∪ μ_3` at `p = 2` and `𝔽_{1^6}` locus `{0} ∪ μ_6` for odd `p ≠ 3`),
      giving zero-exception all-primes `Spec ℤ` good-reduction + Buium-jet coverage across `{E_lem, E_eq}`.
    - `even_of_isBalancedSignTuple`, `signedLegDivisor_recentre_invariant_and_twoLeg_recovery`,
      `multiLeg_cm_shtuka_fiber_counts_and_superposition`, `yunZhangSheetFlipOp_iterate_walshChar`,
      `analyticOrbital_iteratedDeriv_zero_and_parity_vanishing`:
      even leg-count parity, `r`-leg CM torus shtuka fiber counts (`#E(𝔽_p)` split, `#E(𝔽_{p^2})`
      inert), `(d - 2j)^r` sheet-flip eigenvalues, and analytic exponential orbital `r`-th Taylor
      derivatives with root-number parity vanishing.
    - `bsd_baseChange_iteratedDeriv_isolation`,
      `bsd_biquadratic_fourfold_iteratedDeriv_isolation`,
      `criticalLine_hadamardPoly_superPositivity`:
      analytic `ContDiffAt` `iteratedDeriv` quadratic and four-fold `ℚ(ζ_12)` BSD base-change
      isolation paired with Yun–Zhang Appendix B critical-line super-positivity propagation.

18. **`ShtukaMultiplicity/EllipticBuiumJetsRankTwoPushforward_candidate.lean`** `[ACTIVE FRONTIER]`
    - `intBuiumDeriv_iterate_prime_pow`, `buiumJetWronskian_det_mod_prime_and_ne_zero`:
      non-collapsing `(r + 1) × (r + 1)` Buium arithmetic jet Wronskian matrices over `ℤ`, `ℤ[i]`,
      and `ℤ[ω]` (`det ≡ 1 (mod p)` and `det ≠ 0` for **every** prime `p ≥ 2` and **every** rank
      `r ≥ 0`, overcoming `Spec ℤ × Spec ℤ = Spec ℤ`).
    - `lemniscatic_elliptic_buium_first_jet_equation`,
      `equianharmonic_elliptic_buium_first_jet_equation`:
      exact characteristic-`0` and mod-`p` first elliptic Buium jet equations on `J^1(E_lem)` (odd `p`)
      and `J^1(E_0)` (`p ≠ 3`, including smooth mod-`2` vertical-jet solvability at `p = 2`).
    - `cm_rankTwo_pushforward_euler_and_multiLeg_intertwining`,
      `eisensteinIdeal_bezout_eliminates_spurious_divisors`,
      `heightGramMatrix_det_pos_iff_linearIndependent`,
      `yunZhangOrbital_belyi_locus_and_normDifference_multiplicity`:
      rank-`2` `GL₂(ℤ)` shtuka pushforward, `Int.gcd` two-prime Bézout–Eisenstein cuspidal
      extraction, two-way real inner-product height Gram positivity equivalence
      `0 < (heightGramMatrix z).det ↔ LinearIndependent ℝ z`, and `{0, 1, ∞}` orbital section /
      norm-difference Belyi–Beta order-`m` divisibility.

19. **`ShtukaMultiplicity/BuiumLogCharacterRankTwoBSDTest_candidate.lean`** `[ACTIVE FRONTIER]`
    - `padicValNat_le_pred_and_lt_for_odd_prime`,
      `buium_logCharacter_cocycle_cancellation_and_multiLeg_linearity`:
      formal-logarithm denominator integrality (`padicValNat p m ≤ m - 1` for all `p ≥ 2, m ≥ 1` and
      `< m - 1` for all odd `p ≥ 3, m ≥ 2`), `1 + p R` Buium formal-group composition law across
      `ℤ[i]` and `ℤ[ω]`, `p^2` quadratic log defect cancellation (`buiumQuadLogMap`), and exact
      real-analytic log additivity (`buiumRealLogChar`) commuting with balanced `r`-leg shtukas.
    - `bicyclic_mod_prime_certifies_Z_linearIndependence`,
      `nonDouble_mod_group_certifies_rank_two`:
      universal bicyclic mod-`ℓ` rank-`r` Mordell–Weil `ℤ`-linear independence certifier in any
      commutative group whose torsion exponent `t` is coprime to `ℓ`, plus the `G \ 2G` rank-`2`
      non-double criterion.
    - `benchmark_389a1_eisenstein_bezout_and_buium_twoJet`,
      `curve389a1_mod11_bicyclic_nonDouble_and_rank_two`,
      `benchmark_lemniscaticTwist17_groupLaw_and_buium_twoJet`:
      concrete rank-`2` BSD benchmark tests on non-CM `389a1` (`Δ = 389`, `(2, 3)` Bézout–Eisenstein
      recovery `gcd(5, 6) = 1`, torsion coprimality `gcd(9, 13) = 1`, Mathlib `(curve389a1 (ZMod 11)).toAffine.Point`
      non-double `G \ 2G` rank-`2` certification, and nonzero `4`-leg Buium `2`-jet determinants at
      `p = 2, 3, 5`) and CM `E_lem^(17) : v^2 = u^3 - 17 u` (rational Weierstrass group addition
      `(-1, 4) + (-4, -2) = (9, -24)`, `#E(𝔽_3) = 4`, `#E(𝔽_5) = 10`, and nonzero `4`-leg Buium
      `2`-jet determinants at `p = 2, 3`).
    - `cm_twist_neron_period_scaling_and_congruentNumber_law`,
      `bsd_baseChange_leadingConstant_isolation`:
      Chowla–Selberg CM twist Néron period scaling (`Ω(D^2) = Ω(1) / √D`), Beta-integral equivalence,
      strictly positive regulator-period denominator `r! Ω_E det(G_E) C_Tam > 0`, and exact Sha
      isolation from `(L_E · L_twist)^(r)(s₀)`.

20. **`ShtukaMultiplicity/JacquetLanglandsRootParallaxBSD_candidate.lean`** `[ACTIVE FRONTIER]`
    - `quadTwistRootNumber`, `conductor12_characters_at_neg_one`,
      `kleinFour_biquadratic_rootNumber_shield`: universal Klein-four `(ℤ / 12 ℤ)ˣ` root-number
      shield proving that for every even-rank curve (`ε_E = +1`) with `gcd(N_E, 6) = 1`, the twist
      root-number triple `(ε_{χ_4}, ε_{χ_3}, ε_{χ_12})` satisfies `ε_{χ_12} = ε_{χ_4} · ε_{χ_3}` and
      can never equal `(-1, -1, -1)`, classifying all four mod-`12` rescue regimes (`433a1`, `389a1`,
      `571b1`, `563a1`).
    - `jacquetLanglands_split_inert_antithesis_and_fourClass_carriers`: imaginary-quadratic
      split-vs.-inert root-number antithesis (`χ(N_E) = +1` classical `X_0(N_E)` Heegner split
      `⟺ ε(E ⊗ χ) = -1`; `χ(N_E) = -1` definite-quaternion `K ↪ B_{N_E, ∞}` inertness
      `⟺ ε(E ⊗ χ) = +1`) paired with level-`389`, `571`, and `563` supersingular point counts and
      definite quaternion orders `ℍ[ℤ, -1, 1, -389]` and `ℍ[ℤ, -1, -571]`.
    - `biquadratic_galois_sector_decomposition_and_independence`,
      `curve389a1_biquadratic_fourSector_points_and_jets`: exact `Gal(ℚ(i, √-3) / ℚ) ≅ (ℤ / 2 ℤ)^2`
      four-sector decomposition proving that zero-trace anti-invariant points (`Q₄ ∈ A^(-, +)`,
      `Q₁₂ ∈ A^(-, -)`) extend any `ℤ`-linearly independent rational basis `P₁, …, P_r ∈ A^(+, +)`
      to a `ℤ`-linearly independent `(r + 2)`-tuple, verified on `389a1` (`rank E(ℚ(ζ_12)) = 2 + 1 + 0 + 1 = 4`,
      `Q^(-4) = (12, 33)`, `Q^(12) = (-7, 61)`).
    - `brandtWeightedSelfAdjoint_cuspidal_orthogonality`,
      `brandt389a1_eichlerMass_and_modularDegree_forty`: weighted Brandt matrix self-adjointness,
      cuspidal degree orthogonality, Eichler mass formula at level `389` (`∑ 3 / w_i = 97 = (389 - 1) / 4`),
      vanishing at the `j = 0` (`w = 3`) CM class, and exact Ribet–Takahashi / Jacquet–Langlands
      Brandt modular-degree identity `∑_{i < 33} w_i · v_{E, i}^2 = 40 = deg(φ_{389a1})`.

21. **`ShtukaMultiplicity/GoodReductionFormalGroupRankTwoBSD_candidate.lean`** `[ACTIVE FRONTIER]`
    - `ratModNat`, `weierstrass_rat_denom_padicVal_balance`, `weierstrassGoodReductionHom`,
      `weierstrassGoodReductionHom_some_int`:
      universal Weierstrass denominator valuation balance (`3 v_p(x.den) = 2 v_p(y.den)`,
      `v_p(x.den) = 2 e`, `v_p(y.den) = 3 e`) and general good-prime reduction homomorphism
      `E(ℚ) →+ E(𝔽_p)` across **every** `W : WeierstrassCurve ℤ` and **every** prime `p ≥ 2` of good
      reduction (`Δ_p ≠ 0`).
    - `formalGroupParam`, `formalGroupParam_add_congr`,
      `formalGroupParam_nsmul_congr_of_a1_zero`, `formalGroupKernel_torsionFree_of_a1_zero`:
      `ℤ_(p)` elliptic formal-group additive linearizations (`z(P₁ + P₂) ≡ z(P₁) + z(P₂) (mod p^(2m))`
      for arbitrary `W`, boosted to `mod p^(3m)` across all `p ≥ 2` when `W.a₁ = 0`) and complete
      **formal-group torsion-freeness** of `ker(red_p)` across all good primes `p ≥ 2` (`W.a₁ = 0`).
    - `ellipticBuiumModChar`, `ellipticBuiumModSqChar`,
      `ellipticBuiumChar_torsion_zero_and_multiLeg_linearity`:
      mod-`p` (`E(ℚ) →+ ZMod p`) and second-order mod-`p^2` (`E(ℚ) →+ ZMod (p^2)` when `W.a₁ = 0`)
      elliptic formal-logarithm Buium differential characters `(z(N_p • P) / p) mod p^k`, annihilating
      `E(ℚ)_tors` identically and commuting linearly with origin-shifted balanced `r`-leg shtukas.
    - `doubleImage_prime_certifies_rank_two`,
      `curve389a1_unconditional_torsionFree_and_rational_rank_two`,
      `lemniscaticTwist17_unconditional_twoTorsion_and_rational_rank_two`:
      **unconditional zero-hypothesis rational Mordell–Weil rank `≥ 2` proofs** on non-CM `389a1`
      (`E_389(ℚ)_tors = {0}` via `gcd(#E(𝔽_5), #E(𝔽_7)) = gcd(9, 13) = 1` and
      `LinearIndependent ℤ ![P₁, P₂]` via `weierstrassGoodReductionHom` at `p = 11`) and CM
      `E_lem^(17) : v^2 = u^3 - 17 u` (`E_lem^(17)(ℚ)_tors ≅ ℤ / 2ℤ` generated by `T₀ = (0, 0)` via
      `gcd(#E(𝔽_3), #E(𝔽_5)) = gcd(4, 10) = 2` and `LinearIndependent ℤ ![Q₁, Q₂]` via `2 • E(𝔽_41)`
      at the split Gaussian prime `p = 41`).
    - `multiLegTransitionDet`, `pairingGramMatrix`,
      `balancedFourLeg_bilinearGram_eq_transitionDet_sq`,
      `walshFourLeg_simultaneous_regulator_and_buiumJet_nonvanishing`:
      universal balanced multi-leg bilinear regulator factorization
      `(pairingGramMatrix B ![Z_A, Z_B]).det = (det M)^2 * (pairingGramMatrix B ![P₁, P₂]).det` over
      any `[CommRing K]` (covering both real Néron–Tate and Coleman / Perrin–Riou `p`-adic heights)
      together with Walsh–Hadamard simultaneous regulator transition and Buium `2`-jet nonvanishing
      on `389a1` (`(det M)^2 = 256`) and `E_lem^(17)` (`(det M)^2 = 4`).

22. **`ShtukaMultiplicity/TwoIsogenySelmerExactRankTwoBSD_candidate.lean`** `[ACTIVE FRONTIER]`
    - `cmTwoIsogenyHom`, `cmDualTwoIsogenyHom`, `cmTwoIsogeny_dual_comp_ker_and_image`:
      general degree-`2` lemniscatic CM isogeny homomorphisms `φ_d : E_lem^(d)(ℚ) →+ E_lem^(-4 d)(ℚ)`
      and `φ̂_d : E_lem^(-4 d)(ℚ) →+ E_lem^(d)(ℚ)` across all `d ∈ ℚ \ {0}` with `φ̂_d ∘ φ_d = [2]`,
      `φ_d ∘ φ̂_d = [2]`, exact `2`-torsion kernels `{O, (0, 0)}`, and square-abscissa image
      characterizations.
    - `lemniscaticTwist_rat_abscissa_even_padicVal`, `kummerConnectingHom`, `kummerAlpha17`,
      `kummerDualAlpha17`, `kummer17_exactness_and_selmer_surjectivity`:
      universal unramified prime valuation parity on `y^2 = x^3 - d x` and **unconditional `2`-isogeny
      Kummer exactness & full `2`-Selmer surjectivity** (`ker α₁₇ = im φ̂₁₇`, `ker α̂₁₇ = im φ₁₇`,
      `#im α₁₇ = #im α̂₁₇ = 4`, certifying **`Sha[φ̂₁₇] = 0` and `Sha[φ₁₇] = 0`**).
    - `weakMordellWeilHom17`, `twoDoublesSubgroup17`, `weakMordellWeil17_equiv_and_exact_rank_two`:
      complete `3`-bit weak Mordell–Weil homomorphism `Ψ₁₇ : E_lem^(17)(ℚ) →+ (ZMod 2)³` with
      `ker Ψ₁₇ = 2 • E_lem^(17)(ℚ)`, inducing an explicit group isomorphism
      `(E_lem^(17)(ℚ) ⧸ 2 E_lem^(17)(ℚ)) ≃+ (ℤ / 2ℤ)³` of exact cardinality `8 = 2^(1 + 2)` and forcing
      **exact rational rank `r = 2`** in any decomposition `E_lem^(17)(ℚ) ≃+ (ℤ / 2ℤ) × ℤ^r`.
    - `weierstrassNaiveHeight`, `lemniscaticTwist17_naiveHeight_duplication_bound`,
      `no_infinitely_twoDivisible_point_lemniscaticTwist17`:
      Sylvester resultant quartic naive-height duplication bound `78608 * H(2 • Q) ≥ H(Q)^4`
      (`78608 = 16 * 17^3`) and unconditional proof that `⋂_{k ≥ 1} 2^k • E_lem^(17)(ℚ) = {0}`.

23. **`ShtukaMultiplicity/UnconditionalRankTwoMordellWeilBSD_candidate.lean`** `[ACTIVE FRONTIER]`
    - `quadHeight17`, `dualQuadHeight17`, `lemniscaticTwist_canonical_int_coords`,
      `descentStep1_torsion_div17`, `descentStep2_coset_shift_E`, `descentStep3_dualIsogeny_lift`,
      `descentStep4_coset_shift_Ehat`, `descentStep5_isogeny_exact_sq`,
      `baseBox_quadHeight17_lt_168_mem_gen`, `lemniscaticTwist17_all_points_mem_genSubgroup`:
      effective Fermat–Kummer `2`-isogeny ping-pong infinite descent on `E_lem^(17) : y^2 = x^3 - 17 x`
      and `Ê_lem^(17) : Y^2 = X^3 + 68 X` (`17`-adic torsion division, rational `LDLᵀ` sum-of-squares
      parallelogram bounds `min S_E(P ± Q₁) ≤ 25 S_E(P)` and `min S_Ê(Q* ± R̂₁) ≤ 27 S_Ê(Q*)`,
      strict round-trip contraction for `S_E(P) ≥ 168`, and `w₀ = 1, -12 ≤ u ≤ 12` integer base-box
      exhaustion) proving unconditionally that **every** rational point in `E_lem^(17)(ℚ)` lies in
      `⟨T₀, Q₁, Q₂⟩`.
    - `lemniscaticTwist17_unconditional_mordellWeil_equiv`,
      `dualLemniscaticTwist17_unconditional_mordellWeil_equiv`:
      **unconditional full rank-`2` Mordell–Weil group isomorphisms**
      `ZMod 2 × (Fin 2 → ℤ) ≃+ E_lem^(17)(ℚ)` (saturated basis `T₀ = (0, 0)`, `Q₁ = (-1, 4)`,
      `Q₂ = (-4, -2)`, index `I = 1`) and `ZMod 2 × (Fin 2 → ℤ) ≃+ Ê_lem^(17)(ℚ)` (saturated basis
      `T̂₀ = (0, 0)`, `R̂₁ = (2, 12)`, `R̂₂ = (16, 72)`, index `Î = 1`), with **zero** finite-generation
      assumption.
    - `QuarticPhiHatCovering17`, `QuarticPhiCovering17`, `quarticTwoCovering17_all_globally_solvable`,
      `sha_twoPrimary_tower_zero_of_isogeny_selmer_surjective`:
      explicit affine (`z = 1`) integer solutions on all `4 + 4 = 8` Selmer quartic `2`-covering
      homogeneous spaces and homological `2`-isogeny tower vanishing **`Sha[2^∞] = 0`**.
    - `quadHeight17_duplication_sandwich`, `neronTateHeight17`, `neronTateSeq17_tendsto`,
      `neronTateHeight17_basic_properties`, `neronTateHeight17_enclosure_at_one`,
      `neronTatePairing17`, `neronTateRegulator17`, `neronTateRegulator17_gt_one`:
      sharp duplication sandwich `S_E(2 P) ≤ 2 S_E(P)^4` and `S_E(P)^4 ≤ 256 S_E(2 P)` (unramified-`17`),
      unconditional Cauchy limit construction of Tate's canonical Néron–Tate height `ĥ`, and
      unconditional positivity **`(1223 / 576) * (ln 2)^2 ≤ Reg_NT`** (**`1 < Reg_NT(E_lem^(17))`**).
    - `lemniscaticTwist17_globally_minimal_discriminant`, `lemniscaticTwist17RealPeriod`,
      `lemniscaticTwist17RealPeriod_pos_and_betaIntegral`, `lemniscaticTwist17InertEquiv`,
      `card_lemniscaticTwist17_inert_prime`, `FullRankTwoBSDLeadingFormula17`,
      `lemniscaticTwist17_unconditional_mordellWeil_and_bsd_reduction`:
      global minimality (`v_p(314432) < 12` for all `p`), two-component real Néron period
      `Ω_ℝ = Γ(1/4)^2 / (17^(1/4) √(2 π)) > 0`, universal inert-prime supersingular trace `a_p = 0`
      across all primes `p ≡ 3 (mod 4)`, exact Tamagawa–torsion cancellation
      `(c₂ · c₁₇) / (#E_tors)^2 = 4 / 4 = 1`, and complete Rank-`2` BSD reduction to analytic order `2`
      at `s = 1` and odd-primary `#Sha_odd`.

24. **`ShtukaMultiplicity/ShtukaTwinPrimesMartingale_candidate.lean`** `[ACTIVE FRONTIER]`
    - `TwinPrimePair`, `TwinPrimeConjecture`, `shtukaOrdinalf`, `shtukaLeibnizDeriv`,
      `shtuka_groundState_primality_and_minFac_gap`, `shtukaGroundRatio_prime_pow`:
      shtuka prime ordinal operator `f(n) = ∑_{p ∣ n} v_p(n) (ln p / (p - 1))`, arithmetic Leibniz
      product rule `D_f(m n) = m D_f(n) + n D_f(m)`, pointwise primality ground state
      `(n - 1) f(n) = ln n ↔ Nat.Prime n`, Selberg-parity-breaking composite gap
      `n.minFac · ln n < (n - 1) f(n)` across all composites `n ≥ 4`, and prime-power closed form
      `shtukaGroundRatio (p^k) = (p^k - 1) / (p - 1)`.
    - `tsum_primePower_shtukaWeight`, `artanhPoly4_log_bounds`, `shtukaDivisibilityTerm_summable`,
      `shtukaMeanDivisibilityConst_bounds`, `odd_primePow_shiftTwo_negative_covariance`:
      `p`-adic geometric divisibility sum `∑_{k ≥ 1} w_p / p^k = (ln p) / (p - 1)^2`, unconditional
      convergence and two-sided rational enclosure **`1.21 < shtukaMeanDivisibilityConst < 1.265`**
      of the `~1.227` shtuka mean divisibility constant `C(1) = ∑_p (ln p) / (p - 1)^2 ≈ 1.2269688`,
      and negative finite-period shift-`2` divisibility covariance `-1 / p^(2k) < 0` at every odd
      prime power `p^k`.
    - `galtonWatson_shtuka_extinction_duality`, `crt_constellation_sieve_martingale_step`,
      `twinConstellation_allowed_card_and_hardyLittlewood_factor`:
      supercritical/subcritical Poisson Galton–Watson extinction duality (`λ_p = p ln p / (p - 1) > 1`,
      extinction probability `q_p = 1 / p`, Doob `h`-conditioned subcritical mean `w_p < 1`, forest
      extinction `1 / n`), exact Chinese-Remainder-Theorem (CRT) constellation Doob martingale step,
      and Hardy–Littlewood twin survival density identity
      `((p - 2) / p) / (1 - 1 / p)^2 = 1 - 1 / (p - 1)^2`.
    - `twinPrime_mod12_cm_parallax_toggle`,
      `gaussianZoo_lemniscatic_diamond_quartic_and_mod5_filter`, `twinFreyCurve_discriminant`:
      *Gaussian Zoo* (Renze–Wagon–Wick 2001) mod-`12` CM ordinary/supersingular toggle
      (`χ_4(p) χ_4(p + 2) = -1`, proving two real twin primes `> 3` are never both Gaussian primes),
      Sophie Germain's `[1 + i]^4 = -4` diagonal diamond norm factorization `4 a^4 + 1` and `5 ∣ a`
      filter for all `a ≥ 3`, and twin Frey–Legendre discriminant `64 n^2 (n + 2)^2`.
    - `shtukaOrdinalf_lt_one_of_minFac_gt`, `shtukaTwinGroundEnergy_characterization`,
      `finite_twin_primes_contrapositive_collapse`, `ShtukaWeightedTwinSieveBound`,
      `twinPrimeConjecture_of_shtuka_groundState_average`,
      `twinPrimeConjecture_iff_shtukaWeightedTwinSieveBound`,
      `unweighted_z5_survivor_window_benchmark`:
      bottom-edge lemniscatic period-square placement `0 < f(n) < 1` for sieve survivors `n < e^z`,
      finite-twin-primes contrapositive energy divergence `G(n) > z + 2`, vacuity-free necessary and
      sufficient comparator **`TwinPrimeConjecture ↔ ShtukaWeightedTwinSieveBound`**, and unweighted
      `z = 5` survivor calibration on `{11, 17, 29, 41, 47}` (`17 < 35`).

25. **`ShtukaMultiplicity/ShtukaMertensSelbergDispersion_candidate.lean`** `[ACTIVE FRONTIER]`
    - `factorization_eq_sum_primePow_dvd`, `swapped_mertens_shtuka_identity`,
      `swapped_mertens_sieve_survivor_identity`, `mertensCompositeOffDiag`,
      `mertensShiftedCompositeOffDiag`, `swapped_mertens_diagonal_offDiagonal_split`,
      `swapped_mertens_shifted_offDiagonal_eq`:
      exact swapped Mertens prime-power identity
      `∑_{n ∈ S} ν(n) (n - 1) f(n) = ∑_{p > z} (ln p / (p - 1)) ∑_{k ≥ 1} ∑_{p^k ∣ n} ν(n) (n - 1)` on
      `z`-sieve survivors (`2 ≤ n ≤ B`, `z < n.minFac`) and exact prime-diagonal (`∑ ν(p) ln p`) vs.
      composite-off-diagonal (`p^k ∣ n ∧ p < n`) decomposition across both rails `n` and `n + 2`.
    - `selbergTwinAmplitude`, `selbergTwinWeight`, `selbergMoebiusProfile`,
      `selbergMoebiusProfile_support_and_norm`, `selbergTwinWeight_bilinear_lcm_expansion`,
      `swapped_mertens_selberg_bilinear_identity`:
      Selberg squared-Möbius twin-sieve weights `ν_n = (∑_{d ∣ n(n + 2)} λ_d)^2`, smoothed Möbius
      profile built from Mathlib's `ArithmeticFunction.moebius`, exact bilinear LCM expansion, and
      swapped Mertens–Selberg bilinear progression identity.
    - `weightMinusTwo`, `shtukaDensityMinusTwo`, `primeOrdinalOperatorMinusTwo`,
      `weightMinusTwo_chainMultiplicative_and_primeWeight_bridge`, `twinOmega`,
      `twinOmega_prime_values_and_weightMinusTwo`, `twinOmega_mul_of_coprime`,
      `selbergTwinWeight_fullPeriod_mainTerm`, `selbergTwinFactor`, `selbergTwinSumG`,
      `selbergOptimalLambda`, `selberg_bilinear_mainTerm_diagonalization_and_optimum`:
      bridges `weightMinusTwo p = 1 / (p - 2)` (`p ≠ 2`) and `primeOrdinalOperatorMinusTwo` from
      `ChainMultiplicativeConsolidated.lean` directly to CRT multiplicativity of `twinOmega`,
      `twinOmega p / (p - twinOmega p) = 2 * weightMinusTwo p` (`p ≥ 3` prime), full-period Selberg
      progression averaging, and Selberg's exact finite quadratic-form diagonalization & global
      minimum `1 / selbergTwinSumG R` attained at `selbergOptimalLambda R`.
    - `coarse_mod12_parallax_blind_on_survivors`, `shtukaTwistedOrdinalf`, `shtukaMod12Defect`,
      `biquadraticTwinParallaxEnergy`, `shtukaMod12Defect_five_seven_eq_character_parallax`,
      `swapped_mertens_mod12_five_pure_offDiagonal`,
      `biquadratic_parallax_cubeRoot_semiprime_gap_and_limits`:
      two-sided audit of coarse vs. factor-level conductor-`12` CM / Brandt shtuka parallax, proving
      coarse mod-`12` blindness past `z = 3`, exact `{χ_4, χ_3, χ_12}` factor-level projection on
      `(5, 7) mod 12` yielding a pure off-diagonal Mertens progression sum truncated at
      `p ≤ B / (z + 1)` and a cube-root (`B + 2 < (z + 1)^3`) universal non-twin gap `> (z + 1) / 3`,
      paired with explicit `125 = 5^3` (`Ω = 3`) and `(167, 169 = 13^2)` (`(11, 1) mod 12`) escapes.
    - `mertens_offDiagonal_controls_twinGroundEnergy`, `MertensSelbergOffDiagonalDispersion`,
      `twinPrimeConjecture_iff_mertens_selberg_offDiagonal_dispersion`,
      `level_of_distribution_gt_half_threshold_dichotomy`, `ElliottHalberstamShtukaDispersion`,
      `twinPrimeConjecture_of_elliottHalberstam_shtuka_dispersion`,
      `twinPrimeConjecture_of_biquadratic_cubeRoot_dispersion`:
      vacuity-free off-diagonal Mertens–Selberg equivalence, Bombieri–Vinogradov `θ ≤ 1 / 2` modulus
      obstruction vs. `θ > 1 / 2` simultaneous admissibility & Mertens main-term beat, conditional
      proof of `TwinPrimeConjecture` from explicit level-of-distribution `θ > 1 / 2` dispersion on
      `(n - 1) f(n)`, and cube-root `(5, 7) mod 12` pure-progression conditional proof.

26. **`ShtukaMultiplicity/FilteredShtukaDegreeCovolume_candidate.lean`** `[ACTIVE FRONTIER]`
    - `flat_vandermonde_gaussianNormBox_pigeonhole_det_zero`, `flat_vandermonde_frobenius_slope_ceiling`:
      flat 2D Vandermonde `ℤ[i]` norm-box pigeonhole determinant collapse (`k > (2 ⌊R⌋₊ + 1)^2`) and
      sub-`p` Fermat blindness (`k ≤ p`) + universal `1 / p` normalized slope ceiling across all `k ≥ 2`.
    - `complex_gram_consRow_det_le`, `blockRowStack`, `complex_block_gram_completion_det_bound`,
      `CMLocalPrimeCarry`, `cmLocalCarries_blockDiagonal_add`, `greedy_translate_subspace_filling`,
      `cmShtuka_twistedCovolume_completion_bound`, `CMShtukaTwistedCovolumeWitness`,
      `single_hypothesis_cmTwistedCovolume_implies_RH_and_betaGRH`,
      `single_hypothesis_cmTwistedCovolume_implies_standalone_betaGRH`,
      `single_hypothesis_cmTwistedCovolume_implies_standalone_zetaRH`:
      Hermitian auxiliary-completion block-Gram determinant bound preserving `((Y * Yᴴ).det).re`,
      block-diagonal `ℤ[i]` local carry `p`-adic index additivity, greedy translate subspace filling,
      `N * main` baseline cancellation across `(1 - η) N` short and `η N` auxiliary sections, and
      single-hypothesis twisted-covolume reducers for coupled `ζ`-RH ∧ `β`-GRH, standalone `β`-GRH,
      and standalone `ζ`-RH.
    - `cone_separation_linear_degree_exists`, `equivariant_filtered_degree_functional_exists`,
      `CMShtukaFilteredDegreeSystem`, `cmShtuka_filteredDegree_injective_and_cut_budgets`,
      `codimFilteredDegree`, `fqSubspace_codimension_filteredDegree_model`,
      `convex_dilation_residue_functional_le`:
      Hahn–Banach locally-finite-group equivariant filtered degree functional existence from adelic
      cycle nonpositivity, non-vacuous `𝔽_q`-subspace codimension model satisfying exact Grassmann
      coordinate-cut equality, and infinitesimal convex dilation secant reduction (`J ≤ P_v ≤ H`) with
      exponential lift independence.
    - `symmetricJet_binomial_geometric_identity_and_pressure`,
      `symmetricJet_sinh_density_integral_eq_pressure`, `frobenius_radial_shell_log_integral`,
      `dividedPowerCoeff`, `borelDwork_dividedPower_exchange_identity`,
      `legendre_dividedPower_digitSum_and_log_concavity`,
      `pairedRow_bilinear_phase_and_dwork_congruence_split`:
      symmetric-jet negative-binomial sector pressure bound `≤ log(1 / (1 - exp(-u)))`, exact FTC
      integral of `(s - u) / (4 sinh^2(s / 2))`, single-shell radial integral `∫_{1 / ρ}^{q / ρ} da / a = log q`,
      exact Borel–Dwork divided-power row-tap exchange identity, Legendre divided-power digit-sum
      logarithmic concavity, and paired-row bilinear phase separation.
    - `angular_slope_fraction_exact_and_perturbation`, `quadratic_tangent_chord_window_separation`,
      `pad_clock_displacement_triggers_oneSlot_annihilation`, `CanonicalCMShtukaFunctionalConfig`,
      `threeBlockCMPrecision`, `threeBlock_cmCarry_schedule_automatic_dominance`,
      `CanonicalCMShtukaFunctionalPair`, `canonicalCMFunctionalPair_constructs_digitCircuitTower`,
      `single_hypothesis_canonicalCMFunctional_implies_RH_and_betaGRH`,
      `single_hypothesis_canonicalCMFunctional_implies_standalone_betaGRH`,
      `single_hypothesis_canonicalCMFunctional_implies_standalone_zetaRH`:
      angular slope-ratio horizontal fraction & Lipschitz bin perturbation, quadratic tangent-chord
      separation, sub-`v₀` pad clock-displacement one-slot window annihilation, and **unconditional
      discharge of `CMDigitCircuitTowerData.aperture_gain_dominates`** on the canonical three-block
      precision schedule (`[m, 2 m^2 - L_tail)` at `m^6` and `[2 m^2 - L_tail, 2 m^2)` at `L_tail^4`),
      reducing Track I to the clean four-law `CanonicalCMShtukaFunctionalPair`.

27. **`ShtukaMultiplicity/UnconditionalShtukaSelbergBridge_candidate.lean`** `[ACTIVE FRONTIER]`
    - `sq_sub_one_div_sq_add_one_lt_log`, `mul_log_div_sq_sub_one_strictAnti`,
      `shtukaGroundRatio_composite_ge_sqrt_add_one`, `shtukaReciprocalResolvent`,
      `shtukaReciprocalResolvent_characterization`, `UnsievedTwinResolventBound`,
      `twinPrimeConjecture_iff_unsievedTwinResolventBound`, `unsieved_Icc11_17_selbergR3_calibration`:
      **universal unsieved square-root ground-state gap** `Real.sqrt m + 1 ≤ shtukaGroundRatio m`
      across **every** composite `m ≥ 4` (with equality iff `m = p^2` for prime `p`, requiring **zero**
      `z`-sieve cutoff), bounded reciprocal shtuka resolvent `ρ_shtuka(m) ∈ (0, 1]` (`= 1 ↔ Prime m`,
      `≤ 1 / (√m + 1)` on all composites), hard-sieve-free equivalence
      `TwinPrimeConjecture ↔ UnsievedTwinResolventBound`, and unconditional `R = 3` calibration on
      the full unsieved interval `Finset.Icc 11 17` (`selbergTwinSumG 3 = 4`, mass `5 / 2`).
    - `card_Ico_twinDivisor_interval_approx`, `selbergErrorBudget`,
      `selbergTwinWeight_arbitrary_interval_bounds`, `unconditional_selberg_twinPrime_upper_sieve`,
      `sum_prime_powers_divisor_le_two_weightMinusTwo`, `card_divisors_mul_of_coprime`,
      `selbergTwinSumG_ge_quarter_sq_log`:
      unconditional arbitrary-interval progression approximation `|count - N (ω_2(d) / d)| ≤ ω_2(d)`,
      unconditional positive Selberg mass and **Selberg's unconditional twin-prime upper-bound sieve**,
      and **unconditional `(1 / 4) (ln M)^2 ≤ selbergTwinSumG (M^2)` divergence** from first principles
      via `weightMinusTwo` (`1 / (p - 2)`), proving unconditional `O(N / (ln N)^2)` twin-prime upper
      sieve decay.
    - `card_Ico_singlePeriod_coprime_dvd_and_twin`, `selberg_largePrime_fullPeriod_independence`,
      `shtukaDivisibility_tail_upper_bound`:
      unconditional exact large-prime (`p > R`) full-period Selberg–Mertens independence (`1 / p^k`
      factorization) and unconditional closed-form `(1 + ln R) / (R - 1)` tail bound on the `~1.227`
      shtuka divisibility series `∑_{R < p ≤ B} (ln p) / (p - 1)^2`.
    - `BoundedPrimeGaps`, `boundedPrimeGaps_two_iff_twinPrimeConjecture`, `maynardTupleAmplitude`,
      `maynardTupleWeight`, `maynardTupleWeight_combined_modulus_le_sq`,
      `constellation_unsieved_reciprocal_shtuka_ceiling`,
      `bombieriVinogradov_half_level_exceeds_unsieved_ceiling`,
      `boundedPrimeGaps_of_bombieriVinogradov_shtuka_rayleigh`:
      equivalence `BoundedPrimeGaps 2 ↔ TwinPrimeConjecture`, multidimensional Maynard–Tao squared
      sieve weights (combined bilinear modulus `≤ R^2`), universal unsieved `k`-tuple resolvent ceiling
      `≤ r + (k - r) / (√X + 1)`, unconditional `4 < ln 55` proof that **Bombieri–Vinogradov level
      `θ = 1 / 2`** gain `(1 / 4) ln k > 1` strictly beats the unsieved `≤ 1`-prime ceiling for all
      `k ≥ 55`, and the hard-sieve-free `BoundedPrimeGaps Δ` bridge.

28. **`ShtukaMultiplicity/SeesawReblockingChain_candidate.lean`** `[ACTIVE FRONTIER]`
    - `noncomm_weyl_cubic_linearization`, `noncomm_weyl_quartic_linearization`,
      `cmQuarticClock`, `cmQuarticShift`, `cmQuarticNegShift`,
      `cmQuarticClifford_lemniscatic_linearization`, `cmCubicClock`, `cmCubicShift`,
      `cmCubicClifford_equianharmonic_linearization`, `gaussianInt_pow_eq_one_iff_mem_mu4`,
      `no_primitive_weyl_commutation_over_gaussianInt`:
      universal noncommutative generalized-Clifford linearizations (`Y X = ζ X Y` with `1 + ζ + ζ^2 = 0 ⟹
      (X + Y)^3 = X^3 + Y^3` and `ζ^2 = -1 ⟹ (X + Y)^4 = X^4 + Y^4`), explicit integral `M_4(ℤ[i])`
      lemniscatic quartic (`(u • C_4 + v • S_4')^4 = (u^4 - v^4) • 1`) and `M_3(ℤ[ω])` equianharmonic
      cubic (`(u • C_3 + v • S_3)^3 = (u^3 + v^3) • 1`) clock-shift pairs, and the fixed-field `ℤ[i]`
      Weyl root-of-unity ceiling (`μ(ℤ[i]) = μ_4`, forbidding single-step primitive order `d` whenever
      `¬(d ∣ 4)`, including every odd prime `q ≥ 3`).
    - `cmSignDiag`, `cmSignDiag_sq_and_conjTranspose`, `cmFormAdjoint`,
      `cmFormAdjoint_involutive_and_mul`, `cmSeesawReblock`, `cmSeesawReblockEquiv`,
      `cmSeesawReblock_intertwines_and_gram_blocks`:
      denominator-free `ℤ[i]`-Hermitian form-adjoint `J_a Xᴴ J_b` and seesaw arrow-reblocking
      isomorphism `M_{b × a}(ℤ[i]) × M_{c × b}(ℤ[i]) ≃+ M_{(a ⊕ c) × b}(ℤ[i])`, intertwining opposite
      `J_b`-unitary middle-space actions `(g_W' X, Y g_W) ↦ Z g_W`, recovering `(Y J_b X) J_a` in the
      bottom-left block of `Z Zᴴ`, proving the signed quadratic seesaw difference
      `Zᴴ J_{-a ⊕ c} Z = Yᴴ J_c Y - J_b (X J_a Xᴴ) J_b`, and conserving complex column-to-row `ℓ²`-norms.
    - `cmResidueGluedMatrix`, `cmResidueGluedMatrix_factorization_and_nonFactorizable`,
      `threeShare_cubic_allBipartitions_full_cutRank`:
      characteristic-independent shared-residue glued rank retention `= Fintype.card ℛ` & strict
      non-factorizability (`2 ≤ Fintype.card ℛ`), plus full cut-rank `= Fintype.card G` across every
      proper nonempty share bipartition `(S | Sᶜ)` over any finite abelian group `G` and any field `𝔽`.
    - `shtukaChainComp`, `shtukaPairedStep`, `shtukaChainComp_pairRegroup`, `CMCosetCut`,
      `cmCosetCut_mult_isUnit_mod_prime_and_arch_bound`, `cmWeightedCutSumAt`, `cmWeightedCutChain`,
      `map_cmWeightedCutChain`, `cmWeightedCutChain_fixed_of_equivariant`,
      `cmWeightedCutChain_norm_le`, `canonicalCMResidueTowerCut`, `canonicalCMResidueTowerCut_card`:
      functorial `2m`-step correspondence chain pair-regrouping into `m` seesaw double steps,
      `CMCosetCut` `q`-power coverage denominator invertibility in `ZMod p` & `ℤ[i] / (p)` for all
      `gcd(p, q) = 1`, `k`-stage equivariant fixed points & operator norm bounds, and inhabited `q^j`
      CM residue-tower cuts.
    - `explicit_twoStep_cmSeesawReblock_benchmark`, `CMSeesawReblockedChainWitness`,
      `cmSeesawReblockedChain_margin_bound`,
      `single_hypothesis_cmSeesawChain_implies_RH_and_betaGRH`,
      `single_hypothesis_cmSeesawChain_implies_standalone_betaGRH`,
      `single_hypothesis_cmSeesawChain_implies_standalone_zetaRH`:
      worked `(α₅ = 2 + i, q = 5, p = 13)` two-step seesaw benchmark (`v_13(|N(det Z_sub)|) = 2` with
      nonzero mod-`(2 + i)` determinant) and vacuity-immune single-hypothesis seesaw-chain reducers
      for coupled `ζ`-RH ∧ `β`-GRH, standalone `β`-GRH, and standalone `ζ`-RH.

29. **`ShtukaMultiplicity/ParametricCMSelmerFullRankTwoBSD_candidate.lean`** `[ACTIVE FRONTIER]`
    - `phiPrimeHom`, `dualPhiPrimeHom`, `kummerAlphaPrime`, `kummerDualAlphaPrime`,
      `parametric_kummer_exactness_odd_prime`, `lemniscaticTwistPrime_torsion_eq_twoTorsion`,
      `lemniscaticTwistPrime_naiveHeight_duplication_bound`,
      `no_infinitely_twoDivisible_point_lemniscaticTwistPrime`:
      parametric odd-prime (`p ≥ 3`) Kummer exactness (`ker α_p = im φ̂_p`, `ker α̂_p = im φ_p`),
      universal rational torsion `E_lem^(p)(ℚ)_tors = {0, T₀ = (0, 0)} ≅ ℤ / 2ℤ` across **every** odd
      prime `p ≥ 3`, parametric Sylvester resultant quartic duplication bound
      `weierstrassNaiveHeight Q ^ 4 ≤ (16 * p ^ 3) * weierstrassNaiveHeight (Q + Q)`, and
      unconditional vanishing `⋂_{k ≥ 1} 2^k • E_lem^(p)(ℚ) = {0}`.
    - `kummerAlphaPrime_one_zero_parametrization`, `kummerDualAlphaPrime_one_zero_parametrization`,
      `kummerAlphaPrime_inert_mod4_image`, `kummerDualAlphaPrime_mod8_three_or_five_image`,
      `lemniscaticTwistPrime_mod8_three_rank_zero_mordellWeil`,
      `lemniscaticTwistPrime_mod8_five_or_seven_weakMW_le_four`,
      `lemniscaticTwistPrime_parametric_rank_two_of_witnesses`,
      `pellQuarticPrimes_17_97_241_257_unconditional_exact_rank_two`,
      `lemniscaticCongruentTwist_full_twoTorsion_and_period_scaling`:
      **Direction B parametric mod-`8` CM `2`-Selmer BSD dichotomy across infinite prime families**:
      unconditional full Mordell–Weil structure **`E_lem^(p)(ℚ) = {0, T₀} ≃+ ZMod 2` (exact rational
      rank `r = 0` and `Sha[2] = 0`) across every prime `p ≡ 3 (mod 8)`** (`3, 11, 19, 43, 59, …`);
      weak Mordell–Weil rank `≤ 1` bound `Nat.card (E_lem^(p)(ℚ) ⧸ 2 E_lem^(p)(ℚ)) ≤ 4` for
      `p % 8 ∈ {5, 7}`; parametric unconditional rank-`2` certification (`p % 8 = 1`,
      `Sha[φ̂_p] = Sha[φ_p] = 0`, `Nat.card (E_lem^(p)(ℚ) ⧸ 2 E_lem^(p)(ℚ)) = 8`, and
      `LinearIndependent ℤ ![P₁, P₂]` with zero auxiliary mod-`ℓ` primes needed) instantiated on
      `p ∈ {17, 97, 241, 257}`; and full rational `2`-torsion splitting `{0, (0, 0), (p, 0), (-p, 0)}`
      with Chowla–Selberg period scaling `Ω(p^2) = Ω(1) / √p` on congruent-number twists `E_lem^(p^2)`.
    - `fermatNormE17`, `fermatNormDual17`, `mordellWeilDecodeHom17`,
      `mordellWeilDecodeHom17_bijective`, `mordellWeilEquiv17`,
      `full_rankTwo_cm_bsd_lemniscaticTwist17_theorem`:
      computable Fermat quadratic norms (`u^2 + 17 w^4` and `U^2 + 68 W^4`) satisfying full-cycle
      quartic contraction `fermatNormE17 R ^ 4 ≤ 144 ^ 3 * fermatNormE17 P` (`1728^2 = 144^3`) and
      `M_E(P) ≤ 144` integer box exhaustion, yielding `mordellWeilEquiv17 :
      E_lem^(17)(ℚ) ≃+ ZMod 2 × (Fin 2 → ℤ)` (with zero finite-generation assumption) and complete
      rank-`2` CM-BSD synthesis.

30. **`ShtukaMultiplicity/ArtinHasseCrossPrimeTree_candidate.lean`** `[ACTIVE FRONTIER]`
    - `expTrunc_add_eqUpTo`, `artinHasseExpPoly_pow_prime_eqUpTo`,
      `isPIntegral_artinHasseExpCoeff`, `polynomial_lagrange_inversion`,
      `isPIntegral_artinHasseTreeRat`, `artinHasseTreeTauRat_eq_multinomial_sum`,
      `artinHasseTreeTau_pos_and_selfPrime_bound`:
      Dieudonné–Dwork `p`-integrality (`ℤ_{(p)}`) of the Artin–Hasse exponential `E_p(u)` and tree
      fixed-point series `T_p(z) = z E_p(T_p(z))`, pure-polynomial Lagrange inversion
      `n · t_{p,n} = [u^(n - 1)](E_p(u)^n)`, multinomial weight-partition expansion, exact positive
      integrality `0 < artinHasseTreeTau p n`, and Dwork self-prime valuation concentration
      `v_p(n!) ≤ v_p(τ_p(n))`.
    - `artinHasseTreeTau_mod_pred_factorial`, `artinHasseTreeTau_smallPrime_annihilation`:
      sharpened universal factorial congruence **`τ_p(n) ≡ n^(n - 1) (mod (p - 1)!)`** across all
      primes `p` and `n ≥ 1`, and small-prime annihilation `v_q(τ_p(n)) = 0` for all primes `q < p`
      with `q ∤ n` (proving `τ_3(n)` is strictly odd for every odd `n ≥ 1`).
    - `greedy_base_partition_padicVal_strict_dominance`, `artinHasseTreeTau_crossBase_divisor_law`,
      `artinHasse_p3_concrete_benchmarks`:
      greedy base-`p` strict `q`-adic valuation dominance (`p ≥ 3`, prime `q ≥ p + 2`) and **exact
      Cross-Base Divisor Law** **`v_q(τ_p(n)) = v_q((n - 1)!) + s_p(n - 1) · v_q(n)`** for every odd
      prime `p`, every prime `q > p`, and every `n ≥ 1` with `q ∣ n`, verified on `p = 3` benchmarks
      `v_17(τ_3(17)) = 4`, `v_19(τ_3(19)) = 2`, `v_7(τ_3(21)) = 6`, and `v_2(τ_3(27)) = 0` with
      `13 ≤ v_3(τ_3(27))`.
    - `artinHasseDivisorShtukaObs`, `cayley_vs_artinHasse_shtuka_conservation`,
      `artinHasse_p3_resolvent_and_twinLane_carry_law`:
      Cayley (`(n - 1) f(n)`) vs. Artin–Hasse (`s_p(n - 1) f(n)`) cross-prime Legendre–Shtuka
      conservation `(n - 1) f(n) - A_p(n) = (p - 1) v_p((n - 1)!) f(n)`, exact base-`3` twin-lane
      midpoint carry drop `s_3(6 k - 2) - s_3(6 k) = 2 v_3(k) ≥ 0` on `(6 k - 1, 6 k + 1)`, and
      zero-sieve recovery of `shtukaReciprocalResolvent m` across all `m ≥ 5` with `gcd(m, 6) = 1`.

31. **`ShtukaMultiplicity/CrossPrimeArtinHasseArakelovDegree_candidate.lean`** `[ACTIVE FRONTIER]`
    - `duLagariasPascalRowProd`, `duLagarias_pascalRowProduct_valuation_and_shell_blind`,
      `cayleyShiftedHankelMod`, `cayleySeq_mod_prime_euler_period_and_hankel_det_zero`,
      `otterShiftedHankel3`, `borelDwork_integral_hankel_productFormula_and_otter_escape`:
      exact four-regime audit proving why 1D Du–Lagarias Pascal row products (`v_ℓ(Ḡ_n) = 0` for all
      `ℓ > n`), 2D Cayley rooted-tree Hankel determinants (`det H_N ≡ 0 mod q` via Euler period
      `q(q - 1)` only when `q(q - 1) < N`), and 2D Otter unlabeled Hankel determinants
      (`otterShiftedHankel3.det = 1` and the Borel–Dwork integral Hankel product-formula ceiling
      `∑_{p ∈ S} v_p(|det H|) log p ≤ N log(√N C₀) + (3/2) N(N - 1) log ρ_inv`) cannot concentrate
      valuation onto high-scale Frobenius prime shells `ℓ > q^u`.
    - `ahFixedLenPartitions`, `ahCanonicalFixedDigits`, `ahScaledTreeSum`, `ahLagrangeTreeRat`,
      `artinHasse_smallPrime_sieve_clearedCoeff`, `artinHasse_oddPrime_crossPrime_borrow_bound`,
      `artinHasse_crossPrime_digitSum_valuation_law`,
      `artinHasse_evenPrime_two_three_thirtyNine_counterexample`:
      cleared-multinomial small-prime sieve (`q < p`), strong-induction universal odd-prime borrow
      strict inequality, exact Cross-Prime Digit-Sum Valuation Law across all odd primes `p ≥ 3` and
      all primes `q > p` (`q ∣ n`), and **sharp `p = 2, q = 3, n = 39` even-prime parity failure
      counterexample** (`[0, 1, 1, 0, 0, 1]` and `[0, 3, 0, 0, 0, 1]` tying at `v_3 = 20` and
      canceling `2 + 13 = 15`, forcing `3^21 ∣ ahScaledTreeSum 2 39 6` and `v_3 ≠ 20`).
    - `complex_gram_add_psd_det_ge`, `complex_upperBlock_gram_cut_det_ge`,
      `complex_gram_schur_operator_det_le`:
      `2 × 2` block Schur-complement proof of Hermitian PSD Gram determinant monotonicity
      `0 ≤ ((A Aᴴ).det).re ≤ ((A Aᴴ + B Bᴴ).det).re`, `Submodule.starProjection` row-elimination
      proof of **zero-`log 2`-loss** coordinate-cut upper-block Gram submodularity
      `((A₁ A₁ᴴ).det).re · ((B₂ B₂ᴴ).det).re ≤ ((M Mᴴ).det).re`, and explicit finite sum-of-squares
      Schur `ℓ¹-ℓ^∞` defect factorization `(R_max C_max) • 1 = gᵀ (gᵀ)ᴴ + D Dᴴ` giving the
      **dimension-independent** operator bound
      `(((M gᵀ)(M gᵀ)ᴴ).det).re ≤ (R_max C_max)^r · ((M Mᴴ).det).re`.
    - `euclideanArakelovDegree`, `gaussianInt_gram_det_re_ge_one_of_pos`,
      `euclideanArakelovDegree_four_laws`,
      `paired_charZero_charQ_fourLaw_and_crossPrime_shtuka_bridge`:
      concrete characteristic-`0` Euclidean Arakelov lattice degree
      `deg_Ar(M) = -(1 / 2) log (((M_ℂ M_ℂᴴ).det).re)` on nonsingular `ℤ[i]` row lattices satisfying
      **all four** filtered Arakelov degree laws unconditionally (nonpositivity, direct-sum additivity,
      zero-`log 2`-loss coordinate-cut submodularity, and multi-prime saturated image gain at
      dimension-independent Schur operator charge), paired side-by-side with characteristic-`q`
      `codimFilteredDegree (log W.q)` and cross-prime Artin–Hasse valuation across every calibrated
      split-CM Frobenius shell `W : ScaleCalibratedCMShtukaWindow`.

32. **`ShtukaMultiplicity/ModAlphaArakelovReduction_candidate.lean`** `[ACTIVE FRONTIER]`
    - `cmModAlphaRingHom`, `cmModStarAlphaRingHom`, `cmModAlphaRingHom_properties`,
      `row_count_le_col_count_of_gram_det_pos`, `matrixRowSpanSubmodule`,
      `matrixRowSpanSubmodule_eq_span_rows`, `exists_field_kernelFirst_invertible_rowMatrix`,
      `cmModAlphaRowSpan`, `cmModStarAlphaRowSpan`, `cmModAlphaRank`, `cmModStarAlphaRank`,
      `cmModAlpha_crt_row_factorization`:
      canonical mod-`α` (`φ_α : ℤ[i] →+* ZMod q`, `ker φ_α = (α)`) and conjugate mod-`ᾱ`
      (`ψ_ᾱ = φ_α ∘ star`, `ker ψ_ᾱ = (ᾱ)`) CM residue homomorphisms with mod-`q` norm factorization
      `((N(z) : ℤ) : ZMod q) = φ_α(z) · ψ_ᾱ(z)`, kernel-first `GL_r(𝔽)` basis extension over arbitrary
      fields, and **CRT unimodular-mod-`(α, ᾱ)` row factorization over `ℤ[i]`** (`U M = diag(α, …, α, 1, …, 1) M'`
      with `gcd(q, |N(det U)|) = 1`, `U ≡ I_r mod ᾱ`, and **exact conjugate row-span invariance**
      `cmModStarAlphaRowSpan M' = cmModStarAlphaRowSpan M`).
    - `gaussianIntGramDetNat`, `gaussianIntGramDetNat_cast_eq_re`, `codimAugmentedArakelovDegree`,
      `charZeroArakelovDeficitH`, `modAlphaCodimDeficitJ`,
      `modAlpha_reduction_divisibility_and_degree_comparison`,
      `splitPrime_conjugatePair_reduction_doubling`,
      `adelic_multiPrime_modAlpha_and_inert_reduction_bound`,
      `modAlpha_tower_filtration_slope_bound`:
      **the fundamental mod-`α` Arakelov reduction comparison theorem (`0 ≤ J_q(M) ≤ H_q(M)`)**
      proving `q^(r - ρ_α(M)) ∣ gaussianIntGramDetNat M`, exact logarithmic gap
      `H_q(M) - J_q(M) = (1 / 2) log (gaussianIntGramDetNat M / q^(r - ρ_α(M))) ≥ 0`, and tightness
      `H_q(M) = J_q(M) ↔ gaussianIntGramDetNat M = q^(r - ρ_α(M))`; conjugate-pair `(α, ᾱ)` split-prime
      reduction doubling (`q^((r - ρ_α) + (r - ρ_ᾱ)) ∣ gaussianIntGramDetNat M`, doubling to
      `q^(2(r - ρ_α))` under `X`-axis real/conjugate symmetry); global disjoint split-prime + inert-prime
      adelic reduction bound; and `k`-step `α^k` residue-tower filtration
      `q^(∑_{j < k} (r - ρ_α(F_j))) ∣ gaussianIntGramDetNat M`.
    - `matrixRowSpan_upperBlock_and_directSum_finrank`,
      `paired_codimAugmented_arakelov_five_laws`,
      `modAlphaReduction_discharges_canonical_cascade_and_saturated_level`:
      upper-block coordinate-cut rank superadditivity (`ρ(A₁) + ρ(B₂) ≤ ρ(M_cut)`, with equality on
      block-diagonal matrices or whenever `ρ(A₁) = r₁`), the **complete five-law paired `(H_q, J_q)`
      codimension-augmented Arakelov system** with cross-characteristic transfer
      `J_q(M_sat) + (1 / 2) ∑_{p ∈ S} e_p log p ≤ H_q(M) + (r / 2) log(R_max C_max)`, and **zero-error
      (`η_cascade = 0`) discharge** of `CanonicalCMShtukaFunctionalPair.frobenius_cascade_upper`.
    - `concrete_alphaFive_modAlpha_reduction_benchmarks`, `windowModAlphaRank`,
      `ModAlphaSaturatedShtukaWindowWitness`, `modAlphaSaturatedShtuka_window_contradiction`,
      `single_hypothesis_modAlphaSaturatedShtuka_implies_RH_and_betaGRH`,
      `single_hypothesis_modAlphaSaturatedShtuka_implies_standalone_betaGRH`,
      `single_hypothesis_modAlphaSaturatedShtuka_implies_standalone_zetaRH`:
      worked `(α₅ = 2 + i, q = 5)` tightness (`J_5 = H_5 = log 5 / 2 > 0` on `![![2 + i, 0], ![0, 1]]`)
      and Frobenius shell-separation (`0 = J_5 < log 13 / 2 = H_5` on `![![3 + 2 i, 0], ![0, 1]]`)
      benchmarks, plus vacuity-immune single-hypothesis mod-`α` saturated shtuka reducers for coupled
      `ζ`-RH ∧ `β`-GRH, standalone `β`-GRH, and standalone `ζ`-RH.

33. **`ShtukaMultiplicity/ShtukaBladesCesaroMaynardSimplex_candidate.lean`** `[ACTIVE FRONTIER]`
    - `shtukaOrdinalf_injective_on_pos`, `shtukaOrdinalRat`, `shtukaOrdinalRat_nat_div`,
      `shtukaOrdinalRat_pos_monomorphism`, `shtukaOrdinalf_le_log_and_blade_two`,
      `shtukaOrdinalf_odd_le_half_log_and_blade_three`, `shtuka_blade_translation_lambert_decode`,
      `habiroQInteger`, `habiroQInteger_identities`, `shtuka_legendre_log_factorial_identity`:
      global injectivity of `shtukaOrdinalf` on `ℕ_{>0}` via totient clearing `∏ (p - 1)` (zero
      transcendence axioms), extension to an injective group homomorphism `(ℚ_{>0}, ×) → (ℝ, +)`,
      exact `2^k` (`f(n) ≤ ln n`, equality `↔ n = 2^k`) and odd `3^k` (`f(n) ≤ (1/2) ln n`, equality
      `↔ n = 3^k`) blade envelopes with two-branch Lambert step recovery `m · (v / Δf) = m p`, Habiro
      cyclotomic `[p]_q`, and exact Legendre–shtuka factorial identity `ln(N!) = ∑_p (N - s_p(N)) w_p`.
    - `sum_Icc_shtukaOrdinalf_eq_factorial`, `sum_Icc_shtukaOrdinalf_eq_factorial_digits`,
      `cesaro_shtukaOrdinalf_strict_lt_and_error_bound`, `tendsto_cesaro_shtukaOrdinalf`,
      `weighted_mertens_shtukaOrdinalf_error_bound`, `tendsto_weighted_mertens_shtukaOrdinalf`:
      exact finite-`N` closed form `∑_{n=1}^N f(n) = f(N!) = ∑_{p ≤ N} ((N - s_p(N)) / (p - 1)^2) ln p`,
      strict sub-asymptotic inequality `(1 / N) ∑_{n=1}^N f(n) < C(1)`, explicit `O((ln N)^2 / N)`
      two-sided error bound `(1 + ln N)(1 + 2 ln N) / (N - 1)`, and **unconditional convergence** of
      `(1 / N) ∑_{n=1}^N f(n) → shtukaMeanDivisibilityConst ≈ 1.227` and
      `(1 / N^2) ∑_{n=1}^N (n - 1) f(n) → shtukaMeanDivisibilityConst / 2`.
    - `IsAdmissibleTuple`, `isAdmissibleTuple_of_primes_gt`, `admissible55Primes_properties`,
      `exists_admissibleTuple_for_all_k`, `exists_wTrick_admissible_progression`,
      `wTrick_linearForms_pairwise_coprime`, `wTrick_divisor_system_crt_collapse`:
      unconditional prime admissible `k`-tuples for all `k : ℕ` (plus concrete `k = 55`, diameter
      `Δ = 294` tuple `[59, …, 353]`), `W`-trick pre-sieved progression `n = W m + b₀`, universal
      pairwise coprimality `Coprime (W m + b₀ + h_i) (W m + b₀ + h_j)` (`i ≠ j`), and exact CRT
      collapse of `∀ i, q_i ∣ (W m + b₀ + h_i)` to a single residue class `mod (∏_i q_i)`.
    - `simplexBox_subset_simplex`, `maynardBoxRayleighQuotient`,
      `maynardBoxRayleigh_chebyshev_lower_bound`, `maynardBoxRayleigh_exceeds_four_at_1400`,
      `maynardBoxRayleigh_dyadic_unbounded_growth`, `BoundedPrimeClusters`,
      `boundedPrimeClusters_two_iff_boundedPrimeGaps`,
      `boundedPrimeGaps_of_wTrick_maynard24_equidistribution`,
      `boundedPrimeClusters_of_positive_level_dyadic_equidistribution`:
      **unconditional Maynard–Tao `k`-dimensional simplex Chebyshev variational theorems** proving
      `M_{1400}(F) > 4.063 > 4` on an explicit `24`-bin pure-integer step profile (beating the
      Bombieri–Vinogradov `θ = 1 / 2` barrier `2 / θ = 4`) and `M_{2^L}(F) ≥ (L + 1) / 16 → +∞` across
      all `L ≥ 3` via exact `M_2 = T^3` dyadic telescoping, discharging both the admissible-tuple and
      variational `lam`-threshold inputs to `BoundedPrimeGaps` and `BoundedPrimeClusters r Δ` via our
      unsieved `shtukaReciprocalResolvent`.

34. **`ShtukaMultiplicity/AnalyticHeckeRankTwoBSD_candidate.lean`** `[ACTIVE FRONTIER]`
    - `chi17Gauss`, `chi5Gauss`, `chi17Gauss_multiplicative_and_plaquette_laws`,
      `chi5Gauss_unit_and_conj_laws`, `heckeCoeff17`, `heckeCoeff5`,
      `heckeCoeff17_and_5_support_and_norm_le`, `heckeCoeff17_and_5_deuring_trace_table`,
      `plaquette_sOne_rational_decay_and_lemniscatic_17torsion_quartic`:
      computable `ℤ[i]`-valued quartic Hecke Grössencharakters for `E_lem^(17)` (`N = 9248, ε = +1`)
      and `E_lem^(5)` (`N = 800, ε = -1`), full multiplicativity, unit equivariance, conjugation
      invariance, `34 × 34` plaquette anti-periodicity, support on `n ≡ 1 (mod 4)`, universal
      `|a_n| ≤ n` lattice bounds, Deuring Frobenius trace agreement across inert and split primes,
      `s = 1` plaquette `O(|z|⁻³)` rational second-difference identity, and conjugate palindromic
      Gaussian quartic factorization of `[4] P = [i] P` (`E_lem[1 ± 4i]`) on `Y² = X³ - X`.
    - `heckeScale17`, `heckeScale5`, `heckeScale17_and_5_bounds`, `expNegLo8`, `expNegHi8`,
      `expNeg8_enclosure`, `completedLambda17`, `foldedCentralL17`, `completedLambda17Deriv1AtOne`,
      `completedLambda17Deriv2AtOne`, `completedLambda17_functional_equation_and_deriv1_zero`,
      `lemniscaticTwist17RealPeriod_gt_five_halves`, `completedLambda17Deriv2_pos_and_shaOdd_eq_one`,
      `completedLambda17_central_quarterPeriod_enclosure_and_rankTwo_iff`:
      entire completed Hecke `L`-function `Λ₁₇(s)` (`Λ₁₇(2 - s) = Λ₁₇(s)`, `Λ'₁₇(1) = 0`),
      Bohr–Mollerup + Euler-reflection period bound **`5 / 2 < lemniscaticTwist17RealPeriod`**,
      **unconditional second-derivative positivity `0 < completedLambda17Deriv2AtOne`** (`ord_{s=1} Λ₁₇ ≤ 2`),
      sharp upper bound `completedLambda17Deriv2AtOne / (2 * heckeScale17) < 15 / 2 < 3 * Ω_ℝ * Reg_NT`
      forcing **automatic odd-primary `Sha` triviality `shaOddOrder = 1`** under
      `FullRankTwoBSDLeadingFormula17` (ruling out all odd primes `ℓ ≥ 3`), and central quarter-period
      enclosure **`|foldedCentralL17| < (1 / 4) * Ω_ℝ`**.
    - `lemniscaticTwist5_all_points_mem_genSubgroup`, `lemniscaticTwist5_unconditional_mordellWeil_equiv`,
      `GaussianRat`, `lem5GaussR5`, `lemniscaticTwist5_gaussianRat_unconditional_mordellWeil_equiv`,
      `completedLambda5`, `completedLambda5Deriv1AtOne`, `completedLambda5Qi`,
      `completedLambda5_and_Qi_unconditional_analytic_rank_two`,
      `analytic_hecke_rankTwo_bsd_frontier_synthesis`:
      complete Fermat–Kummer `2`-isogeny infinite descent on `E_lem^(5) : y² = x³ - 5 x` proving
      **`ZMod 2 × ℤ ≃+ E_lem^(5)(ℚ)`** (rank `1`), saturated `[1 + i]`-division CM lift via
      `R₅ = (2 - i, 1 - 3i)` proving **unconditional rank-`2` Mordell–Weil
      `ZMod 2 × (Fin 2 → ℤ) ≃+ E_lem^(5)(ℚ(i))`** (index `I = 1`), and **`completedLambda5 1 = 0`**,
      **`0 < completedLambda5Deriv1AtOne`**, **`completedLambda5Qi (2 - s) = completedLambda5Qi s`**,
      **`completedLambda5Qi 1 = 0`**, and **`0 < 2 * completedLambda5Deriv1AtOne ^ 2`**
      (**unconditional analytic order `= 2 = rk_ℤ E_lem^(5)(ℚ(i))`**, BSD Part I in rank `2`!).

35. **`ShtukaMultiplicity/NonCMCubicSelmerRankTwoBSD_candidate.lean`** `[ACTIVE FRONTIER]`
    - `CubicInt389`, `CubicRat389`, `CubicRat389.cubicIntEquivROI`, `CubicRat389.discr_eq_1556`,
      `CubicInt389.classNumber_cubicRat389_eq_one`, `CubicInt389.sigma1`, `CubicInt389.sigma2`,
      `CubicInt389.sigma3`, `CubicInt389.unitGroup_eq_pm_eps1_eps2_zpow`,
      `CubicInt389.unit_sigma1_pos_sq_coset`:
      monogenic totally real cubic `2`-division field `L_389 = ℚ(α)` (`α³ + 2 α² - 8 α + 2 = 0`,
      `4 x³ + 4 x² - 8 x + 1 = 0` at `x = α / 2`) of `curve389a1`, ring-of-integers isomorphism
      `ℤ[α] ≃+* 𝓞 L_389`, exact field discriminant `Δ(L_389) = 1556 = 4 · 389`, Minkowski bound `< 3`
      proving `IsPrincipalIdealRing ℤ[α]` and **`NumberField.classNumber CubicRat389 = 1`**, three
      real embeddings `σ₁, σ₂, σ₃`, and **complete Dirichlet Unit Group Theorem
      `ℤ[α]ˣ = {±1} × ⟨ε₁, ε₂⟩`**.
    - `curve389P1`, `curve389P2`, `curve389P12`, `kummerHom389`,
      `kummerHom389_eq_zero_iff_mem_doubles`, `kummerHom389_eval_generators`,
      `eps1_eps2_squareClass_independent`, `kummerHom389_mem_unit_span`,
      `weakMordellWeilHom389`, `weakMordellWeilHom389_eval_and_exactness`,
      `weakMordellWeilEquiv389`, `card_weakMordellWeil389_eq_four`,
      `curve389a1_P1_P2_linearIndependent`, `curve389a1_exact_rational_rank_eq_two`:
      **complete unconditional non-CM Cassels cubic-field `2`-Selmer descent** on `curve389a1`
      (`E_389 : y² + y = x³ + x² - 2 x`), proving `ker κ_389 = 2 E_389(ℚ)`, all-primes even exact
      valuation in `ℤ[α]` (`im κ_389 = ⟨[ε₁], [ε₂]⟩`), explicit surjective `2`-Selmer homomorphism
      `weakMordellWeilHom389 : E_389(ℚ) →+ ZMod 2 × ZMod 2` certifying **`Sha(E_389/ℚ)[2] = 0`**,
      **`((curve389a1 ℚ).toAffine.Point ⧸ twoDoublesSubgroup389) ≃+ ZMod 2 × ZMod 2`** (`card = 4`),
      `LinearIndependent ℤ ![curve389P1, curve389P2]`, and **exact rational rank `r = 2`**.
    - `curve389a1_naiveHeight_duplication_sandwich`, `no_infinitely_twoDivisible_point_curve389a1`,
      `neronTateHeight389`, `neronTateHeight389_basic_properties`, `neronTateHeight389_enclosure`,
      `neronTateRegulator389`, `neronTateRegulator389_gt_nine_hundredths`,
      `curve389a1_globally_minimal_prime_discriminant`, `realNeronPeriod389`,
      `realNeronPeriod389_ge_pi_and_pos`, `NonCMFullRankTwoBSDLeadingFormula389`,
      `nonCM_cubicSelmer_rankTwo_bsd_curve389a1_theorem`:
      Sylvester duplication height sandwich (`Q ≠ 0 → H(Q)^4 ≤ 1728 H(2Q)` and `H(2Q) ≤ 17 H(Q)^4`),
      `⋂_{k ≥ 1} 2^k • E_389(ℚ) = {0}`, unconditional Cauchy-limit Néron–Tate height & regulator
      lower bound **`9 / 100 < neronTateRegulator389`** (`Reg_NT ≈ 0.15246`), prime minimal
      discriminant `Δ = 389` (`c_389 = ord_389(389) = 1`), full two-component real Néron period
      **`π ≤ realNeronPeriod389`** (`Ω_389 ≈ 4.980425`), and unit Tamagawa–torsion normalization
      `c_389 / (#E_tors)² = 1` forcing `0 < L''(E_389, 1)` under `NonCMFullRankTwoBSDLeadingFormula389`.

36. **`ShtukaMultiplicity/ArtinHasseBellTelescopingChain_candidate.lean`** `[ACTIVE FRONTIER]`
    - `wreath_block_factorial_dvd`, `ahWreathDenom_dvd_weight_factorial`, `ahWreathCoeff`,
      `artinHasseBellPoly`, `ahWreathCoeff_pos_and_mul_eq`,
      `artinHasseBellPoly_eval_diagonal_eq_treeSum`, `artinHasseBellPoly_digitSum_monomial_dvd`,
      `artinHasseBellPoly_decoupled_crossPrime_valuation`, `digits_sum_pow_sub_one`,
      `artinHasseBellPoly_cmShell_repdigit_peak`:
      combinatorial wreath-product factorial divisibility `(p ^ ahPowExp L * ∏ c_r!) ∣ M!` across
      all bases `p ≥ 1` (zero rational denominators), two-parameter integer Artin–Hasse Bell
      polynomials `artinHasseBellPoly p M len : ℤ[X]` with minimal monomial factor
      `X^(s_p(M)) ∣ P_{p, M}(X)` and exact diagonal agreement
      `((artinHasseBellPoly p (n - 1) len).eval (n : ℤ) : ℚ) = ahLagrangeTreeRat p n len`,
      **decoupled `(M, X)` cross-prime radix valuation law**
      `v_q(|P_{p, M}(X)|) = v_q(M!) + s_p(M) * v_q(|X|)` for all odd primes `p < q ∣ X` (`X ≠ 0`,
      `M < p ^ len` decoupled from `X`), and CM-shell repdigit peak specialization `M = W.q^u - 1`
      (`v_ℓ(|P_{W.q, W.q^u - 1}(X)|) = u * (W.q - 1) * v_ℓ(|X|)`).
    - `PowerSavingSplitCMShellFamily`, `powerSavingSplitCMShellFamily_implies_asymptotic`,
      `offLineZero_forces_powerSaving_splitPrime_cmShell_family`,
      `not_betaGRH_forces_powerSaving_splitPrime_cmShell_family`,
      `not_zetaRH_forces_powerSaving_splitPrime_cmShell_family`,
      `not_RH_forces_powerSaving_splitPrime_cmShell_family`,
      `splitPrime_subhalf_cancellation_refutes_powerSaving_cmShell_family`:
      **unconditional Power-Saving Input 1** (`max R₀ 1 * W.scaleX ^ ε ≤ ((W.q ^ u : ℕ) : ℝ) * W.margin`
      with `((W.q ^ 8 : ℕ) : ℝ) ≤ W.scaleX`) for standalone Dirichlet `β`-GRH (`IntrinsicBetaCompletedRH`),
      standalone `ζ`-RH (`RiemannHypothesis`), and coupled Dedekind `ζ_ℚ(i)`, paired with formal GRH
      sub-half split-prime cancellation refutation.
    - `polylog_le_const_mul_rpow`, `polylog_cmSeesawChain_implies_standalone_betaGRH`,
      `polylog_cmSeesawChain_implies_standalone_zetaRH`,
      `polylog_cmSeesawChain_implies_RH_and_betaGRH`,
      `polylog_arakelov_localDetector_implies_standalone_betaGRH`,
      `polylog_modAlphaSaturatedShtuka_implies_standalone_betaGRH`,
      `polylog_modAlphaSaturatedShtuka_implies_standalone_zetaRH`,
      `polylog_modAlphaSaturatedShtuka_implies_RH_and_betaGRH`:
      explicit closed-form polylogarithmic majorization `(1 + log X)^K ≤ (1 + max K 1 / η)^K * X^η`
      eliminating the strict `O(1)` overhead requirement across `CMSeesawReblockedChainWitness`,
      `ArakelovLocalDetectorWindowWitness`, and `ModAlphaSaturatedShtukaWindowWitness`.
    - `CMSaturatedArakelovChain`, `telescoping_euclideanArakelov_chain_bound`,
      `CMTelescopingArakelovChainWitness`, `cmTelescopingArakelovChain_margin_bound`,
      `polylog_telescopingArakelovChain_implies_standalone_betaGRH`,
      `polylog_telescopingArakelovChain_implies_standalone_zetaRH`,
      `polylog_telescopingArakelovChain_implies_RH_and_betaGRH`,
      `explicit_ambientGrowing_twoStep_arakelov_chain_benchmark`:
      `k`-step telescoping Euclidean Arakelov filtration chains with arbitrary growing ambient
      dimensions `L : Fin (k + 1) → ℕ`, exact cancellation of intermediate lattice degrees,
      **one-time initial seed height cost** `-euclideanArakelovDegree (M 0) / r ≤ log H_seed`
      allowing quasi-polynomial seed entries `‖M_0‖ ≤ exp(B₀ (1 + log X)^K)` for standalone
      `β`-GRH and `ζ`-RH, and an explicit ambient-growing (`2 < 3 < 4`) two-step `ℤ[i]` benchmark
      at split prime `p = 13`.

37. **`ShtukaMultiplicity/ShtukaLocalToGlobalEndgame_candidate.lean`** `[ACTIVE FRONTIER]`
    - `gaussianInt_isUnit_iff_norm_eq_one`, `gaussianInt_prime_of_norm_natPrime`,
      `gaussianInt_prime_one_add_I`, `gaussianInt_prime_of_inert_mod_four_three`,
      `exists_gl_gaussianInt_vecMul_eq_single_gcd`,
      `gaussianInt_prime_localDetector_global_extraction`:
      complete Gaussian-integer prime classification (`1 + i`, split `N(π) = p`, inert `p ≡ 3 mod 4`),
      constructive `GL_r(ℤ[i])` Bézout–Givens vector reduction (`V * W = 1`, `W * V = 1`,
      `w ᵥ* W = Pi.single 0 g`), and exact single-prime global matrix extraction `A = C * A'`
      (`C.det = ↑u * ϖ^(∑_i e_i)`) from a mod-`ϖ`-invertible left detector `L`.
    - `gaussianInt_right_unimodularMod_elim`,
      `gaussianInt_allPrimes_rectangular_localToGlobal_saturation`,
      `gaussianInt_chiralSplit_rectangular_localToGlobal_saturation`:
      adjugate right-unimodular column elimination and **unconditional two-sided rectangular
      local-to-global prime-packet saturation over `ℤ[i]`** across all rational primes
      (`p = 2`, `p ≡ 1 mod 4`, `p ≡ 3 mod 4`) and chiral split primes `(π_p, π̄_p)`, producing a
      single global `A = C_sat * M_sat` with `(Zsqrtd.norm C_sat.det).natAbs = ∏_{p ∈ S} p^(2 ∑_i e p i)`
      while **identically preserving** `cmModAlphaRowSpan` (`cmModAlphaRank`) and
      `cmModStarAlphaRowSpan` (`cmModStarAlphaRank`) at every split CM base prime `q = N(α) ∉ S`.
    - `cmRootedTreeBranchMatrix`, `cmRootedTreeCoalesceMatrix`,
      `cmRootedTree_branch_and_coalesce_schur_halving`, `rawShtukaChainEval`,
      `rawShtukaChainEval_arakelov_and_localToGlobal_modAlpha_bound`,
      `concrete_rectangular_multiPrime_13_17_modAlphaFive_benchmark`:
      **rooted `d`-ary CM tree Schur operator cost halving** (`C_max = 1, R_max = d ⟹ (r / 2) log d`,
      with zero-slack exact isometric scaling on uniform `d`-ary unit-weight trees), **unfactored raw
      `k`-step rectangular shtuka correspondence chains** `M₀ g₀ᵀ ⋯ g_{k-1}ᵀ` paying seed height
      `log H_seed` once with zero assumed intermediate `C_sat` factorizations, and the worked
      non-diagonal `2 × 3` multi-prime (`S = {13, 17}`, base `α₅ = 2 + i, q = 5`) rooted-tree
      local-to-global benchmark (`L₁₃ ≠ L₁₇`, `¬IsUnit L₁₃.det`, `244205 ∣ 488410`).
    - `PowerAmplifiedSplitCMShellFamily`,
      `offLineZero_forces_powerAmplified_splitPrime_cmShell_family`,
      `not_RH_forces_powerAmplified_splitPrime_cmShell_family`,
      `not_betaGRH_forces_powerAmplified_splitPrime_cmShell_family`,
      `not_zetaRH_forces_powerAmplified_splitPrime_cmShell_family`,
      `splitPrime_subhalf_cancellation_refutes_powerAmplified_cmShell_family`,
      `polylog_majorized_by_rpow`, `CMRawLocalDetectorChainWitness`,
      `cmRawLocalDetectorChain_margin_bound`,
      `polylog_rawLocalDetectorChain_implies_standalone_betaGRH`,
      `polylog_rawLocalDetectorChain_implies_standalone_zetaRH`,
      `polylog_rawLocalDetectorChain_implies_RH_and_betaGRH`:
      power-amplified Input 1 (`max R₀ 1 * W.scaleX ^ ε ≤ q^u * W.margin`) with GRH cancellation
      refutation, and **polylog-loss unfactored raw local-detector shtuka chain reducers** for
      standalone Dirichlet `β`-GRH (`IntrinsicBetaCompletedRH`), standalone `ζ`-RH (`RiemannHypothesis`),
      and coupled Dedekind `ζ_ℚ(i)`.

38. **`ShtukaMultiplicity/IsotropicGramShellConservation_candidate.lean`** `[ACTIVE FRONTIER]`
    - `nat_log_eq_sum_primeFactors_padicValNat`, `gramPrimeLogShare`, `unfactoredChainEval`,
      `unfactoredChainEval_gram_and_arakelov_bound`, `adelic_gram_sixWay_conservation_identity`,
      `adelic_gram_leak_tightness_ceiling`:
      exact positive-integer prime-factorization logarithm law
      `Real.log G = ∑_{p ∈ G.primeFactors} v_p(G) log p`, backward prefix nonsingularity across
      unfactored `k`-step rectangular chains (`0` assumed intermediate `C_sat` factorizations),
      **exact six-way adelic Gram-covolume conservation identity**
      (`gain_det + leak_undet + share_base + leak_inertShell + leak_outOfRange + slack_arch =
      log H_seed + ∑_{t < k} (1 / 2) log(R_max t * C_max t)`), and **converse leak-tightness ceiling**
      bounding all five non-target budget shares by `log H_seed + deficit + k * δ`.
    - `weightedHermitianGram`, `weightedGramDetNat`, `weightedHermitianGram_one_eq`,
      `weighted_isotropicGram_localDetector_master_bound`,
      `linearRowDetector_induces_isotropicGramDetector`,
      `isotropicGram_strictly_stronger_at_13_and_5`:
      **bilinear `$Q$-weighted` Isotropic Hermitian Gram Detection** (`(p : ℤ[i])^(g_row p i + g_col p j) ∣
      (U_p (A diag(w) Aᴴ) V_p)_{i, j}`) extracting `(∏_{p ∈ S} p^(∑_i (g_row p i + g_col p i))) ∣
      weightedGramDetNat w A` with **zero factor-of-2 loss**, canonically subsuming arbitrary
      non-uniform two-sided linear row detectors `(L_p, R_p, e)` while strictly outperforming both
      linear row detection and mod-`α` row detection on rectangular rows (`A₁₃ = [2, 3]` at `p = 13`
      and `A₅ = [1, 2]` at `α₅ = 2 + i, q = 5`).
    - `multiCM_primitive_norm_inert_prime_exclusion`,
      `gaussianCM_primitive_sumSq_no_inert_and_no_four`, `cmDisjointTwoColMatrix`,
      `cmDisjointTwoColMatrix_zero_inert_and_large_leaks`,
      `fourCol_primitive_inert_leak_at_seven`:
      **universal multi-CM quadratic norm-cone (`a² + d b²`) inert-prime exclusion** for every
      `d ≥ 1` and every prime `p` inert for `-d`, disjoint `r × 2r` Gaussian norm-shell matrices
      with **identically zero inert-prime leak** (`v_p(G) = 0` for all `p % 4 = 3`), **identically
      zero large-prime leak** (`v_p(G) = 0` for all `p > B`), and `v_2(G) ≤ r`, contrasted with
      the `4`-column Lagrange inert-leak counterexample `[1, 1, 1, 2]` (`G = 7 ≡ 3 mod 4`).
    - `scaleCalibratedCMShtukaWindow_sum_log_gt`, `pointwise_shell_detector_rank_lower_bound`,
      `CMIsotropicGramChainWitness`, `cmIsotropicGramChain_margin_bound`,
      `arakelovLocalDetector_to_cmIsotropicGramChain`,
      `polylog_isotropicGramChain_implies_standalone_betaGRH`,
      `polylog_isotropicGramChain_implies_standalone_zetaRH`,
      `polylog_isotropicGramChain_implies_RH_and_betaGRH`:
      **universal `Ω(X^(1/2 + ε))` growing-rank lower bounds** (`D.dim > (1 / 2) X^(1/2 + ε)`,
      `D.r > (1 / 4) X^(1/2 + ε)`) ruling out bounded-rank pointwise shell witnesses, and
      **polylog-loss unfactored isotropic-Gram chain endgame reducers** for standalone `β`-GRH,
      standalone `ζ`-RH, and coupled Dedekind `ζ_ℚ(i)`.

39. **`ShtukaMultiplicity/NonCMFullMordellWeilAnalyticBSD_candidate.lean`** `[ACTIVE FRONTIER]`
    - `curve389a1_naiveHeight_parallelogram_sandwich`, `neronTateHeight389_parallelogram`,
      `neronTateHeight389_quadratic_bilinear_and_faithful`:
      all-cases (`P = 0`, `R = 0`, `P = ±R`, `x(P) ≠ x(R)`) multiplicative Sylvester parallelogram
      sandwich `H(P)² H(R)² ≤ 84400 H(P + R) H(P - R)` and `H(P + R) H(P - R) ≤ 27 H(P)² H(R)²`,
      yielding **Tate's exact canonical height parallelogram law**
      `ĥ(P + R) + ĥ(P - R) = 2 ĥ(P) + 2 ĥ(R)`, `ℤ`-homogeneity `ĥ(m • P) = m² ĥ(P)`, exact
      `ℤ`-bilinearity of `neronTatePairing389`, and strict faithfulness `ĥ(P) = 0 ↔ P = 0`.
    - `curve389_box16_census_decide`, `curve389a1_all_points_mem_span`,
      `curve389a1_unconditional_mordellWeil_equiv`, `nonCM389_sha_twoPrimary_tower_vanishing`:
      **unconditional full rank-`2` Mordell–Weil group isomorphism `(Fin 2 → ℤ) ≃+ E_389(ℚ)`
      (`satIndex = 1`)** with **zero** finite-generation hypothesis (`2`-Selmer coset contraction
      via `84400 / 16 < 17³` into `H ≤ 16` + primitive-recursive `9`-step binary-search box census
      identifying all `13` surviving pairs `(d, x.num)` inside `ℤ P₁ ⊕ ℤ P₂`), paired with
      homological `2`-primary `Sha` tower vanishing `Sha(E_389/ℚ)[2^∞] = 0`.
    - `affineCount389Mod`, `ap389`, `ap389_zmod_pointCount_and_bound`, `eulerCoeff389`,
      `eulerCoeff389_multiplicative_table_and_bound`, `completedLambda389`,
      `completedLambda389_functional_equation_and_deriv1_zero`,
      `realNeronPeriod389_gt_twentyTwo_fifths`:
      all-primes modular point-count Frobenius traces (`ap389 389 = 1` via explicit Kodaira `I₁`
      nodal-cubic slope bijection over `ZMod 389` at split node `(299, 194)`), coprime
      multiplicativity, `|eulerCoeff389 n| ≤ n²`, root-number `+1` entire completed `L`-function
      `completedLambda389 (2 - s) = completedLambda389 s`, `completedLambda389Deriv1AtOne = 0`,
      and sharpened three-interval real Néron period bound `22 / 5 < realNeronPeriod389`.
    - `SaturatedNonCMRankTwoBSD389`, `completedLambda389Deriv2_pos_and_automatic_sha_eq_one`,
      `completedLambda389_central_period_enclosure_and_rankTwo_iff`,
      `nonCM_full_mordellWeil_and_analytic_rankTwo_bsd_curve389a1_theorem`:
      telescoped `4`-box dyadic tangent/secant enclosures proving **unconditional
      `0 < completedLambda389Deriv2AtOne` (`ord_{s=1} Λ_389 ≤ 2`)**,
      `37 / 100 < completedLambda389Deriv2AtOne / (2 * modularScale389) < 28 / 25 < 297 / 250 <
      3 * realNeronPeriod389 * neronTateRegulator389`, **automatic `shaOddOrder = 1`** under
      `SaturatedNonCMRankTwoBSD389`, and central period-lattice enclosure
      `|foldedCentralL389| < 17 / 50 < realNeronPeriod389 / 10` with
      `completedLambda389 1 = ((modularScale389 * foldedCentralL389 : ℝ) : ℂ)`.

40. **`ShtukaMultiplicity/DamerellTorsionNonCMFullMordellWeilRankTwoBSD_candidate.lean`** `[ACTIVE FRONTIER]`
    - `lemniscatic_plaquette_descent_and_fourUnit_orbit_addition`,
      `damerellTorsionSum17_eq_zero_and_central_vanishing`:
      exact lemniscatic `[1 + i]`-endomorphism `(2 + 2i)`-plaquette descent identity
      `16 (Z + 1)² / (Z² - 6 Z + 1) = 16 (φ(Z) - 1) / (φ(Z) + 1)` (`φ(Z) = -(Z - 1)² / (4 Z)`),
      `4`-unit `[i]`-orbit addition collapse
      `∑_{r=0}^3 (X(P₁ + [i^r] P₂)² - 1) / (X(P₁ + [i^r] P₂)² + 1) = (A(Z₁) A(Z₂) - 4 B(Z₁) B(Z₂)) / (4 (φ²(Z₁) φ²(Z₂) - 1))`,
      period-`4` cyclic `φ`-orbit factorization of `P_{1±4i}(T)`, `1`-dimensional cyclic resolvent
      inner-product cancellation `⟨c_A, d_A⟩ = -1/20 + 1/5 i = 4 ⟨c_B, d_B⟩`, and **unconditional
      vanishing of the full `16`-orbit (`256`-point) algebraic Damerell central torsion sum
      `damerellTorsionSum17 Z W = 0`** across all roots `Z, W` (discharging `foldedCentralL17 = 0`
      and `completedLambda17 1 = 0` under Damerell's Kronecker-limit bridge).
    - `curve389a1_opposite_coset_shift_height_le_five`,
      `curve389a1_base_box_height_le_twenty_in_span`,
      `curve389a1_every_rat_point_in_P1_P2_span`,
      `curve389a1_cosetShift_mordellWeil_equiv`,
      `curve389a1_generatorSubgroup_eq_top_and_index_one`:
      **opposite-sign coset product factorization** (`min(H(P + R), H(P - R)) ≤ 5 H(P)` across
      `R ∈ {P₁ = (0, 0), P₂ = (-1, 1), P₁ + P₂ = (1, 0)}`), `26`-point `H(P) ≤ 20` rational base-box
      classification, and `8640 < 21³` infinite-descent proof of the **unconditional full rank-`2`
      Mordell–Weil group isomorphism `(Fin 2 → ℤ) ≃+ E_389(ℚ)`** (`generatorSubgroup389.index = 1`).
    - `eulerCoeff389_abs_le_sq`, `realNeronPeriod389_gt_433_div_100`,
      `completedLambda389Hecke_functional_equation_and_deriv1_zero`,
      `completedLambda389Deriv2_pos_and_shaOdd_eq_one`,
      `completedLambda389_central_enclosure_and_rankTwo_iff`,
      `damerell_torsion_and_nonCM_fullMordellWeil_rankTwo_bsd_theorem`:
      elementary `y`-fiber Euler bound `|eulerCoeff389Fiber n| ≤ n²`, three-subinterval period
      bound `433 / 100 < realNeronPeriod389`, `16`-box `ℤ`-certified folded Mellin enclosures
      `1 / 3 < completedLambda389HeckeDeriv2AtOne / (2 * heckeScale389) < 23 / 20 < 3 Ω_389 Reg_NT`
      and `|foldedCentralL389Hecke| < 1 / 4 < realNeronPeriod389 / 17`, and automatic
      `shaOddOrder = 1` under `NonCMFullRankTwoBSDLeadingFormula389` at `generatorSubgroup389.index = 1`.

41. **`ShtukaMultiplicity/MaynardSimplexSieveDiagonalization_candidate.lean`** `[ACTIVE FRONTIER]`
    - `sqfree_coprime_inv_totient_log_approx`, `sqfree_coprime_bin_inv_totient_approx`:
      PNT-free `W`-coprime squarefree reciprocal-totient asymptotics
      `|∑_{n ≤ N, gcd(n, W) = 1} μ²(n) / φ(n) - (φ(W) / W) ln N| ≤ totientAsymptoticConst W`
      and bin difference bounds via Dirichlet hyperbola / Euler product convergence.
    - `maynardSupportSet`, `card_maynardSupportSet_le`, `maynardDiscreteSimplexY`,
      `maynardSimplexLambda`, `abs_maynardSimplexLambda_le`,
      `maynardSimplexLambda_moebius_inversion`, `sum_sqfree_coprime_sieve_tail_le`:
      piecewise-constant Maynard–Tao `k`-simplex divisor weights, exact `k`-fold Möbius inversion,
      and `≤ 2 / √w` `W`-coprime squarefree sieve tail decay.
    - `maynard_s1_interval_approx`, `maynardS1QuadraticForm_diagonalization`:
      `W`-tricked `S₁` progression interval count and exact bilinear Selberg diagonalization
      `maynardS1QuadraticForm k R W lam = ∑_{r ∈ maynardSupportSet k R W} (∏_i 1 / φ(r_i)) y_r²`.

42. **`ShtukaMultiplicity/MaynardSieveBombieriVinogradov_candidate.lean`** `[ACTIVE FRONTIER]`
    - `piFinset_nonCoprime_drop_le`, `maynardS1QuadraticForm_simplex_bounds`:
      `≤ 2 k² / √w` pairwise-coprime drop bound and discrete-to-continuous `S₁` simplex box enclosure
      against `maynardBoxIntegralI`.
    - `chebyshevThetaAP`, `PrimeThetaDistributionLevel`, `BombieriVinogradovTheorem`,
      `chebyshevThetaAP_dirichlet_character_variance`, `sqfreeCoprime_cauchy_schwarz_theta_error`,
      `maynard_s2_progression_approx`:
      unweighted Chebyshev progression distribution level `θ`, textbook 1965
      `BombieriVinogradovTheorem := PrimeThetaDistributionLevel (1 / 2)`, **unconditional Dirichlet
      character orthogonality Parseval & centered Barban–Davenport–Halberstam variance identities**,
      and Cauchy–Schwarz progression dispersion control on `S₂^{(m₀)}`.
    - `totientMinusTwo`, `totientMinusTwo_inv_eq_prod_weightMinusTwo`,
      `sum_sqfreeCoprimeFinset_totientMinusTwo_kernel_le`,
      `maynardS2CoordQuadraticForm_diagonalization`:
      bridge from `weightMinusTwo p = 1 / (p - 2)` (`ChainMultiplicativeConsolidated.lean`) to the
      `1 / φ₂(g)` Selberg off-diagonal kernel and exact coordinate `S₂^{(m₀)}` diagonalization.

43. **`ShtukaMultiplicity/BoundedPrimeClustersBombieriVinogradov_candidate.lean`** `[ACTIVE FRONTIER]`
    - `maynardS2CoordQuadraticForm_offDiag_bound`, `maynardS2CoordQuadraticForm_diag_lower_bound`,
      `maynardS2CoordQuadraticForm_simplex_lower_bound`:
      discrete-to-continuous coordinate `S₂^{(m₀)}` simplex lower bound against `maynardBoxIntegralJ`.
    - `maynard_singleScale_s2_progression_discrepancy_le`,
      `maynard_asymptotic_wTrick_transfer_of_primeThetaDistributionLevel`:
      end-to-end asymptotic `W`-tricked multidimensional sieve transfer from
      `PrimeThetaDistributionLevel θ` (`0 < θ ≤ 1 / 2`) with **zero** auxiliary sieve hypotheses.
    - `boundedPrimeGaps_of_bombieriVinogradov_admissible1400`,
      `exists_boundedPrimeGaps_of_bombieriVinogradov`,
      `boundedPrimeClusters_of_primeThetaDistributionLevel`,
      `boundedPrimeClusters_of_bombieriVinogradov`:
      **hypothesis-cleared bounded prime gaps (`k = 1400`, `M_{1400}(F) > 4.063 > 4`) from textbook
      `BombieriVinogradovTheorem` alone** and **arbitrary-multiplicity bounded prime clusters
      `∃ Δ, BoundedPrimeClusters r Δ` (`∀ r ≥ 2`, `M_{2^L}(F) ≥ (L + 1) / 16 → +∞`) from any
      `PrimeThetaDistributionLevel θ` (`0 < θ`)** via `shtukaReciprocalResolvent`.
    - `sum_composite_shtukaReciprocalResolvent_le_two_sqrt`,
      `dyadic_twinPrime_shtukaReciprocalResolvent_defect_le_four_sqrt`:
      **unconditional** sub-`√N` global composite leakage (`≤ 2 (√N - 1)`) and sub-`√X` dyadic
      twin-prime defect (`≤ 4 √X`) of `shtukaReciprocalResolvent`.

44. **`ShtukaMultiplicity/ManinModularSymbolRankTwoBSD_candidate.lean`** `[ACTIVE FRONTIER]`
    - `P1Mod389`, `normP1Mod389`, `actP1Mod389`, `normP1Mod389_scale_and_assoc`,
      `heilbronnMerelMatrices`, `heilbronnMerel_det_eq`, `heckeManin389`, `heckeManin389_eq_map_sum`,
      `phi389Plus`, `phi389Minus`, `phi389Plus_manin_hecke_and_winding_zero`,
      `phi389Minus_manin_hecke_and_winding_zero`:
      associative `GL_2(𝔽_389)` right action on `Γ_0(389) \ SL_2(ℤ) ≅ ℙ¹(𝔽_389)` (`390` Manin symbols),
      primitive `±1`-star parabolic Manin cocycles with winding & cusp vanishing
      (`Φ^{±}[0 : 1] = Φ^{±}[1 : 0] = 0`, `Φ^{±}[7 : 1] = 1`), and exact Merel–Hecke `T_p` eigenform
      identities matching `ap389 p` across all `8` primes `p ∈ [2, 3, 5, 7, 11, 13, 17, 19]`.
    - `maninPlus389_multiplicity_one_unique`, `maninMinus389_multiplicity_one_unique`:
      **universal torsion-free multiplicity-one & automatic winding vanishing** over **every**
      `[AddCommGroup M] [NoZeroSMulDivisors ℤ M]` (`ℤ`, `ℚ`, `ℝ`, `ℂ`), proved via `389`-pivot
      Cook–Levin Gaussian-elimination DAG certificates (`1,169` / `1,158` nodes): every `±1`-star
      Manin `T_2 = -2` eigencocycle `v : P1Mod389 → M` satisfies `v x = Φ^{±} x • v [7 : 1]` and
      `v [0 : 1] = v [1 : 0] = 0` automatically (with **zero** period-lattice denominator or Manin-constant
      assumption).
    - `evalZeroToRat389`, `atkinLehnerManin389`, `badPrimeU389Eval`,
      `atkinLehner389_and_badPrimeU389_eigenvalues`, `birchTwistSum389`,
      `birch389_kleinFour_and_realQuadratic_parallax`:
      Euclidean continued-fraction `{0, u / v}` evaluation, Atkin–Lehner involution
      `W_389(Φ^{±}) = -Φ^{±}` (`ε(E_389) = -w_389 = +1`), bad-prime operator
      `U_389(Φ^{±})[7 : 1] = +1 = ap389 389`, and Birch modular-symbol parallax sums across our
      Klein-four `(ℤ / 12 ℤ)ˣ` shield and `ℚ(√5)` (`D = 1 : 0`, Eisenstein `D = -3 : +4 ≠ 0`,
      Gaussian `D = -4 : 0`, real quadratic `D = 12 : 0`, `D = 5 : -8 ≠ 0`).
    - `haberlandSkewSum389`, `haberlandSkewSum389_skew_and_parity_orthog`,
      `haberland389_eq_six_mul_brandtModularDegree_forty`:
      universal skew-symmetry & same-star-parity orthogonality of Haberland's intersection pairing,
      and **Ribet–Takahashi / Haberland–Brandt modular-degree duality**
      `haberlandSkewSum389 phi389Minus phi389Plus = 240 = 6 * ∑_{i < 33} brandt389a1Weights i * (brandt389a1Vec i)^2`
      (`6 · 40`, linking `GL_2` modular symbols directly to our definite-quaternion Brandt modular degree `40`).
    - `cuspModeIm389`, `cuspFormIm389`, `cuspFormIm389_summable_and_central_integral`,
      `CuspQ`, `CuspPathModularity389`, `Gamma0PeriodModularity389`,
      `cuspPathModularity389_induces_periodModularity`,
      `gamma0PeriodModularity389_forces_exact_analytic_rankTwo`,
      `manin_modularSymbol_and_exact_analytic_rankTwo_bsd_curve389a1_theorem`:
      unconditional `q`-series summability for all `y > 0` and central Mellin unfolding
      `2 * ∫_{y > 1} cuspFormIm389 y = modularScale389 * foldedCentralL389`, first-principles
      Cauchy–Manin–Merel descent from classical cusp-path integrals (`path_add`, `gamma0_inv`,
      `neg_inv`, `3`-term left `T_2 = -2`) to `4`-term right Merel `T_2 = -2` Manin cocycles, and
      exact analytic rank **`ord_{s=1} Λ_389(s) = 2 = rank E_389(ℚ)`** (`foldedCentralL389 = 0`,
      `completedLambda389 1 = 0`, `completedLambda389Deriv1AtOne = 0`,
      `0 < completedLambda389Deriv2AtOne`).

45. **`ShtukaMultiplicity/HadamardSpectralMultiplicity_candidate.lean`** `[ACTIVE FRONTIER]`
    - `IsLoewnerSpectralBounded`, `loewnerSpectralBounded_of_schur_l1`,
      `loewnerSpectralBounded_gram_and_arakelov_le`,
      `loewnerSpectralBounded_of_partialHadamard_rowOrthogonal`,
      `loewnerSpectralBounded_of_partialHadamard_colOrthogonal`:
      Loewner PSD spectral-dominance Gram bounds (`-deg_Ar(M gᵀ) ≤ -deg_Ar(M) + (r / 2) log Λ`),
      subsumption of `ℓ¹-ℓ^∞` Schur bounds, zero-slack isometric expansion (`gᴴ g = d • 1_L`), and
      the **Compressing Rectangular Partial-Hadamard Theorem** (`g gᴴ = d • 1_{L'} ⟹
      IsLoewnerSpectralBounded g d` via `(d I_L - K)² = d (d I_L - K)`).
    - `cmHadamard2`, `cmWalshHadamard4`, `cmLemniscateFourier4`,
      `cmHadamard2_W4_F4_exact_orthogonality`, `partialHadamardRowSlice`,
      `partialHadamardRowSlice_rowOrthogonal_and_strict_schur_gain`, `gaussianMatrixKronecker`,
      `gaussianMatrixKronecker_rowOrthogonal`, `cmLemniscateFourierTower`,
      `paleyConferenceMatrix`, `paleyConferenceGaussian`,
      `paleyConferenceMatrix_symmetric_orthogonal_and_modQ_nilpotent`:
      native `ℤ[i]` Hadamard gates (`H₂`, Walsh `W₄`, Lemniscatic Cyclic-`4` Fourier `F₄` over
      `μ₄ = {±1, ±i}`), injective rectangular row-slice closure with strict Schur gain
      (`(1 / 2) log d < (1 / 2) log (k L)`), Kronecker product closure, and **Universal
      Paley–Jacobsthal Conference Matrices** `C_{q+1}` (`entries ∈ {-1, 0, 1} ⊂ ℤ`,
      `C_{q+1}ᵀ = C_{q+1}`, `C_{q+1} C_{q+1}ᵀ = q • 1_{q+1}`, `(C_{q+1} mod q)² = 0`) for every
      split CM prime `q ≡ 1 (mod 4)`.
    - `cmMu4`, `cmMu4_orthogonality`, `fermatLegendreBasis`,
      `lemniscateFourier4_balanced_fermat_pSq_dvd`, `base4Digit`,
      `lemniscateFourierTower_base4_delta`,
      `lemniscateFourierTower_primeUniform_bell_mFold_multiplicity`,
      `concrete_partialHadamard_F4_compress_benchmark`:
      `m = 1 → m = 2` balanced Fermat–Legendre `p²` isolation (`(p : ℤ[i])^2 ∣ 4 (y₁^p - y₁)(y₂^p - y₂)`),
      **`F₄^{\otimes L}` base-`4` exact exponent Kronecker-delta isolation** (`(4 : ℤ[i])^L · δ_{j, r}`
      using only `μ₄ ⊂ ℤ[i]`), prime-uniform `m`-fold Artin–Hasse Bell valuation
      `≥ m * u * (W.q - 1)` across all `ℓ ∈ W.primes`, and worked `3 × 4` partial-Hadamard `F₄`
      compression benchmark (`Gram det 26 → 184 ≤ 16 · 26`).
    - `rawShtukaChainEval_loewnerSpectral_and_localToGlobal_modAlpha_bound`,
      `CMSpectralHadamardChainWitness`, `cmRawLocalDetectorChain_to_spectralHadamardChain`,
      `cmSpectralHadamardChain_margin_bound`,
      `polylog_spectralHadamardChain_implies_standalone_betaGRH`,
      `polylog_spectralHadamardChain_implies_standalone_zetaRH`,
      `polylog_spectralHadamardChain_implies_RH_and_betaGRH`,
      `hilbertPolyaFrequency`, `weilExplicitZeroPairing`,
      `criticalLine_iff_weilExplicitZeroPairing_hermitian_psd`,
      `WeilExplicitZetaPositivity`, `WeilExplicitBetaPositivity`, `HilbertPolyaRealFrequencies`,
      `weilExplicitPositivity_and_hilbertPolya_symbiosis_bridge`:
      Loewner spectral-Hadamard raw shtuka chain GRH reducers and the **Weil Explicit-Formula
      Hermitian Positivity & Hilbert–Pólya Symbiosis Bridge**.

46. **`ShtukaMultiplicity/FloorGroupCarrySpanningRank_candidate.lean`** `[ACTIVE FRONTIER]`
    - `kummer_binomial_digitSum_carry_identity`,
      `duLagarias_pascalRowProduct_digitSum_carry_law`,
      `hornerCarryTransfer`, `hornerCarryTransfer_semigroup_and_unitSeed_powers`,
      `unitSeed_colOrthogonalChain_gramDet_eq_qPow_and_shellPrime_blind`:
      exact Kummer binomial carry conservation `(p - 1) v_p(n.choose k) + s_p(n) = s_p(k) + s_p(n - k)`,
      Du–Lagarias Pascal-row digit-sum carry law (`(p - 1) v_p(Ḡ_n) + (n - 1) s_p(n) = 2 ∑_{k < n} s_p(k)`,
      verified on `Ḡ_6 = 162000`, `v_5(Ḡ_6) = 3`), the `(D + 1) × (D + 1)` **Horner–Taylor Carry-Transfer
      Matrix Semigroup** (`T_{b₁, u₁} T_{b₂, u₂} = T_{b₁ b₂, u₁ + b₁ u₂}`) reconstructing
      `((∑_{t < k} u_t b^t)^m)_{m ≤ D}` from the unit seed `e_0` (`‖e_0‖₂ = 1`) via bounded single-digit
      steps, and the **Pure Square-Isometry Shell-Blindness No-Go Theorem** (`Gram det = q^(k r)`,
      `v_p = 0` for all `p ≠ q`).
    - `hyperbolicPairForm2`, `hyperbolicPair_floorGroup_forces_blockDiagonal`,
      `gaussianBlockDiag`, `loewnerSpectralBounded_floorGroup_blockDiag_kroneckerId_and_comp`:
      Hermitian hyperbolic-pair stretch-shrink invariance & **Floor-Group Block-Diagonal Forcing**
      (fixing `(e, f)` individually in `J_X ⊕ H₂` forces `fromBlocks A B C D = fromBlocks A 0 0 1`),
      zero-cost floor-group identity-block stabilization (`gaussianBlockDiag 1_{L_fix} g` preserves
      `IsLoewnerSpectralBounded _ Λ` when `1 ≤ Λ`), Kronecker-identity routing (`1_m ⊗ g` and `g ⊗ 1_m`),
      and multi-split composition closure (`g₂ * g₁` across incompatible coordinate splits).
    - `complex_matrix_gramSchmidt_factorization`,
      `hermitianGram_trace_sq_and_paleyZygmund_rowSlice_extraction`:
      constructive complex Gram–Schmidt factorization (`A = C * U`, `U * Uᴴ = 1_k`, positive prefix Gram
      minors for all `r ≤ k`) and **Hermitian Cauchy–Schwarz / Paley–Zygmund `r`-Row Extraction**
      (`((r - 1 : ℕ) : ℝ) * (Tr(Q²)).re < ((Tr Q).re)^2 ⟹ ∃ injective sel : Fin r → Fin N,
      0 < det(A_sel * A_selᴴ).re`).
    - `rawShtukaChainEval_partialHadamardRowSlice`,
      `concrete_paleyZygmund_unitSeed_F4_pool_benchmark`,
      `CMPaleyZygmundPoolChainWitness`, `CMPaleyZygmundPoolChainWitness.netLoss`,
      `cmPaleyZygmundPoolChain_exists_spectralHadamardChain`,
      `polylog_paleyZygmundPoolChain_implies_standalone_betaGRH`,
      `polylog_paleyZygmundPoolChain_implies_standalone_zetaRH`,
      `polylog_paleyZygmundPoolChain_implies_RH_and_betaGRH`:
      worked unit-seed (`H_seed = 1`, `log H_seed = 0`) `1₄ → 4 × 3` `F₄` pool benchmark
      (`Tr Q = 12, Tr(Q²) = 48, 96 < 144 ⟹ r = 3` unit-seed rows extracted), automatic zero-seed-loss
      extraction `CMPaleyZygmundPoolChainWitness → CMSpectralHadamardChainWitness`, and polylog-loss
      short-seed pool GRH reducers.

47. **`ShtukaMultiplicity/ReblockedPoolModPCodim_candidate.lean`** `[ACTIVE FRONTIER]`
    - `gaussianInt_inert_prime_irreducible`,
      `square_gaussianInt_gramDet_eq_norm_det_and_inert_even_valuation`,
      `gaussianPermMatrix`, `twoStep_floorGroup_reblocked_F4_unitSeed_escape`:
      square `ℤ[i]`-minor CM norm prime dichotomy (`gaussianIntGramDetNat B = |N(det B)|`, forcing
      inert primes `p ≡ 3 (mod 4)` to divide square `ℤ[i]` Gram determinants exclusively to even
      exponents) and **worked 2-step floor-group interleaved `F₄` unit-seed escape (`5 → 4 → 2`,
      `M_pool = 1_5`, `H_seed = 1`, `log H_seed = 0`)** achieving `Tr Q = 26, Tr(Q²) = 356, 356 < 676`
      and unit-seed `2 × 2` Gram determinants `20 = 2² · 5`, `40 = 2³ · 5`, `52 = 2² · 13` (vs. the
      compatible-split `8 → 4 → 3` power-of-`2` trap `G Gᴴ = 16 • 1_3`).
    - `IsModGaussianNatRightInvertible`, `modGaussianNatRightInvertible_closure`,
      `fullIdentityPool_obstruction_of_modGaussianNatRightInvertible`:
      complete mod-`p` right-invertibility closure across partial-Hadamard row-orthogonal slices
      (`gcd(p, d) = 1`), identity/permutation matrices, `gaussianBlockDiag`, `gaussianMatrixKronecker`,
      and multi-step composition, proving the **Full Identity-Pool Surjectivity Obstruction**
      (`1_{L₀} * G_totᵀ` has zero row-uniform `p`-divisibility and full mod-`(α_p, ᾱ_p)` rank `r`,
      so pool-wide prime-shell divisibility requires breaking mod-`p` right-invertibility).
    - `matrixRowSpan_submatrix_finrank_le`, `cmModAlphaRank_partialHadamardRowSlice_le`,
      `cmInertIdeal`, `cmInertIdeal_isMaximal`, `cmInertModPRank`,
      `cmInertModPRank_monotone_and_reduction_divisibility`:
      universal submatrix row-span monotonicity over arbitrary fields and **basis-invariant inert
      `𝔽_{p²} = ℤ[i] / (p)` subspace codimension reduction** (`p ^ (2 * (r - cmInertModPRank hp hp3 M)) ∣
      gaussianIntGramDetNat M` across all inert primes `p ≡ 3 (mod 4)`).
    - `concrete_paleyC6_fourier_codimPool_unitSeed_benchmark`,
      `CMPaleyZygmundCodimPoolChainWitness`, `CMPaleyZygmundCodimPoolChainWitness.netLoss`,
      `cmPaleyZygmundCodimPoolChain_margin_bound`,
      `polylog_paleyZygmundCodimPoolChain_implies_standalone_betaGRH`,
      `polylog_paleyZygmundCodimPoolChain_implies_standalone_zetaRH`,
      `polylog_paleyZygmundCodimPoolChain_implies_RH_and_betaGRH`:
      worked `6 → 6 → 4` Paley-`C₆` + Fourier fractional-slope unit-seed benchmark (`M_pool = 1_6`,
      `H_seed = 1`, `Tr Q = 70, Tr(Q²) = 1300, 3900 < 4900`, **zero** rows divisible by `5`, yet
      `25 ∣ gaussianIntGramDetNat A_sel` across **every** nonsingular `4`-row unit-seed slice —
      per-row `5`-adic slope `1 / 4 ∈ (0, 1)`) and filter-free fractional-slope codimension pool GRH reducers.

48. **`ShtukaMultiplicity/BombieriVinogradovLargeSieveBridge_candidate.lean`** `[ACTIVE FRONTIER]`
    - `mellendijkChebyPsi`, `MellendijkBombieriVinogradov`, `vaughanLambdaLEU`, `vaughanMoebiusLEV`,
      `vaughanLambdaSharp`, `vaughanLambdaFlat`, `vaughan_lambda_decomp`, `mellendijkDelta`,
      `bv_lambdaLEU_bound`, `character_sum_by_conductor`, `card_zmod_sq_eq_unit_le_two_divisors`,
      `sum_psi_sub_theta_AP_le`, `bombieriVinogradov_of_mellendijk_chebyPsi`,
      `exists_boundedPrimeGaps_of_mellendijkBombieriVinogradov`,
      `boundedPrimeClusters_of_mellendijkBombieriVinogradov`:
      integrates the `amellendijk/lean-bombieri-vinogradov` blueprint interface into Lean 4.27 with
      zero placeholders, proving Vaughan's decomposition `Λ = Λ♯ + Λ♭ + Λ≤U`, small-support progression
      discrepancy bound, primitive-conductor character grouping, `#{r : ZMod q | r^2 = u} ≤ 2 d(q)`,
      and the exact `ψ ⟹ θ` bridge `MellendijkBombieriVinogradov → BombieriVinogradovTheorem`.
    - `dirichletCharacter_normSq_apply`, `gaussSum_normSq_eq_of_isPrimitive`, `addExp`,
      `fejer_dirichlet_kernel_le`, `additive_large_sieve_unconditional`,
      `mellendijk_large_sieve_unconditional`:
      **unconditional proof of the Multiplicative Large Sieve Inequality** (`C_LS = 10`, zero
      postulates), proving `Complex.normSq (gaussSum χ ZMod.stdAddChar) = q` for every primitive
      character `χ mod q` (`q ≥ 1`) and pure finite-sum Fejér duality across `1 / Q^2`-spaced Farey
      fractions.
    - `maynard_asymptotic_wTrick_transfer_unclipped`,
      `boundedPrimeClusters_of_primeThetaDistributionLevel_unclipped`, `ElliottHalberstamConjecture`,
      `maynard30Grid`, `maynard30Step`, `maynardBoxRayleigh_exceeds_two_at_55`,
      `boundedPrimeGaps_294_of_theta_gt_200_div_201`, `boundedPrimeGaps_294_of_elliottHalberstam`,
      `maynardBoxRayleighQuotient_lt_dim`, `maynard_twoTuple_parity_barrier_no_go`:
      **unclipped `0 < θ ≤ 1` Maynard–Tao sieve transfer**, explicit `30`-bin simplex certificate
      `M_{55}(F) > 201 / 100 > 2` proving **`ElliottHalberstamConjecture → BoundedPrimeGaps 294`**
      on `admissible55Primes`, universal simplex dimensionality ceiling `M_k(F) ≤ k T < k`, and the
      **`k = 2` Selberg Parity-Barrier No-Go Theorem & `θ = 0.500000000000000000000001` Dichotomy**.

49. **`ShtukaMultiplicity/EquianharmonicThreeIsogenyInfiniteRankTwoBSD_candidate.lean`** `[ACTIVE FRONTIER]`
    - `cmRealComponentSignHom`, `cmDualTwoAdicParityHom`, `biSquareGaussParam`,
      `biSquareLem_ramified_seed_collision_at_one`,
      `lemniscaticBiSquare_twoPrimaryTorsion_and_rank_ge_two`,
      `infinite_lemniscatic_evenSquare_rank_ge_two`:
      ramified `k = 1` seed collision `(1 + i)(1 - i) = 2` on `E_lem^(2)` (`Q₂(1, 1) = -Q₁(1, 1)` and
      `R̂₁(1, 1) = (0, 0)`), **2D Bi-Square Gaussian Norm Rank-`≥ 2` Theorem** on
      `E_lem^(a^4 + b^4) : y^2 = x^3 - (a^4 + b^4) x` (`a^4 + b^4 = N_{ℚ(i)/ℚ}(a^2 + b^2 i)`, `Odd a`,
      `Even b`, `¬ IsSquare d`), and **unconditional infinite sequence of distinct `j = 1728` CM curves
      over `ℚ` of proved rational Mordell–Weil rank `≥ 2`** (`E_lem^(1 + 16 n^4)` across **all `n ≥ 1`**:
      `17, 257, 1297, 4097, …`, plus `97 = 3^4 + 2^4 = N_i(9 + 4 i)`).
    - `equianharmonicTwistCurve`, `equianharmonicTwist_delta_eq`, `equianharmonicTwist_c4_eq`,
      `eisenstein_sqrtNegThree_sextic_collapse`, `equiThreeIsogenyHom`, `equiSexticScaleHom`,
      `equiDualThreeIsogenyHom`, `equiThreeIsogeny_dual_comp_and_ker`:
      general equianharmonic CM sextic twists `E_equi^(D) : y^2 = x^3 + D` (`j = 0`, `Δ = -432 D^2`),
      Eisenstein sextic coboundary collapse `(2ω - 1)^6 = -27` in `HalfQuadInt 1` (parallel to
      `(1 + i)^4 = -4`), and Velu's rational degree-`3` CM isogeny pair `(φ_{3,D}, φ̂_{3,D})` as exact
      `AddMonoidHom`s satisfying `φ̂_{3,D} ∘ φ_{3,D} = [3]`, `φ_{3,D} ∘ φ̂_{3,D} = [3]`, and exact
      rational kernels across all `D ∈ ℚ \ {0}`.
    - `equiThreeTorsionPt`, `equiCubicKummerVal`, `equiCubicKummer_exact_image_and_threeTorsion`,
      `mod9_cubic_selmer_torsor_obstruction`,
      `infinite_equianharmonic_mod9_five_threeIsogeny_selmer_collapse`:
      **exact cubic Kummer kernel theorem** (`P ∈ im φ̂_{3,c^2} ↔ ∃ t ≠ 0, equiCubicKummerVal c P = t^3`
      via explicit preimage `(3(t^2 + t s + s^2), (9/2)(t + s)(t^2 + t s + s^2))`), mod-`9` non-torsion
      cubic torsor obstruction (`A^3 - 2 B^3 = p d^3` and `A^3 - p B^3 = 2 d^3` have no nonzero integer
      solutions when `p % 9 = 5`), and **unconditional infinite `p ≡ 5 (mod 9)` `3`-isogeny Selmer
      collapse `(E_equi^(p^2)(ℚ) ⧸ im φ̂_{3,p^2}) ≃+ ZMod 3`** (`Sha[φ̂_{3,p^2}] = 0` torsor exactness
      across `p ∈ {5, 23, 41, 59, 113, 131, …}`).
    - `infinite_equianharmonic_torsionFree_of_mod5_mod7`,
      `doubleCM_intersection17_and_catalan73_unconditional_rank_ge_two`,
      `infinite_equianharmonic_sextic_taxicab1729_rank_ge_two`:
      **infinite torsion-free equianharmonic progression** (`5 ∤ D ∧ D ≡ 3 mod 7`), **Double-CM
      `d = 17` intersection `(-1, 4) ∈ E_lem^(17)(ℚ) ∩ E_equi^(17)(ℚ)` & Catalan–Eisenstein
      `73 = N_ω(1 - 9ω)` (`3^2 - 2^3 = 1`) unconditional `E(ℚ)_tors = {0}` + `rk_ℤ ≥ 2`**, and
      **infinite Taxicab-`1729` sextic Gaussian×Eisenstein rank-`≥ 2` family
      `E_equi^(1 + (1729 m + 3)^6)` across every `m : ℕ`** (`1 + k^6 = N_i(1 + k i) · N_ω(1 - k^2 ω)`).

50. **`ShtukaMultiplicity/ShtukaDispersionBilinearReduction_candidate.lean`** `[ACTIVE FRONTIER]`
    - `semiprime_pred_mul_shtukaOrdinalf_identities_and_tight_bounds`,
      `rough_composite_eq_semiprime_and_envelope_of_lt_cube`,
      `mertensCompositeOffDiag_typeII_bilinear_decomposition`: exact factorized semiprime gap
      identities, tight pinch `(p + 1) ln(p q) ≤ (p q - 1) f(p q) ≤ (q + 1) ln(p q)` for primes
      `p ≤ q`, exact `Ω = 2` semiprime collapse & `(z + 2) ln m ≤ (m - 1) f(m) ≤ (⌊B / (z + 1)⌋ + 1) ln m`
      below `(z + 1)^3`, and prime-square (`≤ 2 B ln B · V_max`) vs. Type-II distinct-prime
      bilinear decomposition of `mertensCompositeOffDiag`.
    - `selbergTwinWeight_eq_sq_on_zRough_of_le`,
      `elliottHalberstamShtukaDispersion_iff_unweighted_on_R_le_z`,
      `mertens_dispersion_forces_strict_parity_breaking_and_twin_mass`,
      `twinPrimeConjecture_of_rough_semiprime_density_beat`,
      `joint_rough_without_parity_breaking_counterexample_119_121`: rough sieve-blindness
      `selbergTwinWeight lam n = (lam 1)^2` on joint `z`-rough survivors (`R ≤ z`), `R ≤ z`
      unbundling of `ElliottHalberstamShtukaDispersion`, strict `< 1` parity-barrier breaking &
      quantitative twin-mass extraction `≥ (1 / (z + 1)) ∑ ν`, `f(n)`-free semiprime-fraction
      converse reduction of `TwinPrimeConjecture`, and explicit `(119, 121)` witness at `X = 100, z = 6`.
    - `changeLevel_apply_of_minFac_gt`, `sum_one_div_totient_le_cube_log`,
      `zRough_parseval_progression_variance`,
      `zRough_barban_davenport_halberstam_variance_unconditional`,
      `zRough_selectedResidue_L1_progression_bound_unconditional`,
      `roughCompositeShtuka_bdh_variance_unconditional`: **unconditional Barban–Davenport–Halberstam
      `L^2` progression variance up to `Q = z` (`C_LS = 10`, zero postulates)** for arbitrary
      `z`-rough sequences and for the `z`-rough composite shtuka observable `(n - 1) f(n)`.

51. **`ShtukaMultiplicity/FixedFiveSquareFactorial_candidate.lean`** `[ACTIVE FRONTIER]`
    - `FixedFive.shell`, `FixedFive.steps`, `FixedFive.rankSize`, `FixedFive.J`,
      `FixedFive.shell_factorial_exponent`, `FixedFive.J_factorization`,
      `FixedFive.J_dvd_factorial`, `FixedFive.log_J_error`:
      permanent fixed-base `q = 5` (`α_5 = 2 + i`), square-scale `X = n²`, `k = 5^⌊log_5 n⌋`,
      `r = n³` specialization where `k r ≤ n⁴ < p²` truncates Legendre's valuation formula to its
      first quotient `padicValNat p (k r)! = k r / p`, giving exact shell-supported factorial
      divisibility `J_n ∣ (k r)!` and explicit error `|ln J_n / r - k · mass(n²)| ≤ 4 ln(5 n²) / n`.
    - `FixedFive.mass_le_square`, `FixedFive.all_scales_upper`,
      `FixedFive.window`, `FixedFive.pool_iff`:
      square-scale endpoint rounding (`mass N ≤ mass(n²) + 2 ln(5 N) / n` on `n² ≤ N < (n + 1)²`)
      and sharp signed-budget pointwise pool threshold (`∃ P, P.netLoss ≤ b ↔ steps(n) · excess(n) ≤ b`)
      on every positive-excess canonical `q = 5` window (`n ≥ 5`).
    - `FixedFive.SquareBound`, `FixedFive.FactorialBound`, `FixedFive.PoolBound`,
      `FixedFive.squareBound_iff_factorialBound`, `FixedFive.poolBound_iff_squareBound`,
      `FixedFive.poolBound_iff_factorialBound`,
      `FixedFive.squareBound_implies_RH_and_betaGRH`,
      `FixedFive.factorialBound_implies_RH_and_betaGRH`,
      `FixedFive.poolBound_implies_RH_and_betaGRH`:
      formal three-way equivalence **`PoolBound ↔ SquareBound ↔ FactorialBound`** and conditional
      implications to `RiemannHypothesis ∧ IntrinsicBetaCompletedRH`.

52. **`ShtukaMultiplicity/FixedFiveHadamardProjector_candidate.lean`** `[ACTIVE FRONTIER]`
    - `FixedFive.Hadamard.rotation`, `FixedFive.Hadamard.block`,
      `FixedFive.Hadamard.block_gram`, `FixedFive.Hadamard.block_hadamard_eq`,
      `FixedFive.Hadamard.splitMap`, `FixedFive.Hadamard.mergeMap`,
      `FixedFive.Hadamard.split_merge`, `FixedFive.Hadamard.split_intertwines`,
      `FixedFive.Hadamard.split_block`:
      `2 × 2` Gaussian integer blocks `B_j = j I + R` (`B_j B_jᵀ = (j² + 1) I`, attaining Hadamard
      equality individually) and two-channel Walsh–Hadamard conjugate diagonalization
      `S(u) B_j = diag(j + u, j - u) S(u)` over any commutative ring `R` with `u² = -1`
      (`S(u) mergeMap(u) = 2 I`).
    - `FixedFive.Hadamard.phase`, `FixedFive.Hadamard.walsh`, `FixedFive.Hadamard.swap`,
      `FixedFive.Hadamard.switch`, `FixedFive.Hadamard.walsh_identity`,
      `FixedFive.Hadamard.switch_eq`, `FixedFive.Hadamard.switch_gram`,
      `FixedFive.Hadamard.port`, `FixedFive.Hadamard.port_eq`:
      exact orthogonal `2 × 2` integral Frobenius Walsh switch
      `U_d = (1 / 2) H diag(1, χ_4(d)) H` evaluating to `I_2` (`d ≡ 1 mod 4`) or `swap`
      (`d ≡ 3 mod 4`), whose `(0, 0)` port isolates the split residue class.
    - `FixedFive.Hadamard.composite_dvd_filter`, `FixedFive.Hadamard.prime_filter_coprime`,
      `FixedFive.Hadamard.sites`, `FixedFive.Hadamard.weight`, `FixedFive.Hadamard.weight_eq`,
      `FixedFive.Hadamard.weight_idem`, `FixedFive.Hadamard.weight_natural`,
      `FixedFive.Hadamard.weight_tensor`, `FixedFive.Hadamard.project`,
      `FixedFive.Hadamard.project_idem`, `FixedFive.Hadamard.card_project`,
      `FixedFive.Hadamard.card_eq_factorial_part`:
      prime-blind `(X!)²` composite elimination on `{X < d ≤ 5 X : gcd(d, 6) = 1}`, `ZMod d`-linear
      naturality & `⊗ₜ` compatibility, and global idempotent projector `P² = P` on
      `⨁_{X < d ≤ 5 X, (d, 6) = 1} (ℤ / dℤ)^{⌊k n³ / d⌋}` with exact image cardinality **`|im P| = J(n)`**.
    - `FixedFive.Hadamard.Cok`, `FixedFive.Hadamard.card_cok`, `FixedFive.Hadamard.J_le_det`,
      `FixedFive.Hadamard.J_sq_le_column_product`, `FixedFive.Hadamard.PresentationBound`,
      `FixedFive.Hadamard.presentationBound_implies_factorialBound`,
      `FixedFive.Hadamard.presentationBound_implies_RH_and_betaGRH`:
      integral cokernel presentation Hadamard bound `J(n)² ≤ |det A|² ≤ ∏_j ‖A e_j‖₂²` (`im P ⊆ im f`)
      and full reduction `PresentationBound → FactorialBound → RiemannHypothesis ∧ IntrinsicBetaCompletedRH`.

53. **`ShtukaMultiplicity/FixedFiveBalancedPool_candidate.lean`** `[ACTIVE FRONTIER]`
    - `FixedFive.Ratios.rootProduct`, `FixedFive.Ratios.dvd_rootProduct_iff`,
      `FixedFive.Ratios.rootMatrix`, `FixedFive.Ratios.det_rootMatrix`,
      `FixedFive.Reblock.exists_balanced`, `FixedFive.Reblock.exists_packing`,
      `FixedFive.Reblock.exact_presentation`,
      `FixedFive.Reblock.presentationBound_iff_factorialBound`,
      `FixedFive.Reblock.column_product_optimal`:
      greedy least-loaded CRT water-filling (`max D_i ≤ 5 n² min D_j`) and exact `r = n³` diagonal
      presentation attaining the minimum possible Hadamard column product `J(n)²` among all covering
      presentations (`PresentationBound ↔ FactorialBound`).
    - `FixedFive.Reblock.flat_lifts`, `FixedFive.Reblock.trace_padded`,
      `FixedFive.Reblock.full_slope`, `FixedFive.Reblock.digit_channels`,
      `FixedFive.Reblock.universal_chain`, `FixedFive.Reblock.seesaw_chain`:
      flat lifting `E_i ∈ (8 r B, (8 r + 1) B]` yielding strict Paley–Zygmund dispersion and zero
      slope deficit, prime-independent base-`5` `(2 + i)(2 - i) = 5` Gaussian step schedule with
      `∑ (1/2) ln b_i ≤ k ln(5)/2`, and seesaw Gram block recovery.
    - `FixedFive.Reblock.Tight`, `FixedFive.Reblock.tight_pool`,
      `FixedFive.Reblock.tight_pool_loss`, `FixedFive.Reblock.seed_floor`,
      `FixedFive.Reblock.competitive_height`, `FixedFive.Reblock.TightPoolBound`,
      `FixedFive.Reblock.tightPoolBound_iff_factorialBound`,
      `FixedFive.Reblock.tightPoolBound_implies_RH_and_betaGRH`:
      **genuine zero-deficit (`slopeDeficit = 0, spectralExcess = 0`, zero base-`5` rebate) `n³`-rank
      Gaussian pool witness** on every canonical positive-excess window (`n ≥ 5`) with
      `netLoss = k · excess(n) + ln 1000 + 12 ln n`, matching the universal zero-deficit floor
      `H_seed ≥ exp(k · excess(n))` and proving **`TightPoolBound ↔ PresentationBound ↔ FactorialBound`**.

54. **`ShtukaMultiplicity/FixedFiveMultiscale_candidate.lean`** `[ACTIVE FRONTIER]`
    - `FixedFive.Multi.SignedBound`, `FixedFive.Multi.EnergyBound`,
      `FixedFive.Multi.DyadicEnergyBound`, `FixedFive.Multi.signed_of_energy`,
      `FixedFive.Multi.dyadicEnergyBound_iff_energyBound`, `FixedFive.Multi.smooth_mellin`,
      `FixedFive.Multi.smooth_incompatible`, `FixedFive.Multi.offLineZero_forces_signed_prefix`,
      `FixedFive.Multi.signedBound_implies_RH_and_betaGRH`,
      `FixedFive.Multi.prefix_chord`, `FixedFive.Multi.sparseSignedBound_iff_signedBound`:
      signed multiscale shell prefix `S(N) = ∑_{n=1}^N (2 n + 1) excess(n)` permitting cross-shell
      cancellation, Mellin `1 / (w + 1)` smoothing & one-sided Landau off-line zero detection
      (`S(N) ≪_δ N^{1 + δ} ⟹ RH ∧ GRH_β`), and square-prefix chord sufficiency (`N = m²`).
    - `FixedFive.Multi.tentProduct`, `FixedFive.Multi.tentProduct_dvd_factorial`,
      `FixedFive.Multi.tentProductBound_iff_signedBound`, `FixedFive.Multi.splitLCM`,
      `FixedFive.Multi.dvd_splitLCM_iff`, `FixedFive.Multi.detLayers`,
      `FixedFive.Multi.detLayers_dvd_factorial`,
      `FixedFive.Multi.sparseDeterminantBound_iff_signedBound`,
      `FixedFive.Multi.square_layer_test_implies_RH_and_betaGRH`:
      prime-free `2 × 2` Gaussian block-determinant / interval-LCM layer product
      `D(N) = ∏_{j = N + 1}^{5 N} G(⌊5 N (N + 1)² / j⌋)` (`D(N) ∣ (4 N (N + 1)²) !`) and equivalence
      with the pure-integer square-prefix criterion `D(N)² ≤ 5^{5 N ((N + 1)² - 1) + b N²}`.
    - `FixedFive.Multi.clearedCauchy`, `FixedFive.Multi.cauchy_rank`,
      `FixedFive.Multi.clearedCauchy_map_rank`, `FixedFive.Multi.clearedCauchy_mixing_rank_le`,
      `FixedFive.Multi.scalar_seed_cost`, `FixedFive.Multi.clearedCauchy_seed_cost`:
      characteristic-independent Cauchy rank theorems and **row-cleared 1-variable scalar Cauchy
      `𝔽_p`-rank `≤ p` obstruction** forcing `ln H_seed + spectralExcess ≥ (n²/2 - k)(ln 5 / 2)` on
      positive canonical `r = n³` windows (`n ≥ 10`).

55. **`ShtukaMultiplicity/UnconditionalRankTwoBSDPartOneCM17_candidate.lean`** `[ACTIVE FRONTIER]`
    - `theta17_eq_quarter_gaussLattice_tsum`, `theta0_shift_poisson`, `theta1_shift_poisson`,
      `chi17Gauss_dft68_pos`, `theta17_functional_equation`, `summable_plaquetteEllipticH`,
      `foldedCentralL17_eq_plaquetteEllipticH_sum`:
      factorized Gaussian Poisson summation, exact `68 × 68` CRT Gauss sum `W(χ₁₇) = 68 + 68 i`,
      weight-`2` theta functional equation `theta17 (1 / t) = t ^ 2 * theta17 t` for all `t > 0`,
      and compact-interval Mellin + Tannery `O(|mn|⁻³)` dominated-convergence evaluation onto the
      `256`-point `17`-torsion elliptic plaquette sum.
    - `unitSquarePeriodPair`, `unitSquare_weierstrass_symmetries`, `unitSquare_g2_and_e1_ne_zero`,
      `weierXY_lemniscatic_laws`, `weierXY_addition_law`, `plaquetteEllipticH_symmetries`,
      `plaquetteEllipticH_eq_zero_mul_weierX_kernel`:
      Weierstrass `(℘, ℘')` parametrization of `E_lem : Y² = X³ - X` on `(1, i)`, `[i]` / `[1 + i]`
      CM endomorphism laws, chord-addition theorem via pole-cancellation & Liouville's theorem on
      `ℂ / ℤ[i]`, and exact rational identification
      `plaquetteEllipticH ((2 + 2i) z) = plaquetteEllipticH 0 * ((weierX z ^ 2 - 1) / (weierX z ^ 2 + 1))`.
    - `weierX_sq_lem17Quartic_eq_zero`, `unconditional_central_vanishing_cm17`,
      `completedLambda17_entire_and_order_two_at_one`:
      exact `[1 ± 4i]` `17`-torsion quartic splitting (`lem17QuarticPlus`, `lem17QuarticMinus`),
      `256`-point CRT collapse onto `(plaquetteEllipticH 0 / 17) * damerellTorsionSum17 Z_base W_base`,
      **zero-hypothesis central vanishing `foldedCentralL17 = 0` & `completedLambda17 1 = 0`**, and
      **entire complex holomorphicity + exact `iteratedDeriv` vanishing order `= 2 = rk_ℤ E_lem^(17)(ℚ)`
      at `s = 1` (100% unconditional Rank-`2` BSD Part I over `ℚ` on `E_lem^(17)`)**.
    - `lemniscaticTwist17RealPeriod_lt_529_div_200`, `neronTateRegulator17_tight_enclosure`,
      `bsd_partTwo_leading_ratio_between_half_and_two_cm17`,
      `unconditional_rankTwo_bsd_partOne_and_partTwo_enclosure_cm17`:
      Bohr–Mollerup convexity bound `Ω_ℝ(E_lem^(17)) < 529 / 200`, `[4] Q₁, [4] Q₂, [4] (Q₁ + Q₂)`
      regulator enclosure `163 / 100 < Reg_NT < 1933 / 1000`, `15`-box `Mode 1` lower bound
      `260 / 100 < Λ''₁₇(1) / (2 A₁₇)`, **tightened `(1 / 2, 2)` BSD Part II leading-term ratio
      enclosure forcing unique `shaOrder = 1` over all `ℕ`**, and master zero-hypothesis synthesis.

56. **`ShtukaMultiplicity/AlmostPrimeTwinsBombieriVinogradov_candidate.lean`** `[ACTIVE FRONTIER]`
    - `shiftedSelberg1DLambda`, `shiftedSelberg1DLambda_moebius_inversion`,
      `shiftedSelberg1DQuadraticForm_diagonalization`,
      `shiftedSelberg1DPrimeDivForm_diagonalization`, `sum_inv_totientMinusTwo_strip_le`:
      1D shifted-prime Selberg sieve weights `w_R(p + 2) = (∑_{d ∣ (p + 2), gcd(d, W) = 1} λ_d)²`,
      exact `1 / φ₂(u)` quadratic-form diagonalization, `1 / (q - 2)` prime-divisibility quadratic-form
      factorization, and strip reciprocal-totient bound `∑_{R < u ≤ q R} μ²(u) / φ₂(u) ≤ 10 + 18 ln q`.
    - `shiftedSelberg1D_progression_main_and_primeDiv_approx`,
      `almostPrimeTwins_of_primeThetaDistributionLevel`,
      `almostPrimeTwins_P6_of_bombieriVinogradov`,
      `almostPrimeTwins_P6_of_mellendijkBombieriVinogradov`,
      `almostPrimeTwins_P3_of_elliottHalberstam`:
      PNT-free `W`-tricked `1 - ∑_{w < q ≤ z, q ∣ (p + 2)} 1` shifted-prime Richert/Chen engine proving
      infinitely many primes `p` with `(p + 2).minFac > p ^ (2 / 13)` and `primeOmega (p + 2) ≤ 6` under
      `BombieriVinogradovTheorem` / `MellendijkBombieriVinogradov` (and `(p + 2).minFac > p ^ (2 / 7)`,
      `primeOmega (p + 2) ≤ 3` under `ElliottHalberstamConjecture`).
    - `shtukaOrdinalf_ge_log_div_pred`,
      `composite_pred_mul_shtukaOrdinalf_gt_minFac_mul_log`,
      `twoCurve_shtukaGraph_almostPrimeTwin_collapse`:
      strict multiplicative composite separation `(n.minFac : ℝ) * ln n < (n - 1) f(n)` above the prime
      bottom rail `(p - 1) f(p) = ln p`, and the **two-curve shtuka graph `(p, P_6)` dichotomy** where
      infinitely many primes `p` either form a true twin prime on `(p + 1) f(p + 2) = ln(p + 2)` or jump
      strictly above the twin-prime rail by at least `p ^ (2 / 13)` with `2 ≤ Ω(p + 2) ≤ 6`.

57. **`ShtukaMultiplicity/VaughanSiegelWalfiszBombieriVinogradov_candidate.lean`** `[ACTIVE FRONTIER]`
    - `MellendijkUniformPsiBV`, `mellendijkUniformPsiBV_of_mellendijkBombieriVinogradov`,
      `mellendijkUniformPsiBV_iff_bombieriVinogradov`, `mellendijkDelta_dirichletConv_unit`,
      `bv_lambdaSharp_bound`:
      two-way uniform equivalence `MellendijkUniformPsiBV ↔ BombieriVinogradovTheorem` via dyadic Abel
      summation and uniform grid interpolation, plus the **unconditional Type-I Vaughan discrepancy bound**
      `≤ 4 * Q * U * V * Real.log x`.
    - `mellendijkDelta_le_nonprincipal_conductor_sum`, `fejerKernel_grid_properties`,
      `fejer_subarc_fourier_weight_bounds`, `large_sieve_hyperbolic_bilinear_unconditional`,
      `bv_lambdaFlat_large_conductor_bound`:
      **zero-integral discrete Fejér separation proof of the hyperbolic bilinear Large-Sieve inequality**
      (discharging upstream `SmoothExistence` and `LargeSieve_convolution` 100% unconditionally with zero
      assumed inputs) and unconditional large-conductor Type-II Vaughan shell bound.
    - `SiegelWalfiszTheorem`, `bv_lambdaFlat_small_conductor_of_siegelWalfisz`,
      `siegelWalfisz_implies_mellendijkBombieriVinogradov`,
      `siegelWalfisz_implies_mellendijk_and_bombieriVinogradov`,
      `exists_boundedPrimeGaps_of_siegelWalfisz`, `boundedPrimeClusters_of_siegelWalfisz`,
      `almostPrimeTwins_P6_of_siegelWalfisz`, `twoCurve_shtukaGraph_almostPrimeTwin_of_siegelWalfisz`:
      **complete formal deduction `SiegelWalfiszTheorem ⟹ MellendijkBombieriVinogradov ∧ BombieriVinogradovTheorem`**
      (`Challenge.siegel_walfisz ⟹ Challenge.bombieri_vinogradov`), yielding bounded prime gaps, arbitrary
      `r`-prime clusters, and `(p, P_6)` shifted-prime twins on the two-curve shtuka graph from
      `SiegelWalfiszTheorem` alone.

58. **`ShtukaMultiplicity/FixedFiveCenteredLayers_candidate.lean`** `[ACTIVE FRONTIER]`
    - `FixedFive.Multi.cutoffError`, `FixedFive.Multi.centeredLayers`, `FixedFive.Multi.layerFloorLoss`,
      `FixedFive.Multi.layerBias`, `FixedFive.Multi.layer_harmonic_trapezoid`,
      `FixedFive.Multi.layerBias_decomposition`: centered determinant-layer discrepancy
      `∑_{N < j ≤ 5 N} (log G(t_j) - t_j / 2)` and Euler–Maclaurin harmonic trapezoid decomposition.
    - `FixedFive.Multi.splitLCM_log_linear`, `FixedFive.Multi.centeredEstimate_iff_signedEstimate`,
      `FixedFive.Multi.centeredBound_implies_RH_and_betaGRH`: log-free `O(√t)` prime-power `splitLCM`
      bound and `0 ≤ δ` transfer `CenteredEstimate ↔ SignedEstimate` (including endpoint `δ = 0`).
    - `FixedFive.Multi.muR`, `FixedFive.Multi.gcd_gram_eq`, `FixedFive.Multi.count_multiples_error`:
      Smith's Euler-totient diagonalization of the finite GCD quadratic form and interval multiple counting.

59. **`ShtukaMultiplicity/FixedFiveGCDGram_candidate.lean`** `[ACTIVE FRONTIER]`
    - `FixedFive.Multi.bias_trapezoid_lower`, `FixedFive.Multi.layerBias_expansion`,
      `FixedFive.Multi.layerBias_improved`: refined fourth-order deterministic trapezoid bias
      `N² - (278 / 125) N + 2 / 5 ≤ layerBias N` (`278 / 125 = 2.224`, exact linear coefficient
      `(5 / 2) log 5 - 9 / 5 = 2.223594781…` before floor loss).
    - `FixedFive.Multi.gcdEnergy_odd_gap`, `FixedFive.Multi.gcdEnergy_odd_lower_bound`,
      `FixedFive.Multi.gcdEnergy_oddOptimal`, `FixedFive.Multi.oddOptimal_scaled_le`,
      `FixedFive.Multi.small_pairs_abs`, `FixedFive.Multi.centeredLayers_le_gramTail`: **exact odd-support
      GCD Gram minimization** `min_{w_1 = 1, 2 ∣ d ⇒ w_d = 0} ∑_{d, e ≤ z} gcd(d, e) w_d w_e = 1 / H_z`
      via explicit transposed Möbius inversion `oddOptimal`, short-pair `productCut` truncation (`≤ √t`),
      and **unconditional main-term saving**
      `centeredLayers N ≤ layerSum N gramTail - N³ / (1 + 20 log(5 (N + 1)²)) + 320 N²`.
    - `FixedFive.Multi.oddOptimal_absolute_barrier`, `FixedFive.Multi.entrywiseCost_cubic`,
      `FixedFive.Multi.entrywiseCost_not_quadratic`: **certified `N³ / 972` absolute-value obstruction**
      proving signed cancellation across large divisor pairs is essential.
    - `FixedFive.Multi.siftLog_pairs`, `FixedFive.Multi.correctedGram_identity`,
      `FixedFive.Multi.balancedPairWeight`, `FixedFive.Multi.balancedPair_response`,
      `FixedFive.Multi.balancedBand_layers`, `FixedFive.Multi.signedGramBound_iff`,
      `FixedFive.Multi.signedGramBound_implies_RH_and_betaGRH`: **cube-root `y = ⌊t^(1/3)⌋` rough-pair
      decomposition & exact distinct-semiprime algebraic annihilation** (`w_1 = 1, w_d = -1 / (2 d)`:
      response `1` on primes `p`, `0` on distinct semiprimes `p q`, `1 / 2` on prime squares `p²` with
      diagonal bounded by `(1 / 2) √t log 4`), and `SignedGramBound ↔ QuadraticUpper centeredLayers`
      implying `RiemannHypothesis ∧ IntrinsicBetaCompletedRH`.

60. **`ShtukaMultiplicity/KuhnRichertTwoCurveCollapse_candidate.lean`** `[ACTIVE FRONTIER]`
    - `primeOmega_eq_card_primeFactors_of_squarefree`, `squarefree_semiprime_factorization`,
      `shiftedSelberg1DQuadraticForm_upper_le`, `shiftedSelberg1DPrimeDivForm_eq_div_pred_of_gt`,
      `shiftedSelberg1DPrimeDivForm_le_div_pred_mul_quadraticForm`: exact `q > R` Selberg prime-divisor
      coprime factorization (`shiftedSelberg1DPrimeDivForm R W q lam = (1 / (q - 1)) * shiftedSelberg1DQuadraticForm R W lam`),
      allowing the Kuhn–Richert prime cutoff `y` to exceed the Selberg sieve level `R` (`R < y` with
      `y R^2 ≤ X^(θ - ε)`).
    - `abel_decreasing_comparison_Ioc`, `kuhnRichert_abel_telescoping_bound`,
      `divisors_card_le_two_pow_primeOmega`, `shifted_rough_nonSquarefree_sum_le`,
      `shiftedSelberg1D_weighted_primeDiv_approx`,
      `kuhnRichert_squarefree_almostPrimeTwins_of_primeThetaDistributionLevel`: integral-free discrete
      Kuhn–Abel telescoping bound on `(w, y]`, power-saving `z₀`-rough non-squarefree neighbor pruning,
      and parametric Kuhn–Richert squarefree `(p, P_r)` engine.
    - `almostPrimeTwins_squarefree_P4_of_bombieriVinogradov`,
      `almostPrimeTwins_squarefree_P4_of_mellendijkBombieriVinogradov`,
      `almostPrimeTwins_squarefree_P4_of_siegelWalfisz`,
      `twoCurve_shtukaGraph_squarefree_P4_of_siegelWalfisz`,
      `almostPrimeTwins_squarefree_P3_of_theta_five_eighths`: **squarefree `(p, P_4)` shifted-prime twins**
      under `BombieriVinogradovTheorem`, `MellendijkBombieriVinogradov`, and `SiegelWalfiszTheorem` alone,
      plus **squarefree `(p, P_3)` twins** at `θ = 5 / 8`.
    - `almostPrimeTwins_squarefree_P2_of_elliottHalberstam`,
      `strict_semiprime_pred_mul_shtukaOrdinalf_pinch`,
      `strict_twoCurve_shtukaGraph_P2_collapse_of_elliottHalberstam`,
      `twoCurve_shtukaOrdinalf_cutoff_forces_twinPrime`,
      `twinPrimeConjecture_of_elliottHalberstam_and_twoCurve_separator`: **Chen-level squarefree `(p, P_2)`
      and exact two-curve `(n - 1) f(n)` shtuka collapse under `ElliottHalberstamConjecture`** (eliminating
      all `Ω ≥ 3` curves and prime squares so `p + 2` lies exclusively on either the bottom twin-prime
      rail `(p + 1) f(p + 2) = ln(p + 2)` or the distinct-prime semiprime curve
      `(q₁ + 1) ln(p + 2) < (p + 1) f(p + 2) < (q₂ + 1) ln(p + 2)` with `p ^ (1 / 100) < q₁ < q₂`), plus
      the geometric separator-line theorem forcing `TwinPrimePair p` and `TwinPrimeConjecture`.

61. **`ShtukaMultiplicity/FixedFiveGradedConvolution_candidate.lean`** `[ACTIVE FRONTIER]`
    - `FixedFive.Multi.Graded.coeff_prime_axis`, `FixedFive.Multi.Graded.coeff_coprime`,
      `FixedFive.Multi.Graded.grade_support`: divisor-box Dirichlet convolution structure constants,
      Kronecker coprime factorization, and logarithmic derivation identity.
    - `FixedFive.Multi.Graded.gcd_slice_integral`, `FixedFive.Multi.Graded.gcdSlice_eq`,
      `FixedFive.Multi.Graded.sliceEnergy_odd_gap`: Poincaré divisor-reversal GCD contraction and
      exact signed Möbius square-completion gap.
    - `FixedFive.Multi.Graded.logMass_eq`, `FixedFive.Multi.Graded.centeredTrace_iff`,
      `FixedFive.Multi.Graded.nine_fourths_iff_signed`, `FixedFive.Multi.Graded.schoolbookLog_isLittleO`,
      `FixedFive.Multi.Graded.drift_error`, `FixedFive.Multi.Graded.drift_of_floor_mean`: normalized
      divisor-box trace `logMass m = log m`, direct-sum `d^s` (`s ≥ 2`, `s = 9 / 4`) centered equivalence
      `QuadraticUpper (blockLayers (9 / 4)) ↔ SignedGramBound`, schoolbook rank little-`o` gap, and
      exact linear drift `(5 / 2) log 5 - 14 / 5 ≈ 1.223594781…`.

62. **`ShtukaMultiplicity/FixedFiveOverlapInnovations_candidate.lean`** `[ACTIVE FRONTIER]`
    - `FixedFive.Multi.Innovations.cellWeight`, `FixedFive.Multi.Innovations.cellWeight_second_diff`,
      `FixedFive.Multi.Innovations.sample_cells`: exact overlap multiplicity weight `W_n` with constant
      third difference (`W_{n - 1} + W_{n + 1} - 2 W_n = (n + 1)²`) and closed-form divisor-cell variance
      telescoping `cellVariance a N = ∑_{n=1}^{N-1} ((n + 1)² / (W_n W_{n + 1})) S_n²`.
    - `FixedFive.Multi.Innovations.layers_from_cells`,
      `FixedFive.Multi.Innovations.linearRemainder_le`,
      `FixedFive.Multi.Innovations.shtukaMass_eq`: layer-vs.-overlap summation by parts, `O(N)` prime-power
      remainder bound, and shtuka-ordinal divisor-box trace `shtukaMass m = shtukaOrdinalf m`.
    - `FixedFive.Multi.Innovations.chi4LinearTerm_abs_le`,
      `FixedFive.Multi.Innovations.chi4DivisorForm_approx_primeWeightedChi4Theta`,
      `FixedFive.Multi.Innovations.unconditional_primeFree_chi4DivisorForm_implies_betaGRH`:
      **`triLift`-free decoupled `β(s)` (`χ_4`) integer divisor-form reduction** (`|L_{χ_4}(j)| ≤ 2 j (1 + log j)`
      with no pole at `s = 1`, implying `IntrinsicBetaCompletedRH` from `|chi4DivisorForm N| ≤ C_σ N^σ`).

63. **`ShtukaMultiplicity/FixedFiveInnovations_candidate.lean`** `[ACTIVE FRONTIER]`
    - `FixedFive.Innovations.progression_error`, `FixedFive.Innovations.coeff_cost`,
      `FixedFive.Innovations.linear_remainder`: arithmetic-progression `1 (mod 4)` Vaughan bilinear
      remainder engine with explicit divisor-sum Type-I linear cost and `|linearRemainder j| ≤ 2,891,742 j`.
    - `FixedFive.Innovations.block_lower`, `FixedFive.Innovations.variance_psi_iff`,
      `FixedFive.Innovations.variance_form_iff`: uniform lower bound `blockQuad D ≥ 48 / 557` for
      `D ≥ 1,000,000` (refuting positive-semidefinite domination of `triForm` by the odd-divisor GCD block)
      and two-way `L²` equivalences `VarianceBound ↔ MeanSq (psiError j / j) ↔ MeanSq formScore`.

64. **`ShtukaMultiplicity/FixedFiveTensor_candidate.lean`** `[ACTIVE FRONTIER]`
    - `FixedFive.Innovations.Tensor.weightedAtom_divisor_sum`,
      `FixedFive.Innovations.Tensor.determinant_divisor_sum`,
      `FixedFive.Innovations.Tensor.doubleLog_correction`,
      `FixedFive.Innovations.Tensor.doubleLog_eq_iff`: weighted divisor-convolution recovery of
      `shtukaOrdinalf m`, `(i² + 1)` determinant divisor sum, and exact double-logarithm Taylor correction.
    - `FixedFive.Innovations.Tensor.order_binomial`, `FixedFive.Innovations.Tensor.pivot_sum`,
      `FixedFive.Innovations.Tensor.absCorr_lower`, `FixedFive.Innovations.Tensor.schur_eq`,
      `FixedFive.Innovations.Tensor.joined_exact`, `FixedFive.Innovations.Tensor.joined_fourth`:
      **exact two-scale `1`-row Schur-complement elimination of all auxiliary `triLift` coordinates** onto
      the fourth-root ordinary odd Möbius core `d ≤ ⌊√j⌋` (`13` nonzero coordinates at `j = 1024`).
    - `FixedFive.Innovations.Tensor.schur_corner`, `FixedFive.Innovations.Tensor.joined_block`,
      `FixedFive.Innovations.Tensor.width_ge`, `FixedFive.Innovations.Tensor.corner_budget`,
      `FixedFive.Innovations.Tensor.variance_joined_iff`,
      `FixedFive.Innovations.Tensor.variance_trimmed_iff`,
      `FixedFive.Innovations.Tensor.joined_meanSq_implies_RH_and_betaGRH`,
      `FixedFive.Innovations.Tensor.trimmed_meanSq_implies_RH_and_betaGRH`: **top-quarter single-cofactor
      collapse, unconditional `512 H` growing-corner deletion** (`width X D ≥ ⌊D^(1 / 4)⌋`), and end-to-end
      `VarianceBound ↔ MeanSq trimmedScore ⟹ RiemannHypothesis ∧ IntrinsicBetaCompletedRH`.

65. **`ShtukaMultiplicity/RankTwoBSDCM17Spec_candidate.lean`** `[ACTIVE FRONTIER — PURE-MATHLIB SPEC]`
    - `RankTwoBSDCM17Vetting.E17`, `E17AffineFp`, `traceApE17`, `IsHasseWeilDirichletCoeffsE17`,
      `IsCompletedHasseWeilLE17`, `textbookNaiveLogHeight`, `IsNeronTateHeightE17`,
      `neronTatePairingSpec`, `neronTateRegulatorSpec`, `realPeriodIntegralE17`: standalone `260`-line
      **pure-`Mathlib` Palomar / `Comparator` community-vetting specification** (`0` internal project
      imports) for $E_{17} : y^2 = x^3 - 17 x$ over $\mathbb{Q}$.
    - `hasseWeilDirichletCoeffsE17_unique`, `completedHasseWeilLE17_unique`, `neronTateHeightE17_unique`,
      `RankTwoBSDPartOneAndEnclosuresCM17`: built-in pure-`Mathlib` uniqueness audits (Euler-product
      recursion, complex Identity Theorem on $\mathbb{C}$, and Tate height limit uniqueness) plus the
      target Rank-`2` BSD Part I & `(1 / 2, 2)` Part II ratio-enclosure proposition.

66. **`ShtukaMultiplicity/RankTwoBSDCM17VettingBridge_candidate.lean`** `[ACTIVE FRONTIER]`
    - `E17_eq_lemniscaticTwist17`, `isNeronTateHeightE17_neronTateHeight17`,
      `realPeriodIntegralE17_eq_lemniscaticTwist17RealPeriod`,
      `isCompletedHasseWeilLE17_completedLambda17`, `isHasseWeilDirichletCoeffsE17_heckeCoeff17`:
      first-principles textbook equivalence proofs equating internal shtuka/Hecke invariants to
      Tate's naive-height limit, the two-component real elliptic integral over $(-\sqrt{17}, 0)$ and
      $(\sqrt{17}, \infty)$, the unfolded Mellin–Dirichlet series $(\sqrt{9248} / (2 \pi))^s \Gamma(s) \sum_{n \ge 1} a_n n^{-s}$
      for $\operatorname{Re}(s) > 2$, and all-primes Deuring Frobenius traces & Hasse–Weil Euler recurrences.
    - `RankTwoBSDCM17Vetting.rankTwo_bsd_cm17_vetted`: zero-hypothesis master proof of
      `RankTwoBSDPartOneAndEnclosuresCM17` (`[propext, Classical.choice, Quot.sound]` only).

67. **`ShtukaMultiplicity/KroneckerKoenigsRamanujanRankThree82_candidate.lean`** `[ACTIVE FRONTIER]`
    - `koenigsPolyObs`, `koenigsDFTMode`, `koenigs_koopman_orbit_and_exact_dft_extraction`,
      `shtukaPrimeWeightReal`, `lemniscate_padic_koenigs_shtuka_radius_synchronicity`: Koenigs–Koopman
      eigenmode diagonalization $\varphi(f(z)) = \lambda \varphi(z)$, zero-error $N$-point Cauchy–DFT
      extraction ($k < m \le N$) & exact $2 N$-mode aliasing $c_k + c_{k + N} r^N$, `[i]`-linearization
      $(i w)^{4 m + 1} = i w^{4 m + 1}$ of Gauss's lemniscatic formal-group logarithm $\operatorname{arcsl}$,
      and exact archimedean / $p$-adic Koenigs radius synchronicity $e^{-w_p} = p^{-1 / (p - 1)}$
      ($w_p p^{-1 / (p - 1)} = \operatorname{sl}^2(\zeta_p / 2)$).
    - `gaussToZMod82Hom`, `gaussianQuotient82_equiv_and_clNeg328_forms`, `ramanujanG82`,
      `ramanujanClassInvariant82_identities`, `kronecker_ramanujan_lambert_logEta_identity`,
      `kronecker_koenigs_doubling_eliminates_offset`: Gaussian factorization $(1 + 9 i)(1 - 9 i) = 82$,
      $(\mathbb{Z}[i] \mathbin{/} (1 + 9 i)) \simeq_{+\ast} \mathbb{Z} / 82 \mathbb{Z}$, cyclic order-$4$
      reduced form table of $\mathrm{Cl}(-328) \cong \mathbb{Z} / 4 \mathbb{Z}$, Ramanujan's exact radical &
      palindromic octic identities for $g_{82} = \frac{1}{2}\bigl(\sqrt{\frac{13 + \sqrt{41}}{2}} + \sqrt{\frac{5 + \sqrt{41}}{2}}\bigr)$
      ($g_{82}^2 + g_{82}^{-2} = \frac{9 + \sqrt{41}}{2}$, $g_{82}^8 - 9 g_{82}^6 + 12 g_{82}^4 - 9 g_{82}^2 + 1 = 0$),
      double-series Kronecker–Ramanujan Lambert / $\log |\eta|$ collapse $\sum_{m \ge 1} \frac{q^m / m}{1 - q^m} = -\sum_{j \ge 1} \ln(1 - q^j)$,
      and $O(4^{-n})$ Koenigs doubling elimination of $O(1)$ Kronecker discriminant offsets.
    - `single_odd_prime_weakMordellWeil_le_eight_and_E83_rank_zero`,
      `kummer82_exactness_and_full_selmer_surjectivity`,
      `lemniscaticTwist82_torsion_eq_twoTorsion`,
      `weakMordellWeil82_equiv_and_rational_rank_three`: universal single-odd-prime ceiling
      $\#(E_p(\mathbb{Q}) / 2 E_p(\mathbb{Q})) \le 8$ ($\operatorname{rk}_{\mathbb{Z}} E_p(\mathbb{Q}) \le 2$
      for every odd prime $p$) & rank-$0$ collapse $E_{83}(\mathbb{Q}) \simeq_+ \mathbb{Z} / 2 \mathbb{Z}$,
      unconditional $8 \times 4$ `2`-isogeny Selmer surjectivity ($\mathrm{Sha}(E_{82}/\mathbb{Q})[2^\infty] = 0$),
      $E_{82}(\mathbb{Q})_{\mathrm{tors}} = \{0, T_0\} \simeq_+ \mathbb{Z} / 2 \mathbb{Z}$,
      $(E_{82}(\mathbb{Q}) \mathbin{/} 2 E_{82}(\mathbb{Q})) \simeq_+ (\mathbb{Z} / 2 \mathbb{Z})^4$ ($\# = 16 = 2^{1 + 3}$),
      and **`LinearIndependent ℤ ![Q₁, Q₂, Q₃]` (`r = 3`)** on $Q_1 = (-1, 9)$, $Q_2 = (-8, 12)$, $Q_3 = (-9, 3)$
      on our first Rank-`3` curve $E_{82} : y^2 = x^3 - 82 x$.
    - `odd_functional_equation_forces_val_and_deriv2_zero_and_order_three`,
      `twoCurve_parallax_chi3_isolates_rankThree_E82`: automatic odd-parity zeros $\Lambda(1) = \Lambda''(1) = 0$
      under $\Lambda(2 - s) = -\Lambda(s)$, inertness of $2$ and $41$ in $\mathbb{Q}(\sqrt{-3})$ flipping
      $W(E_{82}) = -1$ ($N = 2^8 \cdot 41^2 = 430{,}336$) to $W(E_{82} \otimes \chi_{-3}) = +1$
      ($E_{738} : Y^2 = X^3 - 738 X$, $\Omega_{\mathbb{R}}(738) = \Omega_{\mathbb{R}}(82) / \sqrt{3}$), and
      Rank-`3` base-change Taylor isolation.

68. **`ShtukaMultiplicity/KoenigsArtinHasseGrossZagierRankThreeBSD_candidate.lean`** `[ACTIVE FRONTIER]`
    - `lambertTree_koenigsQuadAccel_collapse_and_schroeder`,
      `koenigsSpectrum_truncated_koopman_intertwining`: Lambert `W` Koenigs quadratic accelerator
      `a = f''(p) / (2 λ (1 - λ)) = 1 / (2 (1 - λ))` (`prepare`), `O(ζ³)` Schröder residual cancellation,
      and truncated Koenigs–Koopman polynomial observable intertwining
      `(g ∘ F^{∘ n})(ψ(X)) ≡ (g ∘ ψ)(λ^n X) (mod X^N)` (`evalG`).
    - `artinHasse_poincareKoenigs_pIntegral_and_exp_k5_obstruction`: Dieudonné–Dwork `p`-integrality of
      the Artin–Hasse Poincaré–Koenigs linearizer `ψ̃_{p, K}` on the full open unit disc `|w|_p < 1` for
      all contracting multipliers `λ ∈ p ℤ_{(p)}` vs. the unlifted `exp` `k = p = 5` denominator wall
      (`b₅ = 313 / 4285440 ∉ ℤ_{(5)}` cured to `4385 / 11142144 ∈ ℤ_{(5)}`).
    - `frobPowerSum_prime_pow_sub_dvd`,
      `ellipticArtinHasse_pIntegrality_supersingular_and_E82_benchmark`: universal Hasse–Weil Witt–Dwork
      `p^k` ghost congruence `p^k ∣ (t_{p^k}(a, p) - t_{p^(k - 1)}(a, p))` across all primes `p ≥ 2`,
      `a ∈ ℤ`, and `k ≥ 1`, Witt-product `p`-integrality of plethystic elliptic Artin–Hasse Lambert `W`
      trees `T_{a, p, N}(z) ≡ z E_{a, p}(T_{a, p, N}(z)) (mod z^(N + 1))`, supersingular collapse at
      `a = 0`, and `E₈₂` (`p = 5, a₅ = -4, t₅ = 76`) `n = 6` tree denominator cure
      (`-55296 / 5 ∉ ℤ_{(5)}` lifted to `-11044 ∈ ℤ`).
    - `lemFormalKoenigs82_hondaDwork_p5_cancellation`,
      `lemHondaDwork_prime_integral_iff_gauss_binomial_trace`,
      `heegnerDisc23_splits_badPrimes82_and_rankThree_descent`,
      `grossZagier_koenigs_odd_functionalEq_forces_order_three`: Honda–Dwork formal-group Koenigs
      cancellation on `E₈₂` (`-164 / 5 → -32` at `k = 5`, `280902164395776 / 25 → 11236086575805` at
      `k = 25`), universal `p ≡ 1 (mod 4)` equivalence between Honda–Dwork `k = p` `p`-integrality and
      Gauss's binomial / Cayley-tree trace congruence, Gross–Zagier Heegner `D = 23` (`ℚ(√-23)`)
      splitting at both bad primes `2` and `41` of `N(E₈₂) = 2^8 · 41^2 = 430336` & minus-eigenspace twist
      `E₈₂^(-23) : y² = x³ - 43378 x` period scaling `Ω_ℝ(43378) = Ω_ℝ(82) / √23`, and formal-group
      Koenigs torsion annihilation forcing `ĥ(P_K) = 0 ⟹ Λ'(1) = 0` alongside `Λ(1) = Λ''(1) = 0`.

69. **`ShtukaMultiplicity/UnconditionalRankThreeMordellWeilRegulator82_candidate.lean`** `[ACTIVE FRONTIER]`
    - `lemniscaticTwist82_discriminant_and_globally_minimal`, `quadHeight82`,
      `quadHeight82_torsion_shift_div`, `quadHeight82_distinct_parallelogram_sandwich`,
      `quadHeight82_duplication_sandwich`, `lemniscaticTwist82_all_points_mem_genSubgroup`:
      global minimality of $E_{82} : y^2 = x^3 - 82 x$ over $\mathbb{Z}$ ($\Delta = 35{,}287{,}552 = 2^9 \cdot 41^3$,
      $v_p(\Delta) < 12$ for all primes $p$), `41`-adic torsion contraction $41 S_E(T_0 + P) \le 2 S_E(P) < S_E(P)$,
      universal CM $2$-point parallelogram upper bound $S_E(P + R) S_E(P - R) \le 2 S_E(P)^2 S_E(R)^2$ &
      Bézout resultant lower bound (`17643776 = 32 · 82³`), sharp `41`-unramified duplication lower bound
      $S_E(Q)^4 \le 16 S_E(2 Q)$ ($g \mid 4$ via $82 \equiv 2 \pmod 4$), and **zero-box infinite descent**
      ($16 \cdot 13699 = 219{,}184 < 551{,}368 = 82^3 \le S_E(P)^3$, proving $E_{82}(\mathbb{Q}) = \langle T_0, Q_1, Q_2, Q_3 \rangle$
      with zero finite-box search).
    - `lemniscaticTwist82_unconditional_mordellWeil_equiv`,
      `dualLemniscaticTwist82_unconditional_mordellWeil_equiv`,
      `quarticTwoCovering82_all_globally_solvable`: **unconditional full Rank-`3` Mordell–Weil group
      isomorphisms** $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}^3 \simeq_+ E_{82}(\mathbb{Q})$ (`satIndex = 1`
      on $T_0 = (0,0)$, $Q_1 = (-1,9)$, $Q_2 = (-8,12)$, $Q_3 = (-9,3)$) and
      $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}^3 \simeq_+ \widehat{E}_{82}(\mathbb{Q})$ (`dualSatIndex = 1`
      on $\widehat{T}_0 = (0,0)$, $\widehat{R}_1 = (8,56)$, $\widehat{R}_2 = (81,747)$, $\widehat{R}_3 = (9/4, 219/8)$)
      with zero finite-generation hypothesis, plus explicit global integer solutions across all $8 + 4 = 12$
      Selmer quartic $2$-coverings.
    - `neronTateHeight82`, `neronTateHeight82_basic_and_textbook_limit`, `neronTateHeight82_parallelogram`,
      `neronTatePairing82`, `neronTateHeight82_quadratic_bilinear_and_gram3`: Tate's canonical height limit,
      exact textbook naive logarithmic height limit match (`textbookNaiveLogHeight82`), Tate's parallelogram
      law $\hat{h}(P + R) + \hat{h}(P - R) = 2\hat{h}(P) + 2\hat{h}(R)$, symmetric $\mathbb{Z}$-bilinear
      height pairing, and exact $3 \times 3$ Gram quadratic form expansion.
    - `neronTateRegulator82`, `neronTateHeight82_heightGap_faithfulness_and_regulator_bounds`,
      `lemniscaticTwist82RealPeriod`, `realPeriodIntegralE82`,
      `realPeriodIntegralE82_eq_and_bsd_volume_enclosure`: `[4] P` binary-power log enclosures and strict
      Gershgorin diagonal dominance (`> 101 / 100` in all $3$ rows), **strict non-torsion height discreteness
      gap $1 < \hat{h}(P)$ for all $P \in E_{82}(\mathbb{Q}) \setminus \{0, T_0\}$** ($\hat{h}(P) = 0 \iff P \in \{0, T_0\}$),
      **certified $3 \times 3$ BSD regulator enclosure $19 / 2 < \operatorname{Reg}_{\mathrm{NT}}(E_{82}) < 107 / 10$**
      ($9.5 < 10.207744 < 10.7$), improper two-component real elliptic integral evaluation
      $\int_{-\sqrt{82}}^0 \frac{dx}{\sqrt{x^3 - 82 x}} + \int_{\sqrt{82}}^\infty \frac{dx}{\sqrt{x^3 - 82 x}} = \frac{\Gamma(1/4)^2}{82^{1/4}\sqrt{2\pi}}$,
      $337 / 200 < \Omega_{\mathbb{R}}(E_{82}) < 179 / 100$, and **$16 < \Omega_{\mathbb{R}}(E_{82}) \cdot \operatorname{Reg}_{\mathrm{NT}}(E_{82}) < 96 / 5$**
      ($16 < 17.789135 < 19.2$).

70. **`ShtukaMultiplicity/ChenMobiusSwitchingEndgame_candidate.lean`** `[ACTIVE FRONTIER]`
    - `mobius_dichotomy_on_squarefree_P2`, `shtukaOrdinalf_mobius_locking_on_squarefree_P2`,
      `weighted_chenMobius_iff_twinPrime_and_shtukaSeparator_bridge`,
      `twinPrimeConjecture_of_elliottHalberstam_and_chenMobius_constraint`: exact Möbius binary switch on
      squarefree `P_2`, two-sided locking of `(p + 1) f(p + 2) / ln(p + 2)` to `(1 + μ(p + 2)) / 2`,
      **exact logical equivalence** between Chen–Möbius cancellation $\sum_{p \in S} W_p \mu(p + 2) < \sum_{p \in S} W_p$
      and `TwinPrimePair p`, quantitative twin-prime mass extraction from any average shtuka separator bound,
      and deduction of `TwinPrimeConjecture` from `ElliottHalberstamConjecture` + eventual $\mu(p + 2) < 1$
      on rough squarefree $P_2$.
    - `semiprimeImpostorSet`, `ternaryGoldbach_semiprimeImpostor_certificate`,
      `ternaryGoldbach_scaled_semiprimeImpostor_infinite`: unconditional **Ternary Goldbach Pure-Semiprime
      Parity-Impostor Obstruction** covering every odd integer $N \in [81, 141]$ ($31$ consecutive odd targets)
      by ternary sums $s_1 + s_2 + s_3$ of pure odd squarefree semiprimes ($\Omega(s) = 2$, $\mu(s) = +1$,
      zero primes, $4 \ln s < (s - 1) f(s)$), plus infinite $p \mapsto 3 p$ ($p > 3$) semiprime scaling.
    - `chen_buchstab_mobius_P2_lower_bound`, `rosserSublists`, `rosserSublists_support_le`,
      `rosserSublists_map_prod_nodup`, `rosserListSieveSum_lower_and_upper_bounds`,
      `rosserListMainTerm_deficit_and_excess_identities`: Chen's exact Buchstab–Möbius $P_2$ switching
      inequality on $z$-rough squarefree $n < y^3$, combinatorial degree-$B$ Rosser linear lower/upper sieves
      supported on $d \le D$ (removing the $R^2 \le D$ squaring loss of 1D Selberg), and exact finite
      Buchstab–Rosser deficit/excess identities canceling Euler's constant algebraically.
    - `mertens_first_theorem_twoSided`, `rosserPrimeDensity_filter_le_ratio_and_pos`,
      `richertCappedP3Weight`, `almostPrimeTwins_squarefree_P3_of_bombieriVinogradov`,
      `almostPrimeTwins_squarefree_P3_of_mellendijkBombieriVinogradov`,
      `almostPrimeTwins_squarefree_P3_of_siegelWalfisz`,
      `twoCurve_shtukaGraph_squarefree_P3_of_siegelWalfisz`: elementary Mertens' First Theorem
      $\ln N - 9 \le \sum_{p \le N} \frac{\ln p}{p} \le \ln N + \ln 4$, Abel reciprocal-prime ratio bounds,
      Richert's capped piecewise linear $P_3$ weight $w(q) = \max(0, \min(1/2, \frac{33}{25}(\frac{11}{25} - \frac{\ln q}{\ln X})))$,
      and Cauchy–Schwarz-free injective $W = 30$ Bombieri–Vinogradov transfer **upgrading
      `BombieriVinogradovTheorem`, `MellendijkBombieriVinogradov`, and `SiegelWalfiszTheorem` (`θ = 1 / 2`
      alone, zero `θ > 1 / 2` hypotheses) from `(p, P_4)` all the way to squarefree `(p, P_3)`** with
      $(p + 2).\mathrm{minFac} > p^{1/20}$.
    - `zmodFourierSum`, `zmodShiftCorr`, `natToZModSeq`, `zmodStdAddChar_conj_and_orthogonality`,
      `circleMethod_binary_shift_correlation_and_parseval`,
      `circleMethod_almostAll_evenShifts_exceptional_bound`,
      `circleMethod_ternary_goldbach_positivity_of_minorArc_sup`,
      `chen_mobius_rosser_fourier_twoCurve_endgame`: discrete `ZMod M` circle-method shift-correlation,
      $L^2$ energy conservation, centered minor-arc Parseval shift-variance, Chebyshev–Parseval almost-all
      even-shift ($2 k \le X$) exceptional-set bound + $1 \notin \mathrm{Exc} \implies \mathrm{TwinPrimeConjecture}$,
      pointwise ternary $L^\infty \times L^2$ minor-arc positivity, and the unified master endgame synthesis.

71. **`ShtukaMultiplicity/ShtukaAdelicCalculusJensenHierarchy_candidate.lean`** `[ACTIVE FRONTIER]`
    - `shtukaBernoulliPsi`, `shtukaBernoulliPsi_tangent_ineq`,
      `shtukaOrdinalf_jensen_multiplicity_hierarchy`, `shtukaOrdinalf_semiprime_and_P3_jensen_floors`,
      `shtukaOrdinalf_roughnessFree_sqrt_mobius_locking`,
      `weighted_roughnessFree_sqrt_shtukaSeparator_bridge`, `shtukaHeightShare_convex_envelope`,
      `twoCurve_shtukaGraph_jensen_P3_of_siegelWalfisz`: strict convexity of $\psi(t) = t / (e^t - 1)$ on
      $(0, \infty)$, universal **roughness-free Jensen–Bernoulli multiplicity hierarchy**
      $\left(\sum_{j=0}^{r-1} n^{j/r}\right) \ln n \le (n - 1) f(n)$ ($r = \Omega(n)$, equality **if and only
      if** $n = p^r$ is a pure prime power), roughness-free $\sqrt{p + 2}$ two-sided Möbius locking on
      squarefree $P_2$, convex height-share envelope $\ln n / f(n) = \sum_{p \mid n} \lambda_p (p - 1)$, and
      Jensen-stratified level-$1/2$ $(p, P_3)$ shtuka graph branches.
    - `exp_shtukaOrdinalf_pow_nat_and_isAlgebraic`, `shtukaOrdinalf_eq_iff`, `shtukaPulledMetric`,
      `shtukaPulledMetric_laws`, `shtukaOrdinalf_primePow_dense_Ici_zero`: radical algebraicity
      $(e^{f(n)})^{\prod_{p \mid n}(p - 1)} \in \mathbb{N}_{\ge 1}$ (`IsAlgebraic ℚ (Real.exp (shtukaOrdinalf n))`),
      exact injectivity $f(m) = f(n) \iff m = n$ on $\mathbb{N}_{\ge 1}$, multiplicative-translation-invariant
      metric $d_f(a m, a n) = d_f(m, n)$, and constructive prime-power density $\{f(p^k)\}$ across $[0, \infty)$.
    - `adelicShtukaF`, `adelicShtukaF_hom_and_special_values`, `placeCancelH`,
      `placeCancelH_annihilation_and_semiprime_signFlip`, `shtukaMangoldt`,
      `adelicShtukaF_mangoldt_and_moebius_inversion`, `basePDigitSum`, `intBuiumDeriv`,
      `factorial_checkpoint_ftc_and_strict_deficit`: complex adelic family $F_s : \mathbb{Q} \to \mathbb{C}$
      ($F_0(x) = \ln |x|$ for $x \ne 0$, $F_1(n) = f(n)$), place-$r$ annihilation $H_{r,s}(r x) = H_{r,s}(x)$,
      semiprime opposite-sign flip $\operatorname{Re} H_{q_2,0}(q_1 q_2) < 0 < \operatorname{Re} H_{q_1,0}(q_1 q_2)$
      ($q_1 < q_2$), Shtuka–Mangoldt Möbius inversion, base-$p$ digit-carry 1st/2nd differences & two-step twin
      carry law, universal Buium jet valuation lowering $v_p(|\delta_p(n)|) = v_p(n) - 1$ ($p \mid n$), and the
      Factorial Checkpoint FTC with strict universal deficit $\sum_{n=1}^X f(n) < C(1) X$ ($X \ge 1$).
    - `adelicMeanC`, `adelicMeanC_one_and_factorial_tendsto`,
      `adelicMeanC_re_gt_seven_hundredths_of_re_ge_three_quarters`: complex limiting factorial mean
      $C(s) = \sum_p \frac{\ln p}{(p - 1)^{s+1}}$ ($C(1) = C_{\mathrm{div}} \approx 1.2269688$), convergence
      $F_s(N!)/N \to C(s)$ across $\operatorname{Re} s > 0$, trigonometric $\{3, 5\}$ pair minorant, and
      **zero-free half-plane $\operatorname{Re} C(s) > 7 / 100$ ($C(s) \ne 0$) across $\operatorname{Re} s \ge 3 / 4$**.

72. **`ShtukaMultiplicity/ChenTwoCurveCollapseSiegelWalfisz_candidate.lean`** `[ACTIVE FRONTIER]`
    - `logRat3`, `log_le_logRat3`, `mertens_stieltjes_increasing_Ioc_le`,
      `mertens_stieltjes_decreasing_Ioc_le`, `rosserErrAtDepth_div_acc_eq`,
      `rosserErrAtDepth_B3_eq_zero_of_pow_le`, `rosser_B3_mainTerm_surplus_bounds`: MVT fifth-order rational
      logarithm majorant, universal 1D monotone $C^1$ Riemann–Stieltjes Mertens prime-sum bounds, and degree-$3$
      combinatorial Rosser linear sieve main-term propagation ($m = 0 \to 5$ plus geometric $(64/100)^k$
      tail contraction) certifying $\ge +3/1000$ positive net main-term surplus at
      $D = \lfloor X^{4997/10000} \rfloor$, $z = \lfloor X^{9/100} \rfloor$,
      $z_{\mathrm{sw}} = \lfloor X^{1665/10000} \rfloor$.
    - `isChenTriple`, `f_chen`, `chenCRTUnit`, `chen_crt_progression_delta_eq`,
      `chen_bad_coprime_strip_sum_le`, `chen_large_conductor_bilinear_le`,
      `chen_small_conductor_bv_sum_le`, `chen_conductor_divisor_sum_le`,
      `chen_switched_sieve_progression_upper_bound`: CRT progression switching modulo $W d$, non-coprime triple
      stripping, unconditional Type-II prime $\times$ semiprime hyperbolic large-sieve bound for conductors
      $c > D_0 = \lfloor (1 + \ln K_2)^9 \rfloor$, and small-conductor `mellendijkUniformPsiBV` bound at
      $A = 35$ from `BombieriVinogradovTheorem` alone ($\theta = 1 / 2$).
    - `rosserPrimeDensity_upper_ratio_le`, `chen_T_all_48panel_upper_bound`,
      `chen_P2_injective_wTrick_lower_transfer`: upper Mertens product ratio $V(L_{\mathrm{sw}}) / V(L)$,
      $48$-panel PNT Chen triple-count majorant $|\mathcal{T}_{\mathrm{all}}| \le \frac{3092}{10000} \frac{K_2}{\ln X}$,
      and Cauchy–Schwarz-free injective $W$-trick lower transfer.
    - `almostPrimeTwins_squarefree_P2_of_bombieriVinogradov`,
      `almostPrimeTwins_squarefree_P2_of_mellendijkBombieriVinogradov`,
      `almostPrimeTwins_squarefree_P2_of_siegelWalfisz`,
      `strict_twoCurve_shtukaGraph_P2_collapse_of_siegelWalfisz`,
      `twinPrimeConjecture_of_siegelWalfisz_and_twoCurve_separator`,
      `twinPrimeConjecture_of_siegelWalfisz_and_chenMobius_constraint`: **Chen's full squarefree $(p, P_2)$
      theorem and strict $\sqrt{p + 2}$-separated two-curve $(n - 1) f(n)$ shtuka graph collapse under
      `BombieriVinogradovTheorem`, `MellendijkBombieriVinogradov`, and `SiegelWalfiszTheorem` alone
      ($\theta = 1 / 2$, zero $\theta > 1 / 2$ hypotheses)** with $(p + 2).\mathrm{minFac} > p^{1/12}$, plus
      the upgraded level-$1/2$ deductions of `TwinPrimeConjecture` eliminating `ElliottHalberstamConjecture`.

73. **`ShtukaMultiplicity/IntrinsicShtukaFrontierBridge_candidate.lean`** `[ACTIVE FRONTIER]`
    - `intrinsic_shtuka_lambdaRing_frontier_summary`,
      `canonical_shtuka_routes_and_decoupled_rh_summary`,
      `assembled_cm_shtuka_multiplicity_summary`,
      `frobenius_shell_arakelov_unconditional_input1_summary`,
      `arakelov_submodular_carry_and_hall_unfolding_summary`,
      `rank_two_parallax_shtuka_bsd_summary`,
      `biquadratic_buiumJet_analyticTaylor_bsd_summary`,
      `buium_logCharacter_rankTwo_benchmarks_bsd_summary`,
      `jacquetLanglands_kleinFour_brandt_bsd_summary`,
      `goodReduction_formalGroup_unconditional_rankTwo_bsd_summary`,
      `twoIsogeny_selmer_weakMordellWeil_exactRankTwo_bsd_summary`,
      `unconditional_rankTwo_mordellWeil_and_bsd_ledger_summary`,
      `shtuka_twinPrimes_martingale_gaussianZoo_summary`,
      `shtuka_mertens_selberg_dispersion_twinPrimes_summary`,
      `filtered_shtuka_degree_covolume_and_carry_dominance_summary`,
      `unconditional_shtuka_selberg_and_maynard_resolvent_summary`,
      `seesaw_reblocking_clifford_and_cosetCut_chain_summary`,
      `parametric_cmSelmer_and_full_mordellWeil_rankTwo_bsd_summary`,
      `artinHasse_crossPrime_tree_and_shtuka_twinLane_summary`,
      `crossPrime_artinHasse_and_euclidean_arakelov_degree_summary`,
      `modAlpha_arakelov_reduction_and_fiveLaw_transfer_summary`,
      `shtuka_blades_cesaro_and_maynard_simplex_summary`,
      `analytic_hecke_rankTwo_bsd_frontier_summary`,
      `nonCM_cubicSelmer_rankTwo_bsd_curve389a1_bridge_summary`,
      `artinHasse_bellPoly_powerSaving_and_telescoping_chain_summary`,
      `shtuka_localToGlobal_rootedTree_and_rawChain_endgame_summary`,
      `isotropic_gram_sixWay_conservation_and_growingRank_summary`,
      `nonCM_full_mordellWeil_and_analytic_rankTwo_bsd_curve389a1_bridge_summary`,
      `damerell_torsion_and_nonCM_fullMordellWeil_rankTwo_bsd_bridge_summary`,
      `maynard_simplex_sieve_bombieriVinogradov_boundedPrimeClusters_summary`,
      `manin_modularSymbol_and_exact_analytic_rankTwo_bsd_curve389a1_bridge_summary`,
      `hadamard_spectral_multiplicity_and_weil_positivity_summary`,
      `floorGroup_carry_and_paleyZygmund_spanningRank_summary`,
      `reblocked_unitSeed_escape_obstruction_and_codimPool_summary`,
      `mellendijk_bombieriVinogradov_largeSieve_and_parityBarrier_summary`,
      `equianharmonic_threeIsogeny_and_infinite_cm_rankTwo_bsd_summary`,
      `shtuka_dispersion_semiprime_and_unconditional_bdh_summary`,
      `fixedFive_squareScale_and_shellFactorial_equivalence_summary`,
      `fixedFive_hadamardProjector_and_cokernelPresentation_summary`,
      `fixedFive_balancedPool_multiscale_and_cauchyObstruction_summary`,
      `unconditional_rankTwo_bsd_partOne_cm17_summary`,
      `almostPrimeTwins_and_vaughanSiegelWalfisz_bv_summary`,
      `fixedFive_centeredLayers_gcdGram_and_semiprimeAnnihilation_summary`,
      `kuhnRichert_squarefree_almostPrimeTwins_and_twoCurve_P2_collapse_summary`,
      `fixedFive_gradedConvolution_twoScaleMoebius_and_chi4Divisor_summary`,
      `rankTwo_bsd_cm17_palomar_vetted_summary`,
      `kronecker_koenigs_ramanujan_rankThree82_summary`,
      `koenigs_artinHasse_grossZagier_rankThree82_summary`,
      `unconditional_rankThree_mordellWeil_and_regulator82_summary`,
      `chen_mobius_rosser_fourier_twoCurve_endgame_summary`,
      `shtuka_adelic_calculus_jensen_hierarchy_summary`,
      `chen_twoCurve_collapse_siegelWalfisz_summary`: top-level active-frontier synthesis
      importing **only** the seventy-two intrinsic frontier modules above (zero `[NON-FRONTIER]` imports).

---

## B. Verification Scripts & Companion Technical Audits

- **`palomar/` (`comparator.json`, `formalization.yaml`, `run_comparator_audit.sh`, `README.md`)** &
  **`docs/COMMUNITY_VETTING_RANK2_BSD_CM17.md`** — Palomar / Lean FRO `Comparator` community-vetting
  bundle for `RankTwoBSDCM17Vetting.rankTwo_bsd_cm17_vetted`, auditing Mathlib-only specification
  imports, exact kernel type matching against `RankTwoBSDPartOneAndEnclosuresCM17`, `#print axioms`
  (`[propext, Classical.choice, Quot.sound]` only), and transparent scope disclosures.
- **`docs/from_shtuka_to_rank2_bsd_collapse.pdf`** (`docs/from_shtuka_to_rank2_bsd_collapse.tex`) —
  9-page mathematical exposition detailing the seven structural collapses from the Absolute Shtuka
  on $g(z) = e^z / z$ and $E_{\mathrm{lem}} : v^2 = u^3 - u$ to Unconditional Rank-`2` BSD Part I
  ($\operatorname{ord}_{s=1} \Lambda_{17}(s) = \operatorname{rk}_{\mathbb{Z}} E_{17}(\mathbb{Q}) = 2$)
  and the `(1 / 2, 2)` BSD Part II leading-term ratio enclosure on $E_{17} : y^2 = x^3 - 17 x$.

- **`scripts/check_codim_pool.py`** — Exact integer & rational-interval Gaussian pool audit
  (`python3 scripts/check_codim_pool.py --expand`, Python 3.10+ stdlib only): certifies the two-step
  `{13, 17}` expand-then-compress witness (`Δ_slope = 0, Δ_spec = 0`), the five-step calibrated
  `q = 5, X = 226, k = 5` nonnegative-error witness (`1093 · 1117`, `Δ_slope = 0.551, Δ_spec = 0`,
  including full `228`-row direct-sum cross-check), and the rank-`2` sharp signed-budget witness at `X = 228`.
- **`scripts/check_fixed_five_reblocking.py`** — Exact outward-interval Python 3.10+ stdlib audit
  (`python3 scripts/check_fixed_five_reblocking.py 15 108`): certifies prime-blind `(X!)²` greedy
  CRT water-filling (`max D ≤ 5 X min D`), flat lifting `E_i ∈ (8 r B, (8 r + 1) B]` with strict
  Paley–Zygmund dispersion, and the universal `(2 + i)(2 - i) = 5` base-`5` Gaussian chain achieving
  **`slopeDeficit = 0` and `spectralExcess = 0`** (with zero base-`5` rebate) at `n = 15` (`r = 3,375`,
  `70` primes) and `n = 108` (`r = 1,259,712`, `width = 13,856,832`, `2,254` primes).
- **`scripts/check_fixed_five_multiscale.py`** — Exact Python 3.10+ stdlib verification of
  `G(t) = gcd(lcm(1..t), ∏_{i<t} (i² + 1)) = 2^{⌊log_2 t⌋} ∏_{p^k ≤ t, p ≡ 1 (4)} p`,
  `D(N) ∣ (4 N (N + 1)²) !`, and `D(N)² ≤ 5^{5 N ((N + 1)² - 1)}` (`b = 0`) across 26 scales up to
  `N = 100` (`t_j ≤ 50,500`).
- **`scripts/check_fixed_five_gcd_gram.py`** — Exact Python 3.10+ stdlib verification of the refined
  trapezoid bias `B_N ≥ N² - 2.224 N + 0.4`, exact odd-support GCD Gram minimization `1 / H_z`, the
  reproducing-kernel mixed bilinear identity `B_z(w^opt, w) = 1 / H_z`, the `t = 524,288` (`y = 80`,
  `productCut = 3`, `6,193` distinct semiprimes, `31` prime squares) benchmark (`+8.46731`, `+0.96248`,
  `-0.00869`, `-0.11018` to 5 decimals), and the mixed Möbius–annihilator / disjoint-block parity audit.
- **`scripts/check_fixed_five_overlap_innovations.py`** — Exact Python 3.10+ stdlib verification of
  graded divisor-box traces (`logMass m = log m`, `shtukaMass m = shtukaOrdinalf m`), Poincaré GCD
  contraction, `s = 9 / 4` direct-sum layer gap, closed-form overlap cell variance `sample_cells` across
  `N ∈ {5, 10, 20}`, and the decoupled `triLift`-free `β(s)` (`χ_4`) integer divisor form `D_{χ_4}(N)`
  up to `N = 20,000` (`max |D_{χ_4}(N)| / √N = 0.7204 < 1`).
- **`scripts/check_fixed_five_tensor.py`** — Exact Python 3.10+ stdlib verification of weighted divisor
  convolution `shtukaOrdinalf m`, double-logarithm Taylor identity, two-scale `1`-row Schur-complement
  elimination `μᵀ J(j², ⌊√j⌋, j) μ = Ψ₁(j²) - j² / 2` up to `j = 1024` (`X = 1,048,576`, `13` nonzero
  odd Möbius coordinates), top-quarter single-cofactor collapse, unconditional `512 j` corner deletion
  `J_trim`, and trimmed mean-square diagnostics (`0.0882` at `N = 1024`).
- **`docs/GaussianPoolNotes.pdf`** & **`docs/fixed_five_square_factorial_and_pool_audit.md`** —
  5-page mathematical audit (*Gaussian Integer Pools: Fractional codimension and dispersion*) and
  technical reference covering the permanent `q = 5, X = n²` & shell-supported factorial `J_n`
  equivalence, the `(1 + i)^{F_d(r)}` fixed-dimensional polynomial-grid obstruction, expand-then-compress
  designs, and the calibrated `X = 1,000,000, u = 4, k = 625` (`135,018` split primes) benchmark.

---

## C. Non-Frontier Modules (Archived Pre-Pivot Tensor & Auxiliary-Radix Explorations)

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
