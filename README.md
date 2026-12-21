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

23. **`ShtukaMultiplicity/ShtukaTwinPrimesMartingale_candidate.lean`** `[ACTIVE FRONTIER]`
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

24. **`ShtukaMultiplicity/ShtukaMertensSelbergDispersion_candidate.lean`** `[ACTIVE FRONTIER]`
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

25. **`ShtukaMultiplicity/IntrinsicShtukaFrontierBridge_candidate.lean`** `[ACTIVE FRONTIER]`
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
      `shtuka_twinPrimes_martingale_gaussianZoo_summary`,
      `shtuka_mertens_selberg_dispersion_twinPrimes_summary`: top-level active-frontier synthesis
      importing **only** the twenty-four intrinsic frontier modules above (zero `[NON-FRONTIER]` imports).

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
