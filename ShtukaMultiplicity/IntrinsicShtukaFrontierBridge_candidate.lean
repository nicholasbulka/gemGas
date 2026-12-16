import ShtukaMultiplicity.LambertConjugateGram_candidate
import ShtukaMultiplicity.LemniscatePrimePlacement_candidate
import ShtukaMultiplicity.CayleyTreeTwoLegShtuka_candidate
import ShtukaMultiplicity.QuadraticCharDwork_candidate
import ShtukaMultiplicity.UnitCircleCMDichotomy_candidate
import ShtukaMultiplicity.PolyaLambdaRingMultiplicity_candidate
import ShtukaMultiplicity.AbsoluteShtukaJetTower_candidate
import ShtukaMultiplicity.GaussianDedekindExplicitOscillation_candidate
import ShtukaMultiplicity.ConjugateSimplexBelyiMultiplicity_candidate
import ShtukaMultiplicity.CalibratedShtukaRHComparator_candidate
import ShtukaMultiplicity.DecoupledBetaZetaExplicit_candidate
import ShtukaMultiplicity.CanonicalShtukaRoutes_candidate
import ShtukaMultiplicity.AssembledShtukaMultiplicity_candidate
import ShtukaMultiplicity.FrobeniusShellArakelov_candidate
import ShtukaMultiplicity.ArakelovSubmodularCarry_candidate
import ShtukaMultiplicity.RankTwoParallaxShtukaBSD_candidate
import ShtukaMultiplicity.BiquadraticParallaxMultiLegShtuka_candidate
import ShtukaMultiplicity.EllipticBuiumJetsRankTwoPushforward_candidate
import ShtukaMultiplicity.BuiumLogCharacterRankTwoBSDTest_candidate
import ShtukaMultiplicity.JacquetLanglandsRootParallaxBSD_candidate
import ShtukaMultiplicity.GoodReductionFormalGroupRankTwoBSD_candidate
import ShtukaMultiplicity.TwoIsogenySelmerExactRankTwoBSD_candidate
import ShtukaMultiplicity.ShtukaTwinPrimesMartingale_candidate
import ShtukaMultiplicity.ShtukaMertensSelbergDispersion_candidate

/-!
# Intrinsic Shtuka, Unit-Circle CM Tori, and Borger `𝔽₁` (`Λ`-Ring) Multiplicity Frontier Bridge

> **STATUS: ACTIVE FRONTIER (Umbrella Synthesis — Zero Tensor Vocabulary)**

This top-level active-frontier module imports **only** the twenty-four intrinsic shtuka, CM period-torus,
Cayley/Pólya rooted-tree, Borger `𝔽₁` (`Λ`-ring), Buium arithmetic-jet, unconditional Dedekind–Hurwitz
explicit-oscillation, conjugate-simplex determinant, calibrated CM-Arakelov comparator, unconditional
Frobenius-shell Input-1 / Arakelov local-detector, submodular carry-tower / Hall unfolding,
multi-leg parallax BSD, twin-prime martingale / Gaussian-Zoo comparator, and Mertens–Selberg
dispersion / `1 / (p - 2)` main-term bridge modules
(with **zero** imports of any archived `[NON-FRONTIER]` tensor or external-radix file, **zero**
`BetaMinPath` imports, and **zero** `F1.LambertGRH` imports):

1. `LambertConjugateGram_candidate`:
   Reciprocal organizing identity `comparison t * treeForward t = 1`, unique two-branch Lambert
   decoding across the critical point `1`, and strict `2 × 2` Hadamard Gram compression at every
   complex exponential fixed point `(α, conj α)`.

2. `LemniscatePrimePlacement_candidate`:
   Fixed-point collapse onto `(1, 0) ∈ E[2]` versus injective bottom-edge prime placement
   `primeEdgePoint_injective` on `v^2 = u^3 - u`, period-torus `[n]` primality and CM `ℤ[i]`
   split/inert characterization, and comparison of `τ_p` vs. `[p]` at `P_p`.

3. `CayleyTreeTwoLegShtuka_candidate`:
   Universal Cayley tree power-residue and Gauss binomial trace congruences, inert point-count
   bijection `#lemniscaticPoints p = p`, shared archimedean / `p`-adic Cayley Tree-series radius
   `exp(-a_p) = p^(-1 / (p - 1))`, and two-leg shtuka `(O, P_p)` solution counts on `ℂ / ℤ[i]`.

4. `QuadraticCharDwork_candidate`:
   Multi-quadratic `ℤ[√-d]` and half-integer `HalfQuadInt k` Galois-twisted degree-`p` Dwork `+1`
   divisibility across every prime `p ≥ 2` and Galois conjugacy-class stream reconstruction.

5. `UnitCircleCMDichotomy_candidate`:
   Unit-circle Legendre `j`-invariant dichotomy (`λ = -1` for `j = 1728` vs. `λ = e^(±i π / 3)`
   for `j = 0`), unique real prime-point fiber selection of `λ = -1` over `e^(±i π / 3)`,
   Chowla–Selberg Beta/Gamma period formulas (`Γ(1/4)` and `Γ(1/3)`), and complementary
   all-primes good reduction (`gcd(64, 27) = 1`).

6. `PolyaLambdaRingMultiplicity_candidate`:
   Borger `𝔽₁` (`Λ`-ring) plethystic lift of Lambert `W` to Pólya's unlabelled rooted tree counts
   (OEIS A000081), Gauss–Witt `p^r` ghost congruences, Otter-radius exclusion of `p = 2` vs.
   inclusion of every odd prime `p ≥ 3`, Dieudonné–Dwork `p^r` Frobenius lifting on `ℤ[i]` (odd `p`)
   and `ℤ[ω]` (`p = 2`), order-`m` Belyi–Beta and Stepanov–Bombieri two-leg multiplicity on
   `v^2 = u^3 - u`, and the intrinsic Arakelov / Bost product-formula slope comparator for
   `ζ_ℚ(i)(s) = ζ(s) β(s)`.

7. `AbsoluteShtukaJetTower_candidate`:
   Iterated and chained two-leg shtuka solution counts on `ℂ / ℤ[i]`, Dwork–Witt–Borger `p^r`
   Weil ghost congruences, Buium's CM `Λ`-ring `p`-derivation `δ_p` (`ker δ_p = 𝔽_{1^4}`), and
   global multi-prime Siegel–Hasse `p^m` auxiliary jet sections.

8. `GaussianDedekindExplicitOscillation_candidate`:
   Unconditional strict real-interval sign theorems (`β(σ) > 0`, `ζ(σ) < 0`, `ζ_ℚ(i)(σ) < 0` on
   `(0, 1)`) and unconditional Chebyshev / pure first-power split-prime oscillation theorems
   from any hypothetical right-half-strip zero of `ζ_ℚ(i)(s)`.

9. `ConjugateSimplexBelyiMultiplicity_candidate`:
   Artin–Hasse / Dwork second-Witt-ghost slope `d_p = (p - 1) / p^2`, closed-form `X`-axis
   conjugate-symmetric two-leg simplex determinant and simultaneous all-odd-primes (split + inert)
   CM `Λ`-ring divisibility, native CM-endomorphism radix `q = N(α)` `m`-th power sharing, and
   universal noncommutative-ring order-`m` Belyi–Beta idempotent Hasse-derivative elimination.

10. `CalibratedShtukaRHComparator_candidate`:
    Unconditional single-hypothesis arithmetic reduction of `RiemannHypothesis ∧ IntrinsicBetaCompletedRH`
    to `|splitPrimeTheta N - N| ≤ C_σ N^σ`, vacuity audit of unconstrained `LogPrimeWindowExcess`,
    and the calibrated CM-Dwork Arakelov comparator `CalibratedCMDworkPrimeWindow`.

11. `DecoupledBetaZetaExplicit_candidate`:
    Hurwitz prime-rail decomposition (`ϑ`, `ϑ_χ₄`, `Θ_split`, `ϑ_inert`), standalone right-half-strip
    equivalences and no-Siegel-zero theorems, and **decoupled unconditional explicit prime-oscillation
    reductions** for `IntrinsicBetaCompletedRH` (`β`-GRH alone, via `|ϑ_χ₄(N)| ≤ C_σ N^σ` with no pole
    and no main term `N`) and `RiemannHypothesis` (`ζ`-RH alone, via `|ϑ(N) - N| ≤ C_σ N^σ`).

12. `CanonicalShtukaRoutes_candidate`:
    Systematic formalization of all four native Absolute Shtuka horizontal-multiplicity routes:
    CM twist rescaling & 2-point `α^m`-coset conservation ceiling, unitary CM theta–Fourier
    intertwining & quasi-idempotent denominator cost `d^(2m - 2)`, `μ_4 = (𝔽_{1^4})ˣ` Belyi quotient
    & the global bounded-`[0, 1]` Belyi–Beta CM Frobenius lift `b_{(p + 1) / 2}(X)`, and the
    surviving core (CM torsion power-sharing rank jump `q^(m + 1) < q^(m + 2)`, unconditional
    noncommutative fast/slow Belyi–Beta window elimination with zero commutativity hypothesis,
    Atkinson–Spitzer 3-window decreasing slope factorization uniqueness + one-slot cancellation, and
    scale-shell `(X, q X]` calibration).

13. `AssembledShtukaMultiplicity_candidate`:
    Assembled native CM-Shtuka horizontal-multiplicity architecture: sharp unit-free `ℤ[i]`
    `α^j`-lattice rounding representatives (`‖(r : ℂ)‖ ≤ (√q)^j / √2`), dual-modulus keep/correction
    auxiliary-shift & one-slot slope-window annihilation across `2m` designated slots, Stirling
    binomial & Legendre–Fenchel exponential activation decay across all odd primes (both split
    `p ≡ 1 mod 4` and inert `p ≡ 3 mod 4`), shared-carry `H`-vs.-`J` baseline cancellation, and
    coupled/standalone Dedekind, `β`-GRH, and `ζ`-RH carry-tower reducers.

14. `FrobeniusShellArakelov_candidate`:
    Second-stage vacuity audit (`AllOddScaleCalibratedCMShtukaWindow` inhabited via split+inert
    Chebotarev density doubling) and arbitrarily large split Gaussian CM primes (`exists_split_gaussianPrime_ge`),
    Landau's non-negative Mellin real-axis analytic propagation (`landau_mellin_nonneg_differentiableOn`),
    unconditional `(q^w - 1)` `dslope` double-pole cancellation and **unconditional discharge of Input 1
    (Scale-Shell Extraction)** (`not_RH_forces_asymptotic_splitPrime_cmShell_family`,
    `not_betaGRH_forces_asymptotic_splitPrime_cmShell_family`,
    `not_zetaRH_forces_asymptotic_splitPrime_cmShell_family`), formal GRH-compatibility / non-vacuity
    certificate (`splitPrime_subhalf_cancellation_refutes_asymptotic_cmShell_family`), native Arakelov
    local-detector Gram-covolume slope bound (`arakelov_localDetector_gram_slope_bound`), and
    single-hypothesis vacuity-immune reducers for coupled `ζ`-RH ∧ `β`-GRH, standalone `β`-GRH, and
    standalone `ζ`-RH.

15. `ArakelovSubmodularCarry_candidate`:
    Explicit Bézout coprimality `IsCoprime (α^j) ((star α)^j)` and canonical CM residue-tower ring
    isomorphism `cmResidueTowerRingEquiv : ZMod (q^j) ≃+* (GaussianInt ⧸ Ideal.span {α^j})` for every
    split Gaussian prime `α ∈ ℤ[i]` of odd prime norm `q = N(α)` (`q ≠ 2`, contrasted with the ramified
    `q = 2` failure), characteristic-independent zero-sum share cut-rank `= |G|` over **every** field
    `𝔽` (`zeroSumShareCutMatrix_rank_eq_card_over_any_field`), rectangular Hermitian Gram–Hadamard
    bound and Cauchy–Binet / Bost–Arakelov minor slope filtration (`rectangular_arakelov_minor_slope_bound`),
    closed-form fan-split, CM aperture (`cmApertureDelta > 1 / 38`), and unfolded mirror-reflection
    integrals, Hall regular bipartite matchings and full-row-rank `A (σ_v A)ᵀ = v vᵀ` outer-product
    bijections (`fullRowRank_outerProduct_bijection`), convex carry extrapolation, three-share `ℤ[i]`
    carry norm & box entropy, three-stage Frobenius cascade decay `B₃ exp(-r₃ / 2) / r₃ ≤ C₃ / (3 m log m)`,
    and concrete `CMDigitCircuitTowerData` single-hypothesis RH reducers.

16. `RankTwoParallaxShtukaBSD_candidate`:
    Concrete Rank-2 Absolute Shtuka pushing the two unit-circle CM tori (`J_4` at `j = 1728` and
    `Ω_3` at `j = 0`) into `M_2(ℤ)` as an exact unimodular `ℤ`-basis (`cmParallaxBasisEquiv`)
    decomposing arbitrary non-CM Frobenius matrices `rankTwoFrobeniusMat p a_p`, conductor-`12`
    biquadratic character parallax, balanced `r`-leg signed shtukas with Yun–Zhang `(d - 2|S|)^r`
    sheet-flip eigenvalues, integral Eisenstein-ideal two-prime Bézout cuspidal recovery, all-primes
    biquadratic Buium `1`-jet equations `J^1(E_lem)` & `J^1(E_eq)` (smooth at `p = 2`), and
    Hasse-derivative base-change Taylor isolation paired with height-Gram rank-`r` independence.

17. `BiquadraticParallaxMultiLegShtuka_candidate`:
    Quadratic-reciprocity identifications `(-1/p) = χ_4(p)`, `(-3/p) = χ_3(p)`, `(3/p) = χ_12(p)`
    and mod-`12` ordinary/supersingular/real-`ℚ(√3)` prime parallax, joint all-primes `Spec ℤ`
    good-reduction + `p^r` `Λ`-ring + Buium `p`-derivation coverage, balanced `r`-leg CM torus
    shtuka fiber counts (`#E(𝔽_p)` split, `#E(𝔽_{p^2})` inert) & even leg-count parity, analytic
    exponential orbital `r`-th central Taylor derivative matching `(d - 2j)^r` with root-number
    parity vanishing, complex-analytic `iteratedDeriv` quadratic and four-fold `ℚ(ζ_12)` BSD
    base-change isolation, and Yun–Zhang Appendix B critical-line super-positivity propagation.

18. `EllipticBuiumJetsRankTwoPushforward_candidate`:
    All-ranks non-collapsing `(r + 1) × (r + 1)` Buium arithmetic jet Wronskian matrices over `ℤ`,
    `ℤ[i]`, and `ℤ[ω]` (`det ≡ 1 (mod p)` and `det ≠ 0` for every prime `p ≥ 2` and every rank
    `r ≥ 0`, overcoming `Spec ℤ × Spec ℤ = Spec ℤ`), first elliptic jet equations on `J^1(E_lem)` &
    `J^1(E_0)`, `ℤ[i]`/`ℤ[ω]` rank-2 `GL₂` shtuka pushforward, `Int.gcd` two-prime Bézout–Eisenstein
    cuspidal extraction, two-way real inner-product height Gram positivity criterion
    `0 < (heightGramMatrix z).det ↔ LinearIndependent ℝ z`, and CM norm-difference Belyi–Beta
    order-`m` boundary divisibility.

19. `BuiumLogCharacterRankTwoBSDTest_candidate`:
    Formal-logarithm denominator `p`-adic integrality (`padicValNat p m ≤ m - 1` for all `p ≥ 2, m ≥ 1`
    and `< m - 1` for all odd `p ≥ 3, m ≥ 2`), `1 + p R` Buium formal-group composition law with `p^2`
    quadratic defect cancellation and exact real-log additivity across balanced `r`-leg shtukas,
    universal bicyclic mod-`ℓ` rank-`r` Mordell–Weil linear independence certifiers (with coprime
    torsion), concrete rank-2 Weierstrass group & `4`-leg Buium `2`-jet benchmark tests on non-CM
    `389a1` (`Δ = 389`, `(2, 3)` Bézout–Eisenstein escape, mod-`11` non-double rank-2 certification)
    and CM `E_lem^(17) : v^2 = u^3 - 17 u`, and Chowla–Selberg CM twist Néron period scaling
    (`Ω(D^2) = Ω(1) / √D`) paired with BSD quadratic base-change Sha isolation.

20. `JacquetLanglandsRootParallaxBSD_candidate`:
    Universal Klein-four `(ℤ / 12 ℤ)ˣ` root-number shield (`(ε_{χ_4}, ε_{χ_3}, ε_{χ_12}) ≠ (-1, -1, -1)`
    for all `gcd(N_E, 6) = 1`), Jacquet–Langlands split-vs.-inert root-number antithesis across
    `{433a1, 389a1, 571b1, 563a1}` with definite quaternion orders `ℍ[ℤ, -1, 1, -389]` and
    `ℍ[ℤ, -1, -571]`, biquadratic `Gal(ℚ(i, √-3) / ℚ)` four-sector zero-trace anti-invariant
    `ℤ`-linear independence (`rank E(ℚ(ζ_12)) = 2 + 1 + 0 + 1 = 4` on `389a1`), and weighted Brandt
    cuspidal orthogonality with exact Ribet–Takahashi modular-degree norm `∑ w_i v_{E, i}^2 = 40`.

21. `GoodReductionFormalGroupRankTwoBSD_candidate`:
    Universal Weierstrass denominator valuation balance (`3 v_p(x.den) = 2 v_p(y.den)`), general
    good-prime reduction homomorphisms `weierstrassGoodReductionHom : E(ℚ) →+ E(𝔽_p)` across all
    `WeierstrassCurve ℤ` and all good primes `p ≥ 2`, `ℤ_(p)` elliptic formal-group additive
    congruences (`mod p^(2m)` for all `W`, `mod p^(3m)` when `W.a₁ = 0`) and formal-group
    torsion-freeness `formalGroupKernel_torsionFree_of_a1_zero`, mod-`p` & mod-`p^2` elliptic
    formal-logarithm Buium differential characters (`ellipticBuiumModChar`, `ellipticBuiumModSqChar`),
    **unconditional zero-hypothesis rational rank `≥ 2` proofs** on non-CM `curve389a1`
    (`E_389(ℚ)_tors = {0}` and `LinearIndependent ℤ ![P₁, P₂]`) and CM `E_lem^(17)`
    (`E_lem^(17)(ℚ)_tors ≅ ℤ / 2ℤ` and `LinearIndependent ℤ ![Q₁, Q₂]`), and universal balanced
    multi-leg bilinear regulator factorization `(pairingGramMatrix B ![Z_A, Z_B]).det = (det M)^2 * Reg_B(P₁, P₂)`
    paired with Walsh–Hadamard simultaneous regulator & Buium `2`-jet nonvanishing.

22. `TwoIsogenySelmerExactRankTwoBSD_candidate`:
    General degree-`2` lemniscatic CM isogeny homomorphisms `cmTwoIsogenyHom d` (`φ_d : E_lem^(d)(ℚ) →+ E_lem^(-4 d)(ℚ)`)
    and `cmDualTwoIsogenyHom d` (`φ̂_d : E_lem^(-4 d)(ℚ) →+ E_lem^(d)(ℚ)`) with `φ̂_d ∘ φ_d = [2]`,
    `φ_d ∘ φ̂_d = [2]`, exact `2`-torsion kernels, and square-abscissa image characterizations;
    universal unramified prime valuation parity `lemniscaticTwist_rat_abscissa_even_padicVal`;
    Kummer connecting homomorphisms `kummerAlpha17` and `kummerDualAlpha17` proving exactness and
    full `2`-Selmer surjectivity (`Sha[φ̂₁₇] = 0` and `Sha[φ₁₇] = 0`); complete `3`-bit weak
    Mordell–Weil isomorphism `(E_lem^(17)(ℚ) ⧸ 2 E_lem^(17)(ℚ)) ≃+ (ZMod 2)³` of cardinality `8 = 2^(1 + 2)`
    forcing exact rank `r = 2` in any decomposition `E_lem^(17)(ℚ) ≃+ ZMod 2 × (Fin r → ℤ)`; and
    Sylvester resultant quartic naive-height duplication bound `78608 * H(2 • Q) ≥ H(Q)^4` proving
    `⋂_{k ≥ 1} 2^k • E_lem^(17)(ℚ) = {0}`.

23. `ShtukaTwinPrimesMartingale_candidate`:
    Shtuka prime ordinal operator `shtukaOrdinalf` (`f(n)`) and Leibniz derivation `D_f(n) = n f(n)`,
    pointwise ground-state primality characterization `(n - 1) f(n) = ln n ↔ Nat.Prime n` and
    Selberg-parity-breaking composite gap `n.minFac · ln n < (n - 1) f(n)`, unconditional convergence
    and rational enclosure `1.21 < shtukaMeanDivisibilityConst < 1.265` of the `~1.227` divisibility
    constant `C(1) = ∑_p (ln p) / (p - 1)^2` with negative shift-`2` odd-prime-power covariance,
    Galton–Watson supercritical/subcritical extinction duality (`q_p = 1 / p`, forest extinction `1 / n`)
    and exact Chinese-Remainder-Theorem (CRT) constellation Doob martingale with Hardy–Littlewood
    `1 - 1 / (p - 1)^2` twin survival factor, *Gaussian Zoo* mod-`12` CM ordinary/supersingular toggle
    and `4 a^4 + 1` diagonal diamond `5 ∣ a` filter, twin Frey–Legendre discriminant `64 n^2 (n + 2)^2`,
    finite-twin-primes contrapositive energy jump `G(n) > z + 2`, and the vacuity-free logical
    equivalence `TwinPrimeConjecture ↔ ShtukaWeightedTwinSieveBound`.

24. `ShtukaMertensSelbergDispersion_candidate`:
    Exact swapped Mertens prime-power identity `swapped_mertens_sieve_survivor_identity` and
    prime-diagonal vs. composite-off-diagonal decomposition `swapped_mertens_diagonal_offDiagonal_split`;
    Selberg squared-Möbius weights `selbergTwinWeight`, `selbergMoebiusProfile`, bilinear LCM
    expansion, and `swapped_mertens_selberg_bilinear_identity`; `weightMinusTwo` (`1 / (p - 2)`)
    Leibniz chain-multiplicative operator `primeOrdinalOperatorMinusTwo`, CRT multiplicativity of
    `twinOmega`, `twinOmega p / (p - twinOmega p) = 2 · weightMinusTwo p`, full-period progression
    main term `selbergTwinWeight_fullPeriod_mainTerm`, and Selberg's exact finite quadratic-form
    diagonalization & global minimum `(selbergTwinSumG R)⁻¹` at `selbergOptimalLambda R`; two-sided
    audit of coarse vs. factor-level conductor-`12` biquadratic shtuka parallax (pure off-diagonal
    `(5, 7) mod 12` Mertens sum truncated at `B / (z + 1)` and cube-root `B + 2 < (z + 1)^3`
    semiprime gap `> (z + 1) / 3` vs. `125 = 5^3` and `169 = 13^2` escapes); and conditional proofs
    of `TwinPrimeConjecture` from explicit level-of-distribution `θ > 1 / 2` Elliott–Halberstam
    dispersion on `(n - 1) f(n)` (`twinPrimeConjecture_of_elliottHalberstam_shtuka_dispersion`) and
    `(5, 7) mod 12` cube-root pure-progression dispersion.
-/

namespace F1.ThetaLinkModel
noncomputable section

open scoped Polynomial Quaternion
open Polynomial

/-- **Integrated Intrinsic Shtuka & Borger `𝔽₁` (`Λ`-Ring) Multiplicity Frontier Summary**:
Combines in one theorem:
1. Unique real fiber selection of the lemniscatic branch `λ = -1` over `e^(±i π / 3)` on `‖λ‖ = 1`
   for every prime abscissa `u_p = primeEdgeU p > e > 1`;
2. Chowla–Selberg `Γ(1 / 4)` and `Γ(1 / 3)` period identities for the two unit-circle CM curves
   together with complementary good reduction (`gcd(64, 27) = 1`);
3. Gauss–Witt `p^r` multiplicity congruences on Pólya's unlabelled-tree ghost counts for every
   prime `p` and every `r ≥ 1`, paired with CM `Λ`-ring Dieudonné–Dwork `p^r` Frobenius lifting
   on `ℤ[i]` (all odd primes `p`) and `ℤ[ω]` (`p = 2`);
4. Stepanov–Bombieri two-leg multiplicity `m` (`1 ≤ m ≤ (p - 1) / 2`) across all non-`2`-torsion
   rational points of `v^2 = u^3 - u` over `𝔽_p` for every odd prime `p`;
5. Global Hurwitz decomposition `ζ_ℚ(i)(s) = ζ(0, s) · 4^(-s) (ζ(1/4, s) - ζ(3/4, s))` and logical
   equivalence of right-half-strip nonvanishing with `RiemannHypothesis ∧ IntrinsicBetaCompletedRH`. -/
theorem intrinsic_shtuka_lambdaRing_frontier_summary :
    (∀ (p : ℕ), Nat.Prime p → ∀ (lam : ℂ), ‖lam‖ = 1 → lam ≠ 1 →
      ((∃ v : ℝ, (v : ℂ) ^ 2 =
          (primeEdgeU p : ℂ) * ((primeEdgeU p : ℂ) - 1) * ((primeEdgeU p : ℂ) - lam)) ↔
        lam = -1)) ∧
    (Complex.betaIntegral (1 / 4) (1 / 2) =
        ((Real.Gamma (1 / 4) ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ∧
      Complex.betaIntegral (1 / 3) (1 / 3) =
        ((Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi) : ℝ) : ℂ) ∧
      Nat.Coprime 64 27) ∧
    (∀ (p r : ℕ), Nat.Prime p → 1 ≤ r →
      (p : ℤ) ^ r ∣ polyaGhostCount (p ^ r) - polyaGhostCount (p ^ (r - 1))) ∧
    ((∀ (p r : ℕ), Nat.Prime p → p ≠ 2 → 1 ≤ r → ∀ z : GaussianInt,
        (p : GaussianInt) ^ r ∣ gaussianLambdaPsi p (z ^ (p ^ (r - 1))) - z ^ (p ^ r)) ∧
      (∀ (r : ℕ), 1 ≤ r → ∀ z : HalfQuadInt 1,
        (2 : HalfQuadInt 1) ^ r ∣ eisensteinLambdaPsi 2 (z ^ (2 ^ (r - 1))) - z ^ (2 ^ r))) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (m : ℕ), 1 ≤ m → m ≤ (p - 1) / 2 →
      ∃ F : (ZMod p)[X], F ≠ 0 ∧
        F.natDegree ≤ p * (3 * m) + (m - 1) + 3 * ((p - 1) / 2) ∧
        ∀ u₀ v₀ : ZMod p, v₀ ^ 2 = u₀ ^ 3 - u₀ → v₀ ≠ 0 → (X - Polynomial.C u₀) ^ m ∣ F) ∧
    ((∀ s : ℂ, intrinsicGaussianDedekindZeta s =
        HurwitzZeta.hurwitzZeta 0 s * ((4 : ℂ) ^ (-s) *
          (HurwitzZeta.hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) s -
           HurwitzZeta.hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) s))) ∧
      (IntrinsicGaussianDedekindRightStripFree ↔
        (RiemannHypothesis ∧ IntrinsicBetaCompletedRH))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp lam hnorm hne1
    have hu1 : 1 < primeEdgeU p :=
      lt_trans (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
        (exp_one_lt_primeEdgeU hp.two_le)
    exact (unitCircle_real_fiber_over_real_iff_neg_one hu1 hnorm hne1).2.1
  · exact ⟨lemniscate_periodSquare_beta_eq_gamma_quarter,
      equianharmonic_beta_third_eq_gamma_third,
      lemniscate_and_equianharmonic_cover_all_primes.1⟩
  · intro p r hp hr
    exact polyaGhostCount_prime_pow_dvd hp hr
  · exact ⟨fun p r hp hp2 hr z =>
        gaussianLambdaPsi_lambdaRing_and_prime_pow_multiplicity.2.2.1 p hp hp2 hr z,
      fun r hr z =>
        eisensteinLambdaPsi_repairs_two_and_ramifies_at_three.2.1 hr z⟩
  · intro p _ hp2 m hm1 hm_half
    simpa [Nat.add_sub_cancel] using
      stepanov_bombieri_lemniscatic_twoLeg_multiplicity p hp2 m (3 * m + 1) hm1 hm_half (by omega)
  · exact ⟨intrinsicGaussianDedekindZeta_eq_hurwitz,
      intrinsicGaussianDedekindRightStripFree_iff⟩

/-- **Integrated Decoupled `β`-GRH / `ζ`-RH & Multi-Route Canonical Shtuka Multiplicity Summary**:
Packages in one umbrella theorem:
1. Hurwitz prime-rail identities linking `classicalPrimeTheta`, `splitMinusInertPrimeTheta`,
   `splitPrimeTheta`, and `inertPrimeTheta` for every `N ≥ 2`;
2. Standalone unconditional single-hypothesis reductions for `IntrinsicBetaCompletedRH` (`β`-GRH alone)
   and `RiemannHypothesis` (`ζ`-RH alone);
3. The global bounded-`[0, 1]` Belyi–Beta polynomial `b_{(p + 1) / 2}(X) ∈ ℤ[X]` reducing to `X^p`
   modulo `p` and computing Borger's CM `Λ`-ring Adams operator `gaussianLambdaPsi p z` across all
   odd primes `p` (split and inert) while mapping `[0, 1] → [0, 1]` with `b_{(p + 1) / 2}(1 / 2) = 1 / 2`;
4. Unconditional noncommutative fast/slow Belyi–Beta window elimination in any `[Ring A]` for any
   `M * M = M` and `W 0 = 1` with **zero** commutativity hypothesis between `W i` and `M`. -/
theorem canonical_shtuka_routes_and_decoupled_rh_summary :
    (∀ {N : ℕ}, 2 ≤ N →
      classicalPrimeTheta N = Real.log 2 + splitPrimeTheta N / 2 + inertPrimeTheta N ∧
      splitMinusInertPrimeTheta N = splitPrimeTheta N / 2 - inertPrimeTheta N ∧
      splitPrimeTheta N = classicalPrimeTheta N + splitMinusInertPrimeTheta N - Real.log 2) ∧
    ((∀ σ : ℝ, 1 / 2 < σ → σ < 1 →
        ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          |splitMinusInertPrimeTheta N| ≤ C * (N : ℝ) ^ σ) →
      IntrinsicBetaCompletedRH) ∧
    ((∀ σ : ℝ, 1 / 2 < σ → σ < 1 →
        ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          |classicalPrimeTheta N - (N : ℝ)| ≤ C * (N : ℝ) ^ σ) →
      RiemannHypothesis) ∧
    (∀ {p : ℕ}, Nat.Prime p → p ≠ 2 →
      Polynomial.map (Int.castRingHom (ZMod p)) (belyiBetaPoly ((p + 1) / 2)) =
          (X : (ZMod p)[X]) ^ p ∧
        (∀ z : GaussianInt,
          (p : GaussianInt) ∣ aeval z (belyiBetaPoly ((p + 1) / 2)) - gaussianLambdaPsi p z) ∧
        aeval (1 / 2 : ℝ) (belyiBetaPoly ((p + 1) / 2)) = 1 / 2) ∧
    (∀ {A : Type*} [Ring A] {k : ℕ}, 1 ≤ k → ∀ {M : A}, M * M = M →
      ∀ (W : ℕ → A), W 0 = 1 →
        M =
          (∑ n ∈ Finset.Ico k (2 * k),
            ((belyiBetaPoly k).coeff n : A) * fastSlowOrderedMoment M W n) +
          ∑ i ∈ Finset.Ico k (2 * k),
            W i * (((-(belyiBetaPoly k).coeff i : ℤ) : A) +
              ((((1 + (-1 : ℤ) ^ i) * (belyiBetaPoly k).coeff i : ℤ)) : A) * M)) := by
  refine ⟨fun hN => hurwitz_primeTheta_rail_identities hN,
    unconditional_splitMinusInert_prime_implies_betaGRH,
    unconditional_primeTheta_implies_zetaRH, ?_, ?_⟩
  · intro p hp hp2
    rcases belyiBetaPoly_half_prime_add_one_frobenius_lift hp hp2 with ⟨h1, h2, _, h4⟩
    exact ⟨h1, h2, h4⟩
  · intro A _ k hk M hM W hW0
    exact (belyiBetaPoly_noncomm_fastSlow_elimination hk hM W hW0).1

/-- **Integrated Assembled CM-Shtuka Multiplicity & Legendre–Fenchel Activation Summary**:
Packages in one umbrella theorem:
1. Sharp unit-free `ℤ[i]` `α^j`-lattice rounding (`α^j ∣ x - r` and `‖(r : ℂ)‖ ≤ (√q)^j / √2`, giving
   zero positive rounding slack `δ_z = 0` against `(log q) / 2`);
2. Dual-modulus auxiliary-shift pad reveal (`α^r₀ ∣ L_A - A`) vs. mod-`p` unit recovery of `b` at
   every `p` coprime to `q = N(α)`;
3. Legendre–Fenchel binomial-entropy bound `k * log(e * Df / k) ≤ R * k + Df * exp(-R)` and
   calibrated all-odd-primes CM-shell exponential activation decay
   `((m * W.margin) / 2) * k_bar ≤ U + Df * exp(-((m * W.margin) / 2))`;
4. Standalone assembled `β`-GRH and coupled Dedekind `ζ_ℚ(i)` (`ζ`-RH ∧ `β`-GRH) carry-tower
   contradiction reducers. -/
theorem assembled_cm_shtuka_multiplicity_summary :
    (∀ {α : GaussianInt} {q : ℕ}, 1 ≤ q → Zsqrtd.norm α = (q : ℤ) →
      ∀ (j : ℕ) (x : GaussianInt),
        α ^ j ∣ x - cmBalancedRem x (α ^ j) ∧
        ‖((cmBalancedRem x (α ^ j) : GaussianInt) : ℂ)‖ ≤
          (Real.sqrt (q : ℝ)) ^ j / Real.sqrt 2) ∧
    (∀ {α : GaussianInt} {q : ℕ}, Zsqrtd.norm α = (q : ℤ) → ∀ (r₀ : ℕ) (b A : GaussianInt),
      (α ^ r₀ ∣ cmAuxShiftPad α r₀ b A - A) ∧
      (∀ p : ℕ, Nat.Coprime p q →
        ∃ β_p : GaussianInt, (p : GaussianInt) ∣ β_p * (cmAuxShiftPad α r₀ b A - A) - b)) ∧
    (∀ (W : AllOddScaleCalibratedCMShtukaWindow) {m : ℕ}, 1 ≤ m →
      ∀ {k_bar Df : ℝ} (U : ℝ), 0 < k_bar → 0 < Df →
        ((m : ℝ) * ∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) * k_bar ≤
          k_bar * ((m : ℝ) * (Real.log (W.q : ℝ) / 2)) +
            k_bar * Real.log (Real.exp 1 * Df / k_bar) + U →
        (((m : ℝ) * W.margin) / 2) * k_bar ≤
          U + Df * Real.exp (-(((m : ℝ) * W.margin) / 2))) ∧
    (∀ (W : AllOddScaleCalibratedCMShtukaWindow),
      CMShtukaCarryTowerRealization W → False) := by
  refine ⟨?_, assembled_keepCorrection_dualModulus_dichotomy.{0, 0, 0, 0, 0}.1, ?_,
    assembled_cm_shtuka_functional_contradiction⟩
  · intro α q hq hnorm j x
    rcases cmAlphaPowModRep_bounds hq hnorm j x with ⟨h1, _, h3, _⟩
    exact ⟨h1, h3⟩
  · intro W m hm k_bar Df U hk hDf hact
    exact (cmWindow_activation_exponential_decay W hm).2.2 U hk hDf hact

/-- **Integrated Unconditional Frobenius-Shell Input-1 Discharge, GRH Non-Vacuity Sandwich,
& Single-Hypothesis Arakelov / Carry-Tower RH Summary**:
Packages in one umbrella theorem:
1. Second-stage class-mixing vacuity audit (`Nonempty AllOddScaleCalibratedCMShtukaWindow` and
   `¬∀ W : AllOddScaleCalibratedCMShtukaWindow, Nonempty (CMShtukaCarryTowerRealization W)`)
   paired with arbitrarily large split Gaussian CM prime endomorphisms `exists_split_gaussianPrime_ge`;
2. **Unconditional discharge of Input 1 (Scale-Shell Extraction)** for coupled Dedekind
   `ζ_ℚ(i)(s) = ζ(s) β(s)` (`¬(RiemannHypothesis ∧ IntrinsicBetaCompletedRH) → AsymptoticSplitCMShellFamily`),
   standalone `IntrinsicBetaCompletedRH` (`¬IntrinsicBetaCompletedRH → AsymptoticSplitCMShellFamily`),
   and standalone `RiemannHypothesis` (`¬RiemannHypothesis → AsymptoticSplitCMShellFamily`);
3. **Formal GRH-compatibility / non-vacuity certificate**: sub-half split-prime cancellation
   `|splitPrimeTheta N - N| ≤ C_σ N^σ` (`∀ σ ∈ (1 / 2, 1)`) provably refutes
   `AsymptoticSplitCMShellFamily` (`¬AsymptoticSplitCMShellFamily`);
4. Native Arakelov local-detector Gram-covolume slope inequality on `ℤ[i]^k`
   (`∑_{p ∈ S} (∑_i e(p, i)) log p ≤ log ‖(M.det : ℂ)‖ = (1 / 2) log (det(M_ℂᴴ M_ℂ)).re`)
   paired with **single-hypothesis, vacuity-immune** carry-tower and pure matrix-level Arakelov
   local-detector reducers for coupled `RiemannHypothesis ∧ IntrinsicBetaCompletedRH`, standalone
   `IntrinsicBetaCompletedRH` (`β`-GRH), and standalone `RiemannHypothesis` (`ζ`-RH). -/
theorem frobenius_shell_arakelov_unconditional_input1_summary :
    (Nonempty AllOddScaleCalibratedCMShtukaWindow ∧
      ¬(∀ W : AllOddScaleCalibratedCMShtukaWindow, Nonempty (CMShtukaCarryTowerRealization W)) ∧
      (∀ q₀ : ℕ, ∃ (α : GaussianInt) (q : ℕ),
        q₀ ≤ q ∧ Nat.Prime q ∧ q % 4 = 1 ∧ Zsqrtd.norm α = (q : ℤ))) ∧
    ((¬(RiemannHypothesis ∧ IntrinsicBetaCompletedRH) → AsymptoticSplitCMShellFamily) ∧
      (¬IntrinsicBetaCompletedRH → AsymptoticSplitCMShellFamily) ∧
      (¬RiemannHypothesis → AsymptoticSplitCMShellFamily)) ∧
    ((∀ σ : ℝ, 1 / 2 < σ → σ < 1 →
        ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          |splitPrimeTheta N - (N : ℝ)| ≤ C * (N : ℝ) ^ σ) →
      ¬AsymptoticSplitCMShellFamily) ∧
    (∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) GaussianInt), M.det ≠ 0 →
      ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
      ∀ (L R : ℕ → Matrix (Fin k) (Fin k) GaussianInt) (e : ℕ → Fin k → ℕ),
        (∀ p ∈ S, Nat.Coprime p (Zsqrtd.norm (L p).det).natAbs) →
        (∀ p ∈ S, Nat.Coprime p (Zsqrtd.norm (R p).det).natAbs) →
        (∀ p ∈ S, ∀ i j : Fin k, (p : GaussianInt) ^ (e p i) ∣ ((L p) * M * (R p)) i j) →
          ∑ p ∈ S, (∑ i : Fin k, (e p i : ℝ)) * Real.log (p : ℝ) ≤ Real.log ‖(M.det : ℂ)‖) ∧
    (((∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
          ∃ (q₀ : ℕ) (R₀ : ℝ),
            ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
              1 ≤ u → q₀ ≤ W.q →
              ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
              (∀ p ∈ W.primes, W.q ^ u < p) →
              R₀ ≤ ((W.q ^ u : ℕ) : ℝ) * W.margin →
              Nonempty (CMShtukaCarryTowerRealization W.toAllOdd)) →
        (RiemannHypothesis ∧ IntrinsicBetaCompletedRH)) ∧
      ((∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
          ∃ (q₀ : ℕ) (R₀ : ℝ),
            ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
              1 ≤ u → q₀ ≤ W.q →
              ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
              (∀ p ∈ W.primes, W.q ^ u < p) →
              R₀ ≤ ((W.q ^ u : ℕ) : ℝ) * W.margin →
              Nonempty (CMShtukaCarryTowerRealization W.toAllOdd)) →
        IntrinsicBetaCompletedRH) ∧
      ((∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
          ∃ (q₀ : ℕ) (B₀ : ℝ),
            ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
              1 ≤ u → q₀ ≤ W.q →
              ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
              (∀ p ∈ W.primes, W.q ^ u < p) →
              ∃ D : ArakelovLocalDetectorWindowWitness W (W.q ^ u), D.overhead ≤ B₀) →
        (RiemannHypothesis ∧ IntrinsicBetaCompletedRH))) := by
  refine ⟨⟨allOddScaleCalibratedWindow_inhabited,
      not_universal_allOddScaleCalibrated_carryTower,
      exists_split_gaussianPrime_ge⟩,
    ⟨not_RH_forces_asymptotic_splitPrime_cmShell_family,
      not_betaGRH_forces_asymptotic_splitPrime_cmShell_family,
      not_zetaRH_forces_asymptotic_splitPrime_cmShell_family⟩,
    splitPrime_subhalf_cancellation_refutes_asymptotic_cmShell_family,
    ?_,
    ⟨single_hypothesis_cm_carryTower_implies_RH_and_betaGRH,
      single_hypothesis_cm_carryTower_implies_standalone_betaGRH,
      single_hypothesis_arakelov_localDetector_implies_RH_and_betaGRH⟩⟩
  intro k M hM S hprimes L R e hcopL hcopR hdet
  exact (arakelov_localDetector_gram_slope_bound M hM S hprimes L R e hcopL hcopR hdet).2.2.2

/-- **Integrated CM Residue-Tower Isomorphism, Characteristic-Independent Zero-Share Rank,
Rectangular Bost–Arakelov Minor Filtration, Closed-Form Aperture / Hall Unfolding, & Three-Stage
Carry-Cascade Summary**:
Packages in one umbrella theorem:
1. Canonical CM residue-tower ring isomorphism `ZMod (q ^ j) ≃+* (GaussianInt ⧸ Ideal.span {α ^ j})`
   for every split Gaussian prime `α ∈ ℤ[i]` of odd prime norm `q = N(α)` (`q ≠ 2`) and every `j : ℕ`,
   paired with characteristic-independent zero-sum share cut-rank `= Fintype.card G` over **every**
   field `𝔽` (covering both characteristic `0` and characteristic `q ∣ |G|`);
2. Rectangular Bost–Arakelov–Hadamard minor slope bound on `ℤ[i]` certifying `¬(α ∣ Δ)` and
   `∑_{p ∈ S} ((E p : ℝ) / r) * log p ≤ log H_row` across any `r × r` submatrix nonsingular modulo `α`;
3. Closed-form CM aperture integral `(1 / 2) ∫_2^3 ((1 + t^2) √(1 + t^2))⁻¹ dt = cmApertureDelta > 1 / 38`
   paired with Hall's full-row-rank bilinear outer-product bijection `A.1 * (σ_v A).1ᵀ = v vᵀ` over
   every finite field `𝔽` (`1 ≤ d`, `2 d ≤ L`, including `v = 0`);
4. Three-stage Frobenius cascade decay `B₃ * exp(-(r₃ / 2)) / r₃ ≤ C₃ / (3 * m * log m)` paired with
   the concrete `CMDigitCircuitTowerData` single-hypothesis reducer for coupled
   `RiemannHypothesis ∧ IntrinsicBetaCompletedRH`. -/
theorem arakelov_submodular_carry_and_hall_unfolding_summary :
    ((∀ {α : GaussianInt} {q : ℕ}, Nat.Prime q → q ≠ 2 → Zsqrtd.norm α = (q : ℤ) →
        ∀ j : ℕ,
          Nonempty (ZMod (q ^ j) ≃+* (GaussianInt ⧸ Ideal.span ({α ^ j} : Set GaussianInt)))) ∧
      (∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
        {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
        (_ : ι₁) (_ : ι₂) (𝔽 : Type) [Field 𝔽],
          Module.finrank 𝔽 (LinearMap.range (zeroSumShareCutMatrix G ι₁ ι₂ 𝔽).mulVecLin) =
            Fintype.card G)) ∧
    (∀ {m n r : ℕ}, 1 ≤ r → ∀ (U : Matrix (Fin m) (Fin n) GaussianInt)
      {α : GaussianInt} (rIdx : Fin r → Fin m) (cIdx : Fin r → Fin n),
      ((U.submatrix rIdx cIdx).map
        (Ideal.Quotient.mk (Ideal.span ({α} : Set GaussianInt)))).det ≠ 0 →
      ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
      ∀ (L : ℕ → Matrix (Fin m) (Fin m) GaussianInt) (e : ℕ → Fin m → ℕ) (E : ℕ → ℕ),
        (∀ p ∈ S, Nat.Coprime p (Zsqrtd.norm (L p).det).natAbs) →
        (∀ p ∈ S, ∀ a : Fin m, ∀ b : Fin n,
          (p : GaussianInt) ^ (e p a) ∣ ((L p) * U) a b) →
        (∀ p ∈ S, ∀ J : Finset (Fin m), J.card = r → E p ≤ ∑ a ∈ J, e p a) →
        ∀ {H_row : ℝ}, 0 < H_row →
        (∀ u : Fin r,
          (∑ v : Fin r, ‖((U (rIdx u) (cIdx v) : GaussianInt) : ℂ)‖ ^ 2) ≤ H_row ^ 2) →
        ¬(α ∣ (U.submatrix rIdx cIdx).det) ∧
          ∑ p ∈ S, ((E p : ℝ) / (r : ℝ)) * Real.log (p : ℝ) ≤ Real.log H_row) ∧
    (((1 / 2 : ℝ) * (∫ t in (2 : ℝ)..3, 1 / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) =
          cmApertureDelta ∧
        (1 / 38 : ℝ) < cmApertureDelta) ∧
      (∀ {d L : ℕ}, 1 ≤ d → 2 * d ≤ L →
        ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] (v : Fin d → 𝔽),
          ∃ σ : FullRowRankMatrix d L 𝔽 ≃ FullRowRankMatrix d L 𝔽,
            ∀ A : FullRowRankMatrix d L 𝔽,
              A.1 * (σ A).1.transpose = Matrix.of (fun i j : Fin d => v i * v j))) ∧
    ((∀ {m : ℕ}, 2 ≤ m → ∀ {κ C₀ r₃ B₃ C₃ : ℝ},
        0 < κ → 12 / κ ≤ C₀ → (κ * C₀ / 2) * Real.log (m : ℝ) ≤ r₃ →
        0 ≤ C₃ → B₃ ≤ C₃ * (m : ℝ) ^ 2 →
          B₃ * Real.exp (-(r₃ / 2)) / r₃ ≤ C₃ / (3 * (m : ℝ) * Real.log (m : ℝ))) ∧
      ((∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
          ∃ (q₀ : ℕ) (R₀ : ℝ),
            ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
              1 ≤ u → q₀ ≤ W.q →
              ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
              (∀ p ∈ W.primes, W.q ^ u < p) →
              R₀ ≤ ((W.q ^ u : ℕ) : ℝ) * W.margin →
              Nonempty (CMDigitCircuitTowerData W u)) →
        (RiemannHypothesis ∧ IntrinsicBetaCompletedRH))) := by
  refine ⟨⟨fun hq hq2 hnorm j => ⟨cmResidueTowerRingEquiv hq hq2 hnorm j⟩,
      fun G _ _ _ _ _ _ _ _ _ i₀ j₀ 𝔽 _ =>
        zeroSumShareCutMatrix_rank_eq_card_over_any_field G i₀ j₀ 𝔽⟩,
    ?_,
    ⟨⟨cmApertureDelta_integral_and_lower_bound.1,
        cmApertureDelta_integral_and_lower_bound.2.1⟩,
      fun hd hL 𝔽 _ _ _ v => (fullRowRank_outerProduct_bijection hd hL 𝔽 v).2⟩,
    ⟨fun hm _ _ _ _ _ hκ hC₀ hr₃ hC₃ hB₃ =>
        (threeStage_frobenius_cascade_bound hm hκ hC₀ hr₃ hC₃ hB₃).2.2,
      single_hypothesis_cmDigitCircuit_implies_RH_and_betaGRH⟩⟩
  intro m n r hr U α rIdx cIdx hmod S hprimes L e E hcopL hdetect hmin H_row hH hrow
  rcases rectangular_arakelov_minor_slope_bound hr U rIdx cIdx hmod S hprimes L e E
    hcopL hdetect hmin hH hrow with ⟨hnot_α, _, hleft, hright⟩
  exact ⟨hnot_α, hleft.trans hright⟩

/-- **Integrated Rank-2 & Quaternionic Absolute Shtuka, Two-Curve CM Parallax, Localized `ℤ_(p)` Buium Jets, & BSD Architecture Summary**:
Packages in one umbrella theorem:
1. Unimodular integral CM-parallax decomposition of companion rank-2 Frobenius matrices
   `rankTwoFrobeniusMat p a_p = (p - 1) • (1 - cuspParallaxMat) + cmGaussianMat + a_p • cmParallaxProjector`
   with `det(1 - Φ) = p + 1 - a_p`, paired with the definite-quaternion `M_2(ℝ)` no-go theorem and
   exact rank-`4` supersingular quaternion-order reduced-norm counts `ℍ[ℤ, -1, -p]` (`E_lem`, `p ≡ 3 mod 4`)
   and `ℍ[ℤ, -1, 1, -p]` (`E_eq^min`, `p ≡ 2 mod 3` including `p = 2`);
2. Entire analytic continuation (`Differentiable ℂ`) of Mathlib `DirichletCharacter.LFunction`s for
   `χ_3` and `χ_12`, balanced `r`-leg signed shtuka origin-shift invariance (`∑ μ_i = 0`), and
   Yun–Zhang's `r`-leg sheet-flip eigenvalue `(yunZhangFlipOp d)^[r] χ_S = (d - 2 |S|)^r • χ_S`;
3. Integral two-prime Eisenstein-ideal Bézout recovery of cuspidal components `w_E` with zero
   denominators (verified explicitly on `389a1` with `(-1) * #E(𝔽_2) + 1 * #E(𝔽_3) = -5 + 6 = 1`);
4. All-primes biquadratic Buium arithmetic `1`-jet equations on `E_lem` (all odd `p ≥ 3`) and
   `E_eq^min` (all `p ≠ 3`, smooth modulo `2` at `p = 2`), upgraded to localized `ℤ_(p)` rational-point
   Buium `1`-jets `ratBuiumDeriv p` across all infinite-order rational points `(x, y) ∈ E(ℚ)` of any
   Weierstrass curve over `ℚ`;
5. All-order Hasse-derivative base-change Taylor isolation at order `r` paired with bilinear
   height-Gram rank-`r` linear independence. -/
theorem rank_two_parallax_shtuka_bsd_summary :
    ((∀ p a_p : ℤ,
        (1 - rankTwoFrobeniusMat p a_p).det = p + 1 - a_p ∧
        rankTwoFrobeniusMat p a_p =
          (p - 1) • (1 - cuspParallaxMat) + cmGaussianMat + a_p • cmParallaxProjector) ∧
      (∀ (M : Matrix (Fin 2) (Fin 2) ℝ),
        M * cmGaussianMatReal = -(cmGaussianMatReal * M) →
          ∀ p : ℝ, 0 < p → M ^ 2 ≠ (-p) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
        quatReducedNorm ((⟨0, 0, 1, 0⟩ : ℍ[ℤ, -1, -(p : ℤ)]) - 1) =
          (Fintype.card (lemniscaticPoints p) + 1 : ℤ)) ∧
      (∀ (p : ℕ) [Fact p.Prime], p % 3 = 2 →
        quatReducedNorm ((⟨0, 0, 1, 0⟩ : ℍ[ℤ, -1, 1, -(p : ℤ)]) - 1) =
          (Fintype.card (equianharmonicPoints p) + 1 : ℤ))) ∧
    (Differentiable ℂ intrinsicChi3Dirichlet.LFunction ∧
      Differentiable ℂ intrinsicChi12Dirichlet.LFunction ∧
      (∀ {A : Type*} [AddCommGroup A] {r : ℕ} (μ : Fin r → ℤ),
        (∑ i : Fin r, μ i) = 0 → ∀ (P : Fin r → A) (O₀ : A),
          balancedLegDivisor μ (fun i => P i + O₀) = balancedLegDivisor μ P) ∧
      (∀ {d : ℕ} (S : Finset (Fin d)) (r : ℕ),
        (yunZhangFlipOp d)^[r] (walshSheetBasis (R := ℤ) S) =
          fun ε => ((d : ℤ) - 2 * (S.card : ℤ)) ^ r * walshSheetBasis S ε)) ∧
    ((∀ {M : Type*} [AddCommGroup M] (T₁ T₂ : M →+ M) (p₁ a₁ p₂ a₂ u₁ u₂ : ℤ) (w_Eis w_E : M),
        T₁ w_Eis = (p₁ + 1) • w_Eis → T₁ w_E = a₁ • w_E →
        T₂ w_Eis = (p₂ + 1) • w_Eis → T₂ w_E = a₂ • w_E →
        u₁ * (p₁ + 1 - a₁) + u₂ * (p₂ + 1 - a₂) = 1 →
          u₁ • eisensteinAnnihilator T₁ p₁ (w_Eis + w_E) +
            u₂ • eisensteinAnnihilator T₂ p₂ (w_Eis + w_E) = w_E) ∧
      ((curve389a1AffineFinset 2).card + 1 = 5 ∧
        (curve389a1AffineFinset 3).card + 1 = 6 ∧
        (-1 : ℤ) * (((curve389a1AffineFinset 2).card + 1 : ℕ) : ℤ) +
          1 * (((curve389a1AffineFinset 3).card + 1 : ℕ) : ℤ) = 1)) ∧
    ((∀ {p : ℕ}, Nat.Prime p → p ≠ 2 → ∀ u v : GaussianInt, v ^ 2 = u ^ 3 - u →
        2 * v ^ p * gaussianBuiumDeriv p v - (3 * u ^ (2 * p) - 1) * gaussianBuiumDeriv p u +
          (p : GaussianInt) * (gaussianBuiumDeriv p v) ^ 2 -
          3 * (p : GaussianInt) * u ^ p * (gaussianBuiumDeriv p u) ^ 2 -
          (p : GaussianInt) ^ 2 * (gaussianBuiumDeriv p u) ^ 3 +
          addDefect (gaussianBuiumDeriv p) (u ^ 3 - u) u = 0) ∧
      (∀ {p : ℕ}, Nat.Prime p → p ≠ 3 → ∀ u v : HalfQuadInt 1, v ^ 2 + v = u ^ 3 →
        (2 * v ^ p + 1) * eisensteinBuiumDeriv p v -
          3 * u ^ (2 * p) * eisensteinBuiumDeriv p u +
          (p : HalfQuadInt 1) * (eisensteinBuiumDeriv p v) ^ 2 -
          3 * (p : HalfQuadInt 1) * u ^ p * (eisensteinBuiumDeriv p u) ^ 2 -
          (p : HalfQuadInt 1) ^ 2 * (eisensteinBuiumDeriv p u) ^ 3 +
          addDefect (eisensteinBuiumDeriv p) (v ^ 2) v = 0) ∧
      (∀ {p : ℕ}, Nat.Prime p → ∀ (a : ℤ) {b : ℕ}, b ≠ 0 → Nat.Coprime p b →
        ∃ num : ℤ, ratBuiumDeriv p ((a : ℚ) / (b : ℚ)) = (num : ℚ) / ((b ^ p : ℕ) : ℚ) ∧
          Nat.Coprime p (b ^ p)) ∧
      (∀ (a₁ a₂ a₃ a₄ a₆ : ℚ) {p : ℕ}, p ≠ 0 → ∀ {x y : ℚ},
        y ^ 2 + a₁ * x * y + a₃ * y = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆ →
        let dx := ratBuiumDeriv p x
        let dy := ratBuiumDeriv p y
        (p : ℚ) * ((2 * y ^ p + a₁ * x ^ p + a₃) * dy -
          (3 * (x ^ p) ^ 2 + 2 * a₂ * x ^ p + a₄ - a₁ * y ^ p) * dx +
          (p : ℚ) * (dy ^ 2 + a₁ * dx * dy - a₂ * dx ^ 2 - 3 * x ^ p * dx ^ 2) -
          (p : ℚ) ^ 2 * dx ^ 3) =
        ((x ^ p) ^ 3 + a₂ * (x ^ p) ^ 2 + a₄ * x ^ p + a₆) -
          ((y ^ p) ^ 2 + a₁ * x ^ p * y ^ p + a₃ * y ^ p))) ∧
    ((∀ {R : Type*} [CommRing R] (f g : R[X]) (s₀ : R) (r : ℕ),
        (∀ k < r, (hasseDeriv k f).eval s₀ = 0) →
          (hasseDeriv r (f * g)).eval s₀ = (hasseDeriv r f).eval s₀ * g.eval s₀) ∧
      (∀ {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {r : ℕ}
        (B : V →ₗ[K] V →ₗ[K] K) (z : Fin r → V),
        IsUnit (bilinearGramMatrix B z).det → LinearIndependent K z)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩,
    ⟨conductor12_dirichlet_LFunctions_entire.2.2.1,
      conductor12_dirichlet_LFunctions_entire.2.2.2.1,
      multiLegSignedShtuka_invariance_count_and_pushforward.{_, 0}.1, fun S r => ?_⟩,
    ⟨?_, curve389a1_bezout_and_rational_jet_benchmark.2.1⟩,
    ⟨biquadratic_elliptic_buium_first_jet_equations.1,
      biquadratic_elliptic_buium_first_jet_equations.2.1,
      fun hp a _ hb hcop => ratBuiumDeriv_p_integral hp a hb hcop,
      fun a₁ a₂ a₃ a₄ a₆ _ hp _ _ hcurve =>
        weierstrass_ratBuiumDeriv_first_jet_equation a₁ a₂ a₃ a₄ a₆ hp hcurve⟩,
    ⟨fun f g s₀ r hvan => (hasseDeriv_baseChange_parallax_isolation f g s₀ r).2 hvan,
      fun B z hdet => bilinearGramMatrix_isUnit_det_implies_linearIndependent B z hdet⟩⟩
  · intro p a_p
    rcases rankTwoFrobeniusMat_bsd_and_parallax_properties p a_p with
      ⟨_, _, _, hdet1, _, _, _, hpar⟩
    exact ⟨hdet1, hpar⟩
  · intro M hanti p hp
    exact (no_real_mat2_anticommutes_cmGaussian_sq_neg_pos M hanti).2.2.2 p hp
  · intro p _ hp3
    exact (supersingular_cm_quaternion_orders_and_hurwitz.1 p hp3).2.2.2.1
  · intro p _ hp2mod3
    exact (supersingular_cm_quaternion_orders_and_hurwitz.2.1 p hp2mod3).2.2.2
  · have h := (yunZhangFlipOp_iter_eigenvalue (R := ℤ) S).2 r
    simp only [Int.cast_id] at h
    exact h
  · intro M _ T₁ T₂ p₁ a₁ p₂ a₂ u₁ u₂ w_Eis w_E h1 h2 h3 h4 hbez
    have h := eisensteinIdeal_annihilation_and_bezout_recovery.2
      T₁ T₂ p₁ a₁ p₂ a₂ u₁ u₂ 1 w_Eis w_E h1 h2 h3 h4 hbez
    rwa [one_smul] at h

/-- **Integrated Biquadratic Quadratic-Reciprocity Parallax, Non-Collapsing Rank-`r` Buium Jet Wronskian, Analytic Taylor BSD Isolation, Super-Positivity, & Two-Way Height Gram Summary**:
Packages in one umbrella theorem:
1. Quadratic-reciprocity mod-`12` ordinary/supersingular/`ℚ(√3)` parallax across `{E_lem, E_eq}`
   paired with joint all-primes `Spec ℤ` smooth-reduction & Buium `p`-derivation coverage (`∀ p ≥ 2`);
2. Non-collapsing `(r + 1) × (r + 1)` Buium arithmetic jet Wronskian determinants over `ℤ`, `ℤ[i]`,
   and `ℤ[ω]` (`(p : ℤ) ∣ (det - 1)` and `det ≠ 0` for **every** prime `p ≥ 2` and **every** rank `r ≥ 0`,
   overcoming `(Spec ℤ)^r = Spec ℤ`);
3. Balanced `r`-leg CM torus shtuka fiber counts (`#E(𝔽_p)` split, `(p + 1)^2` inert) and analytic
   orbital `r`-th central Taylor derivative matching `(d - 2j)^r` with root-number parity vanishing;
4. Analytic `ContDiffAt` `iteratedDeriv` BSD base-change Taylor isolation (`(L_E · L_twist)^(r)(s₀) = L_E^(r)(s₀) · L_twist(s₀)`)
   paired with Yun–Zhang Appendix B critical-line super-positivity (`0 < coeff (r₀ + 2 i)`);
5. Two-way positive-definite real inner-product height Gram determinant equivalence
   `0 ≤ (heightGramMatrix z).det ∧ (0 < (heightGramMatrix z).det ↔ LinearIndependent ℝ z)`. -/
theorem biquadratic_buiumJet_analyticTaylor_bsd_summary :
    ((∀ {p : ℕ} [Fact p.Prime], p ≠ 2 → p ≠ 3 →
        legendreSym p (-1) = biquadChi4 p ∧
        legendreSym p 3 = biquadChi12 p ∧
        legendreSym p (-3) = biquadChi3 p ∧
        (p % 12 = 5 → IsSquare (-1 : ZMod p) ∧ Fintype.card (equianharmonicPoints p) = p) ∧
        (p % 12 = 7 → Fintype.card (lemniscaticPoints p) = p ∧ IsSquare (-3 : ZMod p)) ∧
        (p % 12 = 11 → Fintype.card (lemniscaticPoints p) = p ∧
          Fintype.card (equianharmonicPoints p) = p ∧ IsSquare (3 : ZMod p))) ∧
      (∀ p : ℕ, Nat.Prime p →
        ((lemniscaticCurve (ZMod p)).Δ ≠ 0 ∧
          ∀ z : GaussianInt,
            (p : GaussianInt) * gaussianBuiumDeriv p z = gaussianLambdaPsi p z - z ^ p) ∨
        ((minimalEquianharmonicCurve (ZMod p)).Δ ≠ 0 ∧
          ∀ z : HalfQuadInt 1,
            (p : HalfQuadInt 1) * eisensteinCMBuiumDeriv p z = eisensteinLambdaPsi p z - z ^ p))) ∧
    (∀ r : ℕ,
      (∀ {p : ℕ}, Nat.Prime p →
        (p : ℤ) ∣ ((intBuiumJetMatrix p r).det - 1) ∧ (intBuiumJetMatrix p r).det ≠ 0) ∧
      (∀ {p : ℕ}, Nat.Prime p → p ≠ 2 → (gaussianBuiumJetMatrix p r).det ≠ 0) ∧
      (∀ {p : ℕ}, Nat.Prime p → p ≠ 3 → (eisensteinBuiumJetMatrix p r).det ≠ 0)) ∧
    ((∀ {r : ℕ} (μ : Fin r → ℤ) {p : ℕ} [Fact p.Prime] {π : GaussianInt},
        (p : GaussianInt) = π * star π → ∀ P : Fin r → GaussianPeriodTorus,
          Nat.card (MultiLegShtukaSolutions (star π - 1) μ P) =
            ((p : ℤ) + 1 - 2 * π.re).natAbs) ∧
      (∀ (d : ℕ) (logq : ℂ) (c : ℕ → ℂ) (r : ℕ),
        iteratedDeriv r (analyticOrbitalPoly d logq c) 0 =
          logq ^ r *
            ∑ j ∈ Finset.range (d + 1), ((((d : ℤ) - 2 * (j : ℤ)) ^ r : ℤ) : ℂ) * c j ∧
        ∀ ε : ℕ, Odd (r + ε) → (∀ j ≤ d, c (d - j) = (-1 : ℂ) ^ ε * c j) →
          (∑ j ∈ Finset.range (d + 1), ((((d : ℤ) - 2 * (j : ℤ)) ^ r : ℤ) : ℂ) * c j) = 0)) ∧
    ((∀ {𝕜 : Type} [NontriviallyNormedField 𝕜] {L_E L_twist : 𝕜 → 𝕜} {r : ℕ} {s₀ : 𝕜},
        ContDiffAt 𝕜 (r : ℕ∞) L_E s₀ → ContDiffAt 𝕜 (r : ℕ∞) L_twist s₀ →
        (∀ j < r, iteratedDeriv j L_E s₀ = 0) →
          iteratedDeriv r (fun s => L_E s * L_twist s) s₀ =
            iteratedDeriv r L_E s₀ * L_twist s₀) ∧
      (∀ (r₀ : ℕ) (γ : List ℝ), (∀ t ∈ γ, t ≠ 0) →
        ∀ i ≤ γ.length, 0 < (criticalLineModelPoly r₀ γ).coeff (r₀ + 2 * i))) ∧
    (∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {r : ℕ} (z : Fin r → V),
      0 ≤ (heightGramMatrix z).det ∧
      (0 < (heightGramMatrix z).det ↔ LinearIndependent ℝ z)) := by
  refine ⟨⟨?_, ?_⟩, buiumJetWronskian_det_mod_prime_and_ne_zero, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro p _ hp2 hp3
    rcases biquadCharacters_eq_legendreSym (p := p) hp2 hp3 with ⟨h1, h2, h3⟩
    rcases twoCurve_ordinary_supersingular_mod12_parallax (p := p) hp2 hp3 with ⟨h5, h7, h11⟩
    exact ⟨h1, h2, h3, h5, h7, h11⟩
  · intro p hp
    rcases all_primes_specZ_cm_buium_parallax p hp with ⟨hΔ, _, hδ⟩ | ⟨hΔ, _, hδ⟩
    · exact Or.inl ⟨hΔ, hδ⟩
    · exact Or.inr ⟨hΔ, hδ⟩
  · intro r μ p _ π hfac P
    exact (multiLeg_cm_shtuka_fiber_counts_and_superposition μ).1 hfac P
  · intro d logq c r
    exact analyticOrbital_iteratedDeriv_zero_and_parity_vanishing d logq c r
  · intro 𝕜 _ L_E L_twist r s₀ hE hT hvan
    exact (bsd_baseChange_iteratedDeriv_isolation hE hT hvan).1
  · intro r₀ γ hnz i hi
    exact (criticalLine_hadamardPoly_superPositivity r₀ γ).2.2.2 hnz i hi
  · intro V _ _ r z
    rcases heightGramMatrix_det_pos_iff_linearIndependent z with ⟨_, ⟨_, hnn⟩, hiff⟩
    exact ⟨hnn, hiff⟩

/-- **Integrated Buium Logarithmic Character, Bicyclic Mod-`ℓ` Rank-`r` Certifier, Rank-2 BSD Benchmarks (`389a1` & `E_lem^(17)`), & CM Twist Period-Regulator Summary**:
Packages in one umbrella theorem:
1. Universal formal-logarithm `p`-adic integrality (`padicValNat p m ≤ m - 1` for all `p ≥ 2, m ≥ 1`
   and `padicValNat p m < m - 1` for all odd `p ≥ 3, m ≥ 2`), `p^2` quadratic log defect cancellation,
   and exact real-log additivity `buiumRealLogChar p (formalGroup1p p x y) = buiumRealLogChar p x + buiumRealLogChar p y`;
2. Universal bicyclic mod-`ℓ` rank-`r` Mordell–Weil `ℤ`-linear independence certification in any
   commutative group `A` whose torsion exponent `t` is coprime to `ℓ`;
3. Concrete rank-`2` non-CM (`389a1`) and CM (`E_lem^(17) : v^2 = u^3 - 17 u`) benchmark certificates:
   `(2, 3)` Bézout–Eisenstein recovery on `389a1`, actual Mathlib `(curve389a1 (ZMod 11)).toAffine.Point`
   non-double `G \ 2G` rank-`2` certification, rational Weierstrass group addition on `E_lem^(17)`,
   and nonzero `4`-leg balanced Buium `2`-jet determinants across `{2, 3, 5}`;
4. Chowla–Selberg CM twist Néron period scaling (`lemniscaticTwistRealPeriod (D^2) = lemniscaticTwistRealPeriod 1 / √D`)
   and strictly positive BSD regulator-period normalization isolating the rational Sha invariant from
   `(L_E · L_twist)^(r)(s₀)`. -/
theorem buium_logCharacter_rankTwo_benchmarks_bsd_summary :
    ((∀ {p : ℕ}, Nat.Prime p →
        (∀ {m : ℕ}, 1 ≤ m → padicValNat p m ≤ m - 1) ∧
        (p ≠ 2 → ∀ {m : ℕ}, 2 ≤ m → padicValNat p m < m - 1)) ∧
      (∀ {R : Type} [CommRing R] (p x y : R),
        p ^ 2 ∣
          (buiumQuadLogMap p (formalGroup1p p x y) - buiumQuadLogMap p x - buiumQuadLogMap p y)) ∧
      (∀ {p x y : ℝ}, p ≠ 0 → 0 < 1 + p * x → 0 < 1 + p * y →
        buiumRealLogChar p (formalGroup1p p x y) = buiumRealLogChar p x + buiumRealLogChar p y)) ∧
    (∀ {A V : Type} [AddCommGroup A] [AddCommGroup V] {ℓ : ℕ} [Fact ℓ.Prime]
      [Module (ZMod ℓ) V] {t : ℕ}, Nat.Coprime t ℓ →
      (∀ x : A, (∃ n : ℕ, n ≠ 0 ∧ n • x = 0) → t • x = 0) →
      ∀ {r : ℕ} (P : Fin r → A) (π : A →+ V),
        LinearIndependent (ZMod ℓ) (fun i : Fin r => π (P i)) →
        LinearIndependent ℤ P) ∧
    ((Nat.Prime 389 ∧
        Int.gcd ((2 : ℤ) + 1 - trace389a1 2) ((3 : ℤ) + 1 - trace389a1 3) = 1 ∧
        balancedBuiumTwoJetDet 2 ![1, -1, 1, -1] ![1, 1, -1, -1] ![1, 4, 3, 6] = 270 ∧
        balancedBuiumTwoJetDet 3 ![1, -1, 1, -1] ![1, 1, -1, -1] ![1, 4, 3, 6] = -2394560 ∧
        balancedBuiumTwoJetDet 5 ![1, -1, 1, -1] ![1, 1, -1, -1] ![1, 4, 3, 6] = -565289727003525888) ∧
      (letI : Fact (Nat.Prime 11) := ⟨by decide⟩
       ∃ (P₁ P₂ P₁₂ : (curve389a1 (ZMod 11)).toAffine.Point),
        P₁ + P₂ = P₁₂ ∧
        (∀ Q : (curve389a1 (ZMod 11)).toAffine.Point, Q + Q ≠ P₁) ∧
        (∀ Q : (curve389a1 (ZMod 11)).toAffine.Point, Q + Q ≠ P₂) ∧
        (∀ Q : (curve389a1 (ZMod 11)).toAffine.Point, Q + Q ≠ P₁ + P₂) ∧
        (∀ {A : Type} [AddCommGroup A] {t : ℕ}, Odd t →
          (∀ x : A, (∃ n : ℕ, n ≠ 0 ∧ n • x = 0) → t • x = 0) →
          ∀ (Q₁ Q₂ : A) (red₁₁ : A →+ (curve389a1 (ZMod 11)).toAffine.Point),
            red₁₁ Q₁ = P₁ → red₁₁ Q₂ = P₂ → LinearIndependent ℤ ![Q₁, Q₂])) ∧
      ((∃ (Q₁ Q₂ Q₁₂ : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point), Q₁ + Q₂ = Q₁₂) ∧
        balancedBuiumTwoJetDet 2 ![1, -1, 1, -1] ![1, 1, -1, -1] ![-1, -4, 9, 17] = -319410 ∧
        balancedBuiumTwoJetDet 3 ![1, -1, 1, -1] ![1, 1, -1, -1] ![-1, -4, 9, 17] = 738380165120)) ∧
    ((∀ {D : ℝ}, 0 < D →
        lemniscaticTwistRealPeriod (D ^ 2) = lemniscaticTwistRealPeriod 1 / Real.sqrt D) ∧
      (∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {r : ℕ}
        (z : Fin r → V), LinearIndependent ℝ z →
        ∀ {Ω_E C_Tam T_tors S s₀ : ℝ}, 0 < Ω_E → 0 < C_Tam → 0 < T_tors →
        ∀ {L_E L_twist : ℝ → ℝ},
          ContDiffAt ℝ (r : ℕ∞) L_E s₀ → ContDiffAt ℝ (r : ℕ∞) L_twist s₀ →
          (∀ j < r, iteratedDeriv j L_E s₀ = 0) → L_twist s₀ ≠ 0 →
          iteratedDeriv r L_E s₀ / (Nat.factorial r : ℝ) =
            S * Ω_E * (heightGramMatrix z).det * C_Tam / (T_tors ^ 2) →
          0 < (Nat.factorial r : ℝ) * Ω_E * (heightGramMatrix z).det * C_Tam ∧
          S = (iteratedDeriv r (fun s => L_E s * L_twist s) s₀ * T_tors ^ 2) /
            ((Nat.factorial r : ℝ) * L_twist s₀ * Ω_E * (heightGramMatrix z).det * C_Tam))) := by
  refine ⟨⟨?_, ?_, ?_⟩,
    bicyclic_mod_prime_certifies_Z_linearIndependence.{0, 0},
    ⟨?_, curve389a1_mod11_bicyclic_nonDouble_and_rank_two, ?_⟩,
    ⟨cm_twist_neron_period_scaling_and_congruentNumber_law.2.2,
      bsd_baseChange_leadingConstant_isolation.{0}⟩⟩
  · intro p hp
    exact padicValNat_le_pred_and_lt_for_odd_prime hp
  · intro R _ p x y
    exact (buium_logCharacter_cocycle_cancellation_and_multiLeg_linearity.{0, 0, 0}.2.1 p x y).2
  · exact buium_logCharacter_cocycle_cancellation_and_multiLeg_linearity.{0, 0, 0}.2.2.1
  · rcases benchmark_389a1_eisenstein_bezout_and_buium_twoJet with
      ⟨⟨hp389, _⟩, ⟨_, _, _, _, _, hgcd, _⟩, _, ⟨_, _, hd2, hd3, hd5⟩⟩
    exact ⟨hp389, hgcd, hd2, hd3, hd5⟩
  · rcases benchmark_lemniscaticTwist17_groupLaw_and_buium_twoJet with
      ⟨_, ⟨Q₁, Q₂, Q₁₂, hadd, _⟩, _, ⟨hd2, hd3⟩⟩
    exact ⟨⟨Q₁, Q₂, Q₁₂, hadd⟩, hd2, hd3⟩

/-- **Integrated Klein-Four Root-Number Shield, Jacquet–Langlands Split/Inert Antithesis,
Biquadratic `ℚ(ζ_12)` Four-Sector Synthesis, & Brandt Modular-Degree (`40`) Summary**:
Packages in one umbrella theorem:
1. Universal Klein-four `(ℤ / 12 ℤ)ˣ` root-number shield for every even-rank curve (`ε_E = 1`) with
   `gcd(N_E, 6) = 1`: `(ε_{χ_4}, ε_{χ_3}, ε_{χ_12})` satisfies `ε_{χ_12} = ε_{χ_4} · ε_{χ_3}` and
   never equals `(-1, -1, -1)`;
2. Imaginary-quadratic Jacquet–Langlands split-vs.-inert root-number antithesis (`χ(N_E) = +1`
   classical `GL_2` Heegner split `⟺ ε(E ⊗ χ) = -1`; `χ(N_E) = -1` definite-quaternion `K ↪ B_{N_E, ∞}`
   inertness `⟺ ε(E ⊗ χ) = +1`), paired with `(17 + 10 i)(17 - 10 i) = 389` and supersingular
   `#equianharmonicPoints 389 = 389`, `#lemniscaticPoints 571 = 571`, `#lemniscaticPoints 563 = #equianharmonicPoints 563 = 563`;
3. Biquadratic `Gal(ℚ(i, √-3) / ℚ) ≅ (ℤ / 2 ℤ)^2` zero-trace anti-invariant `ℤ`-linear independence
   extending any rational basis `P₁, …, P_r ∈ A^(+, +)` by `Q₄ ∈ A^(-, +)` and `Q₁₂ ∈ A^(-, -)` to
   rank `r + 2`;
4. Weighted Brandt cuspidal degree orthogonality `(d_p - a_p) · ∑ vL_i = 0` paired with Eichler's
   mass sum `∑ 3 / w_i = 97` (`4 · 97 = 389 - 1`) and exact Ribet–Takahashi Brandt modular-degree
   identity `∑_{i < 33} w_i · v_{E, i}^2 = 40 = deg(φ_{389a1})`. -/
theorem jacquetLanglands_kleinFour_brandt_bsd_summary :
    (∀ N_E : ℤ, N_E % 2 ≠ 0 → N_E % 3 ≠ 0 →
      quadTwistRootNumber 1 chi12Int N_E =
        quadTwistRootNumber 1 chi4Int N_E * quadTwistRootNumber 1 chi3Int N_E ∧
      (quadTwistRootNumber 1 chi4Int N_E = 1 ∨
        quadTwistRootNumber 1 chi3Int N_E = 1 ∨
        quadTwistRootNumber 1 chi12Int N_E = 1)) ∧
    ((∀ (χ : ℤ → ℤ), (∀ a b : ℤ, χ (a * b) = χ a * χ b) → χ (-1) = -1 →
        ∀ N_E : ℤ, (χ N_E = 1 ∨ χ N_E = -1) →
          (χ N_E = 1 ↔ quadTwistRootNumber 1 χ N_E = -1) ∧
          (χ N_E = -1 ↔ quadTwistRootNumber 1 χ N_E = 1)) ∧
      ((⟨17, 10⟩ : GaussianInt) * star (⟨17, 10⟩ : GaussianInt) = (389 : GaussianInt))) ∧
    (∀ {A : Type} [AddCommGroup A] [NoZeroSMulDivisors ℤ A] (σ₄ σ₃ : A →+ A),
      (∀ x : A, σ₄ (σ₄ x) = x) → (∀ x : A, σ₃ (σ₃ x) = x) → (∀ x : A, σ₄ (σ₃ x) = σ₃ (σ₄ x)) →
      ∀ {r : ℕ} (P : Fin r → A) (Q₄ Q₁₂ : A),
        LinearIndependent ℤ P → (∀ i : Fin r, σ₄ (P i) = P i ∧ σ₃ (P i) = P i) →
        Q₄ ≠ 0 → σ₄ Q₄ = -Q₄ → σ₃ Q₄ = Q₄ →
        Q₁₂ ≠ 0 → σ₄ Q₁₂ = -Q₁₂ → σ₃ Q₁₂ = -Q₁₂ →
          Q₄ + σ₄ Q₄ = 0 ∧ Q₁₂ + σ₄ Q₁₂ = 0 ∧ LinearIndependent ℤ (Fin.append P ![Q₄, Q₁₂])) ∧
    ((∀ {ι R : Type} [Fintype ι] [CommRing R] (B : Matrix ι ι R) (w : ι → R) (d_p a_p : R),
        (∀ i j : ι, w j * B i j = w i * B j i) → (∀ i : ι, ∑ j : ι, B i j = d_p) →
        ∀ vL : ι → R, (∀ j : ι, ∑ i : ι, vL i * B i j = a_p * vL j) →
          (d_p - a_p) * (∑ i : ι, vL i) = 0) ∧
      (∑ i : Fin 33, (3 : ℤ) / brandt389a1Weights i = 97 ∧
        ∑ i : Fin 33, brandt389a1Vec i = 0 ∧
        ∑ i : Fin 33, brandt389a1Weights i * (brandt389a1Vec i) ^ 2 = 40)) := by
  refine ⟨kleinFour_biquadratic_rootNumber_shield.1, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro χ hmul hodd N_E hunit
    exact (jacquetLanglands_split_inert_antithesis_and_fourClass_carriers.1 χ hmul hodd N_E hunit).2
  · exact jacquetLanglands_split_inert_antithesis_and_fourClass_carriers.2.1.1
  · intro A _ _ σ₄ σ₃ h4 h3 hcomm r P Q₄ Q₁₂ hli hP hQ4nz hQ4_4 hQ4_3 hQ12nz hQ12_4 hQ12_3
    rcases (biquadratic_galois_sector_decomposition_and_independence σ₄ σ₃ h4 h3 hcomm).2
      P Q₄ Q₁₂ hli hP hQ4nz hQ4_4 hQ4_3 hQ12nz hQ12_4 hQ12_3 with ⟨ht4, ht12, _, _, hli'⟩
    exact ⟨ht4, ht12, hli'⟩
  · intro ι R _ _ B w d_p a_p hsym hrow vL heig
    exact (brandtWeightedSelfAdjoint_cuspidal_orthogonality B w d_p a_p hsym hrow vL heig).2.2
  · rcases brandt389a1_eichlerMass_and_modularDegree_forty with ⟨⟨hm, _⟩, ⟨hv0, _⟩, h40⟩
    exact ⟨hm, hv0, h40⟩

/-- **Integrated Good-Prime Reduction Homomorphism, Formal-Group Torsion Injectivity, Elliptic Buium Characters, Unconditional Rational Rank `≥ 2` (`389a1` & `E_lem^(17)`), & Balanced `4`-Leg Regulator Factorization Summary**:
Packages in one umbrella theorem:
1. Universal Weierstrass denominator valuation balance `3 v_p(x.den) = 2 v_p(y.den)` (`p ∣ x.den ↔ p ∣ y.den`)
   and general good-prime rational-to-`𝔽_p` reduction homomorphism `weierstrassGoodReductionHom : E(ℚ) →+ E(𝔽_p)`
   across every `W : WeierstrassCurve ℤ` and every good prime `p ≥ 2`;
2. Exact `ℤ_(p)` elliptic formal-group additive linearizations (`mod p^(2m)` for arbitrary `W` and
   `mod p^(3m)` when `W.a₁ = 0`), formal-group torsion-freeness `formalGroupKernel_torsionFree_of_a1_zero`
   across all good primes `p ≥ 2` (`W.a₁ = 0`), and mod-`p` / mod-`p^2` elliptic Buium formal-logarithm
   differential characters (`ellipticBuiumModChar`, `ellipticBuiumModSqChar`) annihilating `E(ℚ)_tors`
   and commuting linearly with origin-shifted balanced `r`-leg signed shtuka divisors;
3. **Unconditional zero-hypothesis rational Mordell–Weil rank `≥ 2` certificates** on both:
   - non-CM `curve389a1` (`E_389(ℚ)_tors = {0}` and `∃ P₁ P₂ : E_389(ℚ), LinearIndependent ℤ ![P₁, P₂]`), and
   - CM `E_lem^(17) : v^2 = u^3 - 17 u` (`∀ T ∈ E_lem^(17)(ℚ)_tors, 2 • T = 0`, `∃ T₀ ≠ 0, 2 • T₀ = 0`,
     and `∃ Q₁ Q₂ : E_lem^(17)(ℚ), LinearIndependent ℤ ![Q₁, Q₂]`);
4. Universal bilinear regulator factorization
   `(pairingGramMatrix B ![Z_A, Z_B]).det = (multiLegTransitionDet μ_A μ_B a b : K)^2 * (pairingGramMatrix B ![P₁, P₂]).det`
   over any `[CommRing K]` (covering both real Néron–Tate and `p`-adic Coleman / Perrin–Riou height pairings)
   together with Walsh–Hadamard `4`-leg simultaneous regulator transition and Buium `2`-jet nonvanishing
   on `389a1` (`(det M)^2 = 256`) and `E_lem^(17)` (`(det M)^2 = 4`). -/
theorem goodReduction_formalGroup_unconditional_rankTwo_bsd_summary :
    ((∀ (W : WeierstrassCurve ℤ) {p : ℕ}, Nat.Prime p →
        ∀ {x y : ℚ}, (W.map (Int.castRingHom ℚ)).toAffine.Equation x y →
          3 * padicValNat p x.den = 2 * padicValNat p y.den ∧
          (p ∣ x.den ↔ p ∣ y.den)) ∧
      (∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
        (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0) (x₀ y₀ : ℤ)
        (hQ : (W.map (Int.castRingHom ℚ)).toAffine.Nonsingular (x₀ : ℚ) (y₀ : ℚ))
        (hFp : (W.map (Int.castRingHom (ZMod p))).toAffine.Nonsingular (x₀ : ZMod p) (y₀ : ZMod p)),
          weierstrassGoodReductionHom W p hΔ (.some hQ) = .some hFp)) ∧
    ((∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
        (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0) {m : ℕ}, 1 ≤ m →
        ∀ {P₁ P₂ : (W.map (Int.castRingHom ℚ)).toAffine.Point},
          weierstrassGoodReductionHom W p hΔ P₁ = 0 →
          weierstrassGoodReductionHom W p hΔ P₂ = 0 →
          ratPadicMem p m (formalGroupParam P₁) →
          ratPadicMem p m (formalGroupParam P₂) →
          ratPadicMem p (2 * m)
            (formalGroupParam (P₁ + P₂) - (formalGroupParam P₁ + formalGroupParam P₂)) ∧
          (W.a₁ = 0 → ratPadicMem p (3 * m)
            (formalGroupParam (P₁ + P₂) - (formalGroupParam P₁ + formalGroupParam P₂)))) ∧
      (∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
        (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0), W.a₁ = 0 →
        ∀ {T : (W.map (Int.castRingHom ℚ)).toAffine.Point},
          weierstrassGoodReductionHom W p hΔ T = 0 →
          (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) → T = 0) ∧
      (∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
        (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0) (ha₁ : W.a₁ = 0),
        (∀ T : (W.map (Int.castRingHom ℚ)).toAffine.Point,
          (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) →
            ellipticBuiumModChar W p hΔ T = 0 ∧
            ellipticBuiumModSqChar W p hΔ ha₁ T = 0) ∧
        (∀ {r : ℕ} {μ : Fin r → ℤ}, (∑ i : Fin r, μ i) = 0 →
          ∀ (P : Fin r → (W.map (Int.castRingHom ℚ)).toAffine.Point)
            (O' : (W.map (Int.castRingHom ℚ)).toAffine.Point),
            ellipticBuiumModSqChar W p hΔ ha₁
              (signedLegDivisor μ (fun i => recentre O' (P i))) =
              ∑ i : Fin r, μ i • ellipticBuiumModSqChar W p hΔ ha₁ (P i)))) ∧
    (((∀ T : (curve389a1 ℚ).toAffine.Point, (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) → T = 0) ∧
        (∃ P₁ P₂ : (curve389a1 ℚ).toAffine.Point, LinearIndependent ℤ ![P₁, P₂])) ∧
      ((∀ T : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point,
          (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) → (2 : ℕ) • T = 0) ∧
        (∃ T₀ : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point, T₀ ≠ 0 ∧ (2 : ℕ) • T₀ = 0) ∧
        (∃ Q₁ Q₂ : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point,
          LinearIndependent ℤ ![Q₁, Q₂]))) ∧
    ((∀ {K V : Type} [CommRing K] [AddCommGroup V] [Module K V]
        (B : V →ₗ[K] V →ₗ[K] K) (P₁ P₂ T₀ : V),
        (∀ x : V, B T₀ x = 0) → (∀ x : V, B x T₀ = 0) →
        ∀ {r : ℕ} (μ_A μ_B a b c_tors : Fin r → ℤ),
          (∑ i : Fin r, μ_A i) = 0 → (∑ i : Fin r, μ_B i) = 0 →
          ∀ O' : V,
            let baseLegs : Fin r → V := fun i => a i • P₁ + b i • P₂ + c_tors i • T₀
            let Z_A := signedLegDivisor μ_A (fun i => recentre O' (baseLegs i))
            let Z_B := signedLegDivisor μ_B (fun i => recentre O' (baseLegs i))
            (pairingGramMatrix B ![Z_A, Z_B]).det =
              ((multiLegTransitionDet μ_A μ_B a b : ℤ) : K) ^ 2 *
                (pairingGramMatrix B ![P₁, P₂]).det) ∧
      (let μ_A : Fin 4 → ℤ := ![1, -1, 1, -1]
       let μ_B : Fin 4 → ℤ := ![1, -1, -1, 1]
       (IsBalancedSignTuple μ_A ∧ IsBalancedSignTuple μ_B) ∧
       (multiLegTransitionDet μ_A μ_B ![1, 1, 2, -2] ![1, -1, 0, -2] = 16 ∧
         balancedBuiumTwoJetDet 2 μ_A μ_B ![1, 4, 3, 6] = -864 ∧
         balancedBuiumTwoJetDet 3 μ_A μ_B ![1, 4, 3, 6] = 4235840 ∧
         balancedBuiumTwoJetDet 5 μ_A μ_B ![1, 4, 3, 6] = 739299157001862912) ∧
       (multiLegTransitionDet μ_A μ_B ![1, 0, 1, 1] ![0, 1, 1, 0] = -2 ∧
         balancedBuiumTwoJetDet 2 μ_A μ_B ![-1, -4, 9, 17] = -144900 ∧
         balancedBuiumTwoJetDet 3 μ_A μ_B ![-1, -4, 9, 17] = -57764362240))) := by
  refine ⟨⟨?_, weierstrassGoodReductionHom_some_int⟩,
    ⟨fun W p _ hΔ _ hm _ _ h1 h2 hm1 hm2 => formalGroupParam_add_congr W p hΔ hm h1 h2 hm1 hm2,
      fun W p _ hΔ ha1 _ hker htors => formalGroupKernel_torsionFree_of_a1_zero W p hΔ ha1 hker htors,
      ellipticBuiumChar_torsion_zero_and_multiLeg_linearity⟩,
    ⟨curve389a1_unconditional_torsionFree_and_rational_rank_two,
      lemniscaticTwist17_unconditional_twoTorsion_and_rational_rank_two⟩,
    ⟨?_, walshFourLeg_simultaneous_regulator_and_buiumJet_nonvanishing⟩⟩
  · intro W p hp x y heq
    rcases weierstrass_rat_denom_padicVal_balance W hp heq with ⟨h32, _, _, hiff⟩
    exact ⟨h32, hiff⟩
  · intro K V _ _ _ B P₁ P₂ T₀ hTl hTr r μ_A μ_B a b c_tors hA hB O'
    exact (balancedFourLeg_bilinearGram_eq_transitionDet_sq.{0, 0}
      B P₁ P₂ T₀ hTl hTr μ_A μ_B a b c_tors hA hB).2 O'

/-- **Integrated `2`-Isogeny Kummer / Selmer Descent (`Sha[φ̂₁₇] = Sha[φ₁₇] = 0`), Exact Weak Mordell–Weil
`E_lem^(17)(ℚ) / 2 E_lem^(17)(ℚ) ≃+ (ℤ / 2ℤ)³`, Exact Rank `= 2`, & Sylvester Duplication Height Summary**:
Packages in one umbrella theorem:
1. General degree-`2` lemniscatic CM isogeny homomorphisms `cmTwoIsogenyHom d` and `cmDualTwoIsogenyHom d`
   across all `d ∈ ℚ \ {0}` satisfying `φ̂_d ∘ φ_d = [2]`, `φ_d ∘ φ̂_d = [2]`, exact `2`-torsion
   kernels `{0, (0, 0)}`, and rational square-abscissa image characterizations;
2. Universal unramified prime valuation parity (`Even (padicValNat p x.den)` for all `p` and
   `Even (padicValNat p x.num.natAbs)` for all `p ∤ |d|`), together with unconditional Kummer
   exactness (`ker α₁₇ = im φ̂₁₇`, `ker α̂₁₇ = im φ₁₇`) and full `2`-Selmer surjectivity
   (`Function.Surjective kummerAlpha17` and `Function.Surjective kummerDualAlpha17`, certifying
   `Sha[φ̂₁₇] = 0` and `Sha[φ₁₇] = 0`);
3. Complete `3`-bit weak Mordell–Weil homomorphism `weakMordellWeilHom17 : E_lem^(17)(ℚ) →+ (ZMod 2)³`
   with `ker Ψ₁₇ = twoDoublesSubgroup17`, inducing an explicit isomorphism
   `(E_lem^(17)(ℚ) ⧸ twoDoublesSubgroup17) ≃+ ZMod 2 × ZMod 2 × ZMod 2` (`Nat.card = 8 = 2^(1 + 2)`)
   and forcing exact rational rank `r = 2` in any decomposition `E_lem^(17)(ℚ) ≃+ ZMod 2 × (Fin r → ℤ)`;
4. Sylvester resultant quartic naive-height duplication bound `H(Q)^4 ≤ 78608 * H(Q + Q)`
   (`78608 = 16 * 17^3`, strict growth `H(Q) + 1 ≤ H(Q + Q)` for `88 ≤ H(Q)`) and unconditional
   vanishing `⋂_{k ≥ 1} 2^k • E_lem^(17)(ℚ) = {0}`. -/
theorem twoIsogeny_selmer_weakMordellWeil_exactRankTwo_bsd_summary :
    (∀ (d : ℚ) (hd : d ≠ 0),
      (∀ P : (lemniscaticTwistCurve d).toAffine.Point,
        cmDualTwoIsogenyHom d hd (cmTwoIsogenyHom d hd P) = P + P) ∧
      (∀ Q : (lemniscaticTwistCurve (-4 * d)).toAffine.Point,
        cmTwoIsogenyHom d hd (cmDualTwoIsogenyHom d hd Q) = Q + Q) ∧
      (∀ P : (lemniscaticTwistCurve d).toAffine.Point,
        cmTwoIsogenyHom d hd P = 0 ↔ P = 0 ∨ P = cmTwoTorsionPt hd) ∧
      (∀ {x y : ℚ} (hP : (lemniscaticTwistCurve d).toAffine.Nonsingular x y), x ≠ 0 →
        ((∃ Q, cmDualTwoIsogenyHom d hd Q = .some hP) ↔ ∃ t : ℚ, t ≠ 0 ∧ x = t ^ 2)) ∧
      (∀ {X Y : ℚ} (hQ : (lemniscaticTwistCurve (-4 * d)).toAffine.Nonsingular X Y), X ≠ 0 →
        ((∃ P, cmTwoIsogenyHom d hd P = .some hQ) ↔ ∃ T : ℚ, T ≠ 0 ∧ X = T ^ 2))) ∧
    ((∀ {d : ℤ} {x y : ℚ}, y ^ 2 = x ^ 3 - (d : ℚ) * x → x ≠ 0 →
        (∀ p : ℕ, Nat.Prime p → Even (padicValNat p x.den)) ∧
        (∀ p : ℕ, Nat.Prime p → ¬ (p ∣ d.natAbs) → Even (padicValNat p x.num.natAbs))) ∧
      (∀ P, kummerAlpha17 P = 0 ↔ ∃ Q, dualPhi17Hom Q = P) ∧
      Function.Surjective kummerAlpha17 ∧
      (∀ Q, kummerDualAlpha17 Q = 0 ↔ ∃ P, phi17Hom P = Q) ∧
      Function.Surjective kummerDualAlpha17) ∧
    ((∀ P : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point,
        weakMordellWeilHom17 P = 0 ↔ P ∈ twoDoublesSubgroup17) ∧
      Function.Surjective weakMordellWeilHom17 ∧
      Nonempty (((lemniscaticTwistCurve (17 : ℚ)).toAffine.Point ⧸ twoDoublesSubgroup17) ≃+
        ZMod 2 × ZMod 2 × ZMod 2) ∧
      Nat.card ((lemniscaticTwistCurve (17 : ℚ)).toAffine.Point ⧸ twoDoublesSubgroup17) = 8 ∧
      (∀ {r : ℕ},
        Nonempty ((lemniscaticTwistCurve (17 : ℚ)).toAffine.Point ≃+ ZMod 2 × (Fin r → ℤ)) →
        r = 2)) ∧
    ((∀ Q : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point,
        Q + Q ≠ 0 →
        weierstrassNaiveHeight Q ^ 4 ≤ 78608 * weierstrassNaiveHeight (Q + Q)) ∧
      (∀ Q : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point,
        88 ≤ weierstrassNaiveHeight Q →
        Q + Q ≠ 0 ∧ weierstrassNaiveHeight Q + 1 ≤ weierstrassNaiveHeight (Q + Q)) ∧
      (∀ P : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point,
        (∀ k : ℕ, ∃ Q : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point, (2 ^ k) • Q = P) →
        P = 0)) := by
  refine ⟨?_, ?_, weakMordellWeil17_equiv_and_exact_rank_two, ?_⟩
  · intro d hd
    rcases cmTwoIsogeny_dual_comp_ker_and_image d hd with ⟨hc1, hc2, hk1, _, him1, him2⟩
    exact ⟨hc1, hc2, hk1, him1, him2⟩
  · rcases kummer17_exactness_and_selmer_surjectivity with ⟨_, _, hex1, hsur1, hex2, hsur2⟩
    exact ⟨fun heq hx => lemniscaticTwist_rat_abscissa_even_padicVal heq hx,
      hex1, hsur1, hex2, hsur2⟩
  · rcases lemniscaticTwist17_naiveHeight_duplication_bound with ⟨hb1, hb2⟩
    exact ⟨hb1, hb2, no_infinitely_twoDivisible_point_lemniscaticTwist17⟩

/-- **Integrated Shtuka Ground-State, `~1.227` Divisibility Constant, Galton–Watson / CRT Martingale,
Gaussian-Zoo Parallax, & Twin Prime Conjecture Comparator Summary**:
Combines in one umbrella theorem:
1. Pointwise shtuka ground-state primality characterization `(n - 1) f(n) = ln n ↔ Nat.Prime n`,
   composite `minFac` gap `n.minFac · ln n < (n - 1) f(n)`, and two-sided rational enclosure
   `1.21 < shtukaMeanDivisibilityConst < 1.265` of `C(1) = ∑_p (ln p) / (p - 1)^2 ≈ 1.227`;
2. Galton–Watson supercritical/subcritical extinction duality (`G(1 / t) = 1 / t`, `λ_t / t = w_t`),
   exact CRT constellation sieve martingale conditional expectation, and the Hardy–Littlewood
   `1 - 1 / (p - 1)^2` twin survival density factor;
3. *Gaussian Zoo* mod-`12` ordinary/supersingular CM toggle (`χ_4(p) χ_4(p + 2) = -1`), lemniscatic
   `45°` diagonal diamond `5 ∣ a` filter (`a ≥ 3`), and twin Frey–Legendre discriminant `64 n^2 (n + 2)^2`;
4. Finite-twin-primes contrapositive energy collapse (`G(n) > z + 2`), vacuity-free equivalence
   `TwinPrimeConjecture ↔ ShtukaWeightedTwinSieveBound`, and unweighted `z = 5` survivor calibration. -/
theorem shtuka_twinPrimes_martingale_gaussianZoo_summary :
    ((∀ {n : ℕ}, 2 ≤ n →
        Real.log (n : ℝ) ≤ ((n : ℝ) - 1) * shtukaOrdinalf n ∧
        (¬ Nat.Prime n → (n.minFac : ℝ) * Real.log (n : ℝ) < ((n : ℝ) - 1) * shtukaOrdinalf n) ∧
        (((n : ℝ) - 1) * shtukaOrdinalf n = Real.log (n : ℝ) ↔ Nat.Prime n)) ∧
      ((∑' p : {p : ℕ // Nat.Prime p}, Real.log (p.1 : ℝ) / ((p.1 : ℝ) - 1) ^ 2) =
          shtukaMeanDivisibilityConst ∧
        (121 : ℝ) / 100 < shtukaMeanDivisibilityConst ∧
        shtukaMeanDivisibilityConst < (1265 : ℝ) / 1000)) ∧
    ((∀ {t : ℝ}, 1 < t →
        poissonGWPGF (shtukaSupercritMean t) (1 / t) = 1 / t ∧
        shtukaSupercritMean t * (1 / t) = shtukaRealWeight t ∧
        realTreeForward (shtukaSupercritMean t) = realTreeForward (shtukaRealWeight t)) ∧
      (∀ (A : Finset ℤ) (P : Finset ℕ) {Q p : ℕ},
        (∀ q ∈ P, 0 < q ∧ q ∣ Q) →
        Nat.Prime p → p ∉ P → Nat.Coprime Q p →
        0 < (constellationAllowedMod A p).card →
        ∀ n₀ : ℕ,
          (∑ k : Fin p, constellationMartingale A (insert p P) (n₀ + k.1 * Q)) / (p : ℝ) =
            constellationMartingale A P n₀) ∧
      (∀ {p : ℕ}, Nat.Prime p → p ≠ 2 →
        (constellationAllowedMod twinConstellation p).card = p - 2 ∧
        (((p : ℝ) - 2) / (p : ℝ)) / ((1 - 1 / (p : ℝ)) ^ 2) =
          1 - 1 / (((p : ℝ) - 1) ^ 2))) ∧
    ((∀ {p : ℕ}, TwinPrimePair p → 3 < p →
        ((p % 12 = 5 ∧ (p + 2) % 12 = 7) ∨ (p % 12 = 11 ∧ (p + 2) % 12 = 1)) ∧
        chi4Int p * chi4Int (p + 2) = -1 ∧
        (chi3Int p = -1 ∧ chi3Int (p + 2) = 1) ∧
        chi12Int p * chi12Int (p + 2) = 1) ∧
      (∀ a : ℕ, 3 ≤ a →
        Nat.Prime (2 * a ^ 2 - 2 * a + 1) →
        Nat.Prime (2 * a ^ 2 + 2 * a + 1) →
        5 ∣ a) ∧
      (∀ n : ℤ, (twinFreyCurve n).Δ = 64 * n ^ 2 * (n + 2) ^ 2)) ∧
    ((¬ TwinPrimeConjecture →
        ∃ N₀ : ℕ, 2 ≤ N₀ ∧
          ∀ z n : ℕ, N₀ ≤ n → z < n.minFac → z < (n + 2).minFac →
            ((z : ℝ) + 2) < shtukaTwinGroundEnergy n) ∧
      (TwinPrimeConjecture ↔ ShtukaWeightedTwinSieveBound) ∧
      ((∑ n ∈ ({11, 17, 29, 41, 47} : Finset ℕ), shtukaTwinGroundEnergy n) = 17)) := by
  refine ⟨⟨fun hn => shtuka_groundState_primality_and_minFac_gap hn,
      shtukaMeanDivisibilityConst_bounds⟩,
    ⟨?_, ?_, ?_⟩,
    ⟨fun htwin hp3 => twinPrime_mod12_cm_parallax_toggle htwin hp3,
      fun a ha hp1 hp2 =>
        (gaussianZoo_lemniscatic_diamond_quartic_and_mod5_filter.2.2 a ha hp1 hp2).1,
      fun n => (twinFreyCurve_discriminant n).2⟩,
    ⟨?_, twinPrimeConjecture_iff_shtukaWeightedTwinSieveBound,
      unweighted_z5_survivor_window_benchmark.2.1⟩⟩
  · intro t ht
    rcases galtonWatson_shtuka_extinction_duality.1 ht with ⟨_, _, _, hpgf, _, hcond, htree⟩
    exact ⟨hpgf, hcond, htree⟩
  · intro A P Q p hP hp hp_not hcop hadm n₀
    exact (crt_constellation_sieve_martingale_step A P hP hp hp_not hcop hadm n₀).2.2
  · intro p hp hp2
    rcases twinConstellation_allowed_card_and_hardyLittlewood_factor.2 hp hp2 with ⟨hc, _, hhl⟩
    exact ⟨hc, hhl⟩
  · intro hfin
    rcases finite_twin_primes_contrapositive_collapse hfin with ⟨N₀, h2, hall, _⟩
    exact ⟨N₀, h2, hall⟩

/-- **Integrated Swapped Mertens Identity, Selberg Squared-Möbius Weights, `weightMinusTwo`
(`1 / (p - 2)`) Main-Term Diagonalization, Biquadratic CM-Parallax Audit, & Conditional
Level-of-Distribution `θ > 1 / 2` `TwinPrimeConjecture` Summary**:
Combines in one umbrella theorem:
1. Exact swapped Mertens prime-power identity on `z`-sieve survivors, prime-diagonal vs.
   composite-off-diagonal split (`∑ ν_p ln p + mertensCompositeOffDiag`), and Selberg squared-Möbius
   bilinear LCM progression identity;
2. `weightMinusTwo` (`1 / (p - 2)`) chain-multiplicative Leibniz rule and local `primeWeight` shift,
   `twinOmega p / (p - twinOmega p) = 2 * weightMinusTwo p` across all odd primes `p ≥ 3`, exact
   full-period progression main term, and Selberg's finite quadratic-form diagonalization achieving
   global minimum `1 / selbergTwinSumG R` at `selbergOptimalLambda R`;
3. Coarse mod-`12` character blindness on all `z ≥ 3` survivors vs. factor-level `(5, 7) mod 12`
   biquadratic shtuka parallax (pure off-diagonal Mertens truncation to `p ≤ B / (z + 1)` and
   cube-root `B + 2 < (z + 1)^3` gap `> (z + 1) / 3`, together with the `125 = 5^3` and
   `(167, 169 = 13^2)` algebraic escape witnesses);
4. Vacuity-free off-diagonal equivalence `TwinPrimeConjecture ↔ MertensSelbergOffDiagonalDispersion`,
   Bombieri–Vinogradov `θ ≤ 1 / 2` modulus obstruction vs. `θ > 1 / 2` admissibility, conditional
   Elliott–Halberstam `θ > 1 / 2` dispersion proof of `TwinPrimeConjecture`, and cube-root
   `(5, 7) mod 12` pure-progression conditional proof. -/
theorem shtuka_mertens_selberg_dispersion_twinPrimes_summary :
    ((∀ (z B : ℕ) (S : Finset ℕ) (ν : ℕ → ℝ),
        (∀ n ∈ S, 2 ≤ n ∧ n ≤ B ∧ z < n.minFac) →
        (∑ n ∈ S, ν n * ((n : ℝ) - 1) * shtukaOrdinalf n) =
          (∑ p ∈ (Finset.Ioc z B).filter Nat.Prime,
            (Real.log (p : ℝ) / ((p : ℝ) - 1)) *
              ∑ k ∈ Finset.Icc 1 B,
                ∑ n ∈ S.filter (fun n => p ^ k ∣ n), ν n * ((n : ℝ) - 1)) ∧
        (∑ n ∈ S, ν n * ((n : ℝ) - 1) * shtukaOrdinalf n) =
          (∑ p ∈ S.filter Nat.Prime, ν p * Real.log (p : ℝ)) +
            mertensCompositeOffDiag z B S ν) ∧
      (∀ {z B R : ℕ} (S : Finset ℕ) (lam : ℕ → ℝ),
        (∀ n ∈ S, 2 ≤ n ∧ n ≤ B ∧ z < n.minFac) →
        (∀ d : ℕ, (d = 0 ∨ R < d) → lam d = 0) →
        (∑ n ∈ S, selbergTwinWeight lam n * ((n : ℝ) - 1) * shtukaOrdinalf n) =
          ∑ p ∈ (Finset.Ioc z B).filter Nat.Prime,
            (Real.log (p : ℝ) / ((p : ℝ) - 1)) *
              ∑ k ∈ Finset.Icc 1 B,
                ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
                  lam d₁ * lam d₂ *
                    ∑ n ∈ S.filter (fun n => p ^ k ∣ n ∧ Nat.lcm d₁ d₂ ∣ n * (n + 2)),
                      ((n : ℝ) - 1))) ∧
    ((∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 →
        primeOrdinalOperatorMinusTwo (m * n) =
          (m : ℝ) * primeOrdinalOperatorMinusTwo n + (n : ℝ) * primeOrdinalOperatorMinusTwo m) ∧
      (∀ {p : ℕ}, Nat.Prime p → p ≠ 2 →
        twinOmega p = 2 ∧
        ((twinOmega p : ℝ) / ((p : ℝ) - (twinOmega p : ℝ))) = 2 * weightMinusTwo p) ∧
      (∀ {R : ℕ}, 1 ≤ R →
        0 < selbergTwinSumG R ∧
        selbergOptimalLambda R 1 = 1 ∧
        (∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
          selbergOptimalLambda R d₁ * selbergOptimalLambda R d₂ *
            ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) =
          1 / selbergTwinSumG R ∧
        (∀ lam : ℕ → ℝ,
          (∀ d : ℕ, (d = 0 ∨ R < d ∨ ¬ Squarefree d) → lam d = 0) →
          lam 1 = 1 →
          1 / selbergTwinSumG R ≤
            ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
              lam d₁ * lam d₂ * ((twinOmega (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))))) ∧
    ((∀ {n : ℕ}, 2 ≤ n → 3 < n.minFac → 3 < (n + 2).minFac →
        chi4Int n * chi4Int (n + 2) = -1 ∧
        (chi3Int n = -1 ∧ chi3Int (n + 2) = 1) ∧
        chi12Int n * chi12Int (n + 2) = 1) ∧
      (∀ {n : ℕ}, 3 < n.minFac →
        4 * shtukaMod12Defect 5 n =
          3 * shtukaOrdinalf n - shtukaTwistedOrdinalf chi4Int n +
            shtukaTwistedOrdinalf chi3Int n + shtukaTwistedOrdinalf chi12Int n) ∧
      (∀ (z B : ℕ) (S : Finset ℕ) (ν : ℕ → ℝ),
        (∀ n ∈ S, 2 ≤ n ∧ n ≤ B ∧ z < n.minFac ∧ n % 12 = 5) →
        (∑ n ∈ S, ν n * ((n : ℝ) - 1) * shtukaMod12Defect 5 n) =
          ∑ p ∈ (Finset.Ioc z (B / (z + 1))).filter (fun p => Nat.Prime p ∧ p % 12 ≠ 5),
            F1.ExponentialCoverFlow.primeWeight p *
              ∑ k ∈ Finset.Icc 1 B,
                ∑ n ∈ S.filter (fun n => p ^ k ∣ n), ν n * ((n : ℝ) - 1)) ∧
      (∀ {z B n : ℕ}, 3 ≤ z → 2 ≤ n → n ≤ B → n % 12 = 5 →
        z < n.minFac → z < (n + 2).minFac → B + 2 < (z + 1) ^ 3 → ¬ TwinPrimePair n →
        ((z : ℝ) + 1) / 3 < biquadraticTwinParallaxEnergy n) ∧
      (biquadraticTwinParallaxEnergy 125 = 0 ∧
        shtukaMod12Defect 11 167 = 0 ∧ shtukaMod12Defect 1 (167 + 2) = 0)) ∧
    ((TwinPrimeConjecture ↔ MertensSelbergOffDiagonalDispersion) ∧
      (∀ {θ : ℝ} {X z R : ℕ},
        θ ≤ 1 / 2 → 1 ≤ X → 1 ≤ z → 2 ≤ R → (z + 1) ^ 2 ≤ X →
        (X : ℝ) ^ θ < (2 * (X : ℝ) / (z : ℝ)) * (R : ℝ) ^ 2) ∧
      (∀ {θ C_M : ℝ}, 1 / 2 < θ → 0 < C_M →
        ElliottHalberstamShtukaDispersion θ C_M → TwinPrimeConjecture)) := by
  rcases biquadratic_parallax_cubeRoot_semiprime_gap_and_limits with
    ⟨_, hcube_gap, ⟨_, _, _, _, h125⟩, ⟨_, _, _, _, h167, h169⟩⟩
  refine ⟨⟨?_, fun S _ hS hsupp => swapped_mertens_selberg_bilinear_identity S hS hsupp⟩,
    ⟨fun hm hn => (weightMinusTwo_chainMultiplicative_and_primeWeight_bridge.1 hm hn).2,
      fun hp hp2 => twinOmega_prime_values_and_weightMinusTwo.2.2 hp hp2,
      ?_⟩,
    ⟨fun hn h1 h2 => (coarse_mod12_parallax_blind_on_survivors.1 hn h1 h2).2,
      fun hmin => (shtukaMod12Defect_five_seven_eq_character_parallax hmin).1,
      swapped_mertens_mod12_five_pure_offDiagonal,
      fun hz hn2 hnB h5 hm1 hm2 hcube hnot => hcube_gap hz hn2 hnB h5 hm1 hm2 hcube hnot,
      ⟨h125, h167, h169⟩⟩,
    ⟨twinPrimeConjecture_iff_mertens_selberg_offDiagonal_dispersion,
      fun hθ hX hz hR hsq => level_of_distribution_gt_half_threshold_dichotomy.1 hθ hX hz hR hsq,
      fun hθ hCM hEH => twinPrimeConjecture_of_elliottHalberstam_shtuka_dispersion hθ hCM hEH⟩⟩
  · intro z B S ν hS
    exact ⟨swapped_mertens_sieve_survivor_identity z B S ν hS,
      (swapped_mertens_diagonal_offDiagonal_split z B S ν hS).2⟩
  · intro R hR
    rcases selberg_bilinear_mainTerm_diagonalization_and_optimum hR with
      ⟨hG, h1, _, hopt, hmin⟩
    exact ⟨hG, h1, hopt, hmin⟩

end
end F1.ThetaLinkModel
