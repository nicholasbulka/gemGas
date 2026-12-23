import ShtukaMultiplicity.ModAlphaArakelovReduction_candidate

/-!
# Rectangular `GL_r(ℤ[i])` Local-to-Global Saturation, Rooted `q`-Ary CM Tree Schur Halving, & Unfactored Raw Shtuka Chain Endgame Reducers for `ζ_ℚ(i)`-GRH, `β`-GRH, and `ζ`-RH

> **STATUS: ACTIVE FRONTIER (Local-to-Global `GL_r(ℤ[i])` Saturation, Rooted Tree Schur Cost Halving, & Unfactored Raw Shtuka Chain Endgame — Zero Tensor Vocabulary)**

Building directly on `ModAlphaArakelovReduction_candidate` (the fundamental mod-`α` Arakelov
reduction inequality `0 ≤ J_q(M) ≤ H_q(M)` and conjugate-pair `(α, ᾱ)` doubling) and
`CrossPrimeArtinHasseArakelovDegree_candidate` (the four-law Euclidean Arakelov lattice degree and
dimension-independent Schur `ℓ¹-ℓ^∞` Gram bound), this active-frontier endgame module eliminates
three major structural assumptions from Track I:

1. **Constructive `GL_r(ℤ[i])` Givens–Bézout Row Reduction & Single-Prime Local-Detector Global
   Matrix Extraction (Section 1)**:
   - Classifies units (`IsUnit u ↔ Zsqrtd.norm u = 1`) and proves `Prime` in `GaussianInt` directly
     from `EuclideanDomain.gcd` across all three rational prime regimes: ramified `1 + i` (`p = 2`),
     split factors `π_p, π̄_p` (`p ≡ 1 mod 4`), and inert primes `(p : ℤ[i])` (`p ≡ 3 mod 4`).
   - Proves by constructive `2 × 2` Bézout–Givens induction (`exists_gl_gaussianInt_vecMul_eq_single_gcd`)
     that for every `n : ℕ` and every vector `w : Fin (n + 1) → ℤ[i]`, there exist `g ∈ ℤ[i]` and
     two-sided integral inverse matrices `V, W ∈ M_{(n + 1) × (n + 1)}(ℤ[i])` (`V * W = 1`, `W * V = 1`)
     such that `w ᵥ* W = Pi.single 0 g` and `∀ j, w j = g * V 0 j`.
   - Deduces **Single-Prime Local-to-Global Extraction** (`gaussianInt_prime_localDetector_global_extraction`):
     whenever a rectangular matrix `A ∈ M_{r × L}(ℤ[i])` admits a local left detector `L_ϖ`
     (`¬(ϖ ∣ L_ϖ.det)`) with `ϖ^(f i) ∣ (L_ϖ * A)_{i, l}`, there exists an integral factorization
     `A = C_ϖ * A'` with `C_ϖ.det = u * ϖ^(∑_i f i)` (`u ∈ ℤ[i]ˣ`, zero extraneous prime factors).

2. **All-Primes Two-Sided Rectangular Local-to-Global Saturation, Chiral Split-Prime Saturation, &
   Exact Mod-`(α, ᾱ)` Preservation (Section 2)**:
   - Eliminates arbitrary mod-`ϖ`-invertible right column operations `R_ϖ ∈ M_{L × L}(ℤ[i])` via
     `R_ϖ * R_ϖ.adjugate = R_ϖ.det • 1` (`gaussianInt_right_unimodularMod_elim`).
   - Proves **All-Primes Rectangular Local-to-Global Saturation**
     (`gaussianInt_allPrimes_rectangular_localToGlobal_saturation`): for **every** finite set `S` of
     rational primes (`p = 2`, `p ≡ 1 mod 4`, and `p ≡ 3 mod 4`) and **every** rectangular
     `A ∈ M_{r × L}(ℤ[i])` admitting two-sided local mod-`p` detectors `(L_p, R_p)` with
     `(p : ℤ[i])^(e p i) ∣ (L_p * A * R_p)_{i, l}`, there exists a **single global** integral
     factorization `A = C_sat * M_sat` such that:
     * `(Zsqrtd.norm C_sat.det).natAbs = ∏ p ∈ S, p ^ (2 * ∑_i e p i)` (**exact equality**),
     * `gaussianIntGramDetNat A = (∏ p ∈ S, p ^ (2 * ∑_i e p i)) * gaussianIntGramDetNat M_sat`,
     * for every split CM prime `α ∈ ℤ[i]` of odd prime norm `q = N(α) ∉ S`, both mod-`α` and
       conjugate mod-`ᾱ` row spans and ranks are **preserved identically**
       (`cmModAlphaRowSpan M_sat = cmModAlphaRowSpan A`, `ρ_α(M_sat) = ρ_α(A)`,
       `cmModStarAlphaRowSpan M_sat = cmModStarAlphaRowSpan A`, `ρ_ᾱ(M_sat) = ρ_ᾱ(A)`),
     * yielding the rectangular adelic + mod-`(α, ᾱ)` master inequality
       `∑_{p ∈ S} (∑_i e p i) log p + ((r - ρ_α(A)) + (r - ρ_ᾱ(A))) (log q / 2) ≤ -deg_Ar(A)`.
   - Proves the **Chiral Split-Prime Refinement** (`gaussianInt_chiralSplit_rectangular_localToGlobal_saturation`)
     extracting independent `π_p` and `π̄_p` exponents `e_+(p, i), e_-(p, i)` across split shells
     `S ⊆ {p | p ≡ 1 mod 4}` (`(Zsqrtd.norm C_sat.det).natAbs = ∏ p ∈ S, p ^ (∑_i (e_+ p i + e_- p i))`).

3. **Rooted `d`-Ary CM Tree Branching & Coalescing Schur Cost Halving + Unfactored Raw `k`-Step
   Shtuka Chains (Section 3)**:
   - Formalizes `cmRootedTreeBranchMatrix` (`1`-to-`d` branching along `parent : Fin L' → Fin L`)
     and `cmRootedTreeCoalesceMatrix` (`d`-to-`1` coalescing along `target : Fin L → Fin L'`) with
     Buium-constant weights `ε_k` (`Zsqrtd.norm (ε_k) ≤ 1`).
   - Proves **Rooted Tree Schur Cost Halving** (`cmRootedTree_branch_and_coalesce_schur_halving`):
     because every child in a rooted tree has a unique parent (`C_max = 1`, `R_max = d`) — and dually
     every coalescing leaf has a unique target (`R_max = 1`, `C_max = d`) — the Schur product is
     `R_max * C_max = d` rather than `d^2`, **halving** the per-step Arakelov charge from `r log d`
     down to the exact critical Dwork slope `(r / 2) log q` at `d = q` (with exact isometric Gram
     scaling `(M gᵀ)(M gᵀ)ᴴ = d • (M Mᴴ)` on uniform `d`-ary unit-weight trees).
   - Evaluates **Unfactored Raw `k`-Step Correspondence Chains**
     `rawShtukaChainEval M₀ g = M₀ g₀ᵀ ⋯ g_{k-1}ᵀ` (`L : Fin (k + 1) → ℕ` unconstrained), proving
     `rawShtukaChainEval_arakelov_and_localToGlobal_modAlpha_bound` with **zero** assumed
     intermediate `C_sat` factorizations, **zero** intermediate `gram_pos` hypotheses, one-time seed
     cost `log H_seed`, and direct terminal mod-`(α, ᾱ)` credit on the raw composed operator.

4. **Worked Rectangular Multi-Prime (`S = {13, 17}`, Base `α₅ = 2 + i, q = 5`) Tree-Branched
   Local-to-Global Benchmark (Section 4)**:
   - Verifies `concrete_rectangular_multiPrime_13_17_modAlphaFive_benchmark` on a non-diagonal
     `2 × 3` matrix `A = M₀ * g_treeᵀ` built via a `1`-to-`2` rooted tree branch (`2 → 3`) with
     distinct local detectors `L₁₃ ≠ L₁₇` (`L₁₃.det = 2 ∉ ℤ[i]ˣ`), extracting
     `|N(det C_sat)| = 13^2 * 17^2 = 48841`, preserving `ρ_{2+i}(M_sat) = ρ_{2+i}(A) = 1`, and
     certifying `244205 = 13^2 * 17^2 * 5 ∣ 488410 = gaussianIntGramDetNat A`.

5. **Power-Amplified Input 1 (`max R₀ 1 * W.scaleX ^ ε ≤ q^u * W.margin`) & Polylog-Loss Unfactored
   Raw Local-Detector Shtuka Chain Reducers for `ζ_ℚ(i)`-GRH, `β`-GRH, and `ζ`-RH (Section 5)**:
   - Upgrades `AsymptoticSplitCMShellFamily` unconditionally to `PowerAmplifiedSplitCMShellFamily`
     from `¬(RiemannHypothesis ∧ IntrinsicBetaCompletedRH)`, `¬IntrinsicBetaCompletedRH`, and
     `¬RiemannHypothesis`, paired with its GRH non-vacuity refutation and `(1 + log X)^K ≤ C X^η`.
   - Proves `polylog_rawLocalDetectorChain_implies_RH_and_betaGRH`,
     `polylog_rawLocalDetectorChain_implies_standalone_betaGRH`, and
     `polylog_rawLocalDetectorChain_implies_standalone_zetaRH`: unfactored `W.q^u`-step correspondence
     chains with purely local chiral/rational shell congruences and quasi-polynomial seed /
     polylogarithmic loss `≤ B₀ (1 + log W.scaleX)^K` unconditionally establish `ζ_ℚ(i)`-GRH,
     standalone Dirichlet `β`-GRH, and standalone Riemann `ζ`-RH.
-/

namespace F1.ThetaLinkModel

noncomputable section

open Complex Filter Topology MeasureTheory Set Finset Matrix

/-! ## Section 1. Constructive `GL_r(ℤ[i])` Givens–Bézout Reduction & Single-Prime Local-Detector Extraction -/

private lemma gaussianInt_norm_nonneg (z : GaussianInt) : 0 ≤ Zsqrtd.norm z := by
  simp only [Zsqrtd.norm]
  nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]

private lemma gaussianInt_mul_star_eq_norm (z : GaussianInt) :
    z * star z = (Zsqrtd.norm z : GaussianInt) := by
  ext
  · simp [Zsqrtd.norm, star]
  · simp [Zsqrtd.norm, star]; ring

/-- Units in `ℤ[i]` are characterized by `Zsqrtd.norm u = 1`. -/
theorem gaussianInt_isUnit_iff_norm_eq_one (u : GaussianInt) :
    IsUnit u ↔ Zsqrtd.norm u = 1 := by
  constructor
  · rintro ⟨⟨a, b, hab, _⟩, rfl⟩
    change Zsqrtd.norm a = 1
    have h1 := congrArg Zsqrtd.norm hab
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_one] at h1
    have ha := gaussianInt_norm_nonneg a
    have hb := gaussianInt_norm_nonneg b
    have hb_cases : Zsqrtd.norm b = 0 ∨ 1 ≤ Zsqrtd.norm b := by omega
    rcases hb_cases with hb0 | hb1
    · rw [hb0, mul_zero] at h1; omega
    · nlinarith
  · intro h1
    have hm := gaussianInt_mul_star_eq_norm u
    rw [h1, Int.cast_one] at hm
    exact IsUnit.of_mul_eq_one (star u) hm

private lemma euclideanDomain_irreducible_prime
    {R : Type*} [EuclideanDomain R] [DecidableEq R]
    {ϖ : R} (h_irr : Irreducible ϖ) : Prime ϖ := by
  refine ⟨h_irr.ne_zero, h_irr.not_isUnit, fun a b hab => ?_⟩
  let g := EuclideanDomain.gcd a ϖ
  rcases EuclideanDomain.gcd_dvd_right a ϖ with ⟨q, hq⟩
  rcases h_irr.isUnit_or_isUnit hq with hg_unit | hq_unit
  · rcases hg_unit with ⟨u_g, hu_g⟩
    have hbez : g = a * EuclideanDomain.gcdA a ϖ + ϖ * EuclideanDomain.gcdB a ϖ :=
      EuclideanDomain.gcd_eq_gcd_ab a ϖ
    have hgu_inv : g * (↑(u_g⁻¹) : R) = 1 := by
      dsimp [g]; rw [← hu_g]; exact Units.mul_inv u_g
    have hb_eq :
        b = (a * b) * (EuclideanDomain.gcdA a ϖ * (↑(u_g⁻¹) : R)) +
            ϖ * (b * EuclideanDomain.gcdB a ϖ * (↑(u_g⁻¹) : R)) := by
      calc b = (g * (↑(u_g⁻¹) : R)) * b := by rw [hgu_inv, one_mul]
        _ = (a * EuclideanDomain.gcdA a ϖ + ϖ * EuclideanDomain.gcdB a ϖ) *
              (↑(u_g⁻¹) : R) * b := by rw [← hbez]
        _ = (a * b) * (EuclideanDomain.gcdA a ϖ * (↑(u_g⁻¹) : R)) +
              ϖ * (b * EuclideanDomain.gcdB a ϖ * (↑(u_g⁻¹) : R)) := by ring
    rw [hb_eq]
    exact Or.inr (dvd_add (hab.mul_right _) (dvd_mul_right ϖ _))
  · rcases hq_unit with ⟨u_q, hu_q⟩
    have hϖ_dvd_g : ϖ ∣ g := by
      refine ⟨(↑(u_q⁻¹) : R), ?_⟩
      calc g = g * ((↑u_q : R) * (↑(u_q⁻¹) : R)) := by rw [Units.mul_inv, mul_one]
        _ = (g * q) * (↑(u_q⁻¹) : R) := by rw [hu_q, mul_assoc]
        _ = ϖ * (↑(u_q⁻¹) : R) := by rw [← hq]
    exact Or.inl (dvd_trans hϖ_dvd_g (EuclideanDomain.gcd_dvd_left a ϖ))

/-- Every `ϖ ∈ ℤ[i]` whose Gaussian norm `Zsqrtd.norm ϖ` is a rational prime `p` is `Prime` in `ℤ[i]`. -/
theorem gaussianInt_prime_of_norm_natPrime {ϖ : GaussianInt} {p : ℕ}
    (hp : Nat.Prime p) (hnorm : Zsqrtd.norm ϖ = (p : ℤ)) : Prime ϖ := by
  apply euclideanDomain_irreducible_prime
  refine ⟨?_, fun a b hab => ?_⟩
  · rw [gaussianInt_isUnit_iff_norm_eq_one, hnorm]
    exact_mod_cast hp.ne_one
  · have hmul := congrArg Zsqrtd.norm hab
    rw [hnorm, Zsqrtd.norm_mul] at hmul
    have ha_nn := gaussianInt_norm_nonneg a
    have hb_nn := gaussianInt_norm_nonneg b
    have hnat : p = (Zsqrtd.norm a).natAbs * (Zsqrtd.norm b).natAbs := by
      have h1 := congrArg Int.natAbs hmul
      rwa [Int.natAbs_natCast, Int.natAbs_mul] at h1
    have hdvd : (Zsqrtd.norm a).natAbs ∣ p := ⟨(Zsqrtd.norm b).natAbs, hnat⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with ha1 | hap
    · left
      rw [gaussianInt_isUnit_iff_norm_eq_one]
      omega
    · right
      rw [gaussianInt_isUnit_iff_norm_eq_one]
      have hb1 : (Zsqrtd.norm b).natAbs = 1 := by
        have hp_pos : 0 < p := hp.pos
        nlinarith [hnat, hap]
      omega

/-- The ramified prime `1 + i ∈ ℤ[i]` (`N(1 + i) = 2`) is `Prime` in `ℤ[i]`. -/
theorem gaussianInt_prime_one_add_I : Prime (⟨1, 1⟩ : GaussianInt) :=
  gaussianInt_prime_of_norm_natPrime Nat.prime_two (by decide)

private lemma no_gaussianInt_norm_eq_of_mod_four_three {n : ℕ} (hmod : n % 4 = 3)
    (z : GaussianInt) : Zsqrtd.norm z ≠ (n : ℤ) := by
  intro h
  have h1 : z.re * z.re + z.im * z.im = (n : ℤ) := by
    simpa [Zsqrtd.norm] using h
  have hmod_z : (z.re * z.re + z.im * z.im) % 4 = 3 := by
    rw [h1]
    exact_mod_cast hmod
  have hre_range : z.re % 4 = 0 ∨ z.re % 4 = 1 ∨ z.re % 4 = 2 ∨ z.re % 4 = 3 := by
    have h0 := Int.emod_nonneg z.re (by decide : (4 : ℤ) ≠ 0)
    have h4 := Int.emod_lt_of_pos z.re (by decide : (0 : ℤ) < 4)
    omega
  have him_range : z.im % 4 = 0 ∨ z.im % 4 = 1 ∨ z.im % 4 = 2 ∨ z.im % 4 = 3 := by
    have h0 := Int.emod_nonneg z.im (by decide : (4 : ℤ) ≠ 0)
    have h4 := Int.emod_lt_of_pos z.im (by decide : (0 : ℤ) < 4)
    omega
  have hsum_mod :
      (z.re * z.re + z.im * z.im) % 4 =
        ((z.re % 4) * (z.re % 4) + (z.im % 4) * (z.im % 4)) % 4 := by
    rw [Int.add_emod, Int.mul_emod z.re z.re, Int.mul_emod z.im z.im, ← Int.add_emod]
  rw [hsum_mod] at hmod_z
  rcases hre_range with hr | hr | hr | hr <;>
    rcases him_range with hi | hi | hi | hi <;>
    (rw [hr, hi] at hmod_z; norm_num at hmod_z)

/-- Every inert rational prime `p ≡ 3 (mod 4)` remains `Prime` as `(p : ℤ[i])` in `GaussianInt`. -/
theorem gaussianInt_prime_of_inert_mod_four_three {p : ℕ}
    (hp : Nat.Prime p) (hmod : p % 4 = 3) : Prime (p : GaussianInt) := by
  apply euclideanDomain_irreducible_prime
  have hnorm_p : Zsqrtd.norm (p : GaussianInt) = (p : ℤ) ^ 2 := by
    change ((p : ℤ) * (p : ℤ) - (-1) * (0 * 0)) = (p : ℤ) ^ 2
    ring
  refine ⟨?_, fun a b hab => ?_⟩
  · rw [gaussianInt_isUnit_iff_norm_eq_one, hnorm_p]
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    nlinarith
  · have hmul := congrArg Zsqrtd.norm hab
    rw [hnorm_p, Zsqrtd.norm_mul] at hmul
    have ha_nn := gaussianInt_norm_nonneg a
    have hb_nn := gaussianInt_norm_nonneg b
    let na := (Zsqrtd.norm a).natAbs
    let nb := (Zsqrtd.norm b).natAbs
    have hnat : p ^ 2 = na * nb := by
      have h1 := congrArg Int.natAbs hmul
      have hsq : ((p : ℤ) ^ 2).natAbs = p ^ 2 := by
        rw [sq, Int.natAbs_mul, Int.natAbs_natCast, sq]
      rwa [hsq, Int.natAbs_mul] at h1
    by_cases hna1 : na = 1
    · left
      rw [gaussianInt_isUnit_iff_norm_eq_one]
      omega
    · by_cases hnb1 : nb = 1
      · right
        rw [gaussianInt_isUnit_iff_norm_eq_one]
        omega
      · exfalso
        have hna0 : na ≠ 0 := by intro h0; rw [h0, zero_mul] at hnat; exact pow_ne_zero 2 hp.ne_zero hnat
        have hq_pr : Nat.Prime na.minFac := Nat.minFac_prime hna1
        have hq_dvd_na : na.minFac ∣ na := Nat.minFac_dvd na
        have hq_dvd_p2 : na.minFac ∣ p ^ 2 := hnat ▸ dvd_mul_of_dvd_left hq_dvd_na nb
        have hq_dvd_p : na.minFac ∣ p := hq_pr.dvd_of_dvd_pow hq_dvd_p2
        have hq_eq_p : na.minFac = p :=
          (hp.eq_one_or_self_of_dvd _ hq_dvd_p).resolve_left hq_pr.ne_one
        have hp_dvd_na : p ∣ na := hq_eq_p ▸ hq_dvd_na
        rcases hp_dvd_na with ⟨k, hk⟩
        have hnb0 : nb ≠ 0 := by intro h0; rw [h0, mul_zero] at hnat; exact pow_ne_zero 2 hp.ne_zero hnat
        have hr_pr : Nat.Prime nb.minFac := Nat.minFac_prime hnb1
        have hr_dvd_nb : nb.minFac ∣ nb := Nat.minFac_dvd nb
        have hr_dvd_p2 : nb.minFac ∣ p ^ 2 := hnat ▸ dvd_mul_of_dvd_right hr_dvd_nb na
        have hr_eq_p : nb.minFac = p :=
          (hp.eq_one_or_self_of_dvd _ (hr_pr.dvd_of_dvd_pow hr_dvd_p2)).resolve_left hr_pr.ne_one
        rcases (hr_eq_p ▸ hr_dvd_nb : p ∣ nb) with ⟨l, hl⟩
        have hkl1 : k * l = 1 := by
          have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
          have hprod : p ^ 2 * 1 = p ^ 2 * (k * l) := by
            calc p ^ 2 * 1 = na * nb := by rw [mul_one, hnat]
              _ = (p * k) * (p * l) := by rw [hk, hl]
              _ = p ^ 2 * (k * l) := by ring
          exact Nat.eq_of_mul_eq_mul_left hp2_pos hprod.symm
        have hk1 : k = 1 := Nat.eq_one_of_mul_eq_one_right hkl1
        have hna_eq_p : na = p := by rw [hk, hk1, mul_one]
        have hnorm_a : Zsqrtd.norm a = (p : ℤ) := by
          have : (na : ℤ) = Zsqrtd.norm a := Int.natAbs_of_nonneg ha_nn
          omega
        exact no_gaussianInt_norm_eq_of_mod_four_three hmod a hnorm_a

private def liftSuccMatrix {R : Type*} [Zero R] [One R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => M i' j') j) i

private lemma liftSuccMatrix_mul {R : Type*} [Semiring R] {m : ℕ}
    (M N : Matrix (Fin m) (Fin m) R) :
    liftSuccMatrix M * liftSuccMatrix N = liftSuccMatrix (M * N) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [liftSuccMatrix]
    · simp [liftSuccMatrix]
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [liftSuccMatrix]
    · simp [liftSuccMatrix, Matrix.mul_apply]

private lemma liftSuccMatrix_one {R : Type*} [Semiring R] {m : ℕ} :
    liftSuccMatrix (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  have h0s : ∀ (x : Fin m), (0 : Fin (m + 1)) ≠ x.succ := fun x h => Fin.succ_ne_zero x h.symm
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i' => ?_) i <;>
    refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [liftSuccMatrix, Matrix.one_apply, Fin.succ_inj, h0s]

private def rot01Matrix {R : Type*} [Zero R] [One R] {n : ℕ}
    (a b c d : R) : Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  Matrix.of fun i j =>
    Fin.cases
      (Fin.cases a (fun j₁ => Fin.cases b (fun _ => 0) j₁) j)
      (fun i₁ =>
        Fin.cases
          (Fin.cases c (fun j₁ => Fin.cases d (fun _ => 0) j₁) j)
          (fun i₂ =>
            Fin.cases 0 (fun j₁ => Fin.cases 0 (fun j₂ => if i₂ = j₂ then 1 else 0) j₁) j)
          i₁)
      i

private lemma rot01Matrix_mul_eq_one {R : Type*} [CommRing R] {n : ℕ}
    (a b c d a' b' c' d' : R)
    (h00 : a * a' + b * c' = 1)
    (h01 : a * b' + b * d' = 0)
    (h10 : c * a' + d * c' = 0)
    (h11 : c * b' + d * d' = 1) :
    (rot01Matrix a b c d : Matrix (Fin (n + 2)) (Fin (n + 2)) R) *
      rot01Matrix a' b' c' d' = 1 := by
  have h0s : ∀ {k : ℕ} (x : Fin k), (0 : Fin (k + 1)) ≠ x.succ :=
    fun x h => Fin.succ_ne_zero x h.symm
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i₁ => Fin.cases ?_ (fun i₂ => ?_) i₁) i <;>
    refine Fin.cases ?_ (fun j₁ => Fin.cases ?_ (fun j₂ => ?_) j₁) j
  · simp only [rot01Matrix, Matrix.of_apply, Matrix.one_apply, Fin.cases_zero, Fin.cases_succ]
    simp [h00]
  · simp only [rot01Matrix, Matrix.of_apply, Matrix.one_apply, Fin.cases_zero, Fin.cases_succ]
    simp [h01]
  · simp only [rot01Matrix, Matrix.of_apply, Matrix.one_apply, Fin.cases_zero, Fin.cases_succ]
    simp [h0s]
  · simp only [rot01Matrix, Matrix.of_apply, Matrix.one_apply, Fin.cases_zero, Fin.cases_succ]
    simp [h10]
  · simp only [rot01Matrix, Matrix.of_apply, Matrix.one_apply, Fin.cases_zero, Fin.cases_succ]
    simp [h11]
  · simp only [rot01Matrix, Matrix.of_apply, Matrix.one_apply, Fin.cases_zero, Fin.cases_succ,
      Fin.succ_inj, h0s]
    simp
  · simp only [rot01Matrix, Matrix.of_apply, Matrix.one_apply, Fin.cases_zero, Fin.cases_succ]
    simp
  · simp only [rot01Matrix, Matrix.of_apply, Matrix.one_apply, Fin.cases_zero, Fin.cases_succ,
      Fin.succ_inj, Fin.succ_ne_zero]
    simp
  · simp only [rot01Matrix, Matrix.of_apply, Matrix.one_apply, Fin.cases_zero, Fin.cases_succ,
      zero_mul, zero_add, Fin.succ_inj]
    rw [Finset.sum_eq_single i₂]
    · simp
    · intro m _ hm; simp [hm.symm]
    · intro hmem; exact absurd (Finset.mem_univ i₂) hmem

/-- **Constructive `GL_{n + 1}(ℤ[i])` Givens–Bézout Row Reduction**:
For every `n : ℕ` and every row vector `w : Fin (n + 1) → GaussianInt`, there exist a gcd generator
`g : GaussianInt` and two-sided integral inverse matrices
`V, W : Matrix (Fin (n + 1)) (Fin (n + 1)) GaussianInt` (`V * W = 1`, `W * V = 1`) such that
`w ᵥ* W = Pi.single 0 g` and `∀ j : Fin (n + 1), w j = g * V 0 j`. -/
theorem exists_gl_gaussianInt_vecMul_eq_single_gcd :
    ∀ (n : ℕ) (w : Fin (n + 1) → GaussianInt),
      ∃ (g : GaussianInt) (V W : Matrix (Fin (n + 1)) (Fin (n + 1)) GaussianInt),
        V * W = 1 ∧
        W * V = 1 ∧
        w ᵥ* W = Pi.single 0 g ∧
        (∀ j : Fin (n + 1), w j = g * V 0 j) := by
  intro n
  induction n with
  | zero =>
      intro w
      refine ⟨w 0, 1, 1, mul_one 1, mul_one 1, ?_, ?_⟩
      · funext j
        have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.2)
        subst hj
        simp [Matrix.vecMul, dotProduct]
      · intro j
        have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.2)
        subst hj
        simp
  | succ n ih =>
      intro w
      let w_tail : Fin (n + 1) → GaussianInt := fun i => w i.succ
      rcases ih w_tail with ⟨g₁, V₁, W₁, hVW₁, hWV₁, hwW₁, _⟩
      let V₁_lift : Matrix (Fin (n + 2)) (Fin (n + 2)) GaussianInt := liftSuccMatrix V₁
      let W₁_lift : Matrix (Fin (n + 2)) (Fin (n + 2)) GaussianInt := liftSuccMatrix W₁
      have hVW₁_lift : V₁_lift * W₁_lift = 1 := by
        dsimp [V₁_lift, W₁_lift]
        rw [liftSuccMatrix_mul, hVW₁, liftSuccMatrix_one]
      have hWV₁_lift : W₁_lift * V₁_lift = 1 := by
        dsimp [V₁_lift, W₁_lift]
        rw [liftSuccMatrix_mul, hWV₁, liftSuccMatrix_one]
      have hw_lift : ∀ j : Fin (n + 2),
          (w ᵥ* W₁_lift) j =
            Fin.cases (w 0) (fun j₁ => Fin.cases g₁ (fun _ => 0) j₁) j := by
        intro j
        rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun j₁ => ?_) j
        · simp [W₁_lift, liftSuccMatrix]
        · have hsum : (∑ i : Fin (n + 1), w i.succ * W₁ i j₁) = (w_tail ᵥ* W₁) j₁ := rfl
          simp only [W₁_lift, liftSuccMatrix, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
            mul_zero, zero_add]
          rw [hsum, hwW₁]
          refine Fin.cases ?_ (fun j₂ => ?_) j₁ <;> simp
      let x := w 0
      let y := g₁
      by_cases hxy0 : x = 0 ∧ y = 0
      · refine ⟨0, V₁_lift, W₁_lift, hVW₁_lift, hWV₁_lift, ?_, ?_⟩
        · funext j
          rw [hw_lift j]
          refine Fin.cases ?_ (fun j₁ => Fin.cases ?_ (fun _ => ?_) j₁) j
          · simp only [Fin.cases_zero, Pi.single_eq_same]; exact hxy0.1
          · simp only [Fin.cases_succ, Fin.cases_zero, Pi.single_apply, Fin.succ_ne_zero,
              ↓reduceIte]; exact hxy0.2
          · simp only [Fin.cases_succ, Pi.single_apply, Fin.succ_ne_zero, ↓reduceIte]
        · intro j
          have hw_eq : w = (w ᵥ* W₁_lift) ᵥ* V₁_lift := by
            rw [Matrix.vecMul_vecMul, hWV₁_lift, Matrix.vecMul_one]
          have h0 : w ᵥ* W₁_lift = 0 := by
            funext k
            rw [hw_lift k]
            refine Fin.cases ?_ (fun k₁ => Fin.cases ?_ (fun _ => ?_) k₁) k
            · simp only [Fin.cases_zero]; exact hxy0.1
            · simp only [Fin.cases_succ, Fin.cases_zero]; exact hxy0.2
            · simp only [Fin.cases_succ]; rfl
          rw [hw_eq, h0, Matrix.zero_vecMul, Pi.zero_apply, zero_mul]
      · let g := EuclideanDomain.gcd x y
        have hg_ne0 : g ≠ 0 := by
          intro hg0
          rcases EuclideanDomain.gcd_dvd_left x y with ⟨qx, hqx⟩
          rcases EuclideanDomain.gcd_dvd_right x y with ⟨qy, hqy⟩
          dsimp [g] at hg0
          rw [hg0, zero_mul] at hqx hqy
          exact hxy0 ⟨hqx, hqy⟩
        rcases EuclideanDomain.gcd_dvd_left x y with ⟨x', hx'⟩
        rcases EuclideanDomain.gcd_dvd_right x y with ⟨y', hy'⟩
        let a := EuclideanDomain.gcdA x y
        let b := EuclideanDomain.gcdB x y
        have hbez : g = x * a + y * b := EuclideanDomain.gcd_eq_gcd_ab x y
        have hunit_rel : x' * a + y' * b = 1 := by
          apply mul_left_cancel₀ hg_ne0
          calc g * (x' * a + y' * b)
              = (g * x') * a + (g * y') * b := by ring
            _ = x * a + y * b := by rw [← hx', ← hy']
            _ = g * 1 := by rw [← hbez, mul_one]
        let W₂ : Matrix (Fin (n + 2)) (Fin (n + 2)) GaussianInt := rot01Matrix a (-y') b x'
        let V₂ : Matrix (Fin (n + 2)) (Fin (n + 2)) GaussianInt := rot01Matrix x' y' (-b) a
        have hVW₂ : V₂ * W₂ = 1 :=
          rot01Matrix_mul_eq_one x' y' (-b) a a (-y') b x'
            hunit_rel (by ring) (by ring) (by linear_combination hunit_rel)
        have hWV₂ : W₂ * V₂ = 1 :=
          rot01Matrix_mul_eq_one a (-y') b x' x' y' (-b) a
            (by linear_combination hunit_rel) (by ring) (by ring) (by linear_combination hunit_rel)
        let W : Matrix (Fin (n + 2)) (Fin (n + 2)) GaussianInt := W₁_lift * W₂
        let V : Matrix (Fin (n + 2)) (Fin (n + 2)) GaussianInt := V₂ * V₁_lift
        have hVW : V * W = 1 := by
          calc (V₂ * V₁_lift) * (W₁_lift * W₂)
              = V₂ * (V₁_lift * W₁_lift) * W₂ := by simp only [Matrix.mul_assoc]
            _ = V₂ * W₂ := by rw [hVW₁_lift, Matrix.mul_one]
            _ = 1 := hVW₂
        have hWV : W * V = 1 := by
          calc (W₁_lift * W₂) * (V₂ * V₁_lift)
              = W₁_lift * (W₂ * V₂) * V₁_lift := by simp only [Matrix.mul_assoc]
            _ = W₁_lift * V₁_lift := by rw [hWV₂, Matrix.mul_one]
            _ = 1 := hWV₁_lift
        have hwW : w ᵥ* W = Pi.single 0 g := by
          change w ᵥ* (W₁_lift * W₂) = Pi.single 0 g
          rw [← Matrix.vecMul_vecMul]
          funext j
          rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ,
            hw_lift 0, hw_lift ((0 : Fin (n + 1)).succ)]
          have htail0 :
              (∑ m : Fin n, (w ᵥ* W₁_lift) m.succ.succ * W₂ m.succ.succ j) = 0 := by
            refine Finset.sum_eq_zero fun m _ => ?_
            rw [hw_lift m.succ.succ]
            simp
          rw [htail0, add_zero]
          refine Fin.cases ?_ (fun j₁ => Fin.cases ?_ (fun j₂ => ?_) j₁) j
          · simp only [Fin.cases_zero, W₂, rot01Matrix, Matrix.of_apply, Fin.cases_succ,
              Pi.single_eq_same]
            exact hbez.symm
          · simp only [Fin.cases_zero, Fin.cases_succ, W₂, rot01Matrix, Matrix.of_apply,
              Pi.single_apply, Fin.succ_ne_zero, ↓reduceIte]
            change x * (-y') + y * x' = 0
            linear_combination (-y') * hx' + x' * hy'
          · simp only [Fin.cases_zero, Fin.cases_succ, W₂, rot01Matrix, Matrix.of_apply,
              Pi.single_apply, Fin.succ_ne_zero, ↓reduceIte, mul_zero, add_zero]
        have hw_row : ∀ j : Fin (n + 2), w j = g * V 0 j := by
          intro j
          have hw_id : w = (w ᵥ* W) ᵥ* V := by
            rw [Matrix.vecMul_vecMul, hWV, Matrix.vecMul_one]
          have hj := congrFun hw_id j
          rw [hwW] at hj
          rw [hj]
          simp [Matrix.vecMul, dotProduct, Pi.single_apply]
        exact ⟨g, V, W, hVW, hWV, hwW, hw_row⟩

/-- **Single-Prime Local-Detector Global Matrix Extraction over `ℤ[i]`**:
For every prime element `hϖ : Prime ϖ` of `GaussianInt`, every rectangular matrix
`A : Matrix (Fin r) (Fin L) GaussianInt`, every local left detector
`L_ϖ : Matrix (Fin r) (Fin r) GaussianInt` with `¬(ϖ ∣ L_ϖ.det)`, and every row exponent profile
`f : Fin r → ℕ` satisfying `∀ i l, ϖ ^ (f i) ∣ (L_ϖ * A) i l`, there exist
`C_ϖ : Matrix (Fin r) (Fin r) GaussianInt`, `A' : Matrix (Fin r) (Fin L) GaussianInt`, and a unit
`u : GaussianIntˣ` such that `A = C_ϖ * A'` and `C_ϖ.det = (u : GaussianInt) * ϖ ^ (∑ i, f i)`. -/
theorem gaussianInt_prime_localDetector_global_extraction
    {ϖ : GaussianInt} (hϖ : Prime ϖ)
    {r L : ℕ} (A : Matrix (Fin r) (Fin L) GaussianInt)
    (L_ϖ : Matrix (Fin r) (Fin r) GaussianInt) (hdet : ¬(ϖ ∣ L_ϖ.det))
    (f : Fin r → ℕ)
    (hdvd : ∀ (i : Fin r) (l : Fin L), ϖ ^ (f i) ∣ (L_ϖ * A) i l) :
    ∃ (C_ϖ : Matrix (Fin r) (Fin r) GaussianInt)
      (A' : Matrix (Fin r) (Fin L) GaussianInt)
      (u : GaussianIntˣ),
      A = C_ϖ * A' ∧
      C_ϖ.det = (u : GaussianInt) * ϖ ^ (∑ i : Fin r, f i) := by
  rcases r with _ | n
  · refine ⟨1, A, 1, (Matrix.one_mul A).symm, ?_⟩
    simp
  · generalize hF : (∑ i : Fin (n + 1), f i) = F
    induction F generalizing A L_ϖ f with
    | zero =>
        refine ⟨1, A, 1, (Matrix.one_mul A).symm, ?_⟩
        simp
    | succ F ih =>
        have hex_pos : ∃ i₀ : Fin (n + 1), 1 ≤ f i₀ := by
          by_contra hall
          push_neg at hall
          have hsum0 : (∑ i : Fin (n + 1), f i) = 0 :=
            Finset.sum_eq_zero fun i _ => Nat.lt_one_iff.mp (hall i)
          omega
        rcases hex_pos with ⟨i₀, hi₀_pos⟩
        let w : Fin (n + 1) → GaussianInt := fun j => L_ϖ i₀ j
        rcases exists_gl_gaussianInt_vecMul_eq_single_gcd n w with
          ⟨g, V, W, hVW, hWV, hwW, hw_row⟩
        have hW_unit : IsUnit W.det :=
          IsUnit.of_mul_eq_one V.det (by rw [← Matrix.det_mul, hWV, Matrix.det_one])
        rcases hW_unit with ⟨u_W, hu_W⟩
        -- `ϖ` cannot divide `g`, else row `i₀` of `L_ϖ` is divisible by `ϖ`, forcing `ϖ ∣ L_ϖ.det`
        have hϖ_ndvd_g : ¬(ϖ ∣ g) := by
          intro hgd
          rcases hgd with ⟨g', hg'⟩
          let L_div : Matrix (Fin (n + 1)) (Fin (n + 1)) GaussianInt :=
            Matrix.of fun i j => if i = i₀ then g' * V 0 j else L_ϖ i j
          let D_row : Matrix (Fin (n + 1)) (Fin (n + 1)) GaussianInt :=
            Matrix.diagonal fun i => if i = i₀ then ϖ else 1
          have hL_fac : L_ϖ = D_row * L_div := by
            apply Matrix.ext
            intro i j
            simp only [D_row, L_div, Matrix.diagonal_mul, Matrix.of_apply]
            split_ifs with hi
            · subst hi
              change w j = ϖ * (g' * V 0 j)
              rw [hw_row j, hg']
              ring
            · rw [one_mul]
          have hD_det : D_row.det = ϖ := by
            simp only [D_row, Matrix.det_diagonal]
            rw [Finset.prod_eq_single i₀]
            · simp
            · intro i _ hi; simp [hi]
            · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
          have hdet_eq : L_ϖ.det = ϖ * L_div.det := by
            rw [hL_fac, Matrix.det_mul, hD_det]
          exact hdet ⟨L_div.det, hdet_eq⟩
        -- Row `0` of `V * A` is divisible by `ϖ`
        have hVA0_dvd : ∀ l : Fin L, ϖ ∣ (V * A) 0 l := by
          intro l
          have hLA : ϖ ∣ (L_ϖ * A) i₀ l :=
            dvd_trans (by simpa only [pow_one] using pow_dvd_pow ϖ hi₀_pos) (hdvd i₀ l)
          have hLA_eq : (L_ϖ * A) i₀ l = g * (V * A) 0 l := by
            simp only [Matrix.mul_apply]
            calc (∑ j : Fin (n + 1), L_ϖ i₀ j * A j l)
                = ∑ j : Fin (n + 1), (g * V 0 j) * A j l := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [← hw_row j]
              _ = g * ∑ j : Fin (n + 1), V 0 j * A j l := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => by ring
          rw [hLA_eq] at hLA
          exact (hϖ.dvd_or_dvd hLA).resolve_left hϖ_ndvd_g
        let D₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) GaussianInt :=
          Matrix.diagonal (Fin.cases ϖ (fun _ => 1))
        have hD₀_det : D₀.det = ϖ := by
          simp only [D₀, Matrix.det_diagonal, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ,
            Finset.prod_const_one, mul_one]
        let A₁ : Matrix (Fin (n + 1)) (Fin L) GaussianInt :=
          Matrix.of fun i l =>
            if hi : i = 0 then (hi ▸ hVA0_dvd l).choose else (V * A) i l
        have hVA_eq : V * A = D₀ * A₁ := by
          apply Matrix.ext
          intro i l
          simp only [D₀, A₁, Matrix.diagonal_mul, Matrix.of_apply]
          by_cases hi : i = 0
          · subst hi
            simp only [Fin.cases_zero, ↓reduceDIte]
            exact (hVA0_dvd l).choose_spec
          · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi
            simp [hi]
        have hA_step : A = (W * D₀) * A₁ := by
          calc A = (W * V) * A := by rw [hWV, Matrix.one_mul]
            _ = W * (V * A) := by rw [Matrix.mul_assoc]
            _ = (W * D₀) * A₁ := by rw [hVA_eq, Matrix.mul_assoc]
        -- Update `L_ϖ` to `L_next` by dividing row `i₀` of `(L_ϖ * W) * D₀` by `ϖ`
        let row_g : Fin (n + 1) → GaussianInt := Pi.single 0 g
        have hLW_row : ∀ j : Fin (n + 1), (L_ϖ * W) i₀ j = row_g j := by
          intro j
          change (w ᵥ* W) j = row_g j
          exact congrFun hwW j
        let L_next : Matrix (Fin (n + 1)) (Fin (n + 1)) GaussianInt :=
          Matrix.of fun i j =>
            if i = i₀ then row_g j else ((L_ϖ * W) * D₀) i j
        let D_i₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) GaussianInt :=
          Matrix.diagonal fun i => if i = i₀ then ϖ else 1
        have hD_i₀_det : D_i₀.det = ϖ := by
          simp only [D_i₀, Matrix.det_diagonal]
          rw [Finset.prod_eq_single i₀]
          · simp
          · intro i _ hi; simp [hi]
          · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
        have hLWD_eq : (L_ϖ * W) * D₀ = D_i₀ * L_next := by
          apply Matrix.ext
          intro i j
          simp only [D_i₀, L_next, D₀, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
          split_ifs with hi
          · subst hi
            rw [hLW_row j]
            refine Fin.cases ?_ (fun j' => ?_) j
            · simp [row_g, mul_comm]
            · simp [row_g]
          · rw [one_mul]
        have hL_next_det_eq : L_next.det = L_ϖ.det * W.det := by
          apply mul_left_cancel₀ hϖ.ne_zero
          calc ϖ * L_next.det
              = (D_i₀ * L_next).det := by rw [Matrix.det_mul, hD_i₀_det]
            _ = ((L_ϖ * W) * D₀).det := by rw [← hLWD_eq]
            _ = L_ϖ.det * W.det * ϖ := by rw [Matrix.det_mul, Matrix.det_mul, hD₀_det]
            _ = ϖ * (L_ϖ.det * W.det) := by ring
        have hL_next_ndvd : ¬(ϖ ∣ L_next.det) := by
          rw [hL_next_det_eq]
          intro hd
          rcases hϖ.dvd_or_dvd hd with h1 | h2
          · exact hdet h1
          · exact hϖ.not_unit (isUnit_of_dvd_unit h2 ⟨u_W, hu_W⟩)
        let f' : Fin (n + 1) → ℕ := fun i => if i = i₀ then f i₀ - 1 else f i
        have hf'_sum : (∑ i : Fin (n + 1), f' i) = F := by
          have h1 : (∑ i : Fin (n + 1), f i) = f i₀ + ∑ i ∈ Finset.univ.erase i₀, f i :=
            (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)).symm
          have h2 : (∑ i : Fin (n + 1), f' i) = f' i₀ + ∑ i ∈ Finset.univ.erase i₀, f' i :=
            (Finset.add_sum_erase Finset.univ f' (Finset.mem_univ i₀)).symm
          have herase :
              (∑ i ∈ Finset.univ.erase i₀, f' i) = ∑ i ∈ Finset.univ.erase i₀, f i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            simp [f', hne]
          have hfi₀ : f' i₀ = f i₀ - 1 := by simp [f']
          omega
        have hdvd_next : ∀ (i : Fin (n + 1)) (l : Fin L), ϖ ^ (f' i) ∣ (L_next * A₁) i l := by
          intro i l
          have hmul_id : (D_i₀ * (L_next * A₁)) i l = (L_ϖ * A) i l := by
            have hm : D_i₀ * (L_next * A₁) = L_ϖ * A := by
              calc D_i₀ * (L_next * A₁)
                  = (D_i₀ * L_next) * A₁ := (Matrix.mul_assoc _ _ _).symm
                _ = ((L_ϖ * W) * D₀) * A₁ := by rw [← hLWD_eq]
                _ = L_ϖ * ((W * D₀) * A₁) := by simp only [Matrix.mul_assoc]
                _ = L_ϖ * A := by rw [← hA_step]
            rw [hm]
          simp only [D_i₀, Matrix.diagonal_mul] at hmul_id
          by_cases hi : i = i₀
          · subst hi
            simp only [↓reduceIte] at hmul_id
            simp only [f', ↓reduceIte]
            have hpow : ϖ * ϖ ^ (f i - 1) = ϖ ^ (f i) := by
              rw [← pow_succ', Nat.sub_add_cancel hi₀_pos]
            have hd_orig : ϖ * ϖ ^ (f i - 1) ∣ ϖ * (L_next * A₁) i l := by
              rw [hpow, hmul_id]
              exact hdvd i l
            exact (mul_dvd_mul_iff_left hϖ.ne_zero).mp hd_orig
          · simp only [hi, ↓reduceIte, one_mul] at hmul_id
            simp only [f', hi, ↓reduceIte, hmul_id]
            exact hdvd i l
        rcases ih A₁ L_next hL_next_ndvd f' hdvd_next hf'_sum with
          ⟨C₁, A', u₁, hA₁_eq, hC₁_det⟩
        refine ⟨(W * D₀) * C₁, A', u_W * u₁, ?_, ?_⟩
        · rw [hA_step, hA₁_eq, ← Matrix.mul_assoc]
        · rw [Matrix.det_mul, Matrix.det_mul, ← hu_W, hD₀_det, hC₁_det, pow_succ, Units.val_mul]
          ring

/-! ## Section 2. All-Primes & Chiral Split-Prime Two-Sided Rectangular Local-to-Global Saturation -/

private lemma prime_pow_dvd_of_dvd_mul_left {ϖ d z : GaussianInt}
    (hϖ : Prime ϖ) (hndvd : ¬(ϖ ∣ d)) :
    ∀ k : ℕ, ϖ ^ k ∣ d * z → ϖ ^ k ∣ z := by
  intro k
  induction k generalizing z with
  | zero => intro _; exact one_dvd z
  | succ k ih =>
      intro hd
      rw [pow_succ'] at hd ⊢
      have h1 : ϖ ∣ d * z := dvd_trans (dvd_mul_right ϖ (ϖ ^ k)) hd
      have hz1 : ϖ ∣ z := (hϖ.dvd_or_dvd h1).resolve_left hndvd
      rcases hz1 with ⟨z', rfl⟩
      have hd' : ϖ * ϖ ^ k ∣ ϖ * (d * z') := by
        convert hd using 1; ring
      have hk : ϖ ^ k ∣ d * z' := (mul_dvd_mul_iff_left hϖ.ne_zero).mp hd'
      exact mul_dvd_mul_left ϖ (ih hk)

/-- **Elimination of Right Column Operations `R_ϖ` via `R_ϖ * R_ϖ.adjugate = R_ϖ.det • 1`**:
Whenever `Prime ϖ` does not divide `R_ϖ.det` and `ϖ ^ k ∣ (B * R_ϖ) i l` across all columns `l`,
we automatically have `ϖ ^ k ∣ B i l` across all columns `l`. -/
theorem gaussianInt_right_unimodularMod_elim
    {ϖ : GaussianInt} (hϖ : Prime ϖ)
    {r L : ℕ} (B : Matrix (Fin r) (Fin L) GaussianInt)
    (R_ϖ : Matrix (Fin L) (Fin L) GaussianInt) (hR_det : ¬(ϖ ∣ R_ϖ.det))
    (f : Fin r → ℕ)
    (hdvd : ∀ (i : Fin r) (l : Fin L), ϖ ^ (f i) ∣ (B * R_ϖ) i l) :
    ∀ (i : Fin r) (l : Fin L), ϖ ^ (f i) ∣ B i l := by
  intro i l
  have hid : ((B * R_ϖ) * R_ϖ.adjugate) i l = R_ϖ.det * B i l := by
    have hm : (B * R_ϖ) * R_ϖ.adjugate = R_ϖ.det • B := by
      rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    rw [hm, Matrix.smul_apply, smul_eq_mul]
  have hd_adj : ϖ ^ (f i) ∣ ((B * R_ϖ) * R_ϖ.adjugate) i l := by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun m _ => (hdvd i m).mul_right (R_ϖ.adjugate m l)
  rw [hid] at hd_adj
  exact prime_pow_dvd_of_dvd_mul_left hϖ hR_det (f i) hd_adj

private lemma single_natPrime_localToGlobal_factorization
    {p : ℕ} (hp : Nat.Prime p)
    {r L : ℕ} (A : Matrix (Fin r) (Fin L) GaussianInt)
    (L_p : Matrix (Fin r) (Fin r) GaussianInt)
    (R_p : Matrix (Fin L) (Fin L) GaussianInt)
    (hcopL : Nat.Coprime p (Zsqrtd.norm L_p.det).natAbs)
    (hcopR : Nat.Coprime p (Zsqrtd.norm R_p.det).natAbs)
    (e_p : Fin r → ℕ)
    (hdvd : ∀ (i : Fin r) (l : Fin L), (p : GaussianInt) ^ (e_p i) ∣ (L_p * A * R_p) i l) :
    ∃ (C_p : Matrix (Fin r) (Fin r) GaussianInt)
      (A' : Matrix (Fin r) (Fin L) GaussianInt),
      A = C_p * A' ∧
      (Zsqrtd.norm C_p.det).natAbs = p ^ (2 * ∑ i : Fin r, e_p i) := by
  by_cases hp2 : p = 2
  · subst hp2
    let ϖ : GaussianInt := ⟨1, 1⟩
    have hϖ : Prime ϖ := gaussianInt_prime_one_add_I
    have h2_eq : ((2 : ℕ) : GaussianInt) = ⟨0, -1⟩ * ϖ ^ 2 := by ext <;> decide
    have hndvd_of_cop : ∀ d : GaussianInt, Nat.Coprime 2 (Zsqrtd.norm d).natAbs → ¬(ϖ ∣ d) := by
      intro d hcop ⟨k, hk⟩
      have hn : 2 ∣ (Zsqrtd.norm d).natAbs := by
        rw [hk, Zsqrtd.norm_mul, Int.natAbs_mul]
        exact dvd_mul_right 2 _
      have h1 : 2 ∣ Nat.gcd 2 (Zsqrtd.norm d).natAbs := Nat.dvd_gcd (dvd_refl 2) hn
      rw [hcop] at h1
      omega
    have hdvd_ϖ : ∀ (i : Fin r) (l : Fin L), ϖ ^ (2 * e_p i) ∣ ((L_p * A) * R_p) i l := by
      intro i l
      have hpow :
          ((2 : ℕ) : GaussianInt) ^ (e_p i) =
            (⟨0, -1⟩ : GaussianInt) ^ (e_p i) * ϖ ^ (2 * e_p i) := by
        rw [h2_eq, mul_pow, ← pow_mul]
      have h1 := hdvd i l
      rw [hpow] at h1
      exact dvd_trans (dvd_mul_left _ _) h1
    have hdvd_left :=
      gaussianInt_right_unimodularMod_elim hϖ (L_p * A) R_p (hndvd_of_cop _ hcopR)
        (fun i => 2 * e_p i) hdvd_ϖ
    rcases gaussianInt_prime_localDetector_global_extraction hϖ A L_p (hndvd_of_cop _ hcopL)
      (fun i => 2 * e_p i) hdvd_left with ⟨C_2, A', u, hA_eq, hC_det⟩
    refine ⟨C_2, A', hA_eq, ?_⟩
    have hu_norm : (Zsqrtd.norm (u : GaussianInt)).natAbs = 1 := by
      have h1 := (gaussianInt_isUnit_iff_norm_eq_one (u : GaussianInt)).mp u.isUnit
      rw [h1]; rfl
    have hsum2 : (∑ i : Fin r, 2 * e_p i) = 2 * ∑ i : Fin r, e_p i :=
      (Finset.mul_sum Finset.univ e_p 2).symm
    have hpow_norm : ∀ k : ℕ, (Zsqrtd.norm (ϖ ^ k)).natAbs = 2 ^ k := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
          rw [pow_succ, Zsqrtd.norm_mul, Int.natAbs_mul, ih, show (Zsqrtd.norm ϖ).natAbs = 2 by decide,
            pow_succ]
    rw [hC_det, Zsqrtd.norm_mul, Int.natAbs_mul, hu_norm, one_mul, hsum2, hpow_norm]
  · have hodd : p % 2 = 1 :=
      Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left hp2)
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with hmod1 | hmod3
    · haveI : Fact p.Prime := ⟨hp⟩
      rcases Nat.Prime.sq_add_sq (by omega : p % 4 ≠ 3) with ⟨a, b, hab⟩
      let π_p : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
      have hπ_norm : Zsqrtd.norm π_p = (p : ℤ) := by
        simp only [Zsqrtd.norm, π_p]
        have hcast : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) = (p : ℤ) := by exact_mod_cast hab
        linarith [show (a : ℤ) * (a : ℤ) + (b : ℤ) * (b : ℤ) = ((a ^ 2 + b ^ 2 : ℕ) : ℤ) by
          push_cast; ring]
      have hstar_norm : Zsqrtd.norm (star π_p) = (p : ℤ) := by
        have h1 : Zsqrtd.norm (star π_p) = Zsqrtd.norm π_p := by simp [Zsqrtd.norm, star]
        rw [h1, hπ_norm]
      have hπ_pr : Prime π_p := gaussianInt_prime_of_norm_natPrime hp hπ_norm
      have hstar_pr : Prime (star π_p) := gaussianInt_prime_of_norm_natPrime hp hstar_norm
      have hp_fac : (p : GaussianInt) = π_p * star π_p := by
        have hm := gaussianInt_mul_star_eq_norm π_p
        rw [hπ_norm] at hm
        simpa using hm.symm
      have hndvd_star_π : ¬(star π_p ∣ π_p) := by
        intro hd
        rcases (isCoprime_cmSplitPrime_star hp hp2 hπ_norm).1 with ⟨u₁, v₁, huv⟩
        have h1 : star π_p ∣ (1 : GaussianInt) := by
          rw [← huv]
          exact dvd_add (hd.mul_left u₁) (dvd_mul_left (star π_p) v₁)
        exact hstar_pr.not_unit (isUnit_of_dvd_one h1)
      have hndvd_of_cop : ∀ ϖ : GaussianInt, Zsqrtd.norm ϖ = (p : ℤ) →
          ∀ d : GaussianInt, Nat.Coprime p (Zsqrtd.norm d).natAbs → ¬(ϖ ∣ d) := by
        intro ϖ hnw d hcop ⟨k, hk⟩
        have hn : p ∣ (Zsqrtd.norm d).natAbs := by
          rw [hk, Zsqrtd.norm_mul, Int.natAbs_mul, hnw, Int.natAbs_natCast]
          exact dvd_mul_right p _
        have h1 : p ∣ Nat.gcd p (Zsqrtd.norm d).natAbs := Nat.dvd_gcd (dvd_refl p) hn
        rw [hcop] at h1
        exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
      have hdvd_π : ∀ i l, π_p ^ (e_p i) ∣ ((L_p * A) * R_p) i l := by
        intro i l
        have h1 := hdvd i l
        rw [hp_fac, mul_pow] at h1
        exact dvd_trans (dvd_mul_right _ _) h1
      have hdvd_star : ∀ i l, (star π_p) ^ (e_p i) ∣ ((L_p * A) * R_p) i l := by
        intro i l
        have h1 := hdvd i l
        rw [hp_fac, mul_pow] at h1
        exact dvd_trans (dvd_mul_left _ _) h1
      have hdvd_π_left :=
        gaussianInt_right_unimodularMod_elim hπ_pr (L_p * A) R_p
          (hndvd_of_cop π_p hπ_norm _ hcopR) e_p hdvd_π
      have hdvd_star_left :=
        gaussianInt_right_unimodularMod_elim hstar_pr (L_p * A) R_p
          (hndvd_of_cop (star π_p) hstar_norm _ hcopR) e_p hdvd_star
      rcases gaussianInt_prime_localDetector_global_extraction hπ_pr A L_p
        (hndvd_of_cop π_p hπ_norm _ hcopL) e_p hdvd_π_left with
        ⟨C₁, A₁, u₁, hA₁_eq, hC₁_det⟩
      -- Transfer `star π_p` detector to `A₁` via `L₂ = L_p * C₁`
      let L₂ := L_p * C₁
      have hL₂_ndvd : ¬(star π_p ∣ L₂.det) := by
        dsimp [L₂]
        rw [Matrix.det_mul, hC₁_det]
        intro hd
        rcases hstar_pr.dvd_or_dvd hd with hL | hC
        · exact hndvd_of_cop (star π_p) hstar_norm L_p.det hcopL hL
        · rcases hstar_pr.dvd_or_dvd hC with hu | hpow
          · exact hstar_pr.not_unit (isUnit_of_dvd_unit hu u₁.isUnit)
          · exact hndvd_star_π (hstar_pr.dvd_of_dvd_pow hpow)
      have hdvd_star_A₁ : ∀ i l, (star π_p) ^ (e_p i) ∣ (L₂ * A₁) i l := by
        intro i l
        have hm : L₂ * A₁ = L_p * A := by dsimp [L₂]; rw [Matrix.mul_assoc, ← hA₁_eq]
        rw [hm]
        exact hdvd_star_left i l
      rcases gaussianInt_prime_localDetector_global_extraction hstar_pr A₁ L₂ hL₂_ndvd e_p
        hdvd_star_A₁ with ⟨C₂, A₂, u₂, hA₂_eq, hC₂_det⟩
      refine ⟨C₁ * C₂, A₂, ?_, ?_⟩
      · rw [hA₁_eq, hA₂_eq, Matrix.mul_assoc]
      · have hpow_norm : ∀ (ϖ : GaussianInt), Zsqrtd.norm ϖ = (p : ℤ) →
            ∀ k : ℕ, (Zsqrtd.norm (ϖ ^ k)).natAbs = p ^ k := by
          intro ϖ hnw k
          induction k with
          | zero => simp [Zsqrtd.norm]
          | succ k ih =>
              rw [pow_succ, Zsqrtd.norm_mul, Int.natAbs_mul, ih, hnw, Int.natAbs_natCast, pow_succ]
        have hu₁_n : (Zsqrtd.norm (u₁ : GaussianInt)).natAbs = 1 := by
          rw [(gaussianInt_isUnit_iff_norm_eq_one _).mp u₁.isUnit]; rfl
        have hu₂_n : (Zsqrtd.norm (u₂ : GaussianInt)).natAbs = 1 := by
          rw [(gaussianInt_isUnit_iff_norm_eq_one _).mp u₂.isUnit]; rfl
        rw [Matrix.det_mul, Zsqrtd.norm_mul, Int.natAbs_mul, hC₁_det, hC₂_det,
          Zsqrtd.norm_mul, Zsqrtd.norm_mul, Int.natAbs_mul, Int.natAbs_mul,
          hu₁_n, hu₂_n, one_mul, one_mul, hpow_norm π_p hπ_norm, hpow_norm (star π_p) hstar_norm,
          ← pow_add, two_mul]
    · have hϖ : Prime (p : GaussianInt) := gaussianInt_prime_of_inert_mod_four_three hp hmod3
      have hndvd_of_cop : ∀ d : GaussianInt,
          Nat.Coprime p (Zsqrtd.norm d).natAbs → ¬((p : GaussianInt) ∣ d) := by
        intro d hcop ⟨k, hk⟩
        have hn : p ∣ (Zsqrtd.norm d).natAbs := by
          have hp_n : (Zsqrtd.norm (p : GaussianInt)).natAbs = p * p := by
            change ((p : ℤ) * (p : ℤ) - (-1) * (0 * 0)).natAbs = p * p
            simp [Int.natAbs_mul]
          rw [hk, Zsqrtd.norm_mul, Int.natAbs_mul, hp_n, mul_assoc]
          exact dvd_mul_right p _
        have h1 : p ∣ Nat.gcd p (Zsqrtd.norm d).natAbs := Nat.dvd_gcd (dvd_refl p) hn
        rw [hcop] at h1
        exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
      have hdvd_left :=
        gaussianInt_right_unimodularMod_elim hϖ (L_p * A) R_p (hndvd_of_cop _ hcopR) e_p hdvd
      rcases gaussianInt_prime_localDetector_global_extraction hϖ A L_p (hndvd_of_cop _ hcopL)
        e_p hdvd_left with ⟨C_p, A', u, hA_eq, hC_det⟩
      refine ⟨C_p, A', hA_eq, ?_⟩
      have hu_n : (Zsqrtd.norm (u : GaussianInt)).natAbs = 1 := by
        rw [(gaussianInt_isUnit_iff_norm_eq_one _).mp u.isUnit]; rfl
      have hpow_norm : ∀ k : ℕ, (Zsqrtd.norm ((p : GaussianInt) ^ k)).natAbs = p ^ (2 * k) := by
        intro k
        induction k with
        | zero => simp [Zsqrtd.norm]
        | succ k ih =>
            have hp_n : (Zsqrtd.norm (p : GaussianInt)).natAbs = p ^ 2 := by
              change ((p : ℤ) * (p : ℤ) - (-1) * (0 * 0)).natAbs = p ^ 2
              simp [sq, Int.natAbs_mul]
            rw [pow_succ, Zsqrtd.norm_mul, Int.natAbs_mul, ih, hp_n, ← pow_add,
              show 2 * k + 2 = 2 * (k + 1) by omega]
      rw [hC_det, Zsqrtd.norm_mul, Int.natAbs_mul, hu_n, one_mul, hpow_norm]

private lemma gaussianIntGramDetNat_mul_left {r L : ℕ}
    (C : Matrix (Fin r) (Fin r) GaussianInt)
    (M : Matrix (Fin r) (Fin L) GaussianInt) :
    gaussianIntGramDetNat (C * M) =
      (Zsqrtd.norm C.det).natAbs * gaussianIntGramDetNat M := by
  let C_C : Matrix (Fin r) (Fin r) ℂ := C.map GaussianInt.toComplex
  let M_C : Matrix (Fin r) (Fin L) ℂ := M.map GaussianInt.toComplex
  have hCM_map : (C * M).map GaussianInt.toComplex = C_C * M_C := by
    dsimp [C_C, M_C]; exact Matrix.map_mul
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

private lemma cmModAlpha_and_star_rowSpan_preserved_of_coprime_factor
    {α : GaussianInt} {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2)
    (hnorm : Zsqrtd.norm α = (q : ℤ))
    {r L : ℕ} (A M_sat : Matrix (Fin r) (Fin L) GaussianInt)
    (C_sat : Matrix (Fin r) (Fin r) GaussianInt)
    (hfac : A = C_sat * M_sat)
    (hcop : Nat.Coprime q (Zsqrtd.norm C_sat.det).natAbs) :
    cmModAlphaRowSpan hq hq2 hnorm M_sat = cmModAlphaRowSpan hq hq2 hnorm A ∧
    cmModStarAlphaRowSpan hq hq2 hnorm M_sat = cmModStarAlphaRowSpan hq hq2 hnorm A ∧
    cmModAlphaRank hq hq2 hnorm M_sat = cmModAlphaRank hq hq2 hnorm A ∧
    cmModStarAlphaRank hq hq2 hnorm M_sat = cmModStarAlphaRank hq hq2 hnorm A := by
  haveI : Fact q.Prime := ⟨hq⟩
  let φ := cmModAlphaRingHom hq hq2 hnorm
  let ψ := cmModStarAlphaRingHom hq hq2 hnorm
  have hnorm_mod_ne0 : ((Zsqrtd.norm C_sat.det : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have hdvd_int : (q : ℤ) ∣ Zsqrtd.norm C_sat.det :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
    have hdvd_nat : q ∣ (Zsqrtd.norm C_sat.det).natAbs := Int.natCast_dvd.mp hdvd_int
    have h1 : q ∣ Nat.gcd q (Zsqrtd.norm C_sat.det).natAbs := Nat.dvd_gcd (dvd_refl q) hdvd_nat
    rw [hcop] at h1
    exact hq.ne_one (Nat.eq_one_of_dvd_one h1)
  have hprod_mod :
      ((Zsqrtd.norm C_sat.det : ℤ) : ZMod q) = φ C_sat.det * ψ C_sat.det :=
    (cmModAlphaRingHom_properties hq hq2 hnorm).2.2.1 C_sat.det
  have hφ_ne0 : φ C_sat.det ≠ 0 := fun h0 => hnorm_mod_ne0 (by rw [hprod_mod, h0, zero_mul])
  have hψ_ne0 : ψ C_sat.det ≠ 0 := fun h0 => hnorm_mod_ne0 (by rw [hprod_mod, h0, mul_zero])
  have hspan_eq_for :
      ∀ χ : GaussianInt →+* ZMod q, χ C_sat.det ≠ 0 →
        matrixRowSpanSubmodule (M_sat.map χ) = matrixRowSpanSubmodule (A.map χ) := by
    intro χ hdet_ne0
    have hC_det_ne0 : (C_sat.map χ).det ≠ 0 := by
      have hmap_det : χ C_sat.det = (C_sat.map χ).det := by
        simpa using RingHom.map_det χ C_sat
      rwa [← hmap_det]
    have hC_unit : IsUnit (C_sat.map χ).det := isUnit_iff_ne_zero.mpr hC_det_ne0
    have hmap_fac : A.map χ = (C_sat.map χ) * (M_sat.map χ) := by
      rw [hfac, Matrix.map_mul]
    have hmap_inv : M_sat.map χ = (C_sat.map χ)⁻¹ * (A.map χ) := by
      rw [hmap_fac, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hC_unit, Matrix.one_mul]
    apply le_antisymm
    · rintro y ⟨v, rfl⟩
      refine ⟨((C_sat.map χ)⁻¹).transpose.mulVecLin v, ?_⟩
      rw [hmap_inv, Matrix.transpose_mul]
      simp only [Matrix.mulVecLin_apply]
      exact Matrix.mulVec_mulVec v _ _
    · rintro y ⟨v, rfl⟩
      refine ⟨(C_sat.map χ).transpose.mulVecLin v, ?_⟩
      rw [hmap_fac, Matrix.transpose_mul]
      simp only [Matrix.mulVecLin_apply]
      exact Matrix.mulVec_mulVec v _ _
  have hα_span : cmModAlphaRowSpan hq hq2 hnorm M_sat = cmModAlphaRowSpan hq hq2 hnorm A :=
    hspan_eq_for φ hφ_ne0
  have hstar_span : cmModStarAlphaRowSpan hq hq2 hnorm M_sat = cmModStarAlphaRowSpan hq hq2 hnorm A :=
    hspan_eq_for ψ hψ_ne0
  refine ⟨hα_span, hstar_span, ?_, ?_⟩
  · unfold cmModAlphaRank; rw [hα_span]
  · unfold cmModStarAlphaRank; rw [hstar_span]

/-- **All-Primes Rectangular Two-Sided Local-to-Global Saturation & Mod-`(α, ᾱ)` Preservation Theorem**:
For **every** finite set `S : Finset ℕ` of rational primes (`∀ p ∈ S, Nat.Prime p` — including
`p = 2`, `p ≡ 1 mod 4`, and `p ≡ 3 mod 4`) and **every** rectangular matrix
`A : Matrix (Fin r) (Fin L) GaussianInt` admitting two-sided unimodular-mod-`p` local detectors
`(L_p p, R_p p)` with `(p : GaussianInt) ^ (e p i) ∣ ((L_p p) * A * (R_p p)) i l`:
1. There exists a **single global** matrix factorization `A = C_sat * M_sat` over `ℤ[i]` with
   **exact** determinant norm `(Zsqrtd.norm C_sat.det).natAbs = ∏ p ∈ S, p ^ (2 * ∑_i e p i)` and
   `gaussianIntGramDetNat A = (∏ p ∈ S, p ^ (2 * ∑_i e p i)) * gaussianIntGramDetNat M_sat`;
2. For every split CM prime `α ∈ ℤ[i]` of odd prime norm `q = N(α) ∉ S`, both `cmModAlphaRowSpan`
   (`cmModAlphaRank`) and `cmModStarAlphaRowSpan` (`cmModStarAlphaRank`) of `M_sat` equal those of `A`;
3. Whenever `A` is nonsingular (`0 < ((A_ℂ * A_ℂᴴ).det).re`), `M_sat` is also nonsingular,
   `(∏ p ∈ S, p ^ (2 * ∑_i e p i)) * q ^ ((r - ρ_α(A)) + (r - ρ_ᾱ(A))) ∣ gaussianIntGramDetNat A`,
   and
   `∑ p ∈ S, (∑_i e p i) * log p + ((r - ρ_α(A)) + (r - ρ_ᾱ(A))) * (log q / 2) ≤ -euclideanArakelovDegree A`. -/
theorem gaussianInt_allPrimes_rectangular_localToGlobal_saturation
    {r L : ℕ} (A : Matrix (Fin r) (Fin L) GaussianInt)
    (S : Finset ℕ) (hprimes : ∀ p ∈ S, Nat.Prime p)
    (L_p : ℕ → Matrix (Fin r) (Fin r) GaussianInt)
    (R_p : ℕ → Matrix (Fin L) (Fin L) GaussianInt)
    (e : ℕ → Fin r → ℕ)
    (hcopL : ∀ p ∈ S, Nat.Coprime p (Zsqrtd.norm (L_p p).det).natAbs)
    (hcopR : ∀ p ∈ S, Nat.Coprime p (Zsqrtd.norm (R_p p).det).natAbs)
    (hdvd : ∀ p ∈ S, ∀ (i : Fin r) (l : Fin L),
      (p : GaussianInt) ^ (e p i) ∣ ((L_p p) * A * (R_p p)) i l) :
    ∃ (C_sat : Matrix (Fin r) (Fin r) GaussianInt)
      (M_sat : Matrix (Fin r) (Fin L) GaussianInt),
      A = C_sat * M_sat ∧
      (Zsqrtd.norm C_sat.det).natAbs = ∏ p ∈ S, p ^ (2 * ∑ i : Fin r, e p i) ∧
      gaussianIntGramDetNat A =
        (∏ p ∈ S, p ^ (2 * ∑ i : Fin r, e p i)) * gaussianIntGramDetNat M_sat ∧
      (∀ {α : GaussianInt} {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2)
        (hnorm : Zsqrtd.norm α = (q : ℤ)), q ∉ S →
        (cmModAlphaRowSpan hq hq2 hnorm M_sat = cmModAlphaRowSpan hq hq2 hnorm A ∧
          cmModStarAlphaRowSpan hq hq2 hnorm M_sat = cmModStarAlphaRowSpan hq hq2 hnorm A ∧
          cmModAlphaRank hq hq2 hnorm M_sat = cmModAlphaRank hq hq2 hnorm A ∧
          cmModStarAlphaRank hq hq2 hnorm M_sat = cmModStarAlphaRank hq hq2 hnorm A) ∧
        (0 < ((((A.map GaussianInt.toComplex) *
            (A.map GaussianInt.toComplex).conjTranspose).det).re) →
          0 < ((((M_sat.map GaussianInt.toComplex) *
              (M_sat.map GaussianInt.toComplex).conjTranspose).det).re) ∧
          ((∏ p ∈ S, p ^ (2 * ∑ i : Fin r, e p i)) *
              q ^ ((r - cmModAlphaRank hq hq2 hnorm A) +
                (r - cmModStarAlphaRank hq hq2 hnorm A))) ∣
            gaussianIntGramDetNat A ∧
          (∑ p ∈ S, (∑ i : Fin r, (e p i : ℝ)) * Real.log (p : ℝ)) +
              (((r - cmModAlphaRank hq hq2 hnorm A) +
                (r - cmModStarAlphaRank hq hq2 hnorm A) : ℕ) : ℝ) *
                (Real.log (q : ℝ) / 2) ≤
            -euclideanArakelovDegree A)) := by
  classical
  have hcore :
      ∃ (C_sat : Matrix (Fin r) (Fin r) GaussianInt)
        (M_sat : Matrix (Fin r) (Fin L) GaussianInt),
        A = C_sat * M_sat ∧
        (Zsqrtd.norm C_sat.det).natAbs = ∏ p ∈ S, p ^ (2 * ∑ i : Fin r, e p i) := by
    induction S using Finset.induction_on generalizing A L_p with
    | empty =>
        refine ⟨1, A, (Matrix.one_mul A).symm, ?_⟩
        simp [Zsqrtd.norm]
    | insert p s hp_not ih =>
        have hp_mem : p ∈ insert p s := Finset.mem_insert_self p s
        have hp : Nat.Prime p := hprimes p hp_mem
        rcases single_natPrime_localToGlobal_factorization hp A (L_p p) (R_p p)
          (hcopL p hp_mem) (hcopR p hp_mem) (e p) (hdvd p hp_mem) with
          ⟨C_p, A₁, hA₁_eq, hCp_norm⟩
        let L_s : ℕ → Matrix (Fin r) (Fin r) GaussianInt := fun q => (L_p q) * C_p
        have hcopL_s : ∀ q ∈ s, Nat.Coprime q (Zsqrtd.norm (L_s q).det).natAbs := by
          intro q hq_s
          have hq_mem : q ∈ insert p s := Finset.mem_insert_of_mem hq_s
          have hq_pr : Nat.Prime q := hprimes q hq_mem
          have hqp_ne : q ≠ p := fun heq => hp_not (heq ▸ hq_s)
          have hcop_qp : Nat.Coprime q p :=
            hq_pr.coprime_iff_not_dvd.mpr fun hd =>
              hqp_ne ((hp.eq_one_or_self_of_dvd q hd).resolve_left hq_pr.ne_one)
          dsimp [L_s]
          rw [Matrix.det_mul, Zsqrtd.norm_mul, Int.natAbs_mul, hCp_norm]
          exact (hcopL q hq_mem).mul_right (hcop_qp.pow_right _)
        have hdvd_s : ∀ q ∈ s, ∀ (i : Fin r) (l : Fin L),
            (q : GaussianInt) ^ (e q i) ∣ ((L_s q) * A₁ * (R_p q)) i l := by
          intro q hq_s i l
          have hm : (L_s q) * A₁ = (L_p q) * A := by
            dsimp [L_s]; rw [Matrix.mul_assoc, ← hA₁_eq]
          rw [hm]
          exact hdvd q (Finset.mem_insert_of_mem hq_s) i l
        rcases ih A₁ (fun q hq => hprimes q (Finset.mem_insert_of_mem hq))
          L_s hcopL_s (fun q hq => hcopR q (Finset.mem_insert_of_mem hq)) hdvd_s with
          ⟨C_s, M_sat, hA₁_sat, hCs_norm⟩
        refine ⟨C_p * C_s, M_sat, ?_, ?_⟩
        · rw [hA₁_eq, hA₁_sat, Matrix.mul_assoc]
        · rw [Finset.prod_insert hp_not, Matrix.det_mul, Zsqrtd.norm_mul, Int.natAbs_mul,
            hCp_norm, hCs_norm]
  rcases hcore with ⟨C_sat, M_sat, hfac, hC_norm⟩
  have hgram_eq :
      gaussianIntGramDetNat A =
        (∏ p ∈ S, p ^ (2 * ∑ i : Fin r, e p i)) * gaussianIntGramDetNat M_sat := by
    rw [hfac, gaussianIntGramDetNat_mul_left, hC_norm]
  refine ⟨C_sat, M_sat, hfac, hC_norm, hgram_eq, ?_⟩
  intro α q hq hq2 hnorm hq_not_S
  have hcop_q : Nat.Coprime q (Zsqrtd.norm C_sat.det).natAbs := by
    rw [hC_norm]
    refine Nat.Coprime.prod_right fun p hp_S => ?_
    have hp : Nat.Prime p := hprimes p hp_S
    have hqp : q ≠ p := fun heq => hq_not_S (heq ▸ hp_S)
    have hcop_qp : Nat.Coprime q p :=
      hq.coprime_iff_not_dvd.mpr fun hd =>
        hqp ((hp.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one)
    exact hcop_qp.pow_right _
  have hspans :=
    cmModAlpha_and_star_rowSpan_preserved_of_coprime_factor hq hq2 hnorm A M_sat C_sat hfac hcop_q
  refine ⟨hspans, ?_⟩
  intro hposA
  have hgramA_pos : 0 < gaussianIntGramDetNat A :=
    (gaussianIntGramDetNat_cast_eq_re A).2.mpr hposA
  have hgramSat_pos : 0 < gaussianIntGramDetNat M_sat := by
    by_contra h0
    have h0' : gaussianIntGramDetNat M_sat = 0 := by omega
    rw [h0', mul_zero] at hgram_eq
    omega
  have hposSat :
      0 < ((((M_sat.map GaussianInt.toComplex) *
        (M_sat.map GaussianInt.toComplex).conjTranspose).det).re) :=
    (gaussianIntGramDetNat_cast_eq_re M_sat).2.mp hgramSat_pos
  rcases (splitPrime_conjugatePair_reduction_doubling hq hq2 hnorm M_sat hposSat).1 with
    ⟨hdvd_q_sat, _⟩
  rw [hspans.2.2.1, hspans.2.2.2] at hdvd_q_sat
  let ρ₁ := cmModAlphaRank hq hq2 hnorm A
  let ρ₂ := cmModStarAlphaRank hq hq2 hnorm A
  let P_S := ∏ p ∈ S, p ^ (2 * ∑ i : Fin r, e p i)
  have hdvd_tot : (P_S * q ^ ((r - ρ₁) + (r - ρ₂))) ∣ gaussianIntGramDetNat A := by
    rw [hgram_eq]
    exact Nat.mul_dvd_mul_left P_S hdvd_q_sat
  have hPS_pos : 0 < P_S :=
    Finset.prod_pos fun p hp_S => Nat.pow_pos (hprimes p hp_S).pos
  have hqpow_pos : 0 < q ^ ((r - ρ₁) + (r - ρ₂)) := Nat.pow_pos hq.pos
  have hle_nat : P_S * q ^ ((r - ρ₁) + (r - ρ₂)) ≤ gaussianIntGramDetNat A :=
    Nat.le_of_dvd hgramA_pos hdvd_tot
  have hle_R :
      ((P_S : ℝ) * ((q ^ ((r - ρ₁) + (r - ρ₂)) : ℕ) : ℝ)) ≤
        (gaussianIntGramDetNat A : ℝ) := by
    exact_mod_cast hle_nat
  have hPS_pos_R : (0 : ℝ) < (P_S : ℝ) := by exact_mod_cast hPS_pos
  have hqpow_pos_R : (0 : ℝ) < ((q ^ ((r - ρ₁) + (r - ρ₂)) : ℕ) : ℝ) := by
    exact_mod_cast hqpow_pos
  have hlog_le := Real.log_le_log (mul_pos hPS_pos_R hqpow_pos_R) hle_R
  rw [Real.log_mul hPS_pos_R.ne' hqpow_pos_R.ne'] at hlog_le
  have hlog_PS :
      Real.log (P_S : ℝ) =
        2 * ∑ p ∈ S, (∑ i : Fin r, (e p i : ℝ)) * Real.log (p : ℝ) := by
    dsimp [P_S]
    rw [Nat.cast_prod, Real.log_prod (fun p hp_S => by
      exact_mod_cast (Nat.pow_pos (hprimes p hp_S).pos).ne'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_two, Nat.cast_sum]
    ring
  have hlog_qpow :
      Real.log ((q ^ ((r - ρ₁) + (r - ρ₂)) : ℕ) : ℝ) =
        (((r - ρ₁) + (r - ρ₂) : ℕ) : ℝ) * Real.log (q : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [hlog_PS, hlog_qpow, (gaussianIntGramDetNat_cast_eq_re A).1] at hlog_le
  refine ⟨hposSat, hdvd_tot, ?_⟩
  unfold euclideanArakelovDegree
  linarith

/-- **Chiral Split-Prime Rectangular Local-to-Global Saturation Theorem**:
On any finite packet `S` of odd split primes `p = N(π_p)` (`p ≠ 2`), independent chiral local
detectors `(L_plus p, R_plus p, e_plus p)` for `π_p` and `(L_minus p, R_minus p, e_minus p)` for
`star (π_p)` extract a single global `A = C_sat * M_sat` over `ℤ[i]` with exact determinant norm
`(Zsqrtd.norm C_sat.det).natAbs = ∏ p ∈ S, p ^ (∑_i (e_plus p i + e_minus p i))` while preserving
`cmModAlphaRowSpan` (`ρ_α`) and `cmModStarAlphaRowSpan` (`ρ_ᾱ`) at every split CM base prime
`q = N(α) ∉ S`. -/
theorem gaussianInt_chiralSplit_rectangular_localToGlobal_saturation
    {r L : ℕ} (A : Matrix (Fin r) (Fin L) GaussianInt)
    (S : Finset ℕ) (π_p : ℕ → GaussianInt)
    (hsplit : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2 ∧ Zsqrtd.norm (π_p p) = (p : ℤ))
    (L_plus L_minus : ℕ → Matrix (Fin r) (Fin r) GaussianInt)
    (R_plus R_minus : ℕ → Matrix (Fin L) (Fin L) GaussianInt)
    (e_plus e_minus : ℕ → Fin r → ℕ)
    (hL_plus : ∀ p ∈ S, ¬(π_p p ∣ (L_plus p).det))
    (hR_plus : ∀ p ∈ S, ¬(π_p p ∣ (R_plus p).det))
    (hL_minus : ∀ p ∈ S, ¬(star (π_p p) ∣ (L_minus p).det))
    (hR_minus : ∀ p ∈ S, ¬(star (π_p p) ∣ (R_minus p).det))
    (hdvd_plus : ∀ p ∈ S, ∀ (i : Fin r) (l : Fin L),
      (π_p p) ^ (e_plus p i) ∣ ((L_plus p) * A * (R_plus p)) i l)
    (hdvd_minus : ∀ p ∈ S, ∀ (i : Fin r) (l : Fin L),
      (star (π_p p)) ^ (e_minus p i) ∣ ((L_minus p) * A * (R_minus p)) i l) :
    ∃ (C_sat : Matrix (Fin r) (Fin r) GaussianInt)
      (M_sat : Matrix (Fin r) (Fin L) GaussianInt),
      A = C_sat * M_sat ∧
      (Zsqrtd.norm C_sat.det).natAbs =
        ∏ p ∈ S, p ^ (∑ i : Fin r, (e_plus p i + e_minus p i)) ∧
      gaussianIntGramDetNat A =
        (∏ p ∈ S, p ^ (∑ i : Fin r, (e_plus p i + e_minus p i))) *
          gaussianIntGramDetNat M_sat ∧
      (∀ {α : GaussianInt} {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2)
        (hnorm : Zsqrtd.norm α = (q : ℤ)), q ∉ S →
        cmModAlphaRank hq hq2 hnorm M_sat = cmModAlphaRank hq hq2 hnorm A ∧
        cmModStarAlphaRank hq hq2 hnorm M_sat = cmModStarAlphaRank hq hq2 hnorm A) := by
  classical
  have hcore :
      ∃ (C_sat : Matrix (Fin r) (Fin r) GaussianInt)
        (M_sat : Matrix (Fin r) (Fin L) GaussianInt),
        A = C_sat * M_sat ∧
        (Zsqrtd.norm C_sat.det).natAbs =
          ∏ p ∈ S, p ^ (∑ i : Fin r, (e_plus p i + e_minus p i)) := by
    induction S using Finset.induction_on generalizing A L_plus L_minus with
    | empty =>
        refine ⟨1, A, (Matrix.one_mul A).symm, ?_⟩
        simp [Zsqrtd.norm]
    | insert p s hp_not ih =>
        have hp_mem : p ∈ insert p s := Finset.mem_insert_self p s
        rcases hsplit p hp_mem with ⟨hp, hp2, hπ_norm⟩
        have hstar_norm : Zsqrtd.norm (star (π_p p)) = (p : ℤ) := by
          have h1 : Zsqrtd.norm (star (π_p p)) = Zsqrtd.norm (π_p p) := by simp [Zsqrtd.norm, star]
          rw [h1, hπ_norm]
        have hπ_pr : Prime (π_p p) := gaussianInt_prime_of_norm_natPrime hp hπ_norm
        have hstar_pr : Prime (star (π_p p)) := gaussianInt_prime_of_norm_natPrime hp hstar_norm
        have hndvd_star_π : ¬(star (π_p p) ∣ π_p p) := by
          intro hd
          rcases (isCoprime_cmSplitPrime_star hp hp2 hπ_norm).1 with ⟨u₁, v₁, huv⟩
          have h1 : star (π_p p) ∣ (1 : GaussianInt) := by
            rw [← huv]
            exact dvd_add (hd.mul_left u₁) (dvd_mul_left (star (π_p p)) v₁)
          exact hstar_pr.not_unit (isUnit_of_dvd_one h1)
        have hdvd_p_left :=
          gaussianInt_right_unimodularMod_elim hπ_pr ((L_plus p) * A) (R_plus p)
            (hR_plus p hp_mem) (e_plus p) (hdvd_plus p hp_mem)
        have hdvd_m_left :=
          gaussianInt_right_unimodularMod_elim hstar_pr ((L_minus p) * A) (R_minus p)
            (hR_minus p hp_mem) (e_minus p) (hdvd_minus p hp_mem)
        rcases gaussianInt_prime_localDetector_global_extraction hπ_pr A (L_plus p)
          (hL_plus p hp_mem) (e_plus p) hdvd_p_left with ⟨C₁, A₁, u₁, hA₁_eq, hC₁_det⟩
        let Lm_p := (L_minus p) * C₁
        have hLm_ndvd : ¬(star (π_p p) ∣ Lm_p.det) := by
          dsimp [Lm_p]
          rw [Matrix.det_mul, hC₁_det]
          intro hd
          rcases hstar_pr.dvd_or_dvd hd with hL | hC
          · exact hL_minus p hp_mem hL
          · rcases hstar_pr.dvd_or_dvd hC with hu | hpow
            · exact hstar_pr.not_unit (isUnit_of_dvd_unit hu u₁.isUnit)
            · exact hndvd_star_π (hstar_pr.dvd_of_dvd_pow hpow)
        have hdvd_m_A₁ : ∀ i l, (star (π_p p)) ^ (e_minus p i) ∣ (Lm_p * A₁) i l := by
          intro i l
          have hm : Lm_p * A₁ = (L_minus p) * A := by
            dsimp [Lm_p]; rw [Matrix.mul_assoc, ← hA₁_eq]
          rw [hm]; exact hdvd_m_left i l
        rcases gaussianInt_prime_localDetector_global_extraction hstar_pr A₁ Lm_p hLm_ndvd
          (e_minus p) hdvd_m_A₁ with ⟨C₂, A₂, u₂, hA₂_eq, hC₂_det⟩
        let C_p := C₁ * C₂
        have hCp_norm :
            (Zsqrtd.norm C_p.det).natAbs = p ^ (∑ i : Fin r, (e_plus p i + e_minus p i)) := by
          have hpow_norm : ∀ (ϖ : GaussianInt), Zsqrtd.norm ϖ = (p : ℤ) →
              ∀ k : ℕ, (Zsqrtd.norm (ϖ ^ k)).natAbs = p ^ k := by
            intro ϖ hnw k
            induction k with
            | zero => simp [Zsqrtd.norm]
            | succ k ih =>
                rw [pow_succ, Zsqrtd.norm_mul, Int.natAbs_mul, ih, hnw, Int.natAbs_natCast, pow_succ]
          have hu₁_n : (Zsqrtd.norm (u₁ : GaussianInt)).natAbs = 1 := by
            rw [(gaussianInt_isUnit_iff_norm_eq_one _).mp u₁.isUnit]; rfl
          have hu₂_n : (Zsqrtd.norm (u₂ : GaussianInt)).natAbs = 1 := by
            rw [(gaussianInt_isUnit_iff_norm_eq_one _).mp u₂.isUnit]; rfl
          dsimp [C_p]
          rw [Matrix.det_mul, Zsqrtd.norm_mul, Int.natAbs_mul, hC₁_det, hC₂_det,
            Zsqrtd.norm_mul, Zsqrtd.norm_mul, Int.natAbs_mul, Int.natAbs_mul,
            hu₁_n, hu₂_n, one_mul, one_mul, hpow_norm (π_p p) hπ_norm,
            hpow_norm (star (π_p p)) hstar_norm, ← pow_add, Finset.sum_add_distrib]
        let Lp_s : ℕ → Matrix (Fin r) (Fin r) GaussianInt := fun q => (L_plus q) * C_p
        let Lm_s : ℕ → Matrix (Fin r) (Fin r) GaussianInt := fun q => (L_minus q) * C_p
        have hndvd_Cp : ∀ q ∈ s, ∀ ϖ : GaussianInt, Zsqrtd.norm ϖ = (q : ℤ) → ¬(ϖ ∣ C_p.det) := by
          intro q hq_s ϖ hnw ⟨k, hk⟩
          have hq_pr : Nat.Prime q := (hsplit q (Finset.mem_insert_of_mem hq_s)).1
          have hqp : q ≠ p := fun heq => hp_not (heq ▸ hq_s)
          have hqdvd : q ∣ p ^ (∑ i : Fin r, (e_plus p i + e_minus p i)) := by
            rw [← hCp_norm, hk, Zsqrtd.norm_mul, Int.natAbs_mul, hnw, Int.natAbs_natCast]
            exact dvd_mul_right q _
          exact hqp ((hp.eq_one_or_self_of_dvd q (hq_pr.dvd_of_dvd_pow hqdvd)).resolve_left hq_pr.ne_one)
        have hLp_s : ∀ q ∈ s, ¬(π_p q ∣ (Lp_s q).det) := by
          intro q hq_s hd
          have hq_mem : q ∈ insert p s := Finset.mem_insert_of_mem hq_s
          rcases hsplit q hq_mem with ⟨hq_pr, _, hnq⟩
          have hpr_q := gaussianInt_prime_of_norm_natPrime hq_pr hnq
          dsimp [Lp_s] at hd; rw [Matrix.det_mul] at hd
          rcases hpr_q.dvd_or_dvd hd with h1 | h2
          · exact hL_plus q hq_mem h1
          · exact hndvd_Cp q hq_s (π_p q) hnq h2
        have hLm_s : ∀ q ∈ s, ¬(star (π_p q) ∣ (Lm_s q).det) := by
          intro q hq_s hd
          have hq_mem : q ∈ insert p s := Finset.mem_insert_of_mem hq_s
          rcases hsplit q hq_mem with ⟨hq_pr, _, hnq⟩
          have hnq_star : Zsqrtd.norm (star (π_p q)) = (q : ℤ) := by
            have h1 : Zsqrtd.norm (star (π_p q)) = Zsqrtd.norm (π_p q) := by simp [Zsqrtd.norm, star]
            rw [h1, hnq]
          have hpr_q := gaussianInt_prime_of_norm_natPrime hq_pr hnq_star
          dsimp [Lm_s] at hd; rw [Matrix.det_mul] at hd
          rcases hpr_q.dvd_or_dvd hd with h1 | h2
          · exact hL_minus q hq_mem h1
          · exact hndvd_Cp q hq_s (star (π_p q)) hnq_star h2
        have hA_Cp : A = C_p * A₂ := by
          dsimp [C_p]; rw [hA₁_eq, hA₂_eq, Matrix.mul_assoc]
        rcases ih A₂ (fun q hq => hsplit q (Finset.mem_insert_of_mem hq))
          Lp_s Lm_s hLp_s (fun q hq => hR_plus q (Finset.mem_insert_of_mem hq))
          hLm_s (fun q hq => hR_minus q (Finset.mem_insert_of_mem hq))
          (fun q hq i l => by
            have hm : (Lp_s q) * A₂ = (L_plus q) * A := by
              dsimp [Lp_s]; rw [Matrix.mul_assoc, ← hA_Cp]
            rw [hm]; exact hdvd_plus q (Finset.mem_insert_of_mem hq) i l)
          (fun q hq i l => by
            have hm : (Lm_s q) * A₂ = (L_minus q) * A := by
              dsimp [Lm_s]; rw [Matrix.mul_assoc, ← hA_Cp]
            rw [hm]; exact hdvd_minus q (Finset.mem_insert_of_mem hq) i l) with
          ⟨C_s, M_sat, hA₂_sat, hCs_norm⟩
        refine ⟨C_p * C_s, M_sat, ?_, ?_⟩
        · rw [hA_Cp, hA₂_sat, ← Matrix.mul_assoc]
        · rw [Finset.prod_insert hp_not, Matrix.det_mul, Zsqrtd.norm_mul, Int.natAbs_mul,
            hCp_norm, hCs_norm]
  rcases hcore with ⟨C_sat, M_sat, hfac, hC_norm⟩
  have hgram_eq :
      gaussianIntGramDetNat A =
        (∏ p ∈ S, p ^ (∑ i : Fin r, (e_plus p i + e_minus p i))) *
          gaussianIntGramDetNat M_sat := by
    rw [hfac, gaussianIntGramDetNat_mul_left, hC_norm]
  refine ⟨C_sat, M_sat, hfac, hC_norm, hgram_eq, ?_⟩
  intro α q hq hq2 hnorm hq_not_S
  have hcop_q : Nat.Coprime q (Zsqrtd.norm C_sat.det).natAbs := by
    rw [hC_norm]
    refine Nat.Coprime.prod_right fun p hp_S => ?_
    have hp : Nat.Prime p := (hsplit p hp_S).1
    have hqp : q ≠ p := fun heq => hq_not_S (heq ▸ hp_S)
    exact (hq.coprime_iff_not_dvd.mpr fun hd =>
      hqp ((hp.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one)).pow_right _
  have hsp :=
    cmModAlpha_and_star_rowSpan_preserved_of_coprime_factor hq hq2 hnorm A M_sat C_sat hfac hcop_q
  exact ⟨hsp.2.2.1, hsp.2.2.2⟩

/-! ## Section 3. Rooted `d`-Ary CM Tree Schur Cost Halving & Unfactored Raw `k`-Step Shtuka Chains -/

/-- **`1`-to-`d` Rooted CM Tree Branching Matrix** (`L → L'` along `parent : Fin L' → Fin L` with
Buium-constant / unit weights `ε : Fin L' → GaussianInt`). -/
def cmRootedTreeBranchMatrix {L L' : ℕ}
    (parent : Fin L' → Fin L) (ε : Fin L' → GaussianInt) :
    Matrix (Fin L') (Fin L) GaussianInt :=
  Matrix.of fun k i => if parent k = i then ε k else 0

/-- **`d`-to-`1` Rooted CM Tree Coalescing Matrix** (`L → L'` along `target : Fin L → Fin L'` with
weights `ε : Fin L → GaussianInt`). -/
def cmRootedTreeCoalesceMatrix {L L' : ℕ}
    (target : Fin L → Fin L') (ε : Fin L → GaussianInt) :
    Matrix (Fin L') (Fin L) GaussianInt :=
  Matrix.of fun k i => if target i = k then ε i else 0

/-- **Rooted `d`-Ary CM Tree Schur Cost Halving & Exact Isometric Branching Theorem**:
Let `d ≥ 1`. Unlike a dense `d × d` block (`R_max = d`, `C_max = d`, Schur charge `r log d`), a
rooted `d`-ary tree step has **unique parent per child**:
1. **Branching (`cmRootedTreeBranchMatrix parent ε`)**: if `Zsqrtd.norm (ε k) ≤ 1` and each parent
   `i` has `≤ d` children, then `C_max = 1` and `R_max = d`, so `R_max * C_max = d` and for every
   nonsingular `M : Matrix (Fin r) (Fin L) ℤ[i]` with nonsingular `M * gᵀ`,
   `-euclideanArakelovDegree (M * gᵀ) ≤ -euclideanArakelovDegree M + (r / 2) * log d`
   (**halving** `r log d` to `(r / 2) log q` at `d = q`);
2. **Exact Isometric Uniform `d`-Ary Branching**: if every parent `i` has **exact** degree `d` and
   `Zsqrtd.norm (ε k) = 1` (`ε_k ∈ 𝔽_{1^4} = {±1, ±i}`), then `(gᵀ)_ℂ * (gᵀ)_ℂᴴ = (d : ℂ) • 1` and
   `euclideanArakelovDegree (M * gᵀ) = euclideanArakelovDegree M - (r / 2) * log d` (**zero slack**);
3. **Coalescing (`cmRootedTreeCoalesceMatrix target ε`)**: if `Zsqrtd.norm (ε i) ≤ 1` and each
   target `k` merges `≤ d` leaves, then `R_max = 1` and `C_max = d`, so again `R_max * C_max = d`
   and `-euclideanArakelovDegree (M * hᵀ) ≤ -euclideanArakelovDegree M + (r / 2) * log d`. -/
theorem cmRootedTree_branch_and_coalesce_schur_halving
    {d : ℕ} (hd : 1 ≤ d) :
    (∀ {L L' : ℕ} (parent : Fin L' → Fin L) (ε : Fin L' → GaussianInt),
      (∀ k : Fin L', Zsqrtd.norm (ε k) ≤ 1) →
      (∀ i : Fin L, (Finset.univ.filter (fun k : Fin L' => parent k = i)).card ≤ d) →
      let g := cmRootedTreeBranchMatrix parent ε
      (∀ k : Fin L', (∑ i : Fin L, ‖GaussianInt.toComplex (g k i)‖) ≤ (1 : ℝ)) ∧
      (∀ i : Fin L, (∑ k : Fin L', ‖GaussianInt.toComplex (g k i)‖) ≤ (d : ℝ)) ∧
      (∀ {r : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt),
        0 < ((((M.map GaussianInt.toComplex) *
          (M.map GaussianInt.toComplex).conjTranspose).det).re) →
        0 < (((((M * g.transpose).map GaussianInt.toComplex) *
          ((M * g.transpose).map GaussianInt.toComplex).conjTranspose).det).re) →
        -euclideanArakelovDegree (M * g.transpose) ≤
          -euclideanArakelovDegree M + ((r : ℝ) / 2) * Real.log (d : ℝ))) ∧
    (∀ {L L' : ℕ} (parent : Fin L' → Fin L) (ε : Fin L' → GaussianInt),
      (∀ k : Fin L', Zsqrtd.norm (ε k) = 1) →
      (∀ i : Fin L, (Finset.univ.filter (fun k : Fin L' => parent k = i)).card = d) →
      let g := cmRootedTreeBranchMatrix parent ε
      ∀ {r : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt),
        0 < ((((M.map GaussianInt.toComplex) *
          (M.map GaussianInt.toComplex).conjTranspose).det).re) →
        0 < (((((M * g.transpose).map GaussianInt.toComplex) *
          ((M * g.transpose).map GaussianInt.toComplex).conjTranspose).det).re) ∧
        euclideanArakelovDegree (M * g.transpose) =
          euclideanArakelovDegree M - ((r : ℝ) / 2) * Real.log (d : ℝ)) ∧
    (∀ {L L' : ℕ} (target : Fin L → Fin L') (ε : Fin L → GaussianInt),
      (∀ i : Fin L, Zsqrtd.norm (ε i) ≤ 1) →
      (∀ k : Fin L', (Finset.univ.filter (fun i : Fin L => target i = k)).card ≤ d) →
      let h := cmRootedTreeCoalesceMatrix target ε
      (∀ i : Fin L, (∑ k : Fin L', ‖GaussianInt.toComplex (h k i)‖) ≤ (1 : ℝ)) ∧
      (∀ k : Fin L', (∑ i : Fin L, ‖GaussianInt.toComplex (h k i)‖) ≤ (d : ℝ)) ∧
      (∀ {r : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt),
        0 < ((((M.map GaussianInt.toComplex) *
          (M.map GaussianInt.toComplex).conjTranspose).det).re) →
        0 < (((((M * h.transpose).map GaussianInt.toComplex) *
          ((M * h.transpose).map GaussianInt.toComplex).conjTranspose).det).re) →
        -euclideanArakelovDegree (M * h.transpose) ≤
          -euclideanArakelovDegree M + ((r : ℝ) / 2) * Real.log (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hnorm_le_one : ∀ z : GaussianInt, Zsqrtd.norm z ≤ 1 → ‖GaussianInt.toComplex z‖ ≤ 1 := by
    intro z hz
    have hsq : ‖GaussianInt.toComplex z‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
      have hz_R : (z.re : ℝ) * (z.re : ℝ) + (z.im : ℝ) * (z.im : ℝ) ≤ 1 := by
        have h1 : z.re * z.re + z.im * z.im ≤ 1 := by simpa [Zsqrtd.norm] using hz
        exact_mod_cast h1
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one hsq
  refine ⟨?_, ?_, ?_⟩
  · intro L L' parent ε hε hdeg g
    have hrow : ∀ k : Fin L', (∑ i : Fin L, ‖GaussianInt.toComplex (g k i)‖) ≤ (1 : ℝ) := by
      intro k
      rw [Finset.sum_eq_single (parent k)]
      · simp only [g, cmRootedTreeBranchMatrix, Matrix.of_apply, ↓reduceIte]
        exact hnorm_le_one (ε k) (hε k)
      · intro i _ hi
        have hne : parent k ≠ i := hi.symm
        simp [g, cmRootedTreeBranchMatrix, hne]
      · intro hmem; exact absurd (Finset.mem_univ (parent k)) hmem
    have hcol : ∀ i : Fin L, (∑ k : Fin L', ‖GaussianInt.toComplex (g k i)‖) ≤ (d : ℝ) := by
      intro i
      calc (∑ k : Fin L', ‖GaussianInt.toComplex (g k i)‖)
          = ∑ k : Fin L', (if parent k = i then ‖GaussianInt.toComplex (ε k)‖ else 0) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hk : parent k = i <;> simp [g, cmRootedTreeBranchMatrix, hk]
        _ = ∑ k ∈ Finset.univ.filter (fun k : Fin L' => parent k = i),
              ‖GaussianInt.toComplex (ε k)‖ := by
              rw [Finset.sum_filter]
        _ ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin L' => parent k = i), (1 : ℝ) :=
              Finset.sum_le_sum fun k _ => hnorm_le_one (ε k) (hε k)
        _ = ((Finset.univ.filter (fun k : Fin L' => parent k = i)).card : ℝ) := by simp
        _ ≤ (d : ℝ) := by exact_mod_cast hdeg i
    refine ⟨hrow, hcol, ?_⟩
    intro r M hposM hposMg
    have hschur :=
      (complex_gram_schur_operator_det_le (g.map GaussianInt.toComplex) hd_pos.le zero_le_one
        (by intro i; simpa using hcol i) (by intro k; simpa using hrow k)).2
        (M.map GaussianInt.toComplex)
    have hmap_Mg :
        (M * g.transpose).map GaussianInt.toComplex =
          (M.map GaussianInt.toComplex) * (g.map GaussianInt.toComplex).transpose :=
      Matrix.map_mul
    rw [← hmap_Mg, mul_one] at hschur
    have hlog := Real.log_le_log hposMg hschur
    rw [Real.log_mul (pow_pos hd_pos r).ne' hposM.ne', Real.log_pow] at hlog
    unfold euclideanArakelovDegree
    linarith
  · intro L L' parent ε hε1 hdeg_eq g r M hposM
    let g_C := g.map GaussianInt.toComplex
    let M_C := M.map GaussianInt.toComplex
    have hg_iso : g_C.transpose * g_C.transpose.conjTranspose = (d : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
      apply Matrix.ext
      intro i j
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
      have hterm : ∀ k : Fin L',
          g_C.transpose i k * g_C.transpose.conjTranspose k j =
            if parent k = i ∧ parent k = j then (1 : ℂ) else 0 := by
        intro k
        simp only [g_C, g, cmRootedTreeBranchMatrix, Matrix.transpose_apply,
          Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.of_apply]
        by_cases hi : parent k = i
        · by_cases hj : parent k = j
          · rw [if_pos hi, if_pos hj, if_pos ⟨hi, hj⟩, Complex.star_def, Complex.mul_conj]
            have hnsq : Complex.normSq (GaussianInt.toComplex (ε k)) = 1 := by
              rw [Complex.normSq_apply, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
              have h1 : (ε k).re * (ε k).re + (ε k).im * (ε k).im = 1 := by
                simpa [Zsqrtd.norm] using hε1 k
              exact_mod_cast h1
            rw [hnsq]; simp
          · rw [if_pos hi, if_neg hj, if_neg (fun h : parent k = i ∧ parent k = j => hj h.2)]
            simp
        · rw [if_neg hi, if_neg (fun h : parent k = i ∧ parent k = j => hi h.1)]
          simp
      simp_rw [hterm]
      by_cases hij : i = j
      · subst hij
        simp only [and_self, ← Finset.sum_filter]
        simp [hdeg_eq i]
      · have hempty : ∀ k : Fin L', ¬(parent k = i ∧ parent k = j) := by
          rintro k ⟨h1, h2⟩; exact hij (h1.symm.trans h2)
        simp [hij, hempty]
    have hgram_Mg :
        ((M * g.transpose).map GaussianInt.toComplex) *
            ((M * g.transpose).map GaussianInt.toComplex).conjTranspose =
          (d : ℂ) • (M_C * M_C.conjTranspose) := by
      have hmap : (M * g.transpose).map GaussianInt.toComplex = M_C * g_C.transpose :=
        Matrix.map_mul
      rw [hmap, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc g_C.transpose, hg_iso, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul]
    have hdet_Mg :
        (((((M * g.transpose).map GaussianInt.toComplex) *
          ((M * g.transpose).map GaussianInt.toComplex).conjTranspose).det).re) =
          (d : ℝ) ^ r * (((M_C * M_C.conjTranspose).det).re) := by
      rw [hgram_Mg, Matrix.det_smul, Fintype.card_fin]
      have hd_cast : ((d : ℂ) ^ r) = (((d : ℝ) ^ r : ℝ) : ℂ) := by norm_cast
      rw [hd_cast, Complex.re_ofReal_mul]
    have hposMg :
        0 < (((((M * g.transpose).map GaussianInt.toComplex) *
          ((M * g.transpose).map GaussianInt.toComplex).conjTranspose).det).re) := by
      rw [hdet_Mg]
      exact mul_pos (pow_pos hd_pos r) hposM
    refine ⟨hposMg, ?_⟩
    unfold euclideanArakelovDegree
    rw [hdet_Mg, Real.log_mul (pow_pos hd_pos r).ne' hposM.ne', Real.log_pow]
    change -(1 / 2 : ℝ) * ((r : ℝ) * Real.log (d : ℝ) + Real.log (((M_C * M_C.conjTranspose).det).re)) =
      -(1 / 2 : ℝ) * Real.log (((M_C * M_C.conjTranspose).det).re) - ((r : ℝ) / 2) * Real.log (d : ℝ)
    ring
  · intro L L' target ε hε hdeg h
    have hcol : ∀ i : Fin L, (∑ k : Fin L', ‖GaussianInt.toComplex (h k i)‖) ≤ (1 : ℝ) := by
      intro i
      rw [Finset.sum_eq_single (target i)]
      · simp only [h, cmRootedTreeCoalesceMatrix, Matrix.of_apply, ↓reduceIte]
        exact hnorm_le_one (ε i) (hε i)
      · intro k _ hk
        have hne : target i ≠ k := hk.symm
        simp [h, cmRootedTreeCoalesceMatrix, hne]
      · intro hmem; exact absurd (Finset.mem_univ (target i)) hmem
    have hrow : ∀ k : Fin L', (∑ i : Fin L, ‖GaussianInt.toComplex (h k i)‖) ≤ (d : ℝ) := by
      intro k
      calc (∑ i : Fin L, ‖GaussianInt.toComplex (h k i)‖)
          = ∑ i : Fin L, (if target i = k then ‖GaussianInt.toComplex (ε i)‖ else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : target i = k <;> simp [h, cmRootedTreeCoalesceMatrix, hi]
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin L => target i = k),
              ‖GaussianInt.toComplex (ε i)‖ := by
              rw [Finset.sum_filter]
        _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin L => target i = k), (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => hnorm_le_one (ε i) (hε i)
        _ = ((Finset.univ.filter (fun i : Fin L => target i = k)).card : ℝ) := by simp
        _ ≤ (d : ℝ) := by exact_mod_cast hdeg k
    refine ⟨hcol, hrow, ?_⟩
    intro r M hposM hposMh
    have hschur :=
      (complex_gram_schur_operator_det_le (h.map GaussianInt.toComplex) zero_le_one hd_pos.le
        (by intro i; simpa using hcol i) (by intro k; simpa using hrow k)).2
        (M.map GaussianInt.toComplex)
    have hmap_Mh :
        (M * h.transpose).map GaussianInt.toComplex =
          (M.map GaussianInt.toComplex) * (h.map GaussianInt.toComplex).transpose :=
      Matrix.map_mul
    rw [← hmap_Mh, one_mul] at hschur
    have hlog := Real.log_le_log hposMh hschur
    rw [Real.log_mul (pow_pos hd_pos r).ne' hposM.ne', Real.log_pow] at hlog
    unfold euclideanArakelovDegree
    linarith

/-- **Unfactored Raw `k`-Step Rectangular Shtuka Correspondence Evaluation**
`M₀ * g₀ᵀ * g₁ᵀ * ⋯ * g_{k-1}ᵀ : Matrix (Fin r) (Fin (L (Fin.last k))) GaussianInt` across an
arbitrary ambient dimension profile `L : Fin (k + 1) → ℕ`. -/
def rawShtukaChainEval {r : ℕ} :
    ∀ {k : ℕ} {L : Fin (k + 1) → ℕ},
      Matrix (Fin r) (Fin (L 0)) GaussianInt →
      (∀ t : Fin k, Matrix (Fin (L t.succ)) (Fin (L t.castSucc)) GaussianInt) →
      Matrix (Fin r) (Fin (L (Fin.last k))) GaussianInt
  | 0, _, M₀, _ => M₀
  | n + 1, L, M₀, g =>
      (rawShtukaChainEval (k := n) (L := fun s => L s.castSucc) M₀ (fun t => g t.castSucc)) *
        (g (Fin.last n)).transpose

/-- **Unfactored Raw `k`-Step Local-to-Global + Terminal Mod-`(α, ᾱ)` Master Bound**:
Given an initial seed `M₀ : Matrix (Fin r) (Fin (L 0)) GaussianInt` (`1 ≤ r`, row `ℓ²`-norms
`≤ H_seed`) and `k` rectangular correspondences `g t : Matrix (Fin (L t.succ)) (Fin (L t.castSucc)) ℤ[i]`
with Schur `ℓ¹` bounds `(R_max t, C_max t)` whose terminal evaluation `A_raw = rawShtukaChainEval M₀ g`
is nonsingular (`0 < ((A_raw,ℂ * A_raw,ℂᴴ).det).re`):
1. `M₀` is **automatically** nonsingular (`0 < ((M₀,ℂ * M₀,ℂᴴ).det).re`) — zero intermediate
   `gram_pos` hypotheses are needed — and
   `-euclideanArakelovDegree A_raw ≤ r * log H_seed + (r / 2) * ∑_{t < k} log(R_max t * C_max t)`
   (paying `log H_seed` **only once**);
2. Under **purely local** two-sided mod-`p` detectors `(L_p p, R_p p, e p)` across any finite set
   `S` of primes not containing the split CM base prime `q = N(α)`:
   `∑_{p ∈ S} ((∑_i e p i : ℝ) / r) * log p + (((r - ρ_α(A_raw)) + (r - ρ_ᾱ(A_raw))) / r) * (log q / 2) ≤
     log H_seed + (1 / 2) * ∑_{t < k} log(R_max t * C_max t)`. -/
theorem rawShtukaChainEval_arakelov_and_localToGlobal_modAlpha_bound
    {r k : ℕ} (hr : 1 ≤ r) {L : Fin (k + 1) → ℕ}
    (M₀ : Matrix (Fin r) (Fin (L 0)) GaussianInt)
    (g : ∀ t : Fin k, Matrix (Fin (L t.succ)) (Fin (L t.castSucc)) GaussianInt)
    (R_max C_max : Fin k → ℝ)
    (hR_pos : ∀ t : Fin k, 0 < R_max t)
    (hC_pos : ∀ t : Fin k, 0 < C_max t)
    (hcol : ∀ (t : Fin k) (i : Fin (L t.castSucc)),
      (∑ j : Fin (L t.succ), ‖GaussianInt.toComplex (g t j i)‖) ≤ R_max t)
    (hrow : ∀ (t : Fin k) (j : Fin (L t.succ)),
      (∑ i : Fin (L t.castSucc), ‖GaussianInt.toComplex (g t j i)‖) ≤ C_max t)
    (hpos_end :
      0 < (((((rawShtukaChainEval M₀ g).map GaussianInt.toComplex) *
        ((rawShtukaChainEval M₀ g).map GaussianInt.toComplex).conjTranspose).det).re)) :
    let A_raw := rawShtukaChainEval M₀ g
    (0 < ((((M₀.map GaussianInt.toComplex) *
        (M₀.map GaussianInt.toComplex).conjTranspose).det).re) ∧
      -euclideanArakelovDegree A_raw ≤
        -euclideanArakelovDegree M₀ +
          ∑ t : Fin k, ((r : ℝ) / 2) * Real.log (R_max t * C_max t) ∧
      (∀ {H_seed : ℝ}, 0 < H_seed →
        (∀ i : Fin r, (∑ j : Fin (L 0), ‖GaussianInt.toComplex (M₀ i j)‖ ^ 2) ≤ H_seed ^ 2) →
        -euclideanArakelovDegree A_raw ≤
          (r : ℝ) * Real.log H_seed +
            ∑ t : Fin k, ((r : ℝ) / 2) * Real.log (R_max t * C_max t))) ∧
    (∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
      ∀ (L_p : ℕ → Matrix (Fin r) (Fin r) GaussianInt)
        (R_p : ℕ → Matrix (Fin (L (Fin.last k))) (Fin (L (Fin.last k))) GaussianInt)
        (e : ℕ → Fin r → ℕ),
        (∀ p ∈ S, Nat.Coprime p (Zsqrtd.norm (L_p p).det).natAbs) →
        (∀ p ∈ S, Nat.Coprime p (Zsqrtd.norm (R_p p).det).natAbs) →
        (∀ p ∈ S, ∀ (i : Fin r) (l : Fin (L (Fin.last k))),
          (p : GaussianInt) ^ (e p i) ∣ ((L_p p) * A_raw * (R_p p)) i l) →
        ∀ {α : GaussianInt} {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2)
          (hnorm : Zsqrtd.norm α = (q : ℤ)), q ∉ S →
          ∀ {H_seed : ℝ}, 0 < H_seed →
          (∀ i : Fin r, (∑ j : Fin (L 0), ‖GaussianInt.toComplex (M₀ i j)‖ ^ 2) ≤ H_seed ^ 2) →
          (∑ p ∈ S, ((∑ i : Fin r, (e p i : ℝ)) / (r : ℝ)) * Real.log (p : ℝ)) +
            ((((r - cmModAlphaRank hq hq2 hnorm A_raw) +
              (r - cmModStarAlphaRank hq hq2 hnorm A_raw) : ℕ) : ℝ) / (r : ℝ)) *
              (Real.log (q : ℝ) / 2) ≤
            Real.log H_seed +
              ∑ t : Fin k, (1 / 2 : ℝ) * Real.log (R_max t * C_max t)) := by
  intro A_raw
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  -- Step 1: Induction on `k` for automatic prefix nonsingularity and cumulative Schur bound
  have hchain :
      0 < ((((M₀.map GaussianInt.toComplex) *
          (M₀.map GaussianInt.toComplex).conjTranspose).det).re) ∧
        -euclideanArakelovDegree A_raw ≤
          -euclideanArakelovDegree M₀ +
            ∑ t : Fin k, ((r : ℝ) / 2) * Real.log (R_max t * C_max t) := by
    dsimp [A_raw]
    induction k with
    | zero =>
        refine ⟨hpos_end, ?_⟩
        simp [rawShtukaChainEval]
    | succ k ih =>
        let A_prev :=
          rawShtukaChainEval (k := k) (L := fun s => L s.castSucc) M₀ (fun t : Fin k => g t.castSucc)
        let g_last := g (Fin.last k)
        have hRC_pos : 0 < R_max (Fin.last k) * C_max (Fin.last k) :=
          mul_pos (hR_pos (Fin.last k)) (hC_pos (Fin.last k))
        have hschur :=
          (complex_gram_schur_operator_det_le (g_last.map GaussianInt.toComplex)
            (hR_pos (Fin.last k)).le (hC_pos (Fin.last k)).le
            (hcol (Fin.last k)) (hrow (Fin.last k))).2
            (A_prev.map GaussianInt.toComplex)
        have hmap_end :
            (rawShtukaChainEval M₀ g).map GaussianInt.toComplex =
              (A_prev.map GaussianInt.toComplex) * (g_last.map GaussianInt.toComplex).transpose := by
          change (A_prev * g_last.transpose).map GaussianInt.toComplex = _
          exact Matrix.map_mul
        rw [← hmap_end] at hschur
        have hprev_nn :
            0 ≤ ((((A_prev.map GaussianInt.toComplex) *
              (A_prev.map GaussianInt.toComplex).conjTranspose).det).re) :=
          (complex_rectangular_gram_hadamard_bound (A_prev.map GaussianInt.toComplex)).2.1
        have hpos_prev :
            0 < ((((A_prev.map GaussianInt.toComplex) *
              (A_prev.map GaussianInt.toComplex).conjTranspose).det).re) := by
          rcases lt_or_eq_of_le hprev_nn with hlt | heq
          · exact hlt
          · exfalso
            rw [← heq, mul_zero] at hschur
            linarith
        rcases @ih (fun s => L s.castSucc) M₀ (fun t => g t.castSucc)
          (fun t => R_max t.castSucc) (fun t => C_max t.castSucc)
          (fun t => hR_pos t.castSucc) (fun t => hC_pos t.castSucc)
          (fun t => hcol t.castSucc) (fun t => hrow t.castSucc) hpos_prev with
          ⟨hpos0, hdeg_prev⟩
        have hlog_step := Real.log_le_log hpos_end hschur
        rw [Real.log_mul (pow_pos hRC_pos r).ne' hpos_prev.ne', Real.log_pow] at hlog_step
        have hstep_deg :
            -euclideanArakelovDegree (rawShtukaChainEval M₀ g) ≤
              -euclideanArakelovDegree A_prev +
                ((r : ℝ) / 2) * Real.log (R_max (Fin.last k) * C_max (Fin.last k)) := by
          unfold euclideanArakelovDegree
          linarith
        refine ⟨hpos0, ?_⟩
        rw [Fin.sum_univ_castSucc]
        linarith
  have hseed_bound :
      ∀ {H_seed : ℝ}, 0 < H_seed →
        (∀ i : Fin r, (∑ j : Fin (L 0), ‖GaussianInt.toComplex (M₀ i j)‖ ^ 2) ≤ H_seed ^ 2) →
        -euclideanArakelovDegree M₀ ≤ (r : ℝ) * Real.log H_seed := by
    intro H_seed hH_pos hrows
    let M₀_C := M₀.map GaussianInt.toComplex
    rcases complex_rectangular_gram_hadamard_bound M₀_C with ⟨_, _, hhad⟩
    have hprod_le :
        (∏ i : Fin r, ∑ j : Fin (L 0), ‖M₀_C i j‖ ^ 2) ≤ (H_seed ^ 2) ^ r := by
      calc (∏ i : Fin r, ∑ j : Fin (L 0), ‖M₀_C i j‖ ^ 2)
          ≤ ∏ _i : Fin r, H_seed ^ 2 :=
            Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (fun i _ => hrows i)
        _ = (H_seed ^ 2) ^ r := by simp
    have hlog := Real.log_le_log hchain.1 (hhad.trans hprod_le)
    rw [Real.log_pow, Real.log_pow] at hlog
    unfold euclideanArakelovDegree
    push_cast at hlog
    linarith
  refine ⟨⟨hchain.1, hchain.2, fun hH hrows => by linarith [hchain.2, hseed_bound hH hrows]⟩, ?_⟩
  intro S hprimes L_p R_p e hcopL hcopR hdvd α q hq hq2 hnorm hq_not_S H_seed hH_pos hrows
  rcases gaussianInt_allPrimes_rectangular_localToGlobal_saturation A_raw S hprimes L_p R_p e
    hcopL hcopR hdvd with ⟨_, _, _, _, _, hmod_fn⟩
  have hadelic := ((hmod_fn hq hq2 hnorm hq_not_S).2 hpos_end).2.2
  have htot :
      (∑ p ∈ S, (∑ i : Fin r, (e p i : ℝ)) * Real.log (p : ℝ)) +
        (((r - cmModAlphaRank hq hq2 hnorm A_raw) +
          (r - cmModStarAlphaRank hq hq2 hnorm A_raw) : ℕ) : ℝ) *
          (Real.log (q : ℝ) / 2) ≤
        (r : ℝ) * Real.log H_seed +
          ∑ t : Fin k, ((r : ℝ) / 2) * Real.log (R_max t * C_max t) := by
    linarith [hadelic, hchain.2, hseed_bound hH_pos hrows]
  have hdiv := div_le_div_of_nonneg_right htot hr_pos.le
  have hlhs :
      ((∑ p ∈ S, (∑ i : Fin r, (e p i : ℝ)) * Real.log (p : ℝ)) +
        (((r - cmModAlphaRank hq hq2 hnorm A_raw) +
          (r - cmModStarAlphaRank hq hq2 hnorm A_raw) : ℕ) : ℝ) *
          (Real.log (q : ℝ) / 2)) / (r : ℝ) =
      (∑ p ∈ S, ((∑ i : Fin r, (e p i : ℝ)) / (r : ℝ)) * Real.log (p : ℝ)) +
        ((((r - cmModAlphaRank hq hq2 hnorm A_raw) +
          (r - cmModStarAlphaRank hq hq2 hnorm A_raw) : ℕ) : ℝ) / (r : ℝ)) *
          (Real.log (q : ℝ) / 2) := by
    rw [add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => by ring
    · ring
  have hrhs :
      ((r : ℝ) * Real.log H_seed +
        ∑ t : Fin k, ((r : ℝ) / 2) * Real.log (R_max t * C_max t)) / (r : ℝ) =
      Real.log H_seed + ∑ t : Fin k, (1 / 2 : ℝ) * Real.log (R_max t * C_max t) := by
    rw [add_div, mul_div_cancel_left₀ _ hr_pos.ne', Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp [hr_pos.ne']
  rwa [hlhs, hrhs] at hdiv

/-! ## Section 4. Worked Rectangular Multi-Prime (`S = {13, 17}`, Base `α₅ = 2 + i, q = 5`) Tree-Branched Benchmark -/

/-- **Worked Rectangular `2 × 3` Multi-Prime (`S = {13, 17}`) + Base `α₅ = 2 + i` (`q = 5`)
Rooted-Tree Local-to-Global Benchmark**:
Constructs the non-diagonal `2 × 3` matrix
`A = M₀ * g_treeᵀ = ![![13, 34 + 17 i, -17 + 34 i], ![13, 68 + 34 i, -34 + 68 i]]`
from `M₀ = ![![1, 1], ![1, 2]] * ![![13, 0], ![0, 17 * (2 + i)]]` and the `1`-to-`2` rooted CM tree
branching operator `g_tree = cmRootedTreeBranchMatrix ![0, 1, 1] ![1, 1, i] : Matrix (Fin 3) (Fin 2) ℤ[i]`
(`C_max = 1`, `R_max = 2`):
1. Every entry of `A` is nonzero, yet **two distinct** local detectors `L₁₃ = ![![2, -1], ![0, 1]]`
   (`det L₁₃ = 2 ∉ ℤ[i]ˣ`, unimodular mod `13` only) and `L₁₇ = ![![1, 0], ![-1, 1]]` (`L₁₃ ≠ L₁₇`)
   expose `13 ∣ (L₁₃ * A)_{0, l}` and `17 ∣ (L₁₇ * A)_{1, l}`;
2. `gaussianIntGramDetNat A = 488410 = 2 * 5 * 13^2 * 17^2` and `cmModAlphaRank (2 + i) A = 1 < 2`;
3. `gaussianInt_allPrimes_rectangular_localToGlobal_saturation` extracts a **single global**
   `A = C_sat * M_sat` with `(Zsqrtd.norm C_sat.det).natAbs = 48841 = 13^2 * 17^2`,
   `gaussianIntGramDetNat M_sat = 10`, exact mod-`(2 + i)` rank preservation
   `cmModAlphaRank (2 + i) M_sat = 1`, and joint divisibility `244205 = 13^2 * 17^2 * 5 ∣ 488410`. -/
theorem concrete_rectangular_multiPrime_13_17_modAlphaFive_benchmark :
    let α₅ : GaussianInt := ⟨2, 1⟩
    let hq5 : Nat.Prime 5 := by decide
    let hq5_ne2 : (5 : ℕ) ≠ 2 := by decide
    let hnorm5 : Zsqrtd.norm α₅ = (5 : ℤ) := by decide
    let g_tree : Matrix (Fin 3) (Fin 2) GaussianInt :=
      cmRootedTreeBranchMatrix ![0, 1, 1] ![1, 1, ⟨0, 1⟩]
    let M₀ : Matrix (Fin 2) (Fin 2) GaussianInt :=
      ![![13, ⟨34, 17⟩], ![13, ⟨68, 34⟩]]
    let A : Matrix (Fin 2) (Fin 3) GaussianInt := M₀ * g_tree.transpose
    let L₁₃ : Matrix (Fin 2) (Fin 2) GaussianInt := ![![2, -1], ![0, 1]]
    let L₁₇ : Matrix (Fin 2) (Fin 2) GaussianInt := ![![1, 0], ![-1, 1]]
    L₁₃ ≠ L₁₇ ∧
    ¬IsUnit L₁₃.det ∧
    gaussianIntGramDetNat A = 488410 ∧
    cmModAlphaRank hq5 hq5_ne2 hnorm5 A = 1 ∧
    ∃ (C_sat : Matrix (Fin 2) (Fin 2) GaussianInt)
      (M_sat : Matrix (Fin 2) (Fin 3) GaussianInt),
      A = C_sat * M_sat ∧
      (Zsqrtd.norm C_sat.det).natAbs = 48841 ∧
      gaussianIntGramDetNat M_sat = 10 ∧
      cmModAlphaRank hq5 hq5_ne2 hnorm5 M_sat = 1 ∧
      (244205 : ℕ) ∣ gaussianIntGramDetNat A := by
  intro α₅ hq5 hq5_ne2 hnorm5 g_tree M₀ A L₁₃ L₁₇
  have hneq : L₁₃ ≠ L₁₇ := by
    intro h
    have h00 := congrArg (fun M => (M 0 0).re) h
    dsimp [L₁₃, L₁₇] at h00
    omega
  have hL13_det : L₁₃.det = (2 : GaussianInt) := by
    dsimp [L₁₃]; simp [Matrix.det_fin_two]
  have hL13_not_unit : ¬IsUnit L₁₃.det := by
    rw [hL13_det, gaussianInt_isUnit_iff_norm_eq_one]
    decide
  have hgramA : gaussianIntGramDetNat A = 488410 := by
    dsimp only [A, M₀, g_tree, cmRootedTreeBranchMatrix]
    decide
  -- Compute `cmModAlphaRank A = 1` using `concrete_alphaFive_modAlpha_reduction_benchmarks`
  have h23_unit : (2 : ZMod 5) * (3 : ZMod 5) = 1 := by decide
  let φ₅ := cmModAlphaRingHom hq5 hq5_ne2 hnorm5
  have hφ₅_eval : ∀ z : GaussianInt, φ₅ z = (z.re : ZMod 5) + (z.im : ZMod 5) * (3 : ZMod 5) :=
    concrete_alphaFive_modAlpha_reduction_benchmarks.1
  have hA_entries :
      A = ![![13, ⟨34, 17⟩, ⟨-17, 34⟩], ![13, ⟨68, 34⟩, ⟨-34, 68⟩]] := by
    dsimp only [A, M₀, g_tree, cmRootedTreeBranchMatrix]
    decide
  let A_mod : Matrix (Fin 2) (Fin 3) (ZMod 5) := ![![3, 0, 0], ![3, 0, 0]]
  have hA_map : A.map φ₅ = A_mod := by
    rw [hA_entries]
    ext i l
    fin_cases i <;> fin_cases l <;>
      (simp only [A_mod, Matrix.map_apply, hφ₅_eval]; decide)
  haveI : Fact (Nat.Prime 5) := ⟨hq5⟩
  have hrankA : cmModAlphaRank hq5 hq5_ne2 hnorm5 A = 1 := by
    unfold cmModAlphaRank cmModAlphaRowSpan
    rw [hA_map]
    let S_sub := matrixRowSpanSubmodule A_mod
    let e_sub : ZMod 5 ≃ₗ[ZMod 5] ↥S_sub :=
      { toFun := fun c =>
          ⟨![c, 0, 0], by
            change ![c, 0, 0] ∈ LinearMap.range A_mod.transpose.mulVecLin
            refine ⟨![(2 : ZMod 5) * c, 0], ?_⟩
            ext l
            fin_cases l
            · simp [A_mod, Matrix.vecMul, dotProduct]
              calc ((2 : ZMod 5) * c) * (3 : ZMod 5)
                  = ((2 : ZMod 5) * (3 : ZMod 5)) * c := by ring
                _ = c := by rw [h23_unit, one_mul]
            · simp [A_mod, Matrix.vecMul, dotProduct]
            · simp [A_mod, Matrix.vecMul, dotProduct]⟩
        map_add' := fun a b => by ext l; fin_cases l <;> simp
        map_smul' := fun r a => by ext l; fin_cases l <;> simp
        invFun := fun v => v.1 0
        left_inv := fun _ => rfl
        right_inv := fun v => by
          rcases v with ⟨vec, ⟨u, rfl⟩⟩
          apply Subtype.ext
          ext l
          fin_cases l <;> simp [A_mod, Matrix.vecMul, dotProduct] }
    have h1 := LinearEquiv.finrank_eq e_sub
    rw [Module.finrank_self (ZMod 5)] at h1
    exact h1.symm
  -- Apply `gaussianInt_allPrimes_rectangular_localToGlobal_saturation` on `S = {13, 17}`
  let S : Finset ℕ := {13, 17}
  have hprimes_S : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  let L_fam : ℕ → Matrix (Fin 2) (Fin 2) GaussianInt := fun p => if p = 13 then L₁₃ else L₁₇
  let R_fam : ℕ → Matrix (Fin 3) (Fin 3) GaussianInt := fun _ => 1
  let e_fam : ℕ → Fin 2 → ℕ := fun p => if p = 13 then ![1, 0] else ![0, 1]
  have hcopL_S : ∀ p ∈ S, Nat.Coprime p (Zsqrtd.norm (L_fam p).det).natAbs := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · dsimp only [L_fam, L₁₃]; decide
    · dsimp only [L_fam, L₁₇]; decide
  have hcopR_S : ∀ p ∈ S, Nat.Coprime p (Zsqrtd.norm (R_fam p).det).natAbs := by
    intro p _
    dsimp only [R_fam]
    rw [Matrix.det_one]
    simp [Zsqrtd.norm]
  have hdvd_S : ∀ p ∈ S, ∀ (i : Fin 2) (l : Fin 3),
      (p : GaussianInt) ^ (e_fam p i) ∣ ((L_fam p) * A * (R_fam p)) i l := by
    intro p hp i l
    dsimp only [R_fam]
    rw [Matrix.mul_one, hA_entries]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · fin_cases i
      · fin_cases l
        · refine ⟨1, ?_⟩; dsimp only [L_fam, L₁₃, e_fam]; decide
        · refine ⟨0, ?_⟩; dsimp only [L_fam, L₁₃, e_fam]; decide
        · refine ⟨0, ?_⟩; dsimp only [L_fam, L₁₃, e_fam]; decide
      · dsimp only [e_fam]; exact one_dvd _
    · fin_cases i
      · dsimp only [e_fam]; exact one_dvd _
      · fin_cases l
        · refine ⟨0, ?_⟩; dsimp only [L_fam, L₁₇, e_fam]; decide
        · refine ⟨⟨2, 1⟩, ?_⟩; dsimp only [L_fam, L₁₇, e_fam]; decide
        · refine ⟨⟨-1, 2⟩, ?_⟩; dsimp only [L_fam, L₁₇, e_fam]; decide
  rcases gaussianInt_allPrimes_rectangular_localToGlobal_saturation A S hprimes_S L_fam R_fam e_fam
    hcopL_S hcopR_S hdvd_S with ⟨C_sat, M_sat, hfac, hC_norm, hgram_split, hmod_fn⟩
  have hprod_val : (∏ p ∈ S, p ^ (2 * ∑ i : Fin 2, e_fam p i)) = 48841 := by
    dsimp only [S, e_fam]
    decide
  rw [hprod_val] at hC_norm hgram_split
  have hgram_Msat : gaussianIntGramDetNat M_sat = 10 := by
    rw [hgramA] at hgram_split
    omega
  have h5_not_S : (5 : ℕ) ∉ S := by dsimp [S]; decide
  rcases hmod_fn hq5 hq5_ne2 hnorm5 h5_not_S with ⟨hspans, _⟩
  have hrank_Msat : cmModAlphaRank hq5 hq5_ne2 hnorm5 M_sat = 1 := by
    rw [hspans.2.2.1, hrankA]
  have hdvd_244205 : (244205 : ℕ) ∣ gaussianIntGramDetNat A := by
    rw [hgramA]; decide
  exact ⟨hneq, hL13_not_unit, hgramA, hrankA,
    ⟨C_sat, M_sat, hfac, hC_norm, hgram_Msat, hrank_Msat, hdvd_244205⟩⟩

/-! ## Section 5. Power-Amplified Input 1 & Polylog-Loss Unfactored Raw Local-Detector Shtuka Chain GRH Reducers -/

/-- **Power-Amplified Pure Split-Prime CM-Shtuka Shell Family**:
Exposes the full `W.scaleX ^ ε` polynomial surplus amplification from `offLineZero_forces_positive_splitPrime_qShell_excess`:
`max R₀ 1 * W.scaleX ^ ε ≤ ((W.q ^ u : ℕ) : ℝ) * W.margin` with `((W.q ^ 8 : ℕ) : ℝ) ≤ W.scaleX`. -/
def PowerAmplifiedSplitCMShellFamily : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
    ∀ (q₀ : ℕ) (R₀ : ℝ),
      ∃ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
        1 ≤ u ∧
        q₀ ≤ W.q ∧
        ((W.q ^ 8 : ℕ) : ℝ) ≤ W.scaleX ∧
        ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) ∧
        (∀ p ∈ W.primes, W.q ^ u < p) ∧
        max R₀ 1 * W.scaleX ^ ε ≤ ((W.q ^ u : ℕ) : ℝ) * W.margin

/-- **Unconditional Off-Line Zero `⟹` `PowerAmplifiedSplitCMShellFamily` Theorem**:
Any right-half-strip zero `ρ₀` (`1 / 2 < Re ρ₀ < 1`) of `intrinsicGaussianDedekindZeta` forces
`PowerAmplifiedSplitCMShellFamily`. -/
theorem offLineZero_forces_powerAmplified_splitPrime_cmShell_family
    {ρ₀ : ℂ} (hhalf : 1 / 2 < ρ₀.re) (hone : ρ₀.re < 1)
    (hzero : intrinsicGaussianDedekindZeta ρ₀ = 0) :
    PowerAmplifiedSplitCMShellFamily := by
  let σ₁ : ℝ := (1 / 2 + ρ₀.re) / 2
  have hσ₁_low : 1 / 2 < σ₁ := by dsimp [σ₁]; linarith
  have hσ₁_high : σ₁ < ρ₀.re := by dsimp [σ₁]; linarith
  let ε : ℝ := (σ₁ - 1 / 2) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_lt_quarter : ε < 1 / 4 := by dsimp [ε, σ₁]; linarith
  refine ⟨ε, hε_pos, by linarith, ?_⟩
  intro q₀ R₀
  obtain ⟨α, q, hq_max, hq_prime, hq_mod4, hα_norm⟩ :=
    exists_split_gaussianPrime_ge (max q₀ 5)
  have hq₀_le : q₀ ≤ q := (le_max_left q₀ 5).trans hq_max
  have hq_ge5 : 5 ≤ q := (le_max_right q₀ 5).trans hq_max
  have hq_ge2 : 2 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
  let R_pos : ℝ := max R₀ 1
  let C_req : ℝ := 2 * (q : ℝ) * R_pos
  obtain ⟨N, hN_q8, _, hexcess⟩ := offLineZero_forces_positive_splitPrime_qShell_excess
    hone hzero hq_ge2 hσ₁_low hσ₁_high C_req (by
      have : 0 < R_pos := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
      dsimp [C_req]; positivity) (q ^ 8)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ q ^ 8 := Nat.pow_pos hq_prime.pos
    exact_mod_cast (le_trans this hN_q8)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN_ge1
  have hpow_ge_q2 : ((q ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 2 - ε) := by
    have hq8_le_N : ((q : ℝ) ^ (8 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN_q8
    have h14 : ((q : ℝ) ^ (2 : ℕ)) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hpow4 : ((q : ℝ) ^ (2 : ℕ)) = (((q : ℝ) ^ (8 : ℕ))) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
        norm_num
      rw [hpow4]
      exact Real.rpow_le_rpow (by positivity) hq8_le_N (by norm_num)
    have hexp_ge : (1 / 4 : ℝ) ≤ 1 / 2 - ε := by linarith
    rw [Nat.cast_pow]
    exact h14.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp_ge)
  let M : ℕ := ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊
  have hq2_le_M : q ^ 2 ≤ M := Nat.le_floor hpow_ge_q2
  have hq_le_M : q ≤ M := by
    have : q * 1 ≤ q * q := Nat.mul_le_mul_left q (by omega)
    rw [sq] at hq2_le_M; omega
  have hM_ne0 : M ≠ 0 := by omega
  let u : ℕ := Nat.log q M
  have hu_ge1 : 1 ≤ u :=
    Nat.le_log_of_pow_le hq_prime.one_lt (by simpa only [pow_one] using hq_le_M)
  have hqu_le_M : q ^ u ≤ M := Nat.pow_log_le_self q hM_ne0
  have hqu_le_rpow : ((q ^ u : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 2 - ε) :=
    (by exact_mod_cast hqu_le_M : ((q ^ u : ℕ) : ℝ) ≤ (M : ℝ)).trans
      (Nat.floor_le (Real.rpow_nonneg hN_pos.le _))
  have hqu_le_N : q ^ u ≤ N := by
    have hr : ((q ^ u : ℕ) : ℝ) ≤ (N : ℝ) := by
      calc ((q ^ u : ℕ) : ℝ)
          ≤ (N : ℝ) ^ (1 / 2 - ε) := hqu_le_rpow
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast hr
  have hqu_lower : (N : ℝ) ^ (1 / 2 - ε) / (2 * (q : ℝ)) ≤ ((q ^ u : ℕ) : ℝ) := by
    have hlt_M1 : (N : ℝ) ^ (1 / 2 - ε) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hM_lt_qu1 : M < q ^ (u + 1) := Nat.lt_pow_succ_log_self hq_prime.one_lt M
    have hM_le_q_qu : (M : ℝ) ≤ (q : ℝ) * ((q ^ u : ℕ) : ℝ) := by
      have h1 : (M : ℝ) ≤ ((q ^ (u + 1) : ℕ) : ℝ) := by exact_mod_cast hM_lt_qu1.le
      rwa [pow_succ', Nat.cast_mul] at h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  let P_shell : Finset ℕ := (Finset.Ioc N (q * N)).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  let marg : ℝ :=
    (∑ p ∈ P_shell, dworkSecondGhostSlope p * Real.log (p : ℝ)) - Real.log (q : ℝ) / 2
  have hR_pos_gt : 0 < R_pos := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hmarg_gt : C_req * (N : ℝ) ^ (σ₁ - 1) < marg := by
    dsimp [marg, P_shell]; linarith
  have hmarg_pos : 0 < marg :=
    lt_of_le_of_lt (mul_nonneg (by dsimp [C_req]; positivity) (Real.rpow_nonneg hN_pos.le _)) hmarg_gt
  have hq_le_N : q ≤ N := by
    have hq1_le : q ^ 1 ≤ q ^ 8 := Nat.pow_le_pow_right hq_prime.pos (by decide)
    simpa using hq1_le.trans hN_q8
  let W : ScaleCalibratedCMShtukaWindow := {
    cmEndo := α
    q := q
    q_prime := hq_prime
    q_mod_four := hq_mod4
    cmEndo_norm := hα_norm
    primes := P_shell
    primes_split_gt := by
      intro p hp
      simp only [P_shell, Finset.mem_filter, Finset.mem_Ioc] at hp
      exact ⟨hp.2.1, hp.2.2, lt_of_le_of_lt hq_le_N hp.1.1⟩
    margin := marg
    margin_pos := hmarg_pos
    dworkWeightedSum_ge := by dsimp [marg]; linarith
    scaleX := (N : ℝ)
    scaleX_ge_one := hN_ge1
    primes_in_shell := by
      intro p hp
      simp only [P_shell, Finset.mem_filter, Finset.mem_Ioc] at hp
      exact ⟨by exact_mod_cast hp.1.1, by rw [← Nat.cast_mul]; exact_mod_cast hp.1.2⟩
  }
  refine ⟨W, u, hu_ge1, hq₀_le, by dsimp only [W]; exact_mod_cast hN_q8, hqu_le_rpow, ?_, ?_⟩
  · intro p hp
    simp only [W, P_shell, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact lt_of_le_of_lt hqu_le_N hp.1.1
  · have hexp_sum : (1 / 2 - ε) + (σ₁ - 1) = ε := by dsimp [ε]; ring
    calc max R₀ 1 * (N : ℝ) ^ ε
        = ((1 / (2 * (q : ℝ))) * C_req) * (N : ℝ) ^ ε := by
            dsimp [C_req, R_pos]; field_simp [hq_pos.ne']
      _ = ((N : ℝ) ^ (1 / 2 - ε) / (2 * (q : ℝ))) * (C_req * (N : ℝ) ^ (σ₁ - 1)) := by
            have hrpow : (N : ℝ) ^ ε = (N : ℝ) ^ (1 / 2 - ε) * (N : ℝ) ^ (σ₁ - 1) := by
              rw [← Real.rpow_add hN_pos, hexp_sum]
            rw [hrpow]; ring
      _ ≤ ((q ^ u : ℕ) : ℝ) * marg :=
            mul_le_mul hqu_lower hmarg_gt.le (by dsimp [C_req]; positivity) (Nat.cast_nonneg _)

/-- Unconditional Power-Amplified Input 1 from `¬(RiemannHypothesis ∧ IntrinsicBetaCompletedRH)`. -/
theorem not_RH_forces_powerAmplified_splitPrime_cmShell_family
    (hnot : ¬(RiemannHypothesis ∧ IntrinsicBetaCompletedRH)) :
    PowerAmplifiedSplitCMShellFamily := by
  have hnot_free : ¬IntrinsicGaussianDedekindRightStripFree :=
    mt intrinsicGaussianDedekindRightStripFree_iff.mp hnot
  unfold IntrinsicGaussianDedekindRightStripFree at hnot_free
  push_neg at hnot_free
  rcases hnot_free with ⟨ρ₀, hhalf, hone, hzero⟩
  exact offLineZero_forces_powerAmplified_splitPrime_cmShell_family hhalf hone hzero

/-- Unconditional Power-Amplified Input 1 from standalone `¬IntrinsicBetaCompletedRH` (`¬β`-GRH). -/
theorem not_betaGRH_forces_powerAmplified_splitPrime_cmShell_family
    (hnot : ¬IntrinsicBetaCompletedRH) :
    PowerAmplifiedSplitCMShellFamily := by
  rw [intrinsicBetaCompletedRH_iff_rightStripFree] at hnot
  push_neg at hnot
  rcases hnot with ⟨ρ₀, hhalf, hone, hβ0⟩
  have hded0 : intrinsicGaussianDedekindZeta ρ₀ = 0 := by
    unfold intrinsicGaussianDedekindZeta; rw [hβ0, mul_zero]
  exact offLineZero_forces_powerAmplified_splitPrime_cmShell_family hhalf hone hded0

/-- Unconditional Power-Amplified Input 1 from standalone `¬RiemannHypothesis` (`¬ζ`-RH). -/
theorem not_zetaRH_forces_powerAmplified_splitPrime_cmShell_family
    (hnot : ¬RiemannHypothesis) :
    PowerAmplifiedSplitCMShellFamily := by
  rw [riemannHypothesis_iff_rightStripFree] at hnot
  push_neg at hnot
  rcases hnot with ⟨ρ₀, hhalf, hone, hζ0⟩
  have hded0 : intrinsicGaussianDedekindZeta ρ₀ = 0 := by
    unfold intrinsicGaussianDedekindZeta; rw [hζ0, zero_mul]
  exact offLineZero_forces_powerAmplified_splitPrime_cmShell_family hhalf hone hded0

/-- **GRH Non-Vacuity Certificate for `PowerAmplifiedSplitCMShellFamily`**:
Sub-half split-prime cancellation `|splitPrimeTheta N - N| ≤ C_σ N^σ` (`∀ σ ∈ (1 / 2, 1)`)
provably refutes `PowerAmplifiedSplitCMShellFamily`. -/
theorem splitPrime_subhalf_cancellation_refutes_powerAmplified_cmShell_family
    (h_subhalf :
      ∀ σ : ℝ, 1 / 2 < σ → σ < 1 →
        ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          |splitPrimeTheta N - (N : ℝ)| ≤ C * (N : ℝ) ^ σ) :
    ¬PowerAmplifiedSplitCMShellFamily := by
  intro ⟨ε, hε_pos, hε_lt, hfam⟩
  refine splitPrime_subhalf_cancellation_refutes_asymptotic_cmShell_family h_subhalf
    ⟨ε, hε_pos, hε_lt, fun q₀ R₀ => ?_⟩
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, _, hscale, hlt_p, hsurp⟩
  have h1 : (1 : ℝ) ≤ W.scaleX ^ ε := Real.one_le_rpow W.scaleX_ge_one hε_pos.le
  have hR_le : R₀ ≤ max R₀ 1 * W.scaleX ^ ε := by
    calc R₀ ≤ max R₀ 1 * 1 := by linarith [le_max_left R₀ 1]
      _ ≤ max R₀ 1 * W.scaleX ^ ε :=
          mul_le_mul_of_nonneg_left h1 (lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)).le
  exact ⟨W, u, hu, hq, hscale, hlt_p, hR_le.trans hsurp⟩

/-- **Explicit Closed-Form Polylogarithmic-to-Power Majorization**:
For every `η > 0` and `K : ℕ`, letting `c = min (η / max K 1) 1 > 0`, every `X ≥ 1` satisfies
`(1 + Real.log X) ^ K ≤ (c⁻¹) ^ K * X ^ η`. -/
theorem polylog_majorized_by_rpow {η : ℝ} (hη : 0 < η) (K : ℕ) :
    let c : ℝ := min (η / ((max K 1 : ℕ) : ℝ)) 1
    0 < (c⁻¹) ^ K ∧
    ∀ {X : ℝ}, 1 ≤ X → (1 + Real.log X) ^ K ≤ (c⁻¹) ^ K * X ^ η := by
  intro c
  have hmax_pos : (0 : ℝ) < ((max K 1 : ℕ) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right K 1))
  let δ : ℝ := η / ((max K 1 : ℕ) : ℝ)
  have hδ_pos : 0 < δ := div_pos hη hmax_pos
  have hc_pos : 0 < c := lt_min hδ_pos zero_lt_one
  refine ⟨pow_pos (inv_pos.mpr hc_pos) K, ?_⟩
  intro X hX
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg hX
  have hc_le1 : c ≤ 1 := min_le_right _ _
  have hc_le_δ : c ≤ δ := min_le_left _ _
  have hlin : c * (1 + Real.log X) ≤ X ^ δ := by
    calc c * (1 + Real.log X)
        = c * 1 + c * Real.log X := by ring
      _ ≤ 1 + δ * Real.log X :=
          add_le_add (by linarith) (mul_le_mul_of_nonneg_right hc_le_δ hlog_nn)
      _ ≤ Real.exp (δ * Real.log X) := by
          linarith [Real.add_one_le_exp (δ * Real.log X)]
      _ = X ^ δ := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
  have hstep1 : 1 + Real.log X ≤ c⁻¹ * X ^ δ := by
    have hmul := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hc_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hmul
  have hpowK : (1 + Real.log X) ^ K ≤ (c⁻¹) ^ K * (X ^ δ) ^ K := by
    calc (1 + Real.log X) ^ K
        ≤ (c⁻¹ * X ^ δ) ^ K := pow_le_pow_left₀ (by linarith) hstep1 K
      _ = (c⁻¹) ^ K * (X ^ δ) ^ K := mul_pow _ _ K
  have hrpow_K : (X ^ δ) ^ K = X ^ (δ * (K : ℝ)) := by
    rw [← Real.rpow_natCast (X ^ δ) K, ← Real.rpow_mul hX_pos.le]
  have hexp_le : δ * (K : ℝ) ≤ η := by
    have hK_le : (K : ℝ) ≤ ((max K 1 : ℕ) : ℝ) := by exact_mod_cast (le_max_left K 1)
    calc δ * (K : ℝ)
        ≤ δ * ((max K 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hK_le hδ_pos.le
      _ = η := div_mul_cancel₀ η hmax_pos.ne'
  rw [hrpow_K] at hpowK
  exact hpowK.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hexp_le)
      (pow_nonneg (inv_nonneg.mpr hc_pos.le) K))

/-- **Unfactored Raw `W.q^u`-Step Local-Detector Shtuka Chain Witness on `(W, u)`**:
Requires **zero** assumed `C_sat` factorizations and **zero** intermediate `gram_pos` checks:
- an initial `r_rank × L 0` Gaussian-integer seed `M₀` with Euclidean row norms `≤ H_seed` (paid **once**),
- `W.q ^ u` rectangular correspondences `g t` (arbitrary ambient profile `L : Fin (W.q ^ u + 1) → ℕ`)
  whose terminal evaluation `A_raw = rawShtukaChainEval M₀ g` is nonsingular over `ℂ`,
- purely **local** two-sided mod-`p` detectors `(L_p p, R_p p, e p)` at `p ∈ W.primes`,
- per-step Schur cost `R_max t * C_max t`, credited by the terminal mod-`(W.cmEndo, star W.cmEndo)`
  codimension drop on `A_raw` itself. -/
structure CMRawLocalDetectorChainWitness
    (W : ScaleCalibratedCMShtukaWindow) (u : ℕ) where
  r_rank : ℕ
  r_rank_pos : 1 ≤ r_rank
  L : Fin (W.q ^ u + 1) → ℕ
  M₀ : Matrix (Fin r_rank) (Fin (L 0)) GaussianInt
  g : ∀ t : Fin (W.q ^ u), Matrix (Fin (L t.succ)) (Fin (L t.castSucc)) GaussianInt
  R_max : Fin (W.q ^ u) → ℝ
  C_max : Fin (W.q ^ u) → ℝ
  R_max_pos : ∀ t : Fin (W.q ^ u), 0 < R_max t
  C_max_pos : ∀ t : Fin (W.q ^ u), 0 < C_max t
  col_l1_le :
    ∀ (t : Fin (W.q ^ u)) (i : Fin (L t.castSucc)),
      (∑ j : Fin (L t.succ), ‖GaussianInt.toComplex (g t j i)‖) ≤ R_max t
  row_l1_le :
    ∀ (t : Fin (W.q ^ u)) (j : Fin (L t.succ)),
      (∑ i : Fin (L t.castSucc), ‖GaussianInt.toComplex (g t j i)‖) ≤ C_max t
  terminal_gram_pos :
    0 < (((((rawShtukaChainEval M₀ g).map GaussianInt.toComplex) *
      ((rawShtukaChainEval M₀ g).map GaussianInt.toComplex).conjTranspose).det).re)
  H_seed : ℝ
  H_seed_ge_one : 1 ≤ H_seed
  seed_row_l2_le :
    ∀ i : Fin r_rank,
      (∑ j : Fin (L 0), ‖GaussianInt.toComplex (M₀ i j)‖ ^ 2) ≤ H_seed ^ 2
  L_p : ℕ → Matrix (Fin r_rank) (Fin r_rank) GaussianInt
  R_p : ℕ → Matrix (Fin (L (Fin.last (W.q ^ u)))) (Fin (L (Fin.last (W.q ^ u)))) GaussianInt
  e : ℕ → Fin r_rank → ℕ
  coprime_L : ∀ p ∈ W.primes, Nat.Coprime p (Zsqrtd.norm (L_p p).det).natAbs
  coprime_R : ∀ p ∈ W.primes, Nat.Coprime p (Zsqrtd.norm (R_p p).det).natAbs
  local_shell_dvd :
    ∀ p ∈ W.primes, ∀ (i : Fin r_rank) (l : Fin (L (Fin.last (W.q ^ u)))),
      (p : GaussianInt) ^ (e p i) ∣ ((L_p p) * (rawShtukaChainEval M₀ g) * (R_p p)) i l
  slopeDeficit : ℝ
  schurExcess : ℝ
  slope_lower :
    ((W.q ^ u : ℕ) : ℝ) * (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) -
        slopeDeficit ≤
      ∑ p ∈ W.primes, ((∑ i : Fin r_rank, (e p i : ℝ)) / (r_rank : ℝ)) * Real.log (p : ℝ)
  net_schur_budget :
    let hq2 : W.q ≠ 2 := by have := W.q_mod_four; omega
    let A_raw := rawShtukaChainEval M₀ g
    (∑ t : Fin (W.q ^ u), (1 / 2 : ℝ) * Real.log (R_max t * C_max t)) -
      ((((r_rank - cmModAlphaRank W.q_prime hq2 W.cmEndo_norm A_raw) +
        (r_rank - cmModStarAlphaRank W.q_prime hq2 W.cmEndo_norm A_raw) : ℕ) : ℝ) /
          (r_rank : ℝ)) * (Real.log (W.q : ℝ) / 2) ≤
      ((W.q ^ u : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2) + schurExcess

/-- Net one-time seed + slope deficit + net Schur excess of `CMRawLocalDetectorChainWitness`. -/
def CMRawLocalDetectorChainWitness.netLoss
    {W : ScaleCalibratedCMShtukaWindow} {u : ℕ}
    (D : CMRawLocalDetectorChainWitness W u) : ℝ :=
  Real.log D.H_seed + D.slopeDeficit + D.schurExcess

/-- **Unfactored Raw Local-Detector Shtuka Chain Margin Inequality**:
Every `D : CMRawLocalDetectorChainWitness W u` forces
`((W.q ^ u : ℕ) : ℝ) * W.margin ≤ Real.log D.H_seed + D.slopeDeficit + D.schurExcess`. -/
theorem cmRawLocalDetectorChain_margin_bound
    {W : ScaleCalibratedCMShtukaWindow} {u : ℕ}
    (D : CMRawLocalDetectorChainWitness W u) :
    ((W.q ^ u : ℕ) : ℝ) * W.margin ≤ D.netLoss := by
  have hprimes : ∀ p ∈ W.primes, Nat.Prime p := fun p hp => (W.primes_split_gt p hp).1
  have hq2 : W.q ≠ 2 := by have := W.q_mod_four; omega
  have hq_not_S : W.q ∉ W.primes := fun hmem =>
    Nat.lt_irrefl W.q (W.primes_split_gt W.q hmem).2.2
  have hH_pos : 0 < D.H_seed := lt_of_lt_of_le zero_lt_one D.H_seed_ge_one
  have hmaster :=
    (rawShtukaChainEval_arakelov_and_localToGlobal_modAlpha_bound D.r_rank_pos D.M₀ D.g
      D.R_max D.C_max D.R_max_pos D.C_max_pos D.col_l1_le D.row_l1_le
      D.terminal_gram_pos).2
      W.primes hprimes D.L_p D.R_p D.e D.coprime_L D.coprime_R D.local_shell_dvd
      W.q_prime hq2 W.cmEndo_norm hq_not_S hH_pos D.seed_row_l2_le
  have hschur := D.net_schur_budget
  dsimp only at hschur
  have hdwork :
      ((W.q ^ u : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2 + W.margin) ≤
        ((W.q ^ u : ℕ) : ℝ) * (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) :=
    mul_le_mul_of_nonneg_left W.dworkWeightedSum_ge (Nat.cast_nonneg _)
  unfold CMRawLocalDetectorChainWitness.netLoss
  linarith [D.slope_lower, hmaster, hschur, hdwork]

/-- **Endgame Polylog-Loss Unfactored Raw Local-Detector Shtuka Chain Reducer for Standalone
Dirichlet `β`-GRH (`IntrinsicBetaCompletedRH`)**:
Constructing unfactored `W.q^u`-step correspondence chains with purely local mod-`p` shell
congruences and quasi-polynomial seed / polylogarithmic net loss `≤ B₀ * (1 + log W.scaleX)^K`
unconditionally establishes `IntrinsicBetaCompletedRH`. -/
theorem polylog_rawLocalDetectorChain_implies_standalone_betaGRH
    (h_raw :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ K : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ D : CMRawLocalDetectorChainWitness W u,
              D.netLoss ≤ B₀ * (1 + Real.log W.scaleX) ^ K) :
    IntrinsicBetaCompletedRH := by
  by_contra hnot
  rcases not_betaGRH_forces_powerAmplified_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_raw hε_pos hε_lt with ⟨q₀, K, B₀, hB₀_nn, hdw⟩
  let c : ℝ := min (ε / ((max K 1 : ℕ) : ℝ)) 1
  rcases polylog_majorized_by_rpow hε_pos K with ⟨_, hpoly_le⟩
  let R₀ : ℝ := B₀ * (c⁻¹) ^ K + 1
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, _, hscale, hlt_p, hsurp⟩
  rcases hdw W u hu hq hscale hlt_p with ⟨D, hD_le⟩
  have hmargin := cmRawLocalDetectorChain_margin_bound D
  have hX_eps_pos : 0 < W.scaleX ^ ε :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one W.scaleX_ge_one) ε
  have hlt : D.netLoss < max R₀ 1 * W.scaleX ^ ε := by
    calc D.netLoss
        ≤ B₀ * (1 + Real.log W.scaleX) ^ K := hD_le
      _ ≤ B₀ * ((c⁻¹) ^ K * W.scaleX ^ ε) :=
          mul_le_mul_of_nonneg_left (hpoly_le W.scaleX_ge_one) hB₀_nn
      _ = (B₀ * (c⁻¹) ^ K) * W.scaleX ^ ε := by ring
      _ < R₀ * W.scaleX ^ ε :=
          mul_lt_mul_of_pos_right (by dsimp [R₀]; linarith) hX_eps_pos
      _ ≤ max R₀ 1 * W.scaleX ^ ε :=
          mul_le_mul_of_nonneg_right (le_max_left R₀ 1) hX_eps_pos.le
  linarith

/-- **Endgame Polylog-Loss Unfactored Raw Local-Detector Shtuka Chain Reducer for Standalone
`RiemannHypothesis` (`ζ`-RH)**. -/
theorem polylog_rawLocalDetectorChain_implies_standalone_zetaRH
    (h_raw :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ K : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ D : CMRawLocalDetectorChainWitness W u,
              D.netLoss ≤ B₀ * (1 + Real.log W.scaleX) ^ K) :
    RiemannHypothesis := by
  by_contra hnot
  rcases not_zetaRH_forces_powerAmplified_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_raw hε_pos hε_lt with ⟨q₀, K, B₀, hB₀_nn, hdw⟩
  let c : ℝ := min (ε / ((max K 1 : ℕ) : ℝ)) 1
  rcases polylog_majorized_by_rpow hε_pos K with ⟨_, hpoly_le⟩
  let R₀ : ℝ := B₀ * (c⁻¹) ^ K + 1
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, _, hscale, hlt_p, hsurp⟩
  rcases hdw W u hu hq hscale hlt_p with ⟨D, hD_le⟩
  have hmargin := cmRawLocalDetectorChain_margin_bound D
  have hX_eps_pos : 0 < W.scaleX ^ ε :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one W.scaleX_ge_one) ε
  have hlt : D.netLoss < max R₀ 1 * W.scaleX ^ ε := by
    calc D.netLoss
        ≤ B₀ * (1 + Real.log W.scaleX) ^ K := hD_le
      _ ≤ B₀ * ((c⁻¹) ^ K * W.scaleX ^ ε) :=
          mul_le_mul_of_nonneg_left (hpoly_le W.scaleX_ge_one) hB₀_nn
      _ = (B₀ * (c⁻¹) ^ K) * W.scaleX ^ ε := by ring
      _ < R₀ * W.scaleX ^ ε :=
          mul_lt_mul_of_pos_right (by dsimp [R₀]; linarith) hX_eps_pos
      _ ≤ max R₀ 1 * W.scaleX ^ ε :=
          mul_le_mul_of_nonneg_right (le_max_left R₀ 1) hX_eps_pos.le
  linarith

/-- **Endgame Polylog-Loss Unfactored Raw Local-Detector Shtuka Chain Reducer for Coupled
Dedekind `ζ_ℚ(i)` (`RiemannHypothesis ∧ IntrinsicBetaCompletedRH`)**. -/
theorem polylog_rawLocalDetectorChain_implies_RH_and_betaGRH
    (h_raw :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ K : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ D : CMRawLocalDetectorChainWitness W u,
              D.netLoss ≤ B₀ * (1 + Real.log W.scaleX) ^ K) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH :=
  ⟨polylog_rawLocalDetectorChain_implies_standalone_zetaRH h_raw,
    polylog_rawLocalDetectorChain_implies_standalone_betaGRH h_raw⟩

end
end F1.ThetaLinkModel
