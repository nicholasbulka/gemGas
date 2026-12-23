import ShtukaMultiplicity.ArtinHasseBellTelescopingChain_candidate

/-!
# Exact Six-Way Adelic Gram Conservation, `$Q$-Weighted` Isotropic Hermitian Gram Detection, Multi-CM Norm-Cone Inert Immunity, & Universal Growing-Rank Reducers for Dirichlet `β`-GRH and `ζ`-RH

> **STATUS: ACTIVE FRONTIER (Exact Adelic Gram-Covolume Conservation, Isotropic Hermitian Gram Local Detectors, Multi-CM Norm Cones `a² + d b²`, & Universal `Ω(X^(1/2 + ε))` Rank Growth — Zero Tensor Vocabulary)**

Guided by exact numerical stress-testing of candidate multi-step correspondence chains
`A_k = M_0 g_0ᵀ ⋯ g_{k-1}ᵀ` across calibrated split-prime CM shells `(W, u)`, this active-frontier
module generalizes both the **process** (from upper-bound inequalities to an exact prime-factorization
six-way adelic budget conservation law with converse leak-tightness bounds, plus a universal growing-rank
theorem ruling out bounded-rank ansatzes) and the **objects** (upgrading column-uniform linear row
detection `L_p A R_p` to bilinear `$Q$-weighted` **Isotropic Hermitian Gram Detection**
`U_p (A Q Aᴴ) V_p` and universal multi-CM quadratic norm cones `a² + d b²`):

1. **Exact Six-Way Adelic Gram-Covolume Conservation Identity & Converse Leak-Tightness Ceiling
   (Section 1)**:
   - Proves the exact positive-integer prime-factorization logarithm law
     `Real.log (G : ℝ) = ∑ p ∈ G.primeFactors, (padicValNat p G : ℝ) * Real.log (p : ℝ)` for every
     `G > 0` (`nat_log_eq_sum_primeFactors_padicValNat`).
   - Evaluates unfactored `k`-step correspondence chains `unfactoredChainEval M₀ g` across arbitrary
     ambient dimension profiles `L : Fin (k + 1) → ℕ` (requiring **zero** intermediate `gram_pos`
     or `C_sat` factorization hypotheses) and partitions `Real.log H_seed + ∑_{t < k} (1 / 2) log(R_t C_t)`
     into **six nonnegative terms** (`adelic_gram_sixWay_conservation_identity`):
     `gain_det + leak_undet + share_base + leak_inertShell + leak_outOfRange + slack_arch =
       Real.log H_seed + ∑_{t < k} (1 / 2) * Real.log (R_max t * C_max t)`,
     with `share_base ≥ (((r - ρ_α(A)) + (r - ρ_ᾱ(A))) / (2 * r)) * Real.log q`.
   - Deduces the **Converse Adelic Leak-Tightness Ceiling** (`adelic_gram_leak_tightness_ceiling`):
     on any shell satisfying `|∑_{p ∈ S} d_p log p - (log q) / 2| ≤ δ` with `R_max t * C_max t ≤ q`,
     achieving the `k`-step Dwork shell target forces the sum of all five non-target terms to obey
     `leak_undet + share_base + leak_inertShell + leak_outOfRange + slack_arch ≤
       Real.log H_seed + deficit + k * δ`.

2. **Generalized `$Q$-Weighted` & Bilinear Isotropic Hermitian Gram Detection Strictly Subsuming
   Linear Row Detection (Section 2)**:
   - Defines `weightedHermitianGram w A = A * diag(w) * Aᴴ` and `weightedGramDetNat w A` across
     arbitrary positive integer column weights `w : Fin L → ℕ` (unifying `A * Aᴴ` at `w = 1` with
     general imaginary-quadratic CM norm forms `a² + d b²` at `w = ![1, d]`).
   - Proves the **Bilinear Weighted Isotropic-Gram Master Inequality**
     (`weighted_isotropicGram_localDetector_master_bound`): local `r × r` Gram detectors `(U_p, V_p)`
     with `(p : ℤ[i])^(g_row p i + g_col p j) ∣ (U_p * (A diag(w) Aᴴ) * V_p)_{i, j}` yield exact
     divisibility `(∏_{p ∈ S} p^(∑_i (g_row p i + g_col p i))) ∣ weightedGramDetNat w A` with
     **zero factor-of-2 loss**.
   - Proves **Canonical Linear-to-Isotropic Subsumption** (`linearRowDetector_induces_isotropicGramDetector`:
     every two-sided linear row detector `(L_p, R_p, e)` with arbitrary non-uniform row exponents `e`
     canonically induces a bilinear Gram detector `(U_p := L_p, V_p := L_pᴴ, g_row := e, g_col := e)`)
     and **Strict Rectangular Separation** (`isotropicGram_strictly_stronger_at_13_and_5`): on
     `A₁₃ = ![![2, 3]]` at `p = 13` and `A₅ = ![![1, 2]]` at `α₅ = 2 + i` (`q = 5`), **no** coprime
     linear detector `(L_p, R_p)` can extract even a single chiral factor `2 + 3i` or `2 + i`
     (and `1 - ρ_{2+i}(A₅) = 0`), whereas Isotropic Gram Detection achieves `100%` of
     `-euclideanArakelovDegree` (`(1 / 2) log 13` and `(1 / 2) log 5`).

3. **Universal Multi-CM Quadratic Norm-Cone Inert-Prime Exclusion (`a² + d b²`) & Disjoint `r × 2r`
   Norm-Shell Matrices vs. `4`-Column Lagrange Leakage (Section 3)**:
   - Proves for **every** `d ≥ 1`, **every** prime `p` inert for `-d` (`∀ t : ZMod p, t ^ 2 ≠ -d`),
     and **every** coprime pair `(a, b) ∈ ℤ²`, `¬((p : ℤ) ∣ a ^ 2 + (d : ℤ) * b ^ 2)`
     (`multiCM_primitive_norm_inert_prime_exclusion`), specializing at `d = 1` (`ℤ[i]`, `j = 1728`)
     to all inert primes `p % 4 = 3`.
   - Constructs `cmDisjointTwoColMatrix a b : Matrix (Fin r) (Fin (r * 2)) GaussianInt`, proving
     exact diagonal Gram factorization, **identically zero inert-prime valuation (`v_p(G) = 0` for
     all `p % 4 = 3`)**, **identically zero large-prime valuation (`v_p(G) = 0` for all `p > B`)**,
     and bounded `2`-adic valuation `v_2(G) ≤ r` (`cmDisjointTwoColMatrix_zero_inert_and_large_leaks`),
     contrasted with the `4`-column primitive counterexample `![![1, 1, 1, 2]]` leaking into the
     inert prime `7 ≡ 3 (mod 4)` (`fourCol_primitive_inert_leak_at_seven`).

4. **Universal Growing-Rank Lower Bound (`r > (1 / 2) X^(1/2 + ε)`) Ruling Out Bounded-Rank Ansatzes
   (Section 4)**:
   - Proves `scaleCalibratedCMShtukaWindow_sum_log_gt`: on every `W : ScaleCalibratedCMShtukaWindow`,
     `W.scaleX * (Real.log W.q / 2 + W.margin) < ∑ p ∈ W.primes, Real.log p`.
   - Proves `pointwise_shell_detector_rank_lower_bound`: every pointwise shell-detecting witness
     (`ArakelovLocalDetectorWindowWitness` or `ModAlphaSaturatedShtukaWindowWitness`) on `(W, W.q ^ u)`
     with `W.q ^ u ≤ W.scaleX ^ (1 / 2 - ε)` and `overhead ≤ W.q ^ u * (Real.log W.q / 2)` **must**
     have matrix rank `D.dim > (1 / 2) * W.scaleX ^ (1 / 2 + ε)` (resp. `D.r > (1 / 4) * W.scaleX ^ (1 / 2 + ε)`).

5. **Endgame Polylog-Loss Unfactored Isotropic-Gram Chain Reducers for Standalone Dirichlet `β`-GRH,
   Standalone `ζ`-RH, and Coupled Dedekind GRH (Section 5)**:
   - Formalizes `CMIsotropicGramChainWitness W u`, proves canonical zero-loss embedding from
     `ArakelovLocalDetectorWindowWitness` (`arakelovLocalDetector_to_cmIsotropicGramChain`), and
     establishes unconditional polylog-loss reducers for standalone `IntrinsicBetaCompletedRH`
     (`polylog_isotropicGramChain_implies_standalone_betaGRH`), standalone `RiemannHypothesis`
     (`polylog_isotropicGramChain_implies_standalone_zetaRH`), and coupled `ζ_ℚ(i)` GRH.
-/

namespace F1.ThetaLinkModel

noncomputable section

open Complex Filter Topology MeasureTheory Set Finset Matrix

/-! ## Section 1. Exact Adelic Gram-Covolume Conservation Law & Six-Way Nonnegative Leak Decomposition -/

/-- **Fundamental Positive-Integer Prime-Factorization Logarithm Identity**:
For every positive natural number `G > 0`,
`Real.log (G : ℝ) = ∑ p ∈ G.primeFactors, (padicValNat p G : ℝ) * Real.log (p : ℝ)`. -/
theorem nat_log_eq_sum_primeFactors_padicValNat {G : ℕ} (hG : 0 < G) :
    Real.log (G : ℝ) =
      ∑ p ∈ G.primeFactors, (padicValNat p G : ℝ) * Real.log (p : ℝ) := by
  have hprod : (∏ p ∈ G.primeFactors, p ^ padicValNat p G) = G := by
    have hf := Nat.factorization_prod_pow_eq_self hG.ne'
    dsimp [Finsupp.prod] at hf
    refine (Finset.prod_congr rfl fun p hp => ?_).trans hf
    rw [Nat.factorization_def G (Nat.prime_of_mem_primeFactors hp)]
  have hcast : (((∏ p ∈ G.primeFactors, p ^ padicValNat p G : ℕ) : ℝ)) = (G : ℝ) := by
    exact_mod_cast hprod
  rw [← hcast, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    exact Nat.cast_ne_zero.mpr
      (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)

/-- Normalized `(1 / (2 r))`-scaled logarithmic Gram share contributed by a finite set `P` of
rational primes to `gaussianIntGramDetNat A`. -/
def gramPrimeLogShare (r : ℕ) {L : ℕ}
    (A : Matrix (Fin r) (Fin L) GaussianInt) (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, ((padicValNat p (gaussianIntGramDetNat A) : ℝ) / (2 * (r : ℝ))) * Real.log (p : ℝ)

theorem gramPrimeLogShare_nonneg (r : ℕ) {L : ℕ}
    (A : Matrix (Fin r) (Fin L) GaussianInt) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 1 ≤ p) :
    0 ≤ gramPrimeLogShare r A P := by
  unfold gramPrimeLogShare
  refine Finset.sum_nonneg fun p hp => ?_
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hP p hp)
  positivity

private lemma gramPrimeLogShare_eq_filter_primeFactors {r L : ℕ}
    (A : Matrix (Fin r) (Fin L) GaussianInt)
    (hG : 0 < gaussianIntGramDetNat A)
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    gramPrimeLogShare r A ((gaussianIntGramDetNat A).primeFactors.filter (· ∈ S)) =
      gramPrimeLogShare r A S := by
  unfold gramPrimeLogShare
  refine Finset.sum_subset (fun p hp => (Finset.mem_filter.mp hp).2) ?_
  intro p hpS hnot
  rw [Finset.mem_filter] at hnot
  have hp_prime : Nat.Prime p := hS p hpS
  have hnot_pf : p ∉ (gaussianIntGramDetNat A).primeFactors := fun hpf => hnot ⟨hpf, hpS⟩
  have hnot_dvd : ¬(p ∣ gaussianIntGramDetNat A) := fun hdvd =>
    hnot_pf (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, hG.ne'⟩)
  rw [padicValNat.eq_zero_of_not_dvd hnot_dvd]
  simp

/-- Unfactored `k`-step rectangular correspondence chain evaluation
`M₀ * g₀ᵀ * g₁ᵀ * ⋯ * g_{k-1}ᵀ` across an unconstrained dimension profile `L : Fin (k + 1) → ℕ`. -/
def unfactoredChainEval {r : ℕ} :
    ∀ {k : ℕ} {L : Fin (k + 1) → ℕ},
      Matrix (Fin r) (Fin (L 0)) GaussianInt →
      (∀ t : Fin k, Matrix (Fin (L t.succ)) (Fin (L t.castSucc)) GaussianInt) →
      Matrix (Fin r) (Fin (L (Fin.last k))) GaussianInt
  | 0, _, M₀, _ => M₀
  | n + 1, L, M₀, g =>
      (unfactoredChainEval (k := n) (L := fun s => L s.castSucc) M₀ (fun t => g t.castSucc)) *
        (g (Fin.last n)).transpose

/-- **Unfactored `k`-Step Chain Prefix Nonsingularity & One-Time Seed Archimedean Bound**:
Requires **zero** intermediate `gram_pos` or `C_sat` factorization hypotheses: positivity of the
terminal Gram determinant automatically propagates backward to `M₀` and bounds
`-euclideanArakelovDegree A / r ≤ Real.log H_seed + ∑_{t < k} (1 / 2) * Real.log (R_max t * C_max t)`. -/
theorem unfactoredChainEval_gram_and_arakelov_bound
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
      0 < (((((unfactoredChainEval M₀ g).map GaussianInt.toComplex) *
        ((unfactoredChainEval M₀ g).map GaussianInt.toComplex).conjTranspose).det).re)) :
    let A := unfactoredChainEval M₀ g
    0 < ((((M₀.map GaussianInt.toComplex) *
        (M₀.map GaussianInt.toComplex).conjTranspose).det).re) ∧
      -euclideanArakelovDegree A / (r : ℝ) ≤
        -euclideanArakelovDegree M₀ / (r : ℝ) +
          ∑ t : Fin k, (1 / 2 : ℝ) * Real.log (R_max t * C_max t) ∧
      (∀ {H_seed : ℝ}, 0 < H_seed →
        (∀ i : Fin r, (∑ j : Fin (L 0), ‖GaussianInt.toComplex (M₀ i j)‖ ^ 2) ≤ H_seed ^ 2) →
        -euclideanArakelovDegree A / (r : ℝ) ≤
          Real.log H_seed +
            ∑ t : Fin k, (1 / 2 : ℝ) * Real.log (R_max t * C_max t)) := by
  intro A
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  have hchain :
      0 < ((((M₀.map GaussianInt.toComplex) *
          (M₀.map GaussianInt.toComplex).conjTranspose).det).re) ∧
        -euclideanArakelovDegree A ≤
          -euclideanArakelovDegree M₀ +
            ∑ t : Fin k, ((r : ℝ) / 2) * Real.log (R_max t * C_max t) := by
    dsimp [A]
    induction k with
    | zero =>
        refine ⟨hpos_end, ?_⟩
        simp [unfactoredChainEval]
    | succ n ih =>
        let A_prev :=
          unfactoredChainEval (k := n) (L := fun s => L s.castSucc) M₀ (fun t : Fin n => g t.castSucc)
        let g_last := g (Fin.last n)
        have hRC_pos : 0 < R_max (Fin.last n) * C_max (Fin.last n) :=
          mul_pos (hR_pos (Fin.last n)) (hC_pos (Fin.last n))
        have hschur :=
          (complex_gram_schur_operator_det_le (g_last.map GaussianInt.toComplex)
            (hR_pos (Fin.last n)).le (hC_pos (Fin.last n)).le
            (hcol (Fin.last n)) (hrow (Fin.last n))).2
            (A_prev.map GaussianInt.toComplex)
        have hmap_end :
            (unfactoredChainEval M₀ g).map GaussianInt.toComplex =
              (A_prev.map GaussianInt.toComplex) * (g_last.map GaussianInt.toComplex).transpose := by
          change (A_prev * g_last.transpose).map GaussianInt.toComplex = _
          exact Matrix.map_mul
        rw [← hmap_end] at hschur
        have hprev_nn :
            0 ≤ ((((A_prev.map GaussianInt.toComplex) *
              (A_prev.map GaussianInt.toComplex).conjTranspose).det).re) :=
          (complex_rectangular_gram_hadamard_bound (A_prev.map GaussianInt.toComplex)).2.1
        have hprev_pos :
            0 < ((((A_prev.map GaussianInt.toComplex) *
              (A_prev.map GaussianInt.toComplex).conjTranspose).det).re) := by
          by_contra hnot
          have hz :
              ((((A_prev.map GaussianInt.toComplex) *
                (A_prev.map GaussianInt.toComplex).conjTranspose).det).re) = 0 := by
            linarith
          rw [hz, mul_zero] at hschur
          linarith
        rcases @ih (fun s => L s.castSucc) M₀ (fun t => g t.castSucc)
          (fun t => R_max t.castSucc) (fun t => C_max t.castSucc)
          (fun t => hR_pos t.castSucc) (fun t => hC_pos t.castSucc)
          (fun t => hcol t.castSucc) (fun t => hrow t.castSucc) hprev_pos with
          ⟨hM0_pos, hprev_deg⟩
        have hlog := Real.log_le_log hpos_end hschur
        rw [Real.log_mul (pow_pos hRC_pos r).ne' hprev_pos.ne', Real.log_pow] at hlog
        have hstep_deg :
            -euclideanArakelovDegree (unfactoredChainEval M₀ g) ≤
              -euclideanArakelovDegree A_prev +
                ((r : ℝ) / 2) * Real.log (R_max (Fin.last n) * C_max (Fin.last n)) := by
          unfold euclideanArakelovDegree
          linarith
        refine ⟨hM0_pos, ?_⟩
        rw [Fin.sum_univ_castSucc]
        linarith
  have hdiv :
      -euclideanArakelovDegree A / (r : ℝ) ≤
        -euclideanArakelovDegree M₀ / (r : ℝ) +
          ∑ t : Fin k, (1 / 2 : ℝ) * Real.log (R_max t * C_max t) := by
    have h1 := div_le_div_of_nonneg_right hchain.2 hr_pos.le
    rw [add_div, Finset.sum_div] at h1
    refine h1.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp [hr_pos.ne']
  refine ⟨hchain.1, hdiv, ?_⟩
  intro H_seed _hH_pos hrows
  let M0_C := M₀.map GaussianInt.toComplex
  rcases complex_rectangular_gram_hadamard_bound M0_C with ⟨_, _, hhad⟩
  have hprod_le :
      (∏ i : Fin r, ∑ j : Fin (L 0), ‖M0_C i j‖ ^ 2) ≤ (H_seed ^ 2) ^ r := by
    calc (∏ i : Fin r, ∑ j : Fin (L 0), ‖M0_C i j‖ ^ 2)
        ≤ ∏ _i : Fin r, H_seed ^ 2 := by
          refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
          intro i _
          simpa [M0_C] using hrows i
      _ = (H_seed ^ 2) ^ r := by simp
  have hlog0 := Real.log_le_log hchain.1 (hhad.trans hprod_le)
  rw [Real.log_pow, Real.log_pow] at hlog0
  have hseed_le : -euclideanArakelovDegree M₀ / (r : ℝ) ≤ Real.log H_seed := by
    unfold euclideanArakelovDegree
    rw [div_le_iff₀ hr_pos]
    push_cast at hlog0
    linarith
  linarith

/-- **Exact Six-Way Adelic Gram-Covolume Conservation Identity**:
For any `k`-step correspondence chain `A = unfactoredChainEval M₀ g` (`1 ≤ r`), any target set
`S` of primes, any split CM prime `α ∈ ℤ[i]` of odd prime norm `q = N(α) ∉ S` (`q ≠ 2`), any cutoff
`X : ℝ`, and any detected shell gain `gain_det ≤ gramPrimeLogShare r A S`, the total archimedean
budget `Real.log H_seed + ∑_{t < k} (1 / 2) * Real.log (R_max t * C_max t)` decomposes with
**exact equality** into six nonnegative shares:
`gain_det + leak_undet + share_base + leak_inertShell + leak_outOfRange + slack_arch`,
with `share_base ≥ (((r - ρ_α(A)) + (r - ρ_ᾱ(A))) / (2 * r)) * Real.log q`. -/
theorem adelic_gram_sixWay_conservation_identity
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
      0 < (((((unfactoredChainEval M₀ g).map GaussianInt.toComplex) *
        ((unfactoredChainEval M₀ g).map GaussianInt.toComplex).conjTranspose).det).re))
    {H_seed : ℝ} (hH_pos : 0 < H_seed)
    (hrows : ∀ i : Fin r, (∑ j : Fin (L 0), ‖GaussianInt.toComplex (M₀ i j)‖ ^ 2) ≤ H_seed ^ 2)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {α : GaussianInt} {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2)
    (hnorm : Zsqrtd.norm α = (q : ℤ)) (hq_not_S : q ∉ S)
    (X : ℝ) {gain_det : ℝ}
    (hgain_nn : 0 ≤ gain_det)
    (hgain_le : gain_det ≤ gramPrimeLogShare r (unfactoredChainEval M₀ g) S) :
    let A := unfactoredChainEval M₀ g
    let P_all := (gaussianIntGramDetNat A).primeFactors
    let P_inertShell :=
      P_all.filter (fun p => p ∉ S ∧ p ≠ q ∧ X < (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) * X)
    let P_out :=
      P_all.filter (fun p => p ∉ S ∧ p ≠ q ∧ ¬(X < (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) * X))
    let leak_undet : ℝ := gramPrimeLogShare r A S - gain_det
    let share_base : ℝ := gramPrimeLogShare r A ({q} : Finset ℕ)
    let leak_inertShell : ℝ := gramPrimeLogShare r A P_inertShell
    let leak_outOfRange : ℝ := gramPrimeLogShare r A P_out
    let slack_arch : ℝ :=
      (Real.log H_seed + ∑ t : Fin k, (1 / 2 : ℝ) * Real.log (R_max t * C_max t)) -
        (-euclideanArakelovDegree A / (r : ℝ))
    0 ≤ gain_det ∧
    0 ≤ leak_undet ∧
    ((((r - cmModAlphaRank hq hq2 hnorm A) +
      (r - cmModStarAlphaRank hq hq2 hnorm A) : ℕ) : ℝ) / (2 * (r : ℝ))) *
        Real.log (q : ℝ) ≤ share_base ∧
    0 ≤ leak_inertShell ∧
    0 ≤ leak_outOfRange ∧
    0 ≤ slack_arch ∧
    gain_det + leak_undet + share_base + leak_inertShell + leak_outOfRange + slack_arch =
      Real.log H_seed + ∑ t : Fin k, (1 / 2 : ℝ) * Real.log (R_max t * C_max t) := by
  classical
  haveI : Fact q.Prime := ⟨hq⟩
  intro A P_all P_inertShell P_out leak_undet share_base leak_inertShell leak_outOfRange slack_arch
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  have hG_cast := (gaussianIntGramDetNat_cast_eq_re A).1
  have hG_pos : 0 < gaussianIntGramDetNat A :=
    (gaussianIntGramDetNat_cast_eq_re A).2.mpr hpos_end
  have harak :=
    (unfactoredChainEval_gram_and_arakelov_bound hr M₀ g R_max C_max hR_pos hC_pos hcol hrow
      hpos_end).2.2 hH_pos hrows
  have hslack_nn : 0 ≤ slack_arch := by dsimp [slack_arch]; linarith
  have hundet_nn : 0 ≤ leak_undet := by dsimp [leak_undet]; linarith
  have hinert_nn : 0 ≤ leak_inertShell :=
    gramPrimeLogShare_nonneg r A fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le
  have hout_nn : 0 ≤ leak_outOfRange :=
    gramPrimeLogShare_nonneg r A fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le
  -- Mod-(α, ᾱ) lower bound on `share_base`
  have hmodα_dvd :
      q ^ ((r - cmModAlphaRank hq hq2 hnorm A) + (r - cmModStarAlphaRank hq hq2 hnorm A)) ∣
        gaussianIntGramDetNat A :=
    (splitPrime_conjugatePair_reduction_doubling hq hq2 hnorm A hpos_end).1.1
  have hval_q_ge :
      (r - cmModAlphaRank hq hq2 hnorm A) + (r - cmModStarAlphaRank hq hq2 hnorm A) ≤
        padicValNat q (gaussianIntGramDetNat A) :=
    (padicValNat_dvd_iff_le hG_pos.ne').mp hmodα_dvd
  have hshare_base_ge :
      ((((r - cmModAlphaRank hq hq2 hnorm A) +
        (r - cmModStarAlphaRank hq hq2 hnorm A) : ℕ) : ℝ) / (2 * (r : ℝ))) *
          Real.log (q : ℝ) ≤ share_base := by
    dsimp [share_base, gramPrimeLogShare]
    rw [Finset.sum_singleton]
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq.one_lt.le)
    have hcast_le :
        (((r - cmModAlphaRank hq hq2 hnorm A) +
          (r - cmModStarAlphaRank hq hq2 hnorm A) : ℕ) : ℝ) ≤
          (padicValNat q (gaussianIntGramDetNat A) : ℝ) := by
      exact_mod_cast hval_q_ge
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hcast_le (by positivity)) hlogq_nn
  -- Exact prime-factorization partition of `-euclideanArakelovDegree A / r`
  have hdeg_eq_all :
      -euclideanArakelovDegree A / (r : ℝ) = gramPrimeLogShare r A P_all := by
    unfold euclideanArakelovDegree gramPrimeLogShare
    rw [← hG_cast, nat_log_eq_sum_primeFactors_padicValNat hG_pos]
    dsimp [P_all]
    have hneg :
        -(-(1 / 2 : ℝ) * ∑ p ∈ (gaussianIntGramDetNat A).primeFactors,
          (padicValNat p (gaussianIntGramDetNat A) : ℝ) * Real.log (p : ℝ)) =
        (1 / 2 : ℝ) * ∑ p ∈ (gaussianIntGramDetNat A).primeFactors,
          (padicValNat p (gaussianIntGramDetNat A) : ℝ) * Real.log (p : ℝ) := by
      ring
    rw [hneg, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    field_simp [hr_pos.ne']
  -- Split `P_all` into 4 disjoint pieces via `sum_filter_add_sum_filter_not`
  let f : ℕ → ℝ := fun p =>
    ((padicValNat p (gaussianIntGramDetNat A) : ℝ) / (2 * (r : ℝ))) * Real.log (p : ℝ)
  have hsplit1 :
      (∑ p ∈ P_all, f p) =
        (∑ p ∈ P_all.filter (· ∈ S), f p) + (∑ p ∈ P_all.filter (· ∉ S), f p) :=
    (Finset.sum_filter_add_sum_filter_not P_all (· ∈ S) f).symm
  have hsplit2 :
      (∑ p ∈ P_all.filter (· ∉ S), f p) =
        (∑ p ∈ (P_all.filter (· ∉ S)).filter (· = q), f p) +
          (∑ p ∈ (P_all.filter (· ∉ S)).filter (· ≠ q), f p) :=
    (Finset.sum_filter_add_sum_filter_not (P_all.filter (· ∉ S)) (· = q) f).symm
  have hsplit3 :
      (∑ p ∈ (P_all.filter (· ∉ S)).filter (· ≠ q), f p) =
        (∑ p ∈ ((P_all.filter (· ∉ S)).filter (· ≠ q)).filter
            (fun p : ℕ => X < (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) * X), f p) +
          (∑ p ∈ ((P_all.filter (· ∉ S)).filter (· ≠ q)).filter
            (fun p : ℕ => ¬(X < (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) * X)), f p) :=
    (Finset.sum_filter_add_sum_filter_not ((P_all.filter (· ∉ S)).filter (· ≠ q))
      (fun p : ℕ => X < (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) * X) f).symm
  have hbase_filt :
      (P_all.filter (· ∉ S)).filter (· = q) = P_all.filter (· ∈ ({q} : Finset ℕ)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hp, _⟩, rfl⟩; exact ⟨hp, rfl⟩
    · rintro ⟨hp, rfl⟩; exact ⟨⟨hp, hq_not_S⟩, rfl⟩
  have hinert_filt :
      ((P_all.filter (· ∉ S)).filter (· ≠ q)).filter
        (fun p : ℕ => X < (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) * X) = P_inertShell := by
    ext p
    simp only [P_inertShell, Finset.mem_filter]
    tauto
  have hout_filt :
      ((P_all.filter (· ∉ S)).filter (· ≠ q)).filter
        (fun p : ℕ => ¬(X < (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) * X)) = P_out := by
    ext p
    simp only [P_out, Finset.mem_filter]
    tauto
  have hS_eq : (∑ p ∈ P_all.filter (· ∈ S), f p) = gramPrimeLogShare r A S :=
    gramPrimeLogShare_eq_filter_primeFactors A hG_pos hS
  have hq_eq :
      (∑ p ∈ P_all.filter (· ∈ ({q} : Finset ℕ)), f p) =
        gramPrimeLogShare r A ({q} : Finset ℕ) :=
    gramPrimeLogShare_eq_filter_primeFactors A hG_pos (fun p hp => by
      rw [Finset.mem_singleton] at hp; subst hp; exact hq)
  have hsum_four :
      gramPrimeLogShare r A P_all =
        gramPrimeLogShare r A S + share_base + leak_inertShell + leak_outOfRange := by
    change (∑ p ∈ P_all, f p) = _
    rw [hsplit1, hsplit2, hsplit3, hbase_filt, hinert_filt, hout_filt, hS_eq, hq_eq]
    dsimp [share_base, leak_inertShell, leak_outOfRange, gramPrimeLogShare, f]
    ring
  refine ⟨hgain_nn, hundet_nn, hshare_base_ge, hinert_nn, hout_nn, hslack_nn, ?_⟩
  dsimp [leak_undet, slack_arch]
  linarith [hdeg_eq_all, hsum_four]

/-- **Converse Adelic Leak-Tightness Ceiling**:
On any shell where `|(∑_{p ∈ S} d_p log p) - (log q) / 2| ≤ δ` and `∀ t, R_max t * C_max t ≤ q`,
if `gain_det` achieves the `k`-step Dwork shell target `k * (∑_{p ∈ S} d_p log p) - deficit`,
then the sum of all five non-target budget shares (`leak_undet + share_base + leak_inertShell +
leak_outOfRange + slack_arch`) is bounded above by `Real.log H_seed + deficit + k * δ`. -/
theorem adelic_gram_leak_tightness_ceiling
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
      0 < (((((unfactoredChainEval M₀ g).map GaussianInt.toComplex) *
        ((unfactoredChainEval M₀ g).map GaussianInt.toComplex).conjTranspose).det).re))
    {H_seed : ℝ} (hH_pos : 0 < H_seed)
    (hrows : ∀ i : Fin r, (∑ j : Fin (L 0), ‖GaussianInt.toComplex (M₀ i j)‖ ^ 2) ≤ H_seed ^ 2)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {α : GaussianInt} {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2)
    (hnorm : Zsqrtd.norm α = (q : ℤ)) (hq_not_S : q ∉ S)
    (hschur_q : ∀ t : Fin k, R_max t * C_max t ≤ (q : ℝ))
    (X : ℝ) {gain_det deficit δ : ℝ}
    (hgain_nn : 0 ≤ gain_det)
    (hgain_le : gain_det ≤ gramPrimeLogShare r (unfactoredChainEval M₀ g) S)
    (htarget :
      (k : ℝ) * (∑ p ∈ S, dworkSecondGhostSlope p * Real.log (p : ℝ)) - deficit ≤ gain_det)
    (hshell_reg :
      |(∑ p ∈ S, dworkSecondGhostSlope p * Real.log (p : ℝ)) - Real.log (q : ℝ) / 2| ≤ δ) :
    let A := unfactoredChainEval M₀ g
    let P_all := (gaussianIntGramDetNat A).primeFactors
    let P_inertShell :=
      P_all.filter (fun p => p ∉ S ∧ p ≠ q ∧ X < (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) * X)
    let P_out :=
      P_all.filter (fun p => p ∉ S ∧ p ≠ q ∧ ¬(X < (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) * X))
    (gramPrimeLogShare r A S - gain_det) +
      gramPrimeLogShare r A ({q} : Finset ℕ) +
      gramPrimeLogShare r A P_inertShell +
      gramPrimeLogShare r A P_out +
      ((Real.log H_seed + ∑ t : Fin k, (1 / 2 : ℝ) * Real.log (R_max t * C_max t)) -
        (-euclideanArakelovDegree A / (r : ℝ))) ≤
      Real.log H_seed + deficit + (k : ℝ) * δ := by
  intro A P_all P_inertShell P_out
  have hcons :=
    (adelic_gram_sixWay_conservation_identity hr M₀ g R_max C_max hR_pos hC_pos hcol hrow
      hpos_end hH_pos hrows S hS hq hq2 hnorm hq_not_S X hgain_nn hgain_le).2.2.2.2.2.2
  have hschur_sum :
      (∑ t : Fin k, (1 / 2 : ℝ) * Real.log (R_max t * C_max t)) ≤
        (k : ℝ) * (Real.log (q : ℝ) / 2) := by
    calc (∑ t : Fin k, (1 / 2 : ℝ) * Real.log (R_max t * C_max t))
        ≤ ∑ _t : Fin k, (1 / 2 : ℝ) * Real.log (q : ℝ) := by
          refine Finset.sum_le_sum fun t _ => ?_
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (mul_pos (hR_pos t) (hC_pos t)) (hschur_q t)) (by norm_num)
      _ = (k : ℝ) * (Real.log (q : ℝ) / 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hshell_lower :
      Real.log (q : ℝ) / 2 - δ ≤ ∑ p ∈ S, dworkSecondGhostSlope p * Real.log (p : ℝ) := by
    linarith [(abs_le.mp hshell_reg).1]
  have hk_mul :
      (k : ℝ) * (Real.log (q : ℝ) / 2 - δ) ≤
        (k : ℝ) * (∑ p ∈ S, dworkSecondGhostSlope p * Real.log (p : ℝ)) :=
    mul_le_mul_of_nonneg_left hshell_lower (Nat.cast_nonneg k)
  linarith

/-! ## Section 2. Generalized `$Q$-Weighted` & Bilinear Isotropic Hermitian Gram Detection vs. Linear Row Detection -/

/-- Generalized diagonal-weighted Hermitian Gram matrix
`A * diag(w) * Aᴴ : Matrix (Fin r) (Fin r) GaussianInt` (unifying `A * Aᴴ` at `w = 1` with
multi-quadratic CM norm forms `a² + d b²` at `L = 2, w = ![1, d]`). -/
def weightedHermitianGram {r L : ℕ} (w : Fin L → ℕ)
    (A : Matrix (Fin r) (Fin L) GaussianInt) : Matrix (Fin r) (Fin r) GaussianInt :=
  A * Matrix.diagonal (fun l => (w l : GaussianInt)) * A.conjTranspose

/-- Exact natural-number determinant `((weightedHermitianGram w A).det.re).natAbs`. -/
def weightedGramDetNat {r L : ℕ} (w : Fin L → ℕ)
    (A : Matrix (Fin r) (Fin L) GaussianInt) : ℕ :=
  ((weightedHermitianGram w A).det.re).natAbs

theorem weightedHermitianGram_one_eq {r L : ℕ}
    (A : Matrix (Fin r) (Fin L) GaussianInt) :
    weightedHermitianGram (fun _ => 1) A = A * A.conjTranspose ∧
      weightedGramDetNat (fun _ => 1) A = gaussianIntGramDetNat A := by
  have h1 : weightedHermitianGram (fun _ => 1) A = A * A.conjTranspose := by
    unfold weightedHermitianGram
    simp
  exact ⟨h1, by unfold weightedGramDetNat gaussianIntGramDetNat; rw [h1]⟩

private lemma isCoprime_gaussianInt_natCast_pow_of_coprime_norm {p : ℕ} {δ : GaussianInt}
    (hcop : Nat.Coprime p (Zsqrtd.norm δ).natAbs) (m : ℕ) :
    IsCoprime ((p : GaussianInt) ^ m) δ := by
  have hcop_pow : Nat.Coprime (p ^ m) (Zsqrtd.norm δ).natAbs := hcop.pow_left m
  have hgcd : (Nat.gcd (p ^ m) (Zsqrtd.norm δ).natAbs : ℤ) = 1 := by
    exact_mod_cast hcop_pow.gcd_eq_one
  have hbez :
      ((p ^ m : ℕ) : ℤ) * Nat.gcdA (p ^ m) (Zsqrtd.norm δ).natAbs +
        ((Zsqrtd.norm δ).natAbs : ℤ) * Nat.gcdB (p ^ m) (Zsqrtd.norm δ).natAbs = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hgcd]
  have hnorm_nn : (0 : ℤ) ≤ Zsqrtd.norm δ := by
    simp only [Zsqrtd.norm]
    nlinarith [mul_self_nonneg δ.re, mul_self_nonneg δ.im]
  have hnorm_abs : ((Zsqrtd.norm δ).natAbs : ℤ) = Zsqrtd.norm δ :=
    Int.natAbs_of_nonneg hnorm_nn
  rw [hnorm_abs] at hbez
  have hmul_star : (Zsqrtd.norm δ : GaussianInt) = star δ * δ := by
    ext <;> (simp [Zsqrtd.norm, star]; try ring)
  refine ⟨(Nat.gcdA (p ^ m) (Zsqrtd.norm δ).natAbs : GaussianInt),
    (Nat.gcdB (p ^ m) (Zsqrtd.norm δ).natAbs : GaussianInt) * star δ, ?_⟩
  have hcast := congrArg (fun z : ℤ => (z : GaussianInt)) hbez
  push_cast at hcast
  rw [hmul_star] at hcast
  linear_combination hcast

/-- **Weighted Rectangular Gram–Hadamard & Bilinear Isotropic-Gram Local-Detector Master Theorem**:
For any column weight `w : Fin L → ℕ` and any `A : Matrix (Fin r) (Fin L) GaussianInt`:
1. `(weightedHermitianGram w A).det` is a nonnegative rational integer:
   `(weightedHermitianGram w A).det = (weightedGramDetNat w A : GaussianInt)` and
   `0 ≤ (weightedGramDetNat w A : ℝ) ≤ ∏ i : Fin r, ∑ l : Fin L, (w l : ℝ) * ‖(A i l : ℂ)‖ ^ 2`;
2. Whenever `0 < weightedGramDetNat w A` and `1 ≤ r`, for any finite set `S` of primes and local
   `r × r` Gram detectors `U_p, V_p : ℕ → Matrix (Fin r) (Fin r) GaussianInt` coprime in norm to `p`
   satisfying the **bilinear Gram divisibility law**
   `∀ p ∈ S, ∀ i j : Fin r, (p : ℤ[i]) ^ (g_row p i + g_col p j) ∣ ((U_p p) * (weightedHermitianGram w A) * (V_p p)) i j`:
   we have `(∏ p ∈ S, p ^ (∑ i : Fin r, (g_row p i + g_col p i))) ∣ weightedGramDetNat w A` and
   `∑ p ∈ S, ((∑ i : Fin r, ((g_row p i + g_col p i : ℕ) : ℝ)) / (2 * (r : ℝ))) * Real.log p ≤
     (1 / (2 * (r : ℝ))) * Real.log (weightedGramDetNat w A : ℝ)` (**zero factor-of-2 loss**). -/
theorem weighted_isotropicGram_localDetector_master_bound
    {r L : ℕ} (w : Fin L → ℕ) (A : Matrix (Fin r) (Fin L) GaussianInt) :
    ((weightedHermitianGram w A).det = (weightedGramDetNat w A : GaussianInt) ∧
      ((weightedGramDetNat w A : ℕ) : ℝ) ≤
        ∏ i : Fin r, ∑ l : Fin L, (w l : ℝ) * ‖GaussianInt.toComplex (A i l)‖ ^ 2) ∧
    (1 ≤ r → 0 < weightedGramDetNat w A →
      ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
        ∀ (U_p V_p : ℕ → Matrix (Fin r) (Fin r) GaussianInt)
          (g_row g_col : ℕ → Fin r → ℕ),
          (∀ p ∈ S, Nat.Coprime p (Zsqrtd.norm (U_p p).det).natAbs) →
          (∀ p ∈ S, Nat.Coprime p (Zsqrtd.norm (V_p p).det).natAbs) →
          (∀ p ∈ S, ∀ i j : Fin r,
            (p : GaussianInt) ^ (g_row p i + g_col p j) ∣
              ((U_p p) * (weightedHermitianGram w A) * (V_p p)) i j) →
          (∏ p ∈ S, p ^ (∑ i : Fin r, (g_row p i + g_col p i))) ∣ weightedGramDetNat w A ∧
            ∑ p ∈ S,
              ((∑ i : Fin r, ((g_row p i + g_col p i : ℕ) : ℝ)) / (2 * (r : ℝ))) *
                Real.log (p : ℝ) ≤
              (1 / (2 * (r : ℝ))) * Real.log ((weightedGramDetNat w A : ℕ) : ℝ)) := by
  let G : Matrix (Fin r) (Fin r) GaussianInt := weightedHermitianGram w A
  let B_C : Matrix (Fin r) (Fin L) ℂ :=
    Matrix.of fun i l => GaussianInt.toComplex (A i l) * (Real.sqrt (w l : ℝ) : ℂ)
  have hconj_map : ∀ z : GaussianInt,
      GaussianInt.toComplex (star z) = star (GaussianInt.toComplex z) := fun z => by
    simpa only [Complex.star_def] using GaussianInt.toComplex_star z
  have hBB_eq : B_C * B_C.conjTranspose = G.map GaussianInt.toComplex := by
    have hG_unfold :
        G = (Matrix.of fun i l => A i l * (w l : GaussianInt)) * A.conjTranspose := by
      dsimp [G, weightedHermitianGram]
      congr 1
      apply Matrix.ext; intro i l
      simp [Matrix.mul_diagonal]
    rw [hG_unfold]
    apply Matrix.ext; intro i j
    simp only [B_C, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.map_apply, map_sum, map_mul, hconj_map, Complex.star_def]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hsqrt_conj : (starRingEnd ℂ) (Real.sqrt (w l : ℝ) : ℂ) = (Real.sqrt (w l : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    have hsqrt_sq :
        (Real.sqrt (w l : ℝ) : ℂ) * (Real.sqrt (w l : ℝ) : ℂ) = ((w l : ℕ) : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt (Nat.cast_nonneg (w l))
    have hw_map : GaussianInt.toComplex (w l : GaussianInt) = ((w l : ℕ) : ℂ) := by
      simp
    rw [hsqrt_conj, hw_map]
    calc GaussianInt.toComplex (A i l) * ↑(Real.sqrt ↑(w l)) *
          ((starRingEnd ℂ) (GaussianInt.toComplex (A j l)) * ↑(Real.sqrt ↑(w l)))
        = GaussianInt.toComplex (A i l) *
            (↑(Real.sqrt ↑(w l)) * ↑(Real.sqrt ↑(w l))) *
            (starRingEnd ℂ) (GaussianInt.toComplex (A j l)) := by ring
      _ = GaussianInt.toComplex (A i l) * ↑(w l) *
            (starRingEnd ℂ) (GaussianInt.toComplex (A j l)) := by rw [hsqrt_sq]
  have hdet_map : (B_C * B_C.conjTranspose).det = GaussianInt.toComplex G.det := by
    rw [hBB_eq]
    exact (RingHom.map_det GaussianInt.toComplex G).symm
  rcases complex_rectangular_gram_hadamard_bound B_C with ⟨him0, hre_nn, hhad⟩
  have hG_im0 : G.det.im = 0 := by
    have h1 : (GaussianInt.toComplex G.det).im = 0 := by
      rw [← hdet_map, him0]
      exact Complex.ofReal_im _
    rw [← GaussianInt.intCast_im G.det] at h1
    exact_mod_cast h1
  have hG_re_eq : ((B_C * B_C.conjTranspose).det).re = (G.det.re : ℝ) := by
    rw [hdet_map]
    exact (GaussianInt.intCast_re G.det).symm
  have hG_re_nn : (0 : ℤ) ≤ G.det.re := by
    have h1 : (0 : ℝ) ≤ (G.det.re : ℝ) := hG_re_eq ▸ hre_nn
    exact_mod_cast h1
  have hG_det_eq : G.det = (weightedGramDetNat w A : GaussianInt) := by
    have hnat : ((weightedGramDetNat w A : ℕ) : ℤ) = G.det.re :=
      Int.natAbs_of_nonneg hG_re_nn
    ext
    · change G.det.re = ((weightedGramDetNat w A : ℕ) : ℤ)
      exact hnat.symm
    · change G.det.im = 0
      exact hG_im0
  have hhad_w :
      ((weightedGramDetNat w A : ℕ) : ℝ) ≤
        ∏ i : Fin r, ∑ l : Fin L, (w l : ℝ) * ‖GaussianInt.toComplex (A i l)‖ ^ 2 := by
    have hcast : ((weightedGramDetNat w A : ℕ) : ℝ) = ((B_C * B_C.conjTranspose).det).re := by
      rw [hG_re_eq]
      unfold weightedGramDetNat
      have h1 : (((weightedHermitianGram w A).det.re.natAbs : ℕ) : ℤ) = G.det.re :=
        Int.natAbs_of_nonneg hG_re_nn
      rw [← Int.cast_natCast, h1]
    rw [hcast]
    refine hhad.trans_eq ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp [B_C]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg (w l)), mul_comm]
  refine ⟨⟨hG_det_eq, hhad_w⟩, ?_⟩
  intro hr hG_pos S hprimes U_p V_p g_row g_col hcopU hcopV hdvd
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  -- Prime-by-prime divisibility `p ^ (∑_i (g_row p i + g_col p i)) ∣ weightedGramDetNat w A`
  have hp_pow_dvd : ∀ p ∈ S,
      p ^ (∑ i : Fin r, (g_row p i + g_col p i)) ∣ weightedGramDetNat w A := by
    intro p hp
    let E_p : ℕ := ∑ i : Fin r, (g_row p i + g_col p i)
    let M_loc : Matrix (Fin r) (Fin r) GaussianInt := (U_p p) * G * (V_p p)
    have hquot : ∀ i j : Fin r, ∃ q_ij : GaussianInt,
        M_loc i j = (p : GaussianInt) ^ (g_row p i) * q_ij * (p : GaussianInt) ^ (g_col p j) := by
      intro i j
      rcases hdvd p hp i j with ⟨q_ij, hq⟩
      refine ⟨q_ij, ?_⟩
      dsimp [M_loc, G]
      rw [hq, pow_add]
      ring
    choose Q_mat hQ_mat using hquot
    let D_row : Matrix (Fin r) (Fin r) GaussianInt :=
      Matrix.diagonal fun i => (p : GaussianInt) ^ (g_row p i)
    let D_col : Matrix (Fin r) (Fin r) GaussianInt :=
      Matrix.diagonal fun j => (p : GaussianInt) ^ (g_col p j)
    have hfac_loc : M_loc = D_row * (Matrix.of Q_mat) * D_col := by
      apply Matrix.ext; intro i j
      simp only [D_row, D_col, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
      exact hQ_mat i j
    have hdet_loc :
        M_loc.det = (p : GaussianInt) ^ E_p * (Matrix.of Q_mat).det := by
      rw [hfac_loc, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
      calc (p : GaussianInt) ^ (∑ i : Fin r, g_row p i) * (Matrix.of Q_mat).det *
            (p : GaussianInt) ^ (∑ i : Fin r, g_col p i)
          = ((p : GaussianInt) ^ (∑ i : Fin r, g_row p i) *
              (p : GaussianInt) ^ (∑ i : Fin r, g_col p i)) * (Matrix.of Q_mat).det := by ring
        _ = (p : GaussianInt) ^ E_p * (Matrix.of Q_mat).det := by
            dsimp [E_p]; rw [Finset.sum_add_distrib, pow_add]
    have hdet_expand :
        M_loc.det = ((U_p p).det * (V_p p).det) * (weightedGramDetNat w A : GaussianInt) := by
      dsimp [M_loc]
      rw [Matrix.det_mul, Matrix.det_mul, hG_det_eq]
      ring
    have hdvd_uv_G :
        (p : GaussianInt) ^ E_p ∣
          ((U_p p).det * (V_p p).det) * (weightedGramDetNat w A : GaussianInt) :=
      ⟨(Matrix.of Q_mat).det, hdet_expand ▸ hdet_loc⟩
    have hcop_uv_norm :
        Nat.Coprime p (Zsqrtd.norm ((U_p p).det * (V_p p).det)).natAbs := by
      rw [Zsqrtd.norm_mul, Int.natAbs_mul]
      exact (hcopU p hp).mul_right (hcopV p hp)
    have hcop_gi :
        IsCoprime ((p : GaussianInt) ^ E_p) ((U_p p).det * (V_p p).det) :=
      isCoprime_gaussianInt_natCast_pow_of_coprime_norm hcop_uv_norm E_p
    rcases hcop_gi.dvd_of_dvd_mul_left hdvd_uv_G with ⟨z, hz⟩
    have hre_z := congrArg Zsqrtd.re hz
    have hp_re : ((p : GaussianInt) ^ E_p * z).re = ((p ^ E_p : ℕ) : ℤ) * z.re := by
      have hnat_gi : ∀ m : ℕ, ((m : GaussianInt)).re = (m : ℤ) ∧ ((m : GaussianInt)).im = 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => simp [ih.1, ih.2]
      have hp_cast : ((p : GaussianInt) ^ E_p) = ((p ^ E_p : ℕ) : GaussianInt) := by
        norm_cast
      rcases hnat_gi (p ^ E_p) with ⟨hre_p, him_p⟩
      rw [hp_cast, Zsqrtd.re_mul, hre_p, him_p]
      ring
    have hG_re_cast : ((weightedGramDetNat w A : GaussianInt)).re =
        ((weightedGramDetNat w A : ℕ) : ℤ) := rfl
    rw [hp_re, hG_re_cast] at hre_z
    exact Int.natCast_dvd_natCast.mp ⟨z.re, hre_z⟩
  -- Combine distinct primes `p ∈ S` by pairwise coprimality
  have hprod_dvd :
      (∏ p ∈ S, p ^ (∑ i : Fin r, (g_row p i + g_col p i))) ∣ weightedGramDetNat w A := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert q_p S' hnot ih =>
        rw [Finset.prod_insert hnot]
        have hq_prime : Nat.Prime q_p := hprimes q_p (Finset.mem_insert_self q_p S')
        have hS'_primes : ∀ p ∈ S', Nat.Prime p := fun p hp =>
          hprimes p (Finset.mem_insert_of_mem hp)
        have hcop_prod :
            Nat.Coprime (q_p ^ (∑ i : Fin r, (g_row q_p i + g_col q_p i)))
              (∏ p ∈ S', p ^ (∑ i : Fin r, (g_row p i + g_col p i))) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          have hp_prime : Nat.Prime p := hS'_primes p hp
          have hne : q_p ≠ p := fun heq => hnot (heq ▸ hp)
          exact ((hq_prime.coprime_iff_not_dvd.mpr fun hd =>
            hne ((Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hd)).pow_left _).pow_right _
        exact hcop_prod.mul_dvd_of_dvd_of_dvd
          (hp_pow_dvd q_p (Finset.mem_insert_self q_p S'))
          (ih hS'_primes (fun p hp => hcopU p (Finset.mem_insert_of_mem hp))
            (fun p hp => hcopV p (Finset.mem_insert_of_mem hp))
            (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
            (fun p hp => hp_pow_dvd p (Finset.mem_insert_of_mem hp)))
  refine ⟨hprod_dvd, ?_⟩
  have hprod_pos :
      0 < ∏ p ∈ S, p ^ (∑ i : Fin r, (g_row p i + g_col p i)) :=
    Finset.prod_pos fun p hp => pow_pos (hprimes p hp).pos _
  have hprod_le :
      ((∏ p ∈ S, p ^ (∑ i : Fin r, (g_row p i + g_col p i)) : ℕ) : ℝ) ≤
        (weightedGramDetNat w A : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hG_pos hprod_dvd
  have hlog_le := Real.log_le_log (by exact_mod_cast hprod_pos) hprod_le
  rw [Nat.cast_prod, Real.log_prod] at hlog_le
  · have hsum_log :
        (∑ p ∈ S, Real.log (((p ^ ∑ i : Fin r, (g_row p i + g_col p i) : ℕ) : ℝ))) =
          ∑ p ∈ S, ((∑ i : Fin r, ((g_row p i + g_col p i : ℕ) : ℝ))) * Real.log (p : ℝ) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      rfl
    rw [hsum_log] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ))
    rw [Finset.sum_div] at hdiv
    have hlhs_eq :
        (∑ p ∈ S,
          ((∑ i : Fin r, ((g_row p i + g_col p i : ℕ) : ℝ)) / (2 * (r : ℝ))) * Real.log (p : ℝ)) =
        (∑ p ∈ S,
          ((∑ i : Fin r, ((g_row p i + g_col p i : ℕ) : ℝ)) * Real.log (p : ℝ)) / (2 * (r : ℝ))) :=
      Finset.sum_congr rfl fun p _ => by ring
    have hrhs_eq :
        Real.log ((weightedGramDetNat w A : ℕ) : ℝ) / (2 * (r : ℝ)) =
          (1 / (2 * (r : ℝ))) * Real.log ((weightedGramDetNat w A : ℕ) : ℝ) := by
      ring
    linarith
  · intro p hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (hprimes p hp).ne_zero)

/-- **Canonical Linear-to-Isotropic Subsumption**:
Every two-sided linear row detector `(L_p, R_p, e)` on a rectangular matrix
`A : Matrix (Fin r) (Fin L) GaussianInt` (with arbitrary non-uniform row exponents `e : Fin r → ℕ`)
canonically induces a bilinear Isotropic-Gram detector `(U_p := L_p, V_p := L_pᴴ, g_row := e, g_col := e)`
on `A * Aᴴ = weightedHermitianGram 1 A` achieving double exponent `e i + e i = 2 * e i` (preserving
`((2 * ∑_i e i) / (2 * r)) * log p = ((∑_i e i) / r) * log p` with zero loss). -/
theorem linearRowDetector_induces_isotropicGramDetector
    {r L p : ℕ} (A : Matrix (Fin r) (Fin L) GaussianInt)
    (L_p : Matrix (Fin r) (Fin r) GaussianInt)
    (R_p : Matrix (Fin L) (Fin L) GaussianInt)
    (e : Fin r → ℕ)
    (hcopL : Nat.Coprime p (Zsqrtd.norm L_p.det).natAbs)
    (hcopR : Nat.Coprime p (Zsqrtd.norm R_p.det).natAbs)
    (hdvd : ∀ (i : Fin r) (l : Fin L), (p : GaussianInt) ^ (e i) ∣ (L_p * A * R_p) i l) :
    Nat.Coprime p (Zsqrtd.norm L_p.det).natAbs ∧
      Nat.Coprime p (Zsqrtd.norm (L_p.conjTranspose).det).natAbs ∧
      ∀ i j : Fin r,
        (p : GaussianInt) ^ (e i + e j) ∣
          (L_p * (weightedHermitianGram (fun _ => 1) A) * L_p.conjTranspose) i j := by
  have hcopL_conj : Nat.Coprime p (Zsqrtd.norm (L_p.conjTranspose).det).natAbs := by
    rw [Matrix.det_conjTranspose]
    have hnorm_star : ∀ z : GaussianInt, Zsqrtd.norm (star z) = Zsqrtd.norm z := fun z => by
      simp [Zsqrtd.norm, star]
    rw [hnorm_star]
    exact hcopL
  -- Eliminate `R_p` via `R_p * R_p.adjugate = R_p.det • 1`
  have hdvd_LA : ∀ (i : Fin r) (l : Fin L), (p : GaussianInt) ^ (e i) ∣ (L_p * A) i l := by
    intro i l
    have hadj : (L_p * A * R_p) * R_p.adjugate = R_p.det • (L_p * A) := by
      rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    have hent := congrArg (fun M => M i l) hadj
    dsimp only at hent
    rw [Matrix.smul_apply, smul_eq_mul] at hent
    have hdvd_sum : (p : GaussianInt) ^ (e i) ∣ R_p.det * (L_p * A) i l := by
      rw [← hent, Matrix.mul_apply]
      exact Finset.dvd_sum fun m _ => dvd_mul_of_dvd_left (hdvd i m) _
    exact (isCoprime_gaussianInt_natCast_pow_of_coprime_norm hcopR (e i)).dvd_of_dvd_mul_left
      hdvd_sum
  refine ⟨hcopL, hcopL_conj, ?_⟩
  intro i j
  rw [(weightedHermitianGram_one_eq A).1]
  have hrew :
      L_p * (A * A.conjTranspose) * L_p.conjTranspose =
        (L_p * A) * (L_p * A).conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hrew, Matrix.mul_apply, pow_add]
  refine Finset.dvd_sum fun l _ => ?_
  simp only [Matrix.conjTranspose_apply]
  have hstar_dvd : (p : GaussianInt) ^ (e j) ∣ star ((L_p * A) j l) := by
    rcases hdvd_LA j l with ⟨q_jl, hq_jl⟩
    refine ⟨star q_jl, ?_⟩
    rw [hq_jl]
    have hmul_s : ∀ x y : GaussianInt, star (x * y) = star x * star y := fun x y => by
      ext <;> (simp [star]; try ring)
    have hp_s : ∀ n : ℕ, star ((p : GaussianInt) ^ n) = (p : GaussianInt) ^ n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [pow_succ, hmul_s, ih]
          have hp0 : star (p : GaussianInt) = (p : GaussianInt) := by ext <;> simp [star]
          rw [hp0]
    rw [hmul_s, hp_s]
  exact mul_dvd_mul (hdvd_LA i l) hstar_dvd

/-- **Strict Separation of Isotropic Gram Detection Over Linear Row & Mod-`α` Row Detection
at `p = 13` (`A₁₃ = [2, 3]`) and `q = 5` (`A₅ = [1, 2]`, `α₅ = 2 + i`)**:
1. On `A₁₃ = ![![2, 3]] : Matrix (Fin 1) (Fin 2) GaussianInt`:
   - **No** coprime two-sided linear detector `(L₁₃, R₁₃)` extracts even a single chiral factor
     `π₁₃ = 2 + 3i` (nor `(13 : ℤ[i])`) across the row `(L₁₃ * A₁₃ * R₁₃) 0`;
   - **Yet** Isotropic Gram Detection (`U = V = 1`) achieves `(13 : ℤ[i]) ^ 1 ∣ (A₁₃ * A₁₃ᴴ) 0 0`
     with exact Arakelov saturation `(1 / 2) * Real.log 13 = -euclideanArakelovDegree A₁₃`.
2. On `A₅ = ![![1, 2]] : Matrix (Fin 1) (Fin 2) GaussianInt` at `α₅ = 2 + i` (`q = 5`):
   - **No** coprime linear detector `(L₅, R₅)` extracts `2 + i`, and the mod-`α₅` codimension
     rank drop `1 - cmModAlphaRank ... A₅` is **`0`**;
   - **Yet** Isotropic Gram Detection (`U = V = 1`) achieves `(5 : ℤ[i]) ^ 1 ∣ (A₅ * A₅ᴴ) 0 0`
     with exact Arakelov saturation `(1 / 2) * Real.log 5 = -euclideanArakelovDegree A₅`. -/
theorem isotropicGram_strictly_stronger_at_13_and_5 :
    let A₁₃ : Matrix (Fin 1) (Fin 2) GaussianInt :=
      Matrix.of fun _ l => if l.val = 0 then 2 else 3
    let A₅ : Matrix (Fin 1) (Fin 2) GaussianInt :=
      Matrix.of fun _ l => if l.val = 0 then 1 else 2
    let hp5 : Nat.Prime 5 := by decide
    let h5_ne2 : (5 : ℕ) ≠ 2 := by decide
    let hα5 : Zsqrtd.norm (⟨2, 1⟩ : GaussianInt) = (5 : ℤ) := by decide
    ((∀ (L₁₃ : Matrix (Fin 1) (Fin 1) GaussianInt)
        (R₁₃ : Matrix (Fin 2) (Fin 2) GaussianInt),
        Nat.Coprime 13 (Zsqrtd.norm L₁₃.det).natAbs →
        Nat.Coprime 13 (Zsqrtd.norm R₁₃.det).natAbs →
        ¬(∀ l : Fin 2, (⟨2, 3⟩ : GaussianInt) ∣ (L₁₃ * A₁₃ * R₁₃) 0 l)) ∧
      (13 : GaussianInt) ^ 1 ∣ (A₁₃ * A₁₃.conjTranspose) 0 0 ∧
      gaussianIntGramDetNat A₁₃ = 13 ∧
      (1 / 2 : ℝ) * Real.log 13 = -euclideanArakelovDegree A₁₃) ∧
    ((∀ (L₅ : Matrix (Fin 1) (Fin 1) GaussianInt)
        (R₅ : Matrix (Fin 2) (Fin 2) GaussianInt),
        Nat.Coprime 5 (Zsqrtd.norm L₅.det).natAbs →
        Nat.Coprime 5 (Zsqrtd.norm R₅.det).natAbs →
        ¬(∀ l : Fin 2, (⟨2, 1⟩ : GaussianInt) ∣ (L₅ * A₅ * R₅) 0 l)) ∧
      1 - cmModAlphaRank hp5 h5_ne2 hα5 A₅ = 0 ∧
      (5 : GaussianInt) ^ 1 ∣ (A₅ * A₅.conjTranspose) 0 0 ∧
      gaussianIntGramDetNat A₅ = 5 ∧
      (1 / 2 : ℝ) * Real.log 5 = -euclideanArakelovDegree A₅) := by
  intro A₁₃ A₅ hp5 h5_ne2 hα5
  have hno13 :
      ∀ (L₁₃ : Matrix (Fin 1) (Fin 1) GaussianInt)
        (R₁₃ : Matrix (Fin 2) (Fin 2) GaussianInt),
        Nat.Coprime 13 (Zsqrtd.norm L₁₃.det).natAbs →
        Nat.Coprime 13 (Zsqrtd.norm R₁₃.det).natAbs →
        ¬(∀ l : Fin 2, (⟨2, 3⟩ : GaussianInt) ∣ (L₁₃ * A₁₃ * R₁₃) 0 l) := by
    intro L₁₃ R₁₃ hL hR hall
    have hadj : (L₁₃ * A₁₃ * R₁₃) * R₁₃.adjugate = R₁₃.det • (L₁₃ * A₁₃) := by
      rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    have hdvd_col : ∀ l : Fin 2, (⟨2, 3⟩ : GaussianInt) ∣ R₁₃.det * (L₁₃ * A₁₃) 0 l := by
      intro l
      have hent := congrArg (fun M => M 0 l) hadj
      dsimp only at hent
      rw [Matrix.smul_apply, smul_eq_mul] at hent
      rw [← hent, Matrix.mul_apply]
      exact Finset.dvd_sum fun m _ => dvd_mul_of_dvd_left (hall m) _
    have hdiff : R₁₃.det * (L₁₃ * A₁₃) 0 1 - R₁₃.det * (L₁₃ * A₁₃) 0 0 = R₁₃.det * L₁₃.det := by
      simp only [A₁₃, Matrix.mul_apply, Fin.sum_univ_one, Matrix.det_fin_one, Matrix.of_apply]
      change R₁₃.det * (L₁₃ 0 0 * 3) - R₁₃.det * (L₁₃ 0 0 * 2) = R₁₃.det * L₁₃ 0 0
      ring
    rcases (hdiff ▸ dvd_sub (hdvd_col 1) (hdvd_col 0)) with ⟨z, hz⟩
    have h13 : 13 ∣ (Zsqrtd.norm R₁₃.det).natAbs * (Zsqrtd.norm L₁₃.det).natAbs := by
      refine ⟨(Zsqrtd.norm z).natAbs, ?_⟩
      have h1 := congrArg (fun w => (Zsqrtd.norm w).natAbs) hz
      have hn : (Zsqrtd.norm (⟨2, 3⟩ : GaussianInt)).natAbs = 13 := by decide
      simpa only [Zsqrtd.norm_mul, Int.natAbs_mul, hn] using h1
    have h1 : 13 ∣ 1 := by
      rw [← (hR.mul_right hL).gcd_eq_one]
      exact Nat.dvd_gcd (dvd_refl 13) h13
    exact absurd h1 (by decide)
  have hno5 :
      ∀ (L₅ : Matrix (Fin 1) (Fin 1) GaussianInt)
        (R₅ : Matrix (Fin 2) (Fin 2) GaussianInt),
        Nat.Coprime 5 (Zsqrtd.norm L₅.det).natAbs →
        Nat.Coprime 5 (Zsqrtd.norm R₅.det).natAbs →
        ¬(∀ l : Fin 2, (⟨2, 1⟩ : GaussianInt) ∣ (L₅ * A₅ * R₅) 0 l) := by
    intro L₅ R₅ hL hR hall
    have hadj : (L₅ * A₅ * R₅) * R₅.adjugate = R₅.det • (L₅ * A₅) := by
      rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    have hdvd_col : ∀ l : Fin 2, (⟨2, 1⟩ : GaussianInt) ∣ R₅.det * (L₅ * A₅) 0 l := by
      intro l
      have hent := congrArg (fun M => M 0 l) hadj
      dsimp only at hent
      rw [Matrix.smul_apply, smul_eq_mul] at hent
      rw [← hent, Matrix.mul_apply]
      exact Finset.dvd_sum fun m _ => dvd_mul_of_dvd_left (hall m) _
    have hdiff : R₅.det * (L₅ * A₅) 0 1 - R₅.det * (L₅ * A₅) 0 0 = R₅.det * L₅.det := by
      simp only [A₅, Matrix.mul_apply, Fin.sum_univ_one, Matrix.det_fin_one, Matrix.of_apply]
      change R₅.det * (L₅ 0 0 * 2) - R₅.det * (L₅ 0 0 * 1) = R₅.det * L₅ 0 0
      ring
    rcases (hdiff ▸ dvd_sub (hdvd_col 1) (hdvd_col 0)) with ⟨z, hz⟩
    have h5 : 5 ∣ (Zsqrtd.norm R₅.det).natAbs * (Zsqrtd.norm L₅.det).natAbs := by
      refine ⟨(Zsqrtd.norm z).natAbs, ?_⟩
      have h1 := congrArg (fun w => (Zsqrtd.norm w).natAbs) hz
      have hn : (Zsqrtd.norm (⟨2, 1⟩ : GaussianInt)).natAbs = 5 := by decide
      simpa only [Zsqrtd.norm_mul, Int.natAbs_mul, hn] using h1
    have h1 : 5 ∣ 1 := by
      rw [← (hR.mul_right hL).gcd_eq_one]
      exact Nat.dvd_gcd (dvd_refl 5) h5
    exact absurd h1 (by decide)
  have hAA13 : (A₁₃ * A₁₃.conjTranspose) 0 0 = (13 : GaussianInt) := by
    ext <;> simp [A₁₃, Matrix.mul_apply, Fin.sum_univ_two, star]
  have hG13 : gaussianIntGramDetNat A₁₃ = 13 := by
    unfold gaussianIntGramDetNat
    rw [Matrix.det_fin_one, hAA13]
    decide
  have hdeg13 : (1 / 2 : ℝ) * Real.log 13 = -euclideanArakelovDegree A₁₃ := by
    unfold euclideanArakelovDegree
    rw [← (gaussianIntGramDetNat_cast_eq_re A₁₃).1, hG13]
    norm_num
  have hAA5 : (A₅ * A₅.conjTranspose) 0 0 = (5 : GaussianInt) := by
    ext <;> simp [A₅, Matrix.mul_apply, Fin.sum_univ_two, star]
  have hG5 : gaussianIntGramDetNat A₅ = 5 := by
    unfold gaussianIntGramDetNat
    rw [Matrix.det_fin_one, hAA5]
    decide
  have hdeg5 : (1 / 2 : ℝ) * Real.log 5 = -euclideanArakelovDegree A₅ := by
    unfold euclideanArakelovDegree
    rw [← (gaussianIntGramDetNat_cast_eq_re A₅).1, hG5]
    norm_num
  have hrank5 : 1 - cmModAlphaRank hp5 h5_ne2 hα5 A₅ = 0 := by
    by_contra hne0
    have hpos5 :
        0 < ((((A₅.map GaussianInt.toComplex) *
          (A₅.map GaussianInt.toComplex).conjTranspose).det).re) :=
      (gaussianIntGramDetNat_cast_eq_re A₅).2.mp (by rw [hG5]; decide)
    have hdoub :=
      (splitPrime_conjugatePair_reduction_doubling hp5 h5_ne2 hα5 A₅ hpos5).2.2
    have hreal5 : A₅.map (starRingEnd GaussianInt) = A₅ := by
      apply Matrix.ext; intro i l
      have h2_star : (starRingEnd GaussianInt) 2 = 2 := by
        rw [show (2 : GaussianInt) = 1 + 1 from rfl, map_add, map_one]
      fin_cases i
      fin_cases l <;> simp [A₅, h2_star]
    have hdvd25 := (hdoub hreal5).1
    rw [hG5] at hdvd25
    have hge1 : 1 ≤ 1 - cmModAlphaRank hp5 h5_ne2 hα5 A₅ := Nat.pos_of_ne_zero hne0
    have h25_dvd : 5 ^ 2 ∣ 5 :=
      dvd_trans (Nat.pow_dvd_pow 5 (by omega : 2 ≤ 2 * (1 - cmModAlphaRank hp5 h5_ne2 hα5 A₅)))
        hdvd25
    exact absurd h25_dvd (by decide)
  exact ⟨⟨hno13, by rw [hAA13, pow_one], hG13, hdeg13⟩,
    ⟨hno5, hrank5, by rw [hAA5, pow_one], hG5, hdeg5⟩⟩

/-! ## Section 3. Universal Multi-CM Quadratic Norm-Cone Inert-Prime Exclusion (`a² + d b²`) & Disjoint `r × 2r` Norm-Shell Matrices -/

/-- **Universal Multi-CM Quadratic Norm-Cone Inert-Prime Exclusion**:
For every positive discriminant parameter `d : ℕ` (`1 ≤ d`), every prime `p : ℕ` that is inert
for `-d` (`∀ t : ZMod p, t ^ 2 ≠ -(d : ZMod p)`), and every coprime integer pair `a b : ℤ`
(`Nat.Coprime a.natAbs b.natAbs`), `¬((p : ℤ) ∣ a ^ 2 + (d : ℤ) * b ^ 2)`. -/
theorem multiCM_primitive_norm_inert_prime_exclusion
    {d p : ℕ} (hp : Nat.Prime p)
    (hinert : ∀ t : ZMod p, t ^ 2 ≠ -(d : ZMod p))
    {a b : ℤ} (hcop : Nat.Coprime a.natAbs b.natAbs) :
    ¬((p : ℤ) ∣ a ^ 2 + (d : ℤ) * b ^ 2) := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro hdvd
  have hmod0 : ((a ^ 2 + (d : ℤ) * b ^ 2 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  push_cast at hmod0
  by_cases hb0 : (b : ZMod p) = 0
  · have ha2 : (a : ZMod p) ^ 2 = 0 := by
      rw [hb0] at hmod0
      simpa using hmod0
    have ha0 : (a : ZMod p) = 0 := eq_zero_of_pow_eq_zero ha2
    have hp_b : p ∣ b.natAbs :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0)
    have hp_a : p ∣ a.natAbs :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0)
    have hp_one : p ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hp_a hp_b
    exact hp.not_dvd_one hp_one
  · let t : ZMod p := (a : ZMod p) * (b : ZMod p)⁻¹
    have ht_sq : t ^ 2 = -(d : ZMod p) := by
      dsimp [t]
      rw [mul_pow, inv_pow]
      have hb2_ne : (b : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hb0
      have ha_eq : (a : ZMod p) ^ 2 = -(d : ZMod p) * (b : ZMod p) ^ 2 := by
        linear_combination hmod0
      rw [ha_eq, mul_assoc, mul_inv_cancel₀ hb2_ne, mul_one]
    exact hinert t ht_sq

/-- **Lemniscatic CM (`d = 1`, `ℤ[i]`, `j = 1728`) Inert-Prime (`p ≡ 3 mod 4`) Norm Immunity**:
No prime `p ≡ 3 (mod 4)` ever divides `a² + b²` for coprime integers `(a, b)`, and `4 ∤ (a² + b²)`. -/
theorem gaussianCM_primitive_sumSq_no_inert_and_no_four
    {a b : ℤ} (hcop : Nat.Coprime a.natAbs b.natAbs) :
    (∀ {p : ℕ}, Nat.Prime p → p % 4 = 3 → ¬((p : ℤ) ∣ a ^ 2 + b ^ 2)) ∧
      ¬((4 : ℤ) ∣ a ^ 2 + b ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro p hp hmod3
    haveI : Fact p.Prime := ⟨hp⟩
    have hinert : ∀ t : ZMod p, t ^ 2 ≠ -((1 : ℕ) : ZMod p) := by
      intro t ht
      have hsq : IsSquare (-1 : ZMod p) := ⟨t, by simpa [sq] using ht.symm⟩
      exact (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq hmod3
    have h1 := multiCM_primitive_norm_inert_prime_exclusion (d := 1) hp hinert hcop
    simpa using h1
  · intro hdvd4
    -- Modulo 4, squares lie in `{0, 1}`; `a^2 + b^2 ≡ 0 (mod 4)` forces both `a, b` even
    have ha_mod : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
      have h := Int.emod_nonneg a (by decide : (4 : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos a (by decide : (0 : ℤ) < 4)
      have hsq : a ^ 2 % 4 = (a % 4) ^ 2 % 4 := by
        rw [sq, Int.mul_emod, ← sq]
      rw [hsq]
      generalize a % 4 = r at h hlt
      interval_cases r <;> decide
    have hb_mod : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
      have h := Int.emod_nonneg b (by decide : (4 : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos b (by decide : (0 : ℤ) < 4)
      have hsq : b ^ 2 % 4 = (b % 4) ^ 2 % 4 := by
        rw [sq, Int.mul_emod, ← sq]
      rw [hsq]
      generalize b % 4 = r at h hlt
      interval_cases r <;> decide
    have hsum0 : (a ^ 2 + b ^ 2) % 4 = 0 := Int.emod_eq_zero_of_dvd hdvd4
    have hadd_mod : (a ^ 2 + b ^ 2) % 4 = (a ^ 2 % 4 + b ^ 2 % 4) % 4 := Int.add_emod _ _ 4
    have hboth0 : a ^ 2 % 4 = 0 ∧ b ^ 2 % 4 = 0 := by
      rcases ha_mod with ha0 | ha1 <;> rcases hb_mod with hb0 | hb1 <;> omega
    have h2a : 2 ∣ a.natAbs := by
      have h4a : (4 : ℤ) ∣ a ^ 2 := Int.dvd_of_emod_eq_zero hboth0.1
      have h4n : 4 ∣ a.natAbs ^ 2 := by
        have : ((a.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 := by simp
        exact Int.natCast_dvd_natCast.mp (this.symm ▸ h4a)
      exact (by decide : Nat.Prime 2).dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 4) h4n)
    have h2b : 2 ∣ b.natAbs := by
      have h4b : (4 : ℤ) ∣ b ^ 2 := Int.dvd_of_emod_eq_zero hboth0.2
      have h4n : 4 ∣ b.natAbs ^ 2 := by
        have : ((b.natAbs ^ 2 : ℕ) : ℤ) = b ^ 2 := by simp
        exact Int.natCast_dvd_natCast.mp (this.symm ▸ h4b)
      exact (by decide : Nat.Prime 2).dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 4) h4n)
    have h2_1 : 2 ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd h2a h2b
    exact absurd h2_1 (by decide)

/-- Disjoint `r × (r * 2)` primitive Gaussian norm-shell row matrix placing `(a i, b i)` in
row `i`'s dedicated two-column CM block `(i, 0), (i, 1)` via `finProdFinEquiv`. -/
def cmDisjointTwoColMatrix {r : ℕ} (a b : Fin r → ℤ) :
    Matrix (Fin r) (Fin (r * 2)) GaussianInt :=
  Matrix.of fun i l =>
    let p := finProdFinEquiv.symm l
    if p.1 = i then
      if p.2.val = 0 then (a i : GaussianInt) else (b i : GaussianInt)
    else 0

/-- **Zero-Inert-Leak & Zero-Large-Prime-Leak Theorem for `cmDisjointTwoColMatrix`**:
For any `r` nonzero coprime integer pairs `(a i, b i)` with `a i ^ 2 + b i ^ 2 ≤ B`:
1. `cmDisjointTwoColMatrix a b * (cmDisjointTwoColMatrix a b)ᴴ =
   Matrix.diagonal (fun i => ((a i ^ 2 + b i ^ 2 : ℤ) : GaussianInt))`;
2. `gaussianIntGramDetNat (cmDisjointTwoColMatrix a b) = ∏ i : Fin r, (a i ^ 2 + b i ^ 2).natAbs > 0`;
3. **Exact Zero Inert-Prime Leak**: `padicValNat p G = 0` for **every** prime `p ≡ 3 (mod 4)`;
4. **Exact Zero Large-Prime Leak**: `padicValNat p G = 0` for **every** prime `p > B`;
5. **Bounded `2`-Adic Valuation**: `padicValNat 2 G ≤ r`. -/
theorem cmDisjointTwoColMatrix_zero_inert_and_large_leaks
    {r B : ℕ} (a b : Fin r → ℤ)
    (hne : ∀ i : Fin r, a i ≠ 0 ∨ b i ≠ 0)
    (hcop : ∀ i : Fin r, Nat.Coprime (a i).natAbs (b i).natAbs)
    (hbound : ∀ i : Fin r, a i ^ 2 + b i ^ 2 ≤ (B : ℤ)) :
    let A := cmDisjointTwoColMatrix a b
    let G := gaussianIntGramDetNat A
    A * A.conjTranspose =
        Matrix.diagonal (fun i : Fin r => ((a i ^ 2 + b i ^ 2 : ℤ) : GaussianInt)) ∧
      G = (∏ i : Fin r, (a i ^ 2 + b i ^ 2).natAbs) ∧
      0 < G ∧
      (∀ {p : ℕ}, Nat.Prime p → p % 4 = 3 → padicValNat p G = 0) ∧
      (∀ {p : ℕ}, Nat.Prime p → B < p → padicValNat p G = 0) ∧
      padicValNat 2 G ≤ r := by
  intro A G
  have hpos_i : ∀ i : Fin r, (0 : ℤ) < a i ^ 2 + b i ^ 2 := by
    intro i
    rcases hne i with ha | hb
    · have : 0 < a i ^ 2 := sq_pos_of_ne_zero ha
      nlinarith [sq_nonneg (b i)]
    · have : 0 < b i ^ 2 := sq_pos_of_ne_zero hb
      nlinarith [sq_nonneg (a i)]
  have hpos_nat : ∀ i : Fin r, 0 < (a i ^ 2 + b i ^ 2).natAbs := fun i =>
    Int.natAbs_pos.mpr (hpos_i i).ne'
  have hgram :
      A * A.conjTranspose =
        Matrix.diagonal (fun i : Fin r => ((a i ^ 2 + b i ^ 2 : ℤ) : GaussianInt)) := by
    apply Matrix.ext; intro i j
    simp only [A, cmDisjointTwoColMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.diagonal_apply]
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Fin.sum_univ_two]
        have h0 : (0 : Fin 2).val = 0 := rfl
        have h1 : (1 : Fin 2).val = 1 := rfl
        rw [h0, h1]
        simp only [↓reduceIte, one_ne_zero]
        ext <;> simp [star, sq]
      · intro k _ hk
        simp [hk]
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hki : k = i
      · subst hki
        have hne_kj : k ≠ j := hij
        simp [hne_kj]
      · simp [hki]
  have hG_eq : G = ∏ i : Fin r, (a i ^ 2 + b i ^ 2).natAbs := by
    dsimp [G]
    unfold gaussianIntGramDetNat
    rw [hgram, Matrix.det_diagonal]
    have hprod_int :
        (∏ i : Fin r, ((a i ^ 2 + b i ^ 2 : ℤ) : GaussianInt)) =
          ((∏ i : Fin r, (a i ^ 2 + b i ^ 2) : ℤ) : GaussianInt) := by
      norm_cast
    rw [hprod_int]
    have hre : (((∏ i : Fin r, (a i ^ 2 + b i ^ 2) : ℤ) : GaussianInt)).re =
        ∏ i : Fin r, (a i ^ 2 + b i ^ 2) := rfl
    rw [hre]
    clear * - hpos_i
    induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
    | empty => simp
    | @insert i s hnot ih =>
        rw [Finset.prod_insert hnot, Finset.prod_insert hnot, Int.natAbs_mul, ih]
  have hG_pos : 0 < G := by
    rw [hG_eq]
    exact Finset.prod_pos fun i _ => hpos_nat i
  refine ⟨hgram, hG_eq, hG_pos, ?_, ?_, ?_⟩
  · -- Zero inert-prime leak
    intro p hp hmod3
    apply padicValNat.eq_zero_of_not_dvd
    rw [hG_eq]
    intro hdvd_prod
    haveI : Fact p.Prime := ⟨hp⟩
    rcases Prime.exists_mem_finset_dvd hp.prime hdvd_prod with ⟨i, _, hi_dvd⟩
    have hdvd_Z : (p : ℤ) ∣ a i ^ 2 + b i ^ 2 := by
      have h1 : ((a i ^ 2 + b i ^ 2).natAbs : ℤ) = a i ^ 2 + b i ^ 2 :=
        Int.natAbs_of_nonneg (hpos_i i).le
      rw [← h1]
      exact Int.natCast_dvd_natCast.mpr hi_dvd
    exact (gaussianCM_primitive_sumSq_no_inert_and_no_four (hcop i)).1 hp hmod3 hdvd_Z
  · -- Zero large-prime leak
    intro p hp hBp
    apply padicValNat.eq_zero_of_not_dvd
    rw [hG_eq]
    intro hdvd_prod
    rcases Prime.exists_mem_finset_dvd hp.prime hdvd_prod with ⟨i, _, hi_dvd⟩
    have hle_B : (a i ^ 2 + b i ^ 2).natAbs ≤ B := by
      have h1 : ((a i ^ 2 + b i ^ 2).natAbs : ℤ) ≤ (B : ℤ) := by
        rw [Int.natAbs_of_nonneg (hpos_i i).le]
        exact hbound i
      exact_mod_cast h1
    have hp_le : p ≤ (a i ^ 2 + b i ^ 2).natAbs :=
      Nat.le_of_dvd (hpos_nat i) hi_dvd
    omega
  · -- Bounded `2`-adic valuation `v_2(G) ≤ r`
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    rw [hG_eq]
    have hv_prod :
        padicValNat 2 (∏ i : Fin r, (a i ^ 2 + b i ^ 2).natAbs) =
          ∑ i : Fin r, padicValNat 2 (a i ^ 2 + b i ^ 2).natAbs := by
      clear * - hpos_nat
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simp
      | @insert i s hnot ih =>
          rw [Finset.prod_insert hnot, Finset.sum_insert hnot]
          have hprod_ne : (∏ j ∈ s, (a j ^ 2 + b j ^ 2).natAbs) ≠ 0 :=
            (Finset.prod_pos fun j _ => hpos_nat j).ne'
          rw [padicValNat.mul (hpos_nat i).ne' hprod_ne, ih]
    rw [hv_prod]
    calc (∑ i : Fin r, padicValNat 2 (a i ^ 2 + b i ^ 2).natAbs)
        ≤ ∑ _i : Fin r, 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_contra hgt1
          have hge2 : 2 ≤ padicValNat 2 (a i ^ 2 + b i ^ 2).natAbs := by omega
          have h4_dvd_nat : 4 ∣ (a i ^ 2 + b i ^ 2).natAbs :=
            dvd_trans (show 4 ∣ 2 ^ padicValNat 2 (a i ^ 2 + b i ^ 2).natAbs from
              by simpa using Nat.pow_dvd_pow 2 hge2) pow_padicValNat_dvd
          have h4_dvd_Z : (4 : ℤ) ∣ a i ^ 2 + b i ^ 2 := by
            rw [← Int.natAbs_of_nonneg (hpos_i i).le]
            exact Int.natCast_dvd_natCast.mpr h4_dvd_nat
          exact (gaussianCM_primitive_sumSq_no_inert_and_no_four (hcop i)).2 h4_dvd_Z
      _ = r := by simp

/-- **Sharp `4`-Column Lagrange Inert-Leak Counterexample**:
Unlike `2`-column CM norm blocks (`v_p = 0` for all `p % 4 = 3`), the primitive `1 × 4` integer row
`A₄ = ![![1, 1, 1, 2]]` has `gaussianIntGramDetNat A₄ = 7` (`7 % 4 = 3`, `padicValNat 7 G = 1 > 0`). -/
theorem fourCol_primitive_inert_leak_at_seven :
    let A₄ : Matrix (Fin 1) (Fin 4) GaussianInt :=
      Matrix.of fun _ l => if l.val < 3 then 1 else 2
    A₄ 0 0 = 1 ∧
      gaussianIntGramDetNat A₄ = 7 ∧
      7 % 4 = 3 ∧
      padicValNat 7 (gaussianIntGramDetNat A₄) = 1 := by
  intro A₄
  have hAA : (A₄ * A₄.conjTranspose) 0 0 = (7 : GaussianInt) := by
    ext <;> simp [A₄, Matrix.mul_apply, Fin.sum_univ_succ, star]
  have hG : gaussianIntGramDetNat A₄ = 7 := by
    unfold gaussianIntGramDetNat
    rw [Matrix.det_fin_one, hAA]
    decide
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨rfl, hG, by decide, ?_⟩
  rw [hG]
  exact padicValNat.self (by decide)

/-! ## Section 4. Universal Growing-Rank Theorem (`r = Ω(X^(1/2 + ε))`) Ruling Out Bounded-Rank Ansatzes -/

/-- **Unconditional Unweighted Log-Prime Sum Lower Bound on `ScaleCalibratedCMShtukaWindow`**:
On every `W : ScaleCalibratedCMShtukaWindow`,
`W.scaleX * (Real.log (W.q : ℝ) / 2 + W.margin) < ∑ p ∈ W.primes, Real.log (p : ℝ)`. -/
theorem scaleCalibratedCMShtukaWindow_sum_log_gt
    (W : ScaleCalibratedCMShtukaWindow) :
    W.scaleX * (Real.log (W.q : ℝ) / 2 + W.margin) <
      ∑ p ∈ W.primes, Real.log (p : ℝ) := by
  have hX_pos : 0 < W.scaleX := lt_of_lt_of_le zero_lt_one W.scaleX_ge_one
  have hbudget_pos : 0 < Real.log (W.q : ℝ) / 2 + W.margin := by
    have hlogq : 0 < Real.log (W.q : ℝ) :=
      Real.log_pos (by exact_mod_cast W.q_prime.one_lt)
    linarith [W.margin_pos]
  have hnonempty : W.primes.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hd := W.dworkWeightedSum_ge
    rw [hempty, Finset.sum_empty] at hd
    linarith
  have hpt_lt : ∀ p ∈ W.primes,
      dworkSecondGhostSlope p * Real.log (p : ℝ) < (1 / W.scaleX) * Real.log (p : ℝ) := by
    intro p hp
    have hp_prime : Nat.Prime p := (W.primes_split_gt p hp).1
    have hp_gt_X : W.scaleX < (p : ℝ) := (W.primes_in_shell p hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hlogp_pos : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    have hslope_lt : dworkSecondGhostSlope p < 1 / W.scaleX := by
      unfold dworkSecondGhostSlope
      have h1 : ((p : ℝ) - 1) / ((p : ℝ) ^ 2) < 1 / (p : ℝ) := by
        rw [div_lt_div_iff₀ (pow_pos hp_pos 2) hp_pos]
        nlinarith
      exact h1.trans (one_div_lt_one_div_of_lt hX_pos hp_gt_X)
    exact mul_lt_mul_of_pos_right hslope_lt hlogp_pos
  have hsum_lt :
      (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) <
        (1 / W.scaleX) * (∑ p ∈ W.primes, Real.log (p : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty hnonempty hpt_lt
  have hcomb : Real.log (W.q : ℝ) / 2 + W.margin <
      (1 / W.scaleX) * (∑ p ∈ W.primes, Real.log (p : ℝ)) :=
    W.dworkWeightedSum_ge.trans_lt hsum_lt
  have hmul := mul_lt_mul_of_pos_left hcomb hX_pos
  have hcancel : W.scaleX * ((1 / W.scaleX) * ∑ p ∈ W.primes, Real.log (p : ℝ)) =
      ∑ p ∈ W.primes, Real.log (p : ℝ) := by
    field_simp [hX_pos.ne']
  rwa [hcancel] at hmul

/-- **Universal Growing-Rank Lower Bound (`r = Ω(X / q^u) = Ω(X^(1/2 + ε))`)**:
1. Every `D : ArakelovLocalDetectorWindowWitness W m` (`1 ≤ m`) satisfies
   `W.scaleX * (Real.log W.q / 2 + W.margin) < (D.dim : ℝ) * (m * (Real.log W.q / 2) + D.overhead)`;
2. When `m = W.q ^ u` with `((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε)` and
   `D.overhead ≤ ((W.q ^ u : ℕ) : ℝ) * (Real.log W.q / 2)`, the matrix dimension **must** obey
   `(1 / 2 : ℝ) * W.scaleX ^ (1 / 2 + ε) < (D.dim : ℝ)` (ruling out all bounded-rank `D.dim = O(1)`
   and sub-`√X`-rank constructions);
3. Analogously, every `D : ModAlphaSaturatedShtukaWindowWitness W (W.q ^ u)` under the same shell
   bounds **must** obey `(1 / 4 : ℝ) * W.scaleX ^ (1 / 2 + ε) < (D.r : ℝ)`. -/
theorem pointwise_shell_detector_rank_lower_bound
    (W : ScaleCalibratedCMShtukaWindow) :
    (∀ {m : ℕ}, 1 ≤ m → ∀ (D : ArakelovLocalDetectorWindowWitness W m),
      W.scaleX * (Real.log (W.q : ℝ) / 2 + W.margin) <
        (D.dim : ℝ) * ((m : ℝ) * (Real.log (W.q : ℝ) / 2) + D.overhead)) ∧
    (∀ {u : ℕ} {ε : ℝ}, 1 ≤ u →
      ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
      ∀ (D : ArakelovLocalDetectorWindowWitness W (W.q ^ u)),
        D.overhead ≤ ((W.q ^ u : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2) →
        (1 / 2 : ℝ) * W.scaleX ^ (1 / 2 + ε) < (D.dim : ℝ)) ∧
    (∀ {u : ℕ} {ε : ℝ}, 1 ≤ u →
      ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
      ∀ (D : ModAlphaSaturatedShtukaWindowWitness W (W.q ^ u)),
        D.overhead ≤ ((W.q ^ u : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2) →
        (1 / 4 : ℝ) * W.scaleX ^ (1 / 2 + ε) < (D.r : ℝ)) := by
  have hprimes : ∀ p ∈ W.primes, Nat.Prime p := fun p hp => (W.primes_split_gt p hp).1
  have hsum_gt := scaleCalibratedCMShtukaWindow_sum_log_gt W
  have hX_pos : 0 < W.scaleX := lt_of_lt_of_le zero_lt_one W.scaleX_ge_one
  have hlogq_pos : 0 < Real.log (W.q : ℝ) :=
    Real.log_pos (by exact_mod_cast W.q_prime.one_lt)
  have hpart1 : ∀ {m : ℕ}, 1 ≤ m → ∀ (D : ArakelovLocalDetectorWindowWitness W m),
      W.scaleX * (Real.log (W.q : ℝ) / 2 + W.margin) <
        (D.dim : ℝ) * ((m : ℝ) * (Real.log (W.q : ℝ) / 2) + D.overhead) := by
    intro m hm D
    have hgram := (arakelov_localDetector_gram_slope_bound D.globalMatrix D.det_ne_zero
      W.primes hprimes D.leftDetector D.rightDetector D.rowExponent
      D.left_coprime D.right_coprime D.row_divisibility).2.2.2
    have hone_le_exp : ∀ p ∈ W.primes, (1 : ℝ) ≤ ∑ i : Fin D.dim, (D.rowExponent p i : ℝ) := by
      intro p hp
      have hpos_lhs : 0 < (D.dim : ℝ) * (m : ℝ) * dworkSecondGhostSlope p := by
        have hd_pos : 0 < dworkSecondGhostSlope p := by
          unfold dworkSecondGhostSlope
          have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hprimes p hp).one_lt
          exact div_pos (by linarith) (by positivity)
        have hdim_pos : (0 : ℝ) < (D.dim : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one D.dim_pos)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
        positivity
      have hnat_pos : (0 : ℝ) < (((∑ i : Fin D.dim, D.rowExponent p i : ℕ) : ℝ)) := by
        simpa using hpos_lhs.trans_le (D.slope_gain p hp)
      have hge1 : 1 ≤ ∑ i : Fin D.dim, D.rowExponent p i := by
        exact_mod_cast hnat_pos
      have hcast : ((1 : ℕ) : ℝ) ≤ (((∑ i : Fin D.dim, D.rowExponent p i : ℕ) : ℝ)) :=
        Nat.cast_le.mpr hge1
      simpa using hcast
    have hsum_le :
        (∑ p ∈ W.primes, Real.log (p : ℝ)) ≤
          ∑ p ∈ W.primes, (∑ i : Fin D.dim, (D.rowExponent p i : ℝ)) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (hprimes p hp).one_lt.le)
      simpa using mul_le_mul_of_nonneg_right (hone_le_exp p hp) hlog_nn
    exact (hsum_gt.trans_le hsum_le).trans_le (hgram.trans D.covolume_bound)
  refine ⟨hpart1, ?_, ?_⟩
  · intro u ε _hu hscale D hover
    have hqu_pos : 0 < W.q ^ u := pow_pos W.q_prime.pos u
    have h1 := hpart1 (Nat.succ_le_of_lt hqu_pos) D
    have hX_split : W.scaleX = W.scaleX ^ (1 / 2 + ε) * W.scaleX ^ (1 / 2 - ε) := by
      rw [← Real.rpow_add hX_pos]
      norm_num
    have hdim_nn : (0 : ℝ) ≤ (D.dim : ℝ) := Nat.cast_nonneg D.dim
    have hrhs_le :
        (D.dim : ℝ) * ((((W.q ^ u : ℕ) : ℝ)) * (Real.log (W.q : ℝ) / 2) + D.overhead) ≤
          (2 * (D.dim : ℝ)) * (W.scaleX ^ (1 / 2 - ε) * (Real.log (W.q : ℝ) / 2)) := by
      have h2 :
          (((W.q ^ u : ℕ) : ℝ)) * (Real.log (W.q : ℝ) / 2) + D.overhead ≤
            2 * (W.scaleX ^ (1 / 2 - ε) * (Real.log (W.q : ℝ) / 2)) := by
        have h3 :
            (((W.q ^ u : ℕ) : ℝ)) * (Real.log (W.q : ℝ) / 2) ≤
              W.scaleX ^ (1 / 2 - ε) * (Real.log (W.q : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hscale (by positivity)
        linarith
      nlinarith
    have hlhs_gt :
        W.scaleX * (Real.log (W.q : ℝ) / 2) < W.scaleX * (Real.log (W.q : ℝ) / 2 + W.margin) :=
      mul_lt_mul_of_pos_left (by linarith [W.margin_pos]) hX_pos
    have hchain_lt :
        (W.scaleX ^ (1 / 2 + ε)) * (W.scaleX ^ (1 / 2 - ε) * (Real.log (W.q : ℝ) / 2)) <
          (2 * (D.dim : ℝ)) * (W.scaleX ^ (1 / 2 - ε) * (Real.log (W.q : ℝ) / 2)) := by
      have hlhs_eq :
          W.scaleX * (Real.log (W.q : ℝ) / 2) =
            (W.scaleX ^ (1 / 2 + ε)) * (W.scaleX ^ (1 / 2 - ε) * (Real.log (W.q : ℝ) / 2)) := by
        nth_rw 1 [hX_split]; ring
      linarith
    have hfac_pos : 0 < W.scaleX ^ (1 / 2 - ε) * (Real.log (W.q : ℝ) / 2) :=
      mul_pos (Real.rpow_pos_of_pos hX_pos _) (by positivity)
    have hlt2 := lt_of_mul_lt_mul_right hchain_lt hfac_pos.le
    linarith
  · intro u ε _hu hscale D hover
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
      -(((D.r - windowModAlphaRank W D.saturatedMatrix : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2))
      at hmodα
    have htransfer :
        (1 / 2 : ℝ) * (∑ p ∈ W.primes, (D.shellExponent p : ℝ) * Real.log (p : ℝ)) ≤
          (D.r : ℝ) * ((((W.q ^ u : ℕ) : ℝ)) * (Real.log (W.q : ℝ) / 2) + D.overhead) := by
      linarith [hlaw4, hmodα, D.archimedean_modAlpha_budget]
    have hqu_pos : 0 < W.q ^ u := pow_pos W.q_prime.pos u
    have hone_le_shell : ∀ p ∈ W.primes, (1 : ℝ) ≤ (D.shellExponent p : ℝ) := by
      intro p hp
      have hd_pos : 0 < dworkSecondGhostSlope p := by
        unfold dworkSecondGhostSlope
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hprimes p hp).one_lt
        exact div_pos (by linarith) (by positivity)
      have hr_pos : (0 : ℝ) < (D.r : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one D.r_pos)
      have hm_pos : (0 : ℝ) < ((W.q ^ u : ℕ) : ℝ) := by exact_mod_cast hqu_pos
      have hpos : (0 : ℝ) < (D.shellExponent p : ℝ) :=
        lt_of_lt_of_le (by positivity) (D.shell_slope_gain p hp)
      have hge1 : 1 ≤ D.shellExponent p := by exact_mod_cast hpos
      exact_mod_cast hge1
    have hsum_le :
        (∑ p ∈ W.primes, Real.log (p : ℝ)) ≤
          ∑ p ∈ W.primes, (D.shellExponent p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (hprimes p hp).one_lt.le)
      simpa using mul_le_mul_of_nonneg_right (hone_le_shell p hp) hlog_nn
    have h1 :
        W.scaleX * (Real.log (W.q : ℝ) / 2) <
          (2 * (D.r : ℝ)) * ((((W.q ^ u : ℕ) : ℝ)) * (Real.log (W.q : ℝ) / 2) + D.overhead) := by
      have hlhs : W.scaleX * (Real.log (W.q : ℝ) / 2) <
          W.scaleX * (Real.log (W.q : ℝ) / 2 + W.margin) :=
        mul_lt_mul_of_pos_left (by linarith [W.margin_pos]) hX_pos
      linarith [hlhs, hsum_gt, hsum_le, htransfer]
    have hX_split : W.scaleX = W.scaleX ^ (1 / 2 + ε) * W.scaleX ^ (1 / 2 - ε) := by
      rw [← Real.rpow_add hX_pos]
      norm_num
    have hr_nn : (0 : ℝ) ≤ (D.r : ℝ) := Nat.cast_nonneg D.r
    have hrhs_le :
        (2 * (D.r : ℝ)) * ((((W.q ^ u : ℕ) : ℝ)) * (Real.log (W.q : ℝ) / 2) + D.overhead) ≤
          (4 * (D.r : ℝ)) * (W.scaleX ^ (1 / 2 - ε) * (Real.log (W.q : ℝ) / 2)) := by
      have h3 :
          (((W.q ^ u : ℕ) : ℝ)) * (Real.log (W.q : ℝ) / 2) ≤
            W.scaleX ^ (1 / 2 - ε) * (Real.log (W.q : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hscale (by positivity)
      nlinarith
    have hchain_lt :
        (W.scaleX ^ (1 / 2 + ε)) * (W.scaleX ^ (1 / 2 - ε) * (Real.log (W.q : ℝ) / 2)) <
          (4 * (D.r : ℝ)) * (W.scaleX ^ (1 / 2 - ε) * (Real.log (W.q : ℝ) / 2)) := by
      have hlhs_eq :
          W.scaleX * (Real.log (W.q : ℝ) / 2) =
            (W.scaleX ^ (1 / 2 + ε)) * (W.scaleX ^ (1 / 2 - ε) * (Real.log (W.q : ℝ) / 2)) := by
        nth_rw 1 [hX_split]; ring
      linarith
    have hfac_pos : 0 < W.scaleX ^ (1 / 2 - ε) * (Real.log (W.q : ℝ) / 2) :=
      mul_pos (Real.rpow_pos_of_pos hX_pos _) (by positivity)
    have hlt4 := lt_of_mul_lt_mul_right hchain_lt hfac_pos.le
    linarith

/-! ## Section 5. Endgame Polylog-Loss Unfactored Isotropic-Gram Shtuka Chain Reducers -/

/-- **Unfactored `k`-Step Isotropic-Gram Shtuka Chain Witness on `(W, u)`**:
Evaluates an unfactored `k`-step (`k` arbitrary, e.g. `0` or `W.q ^ u`) correspondence chain
`A = unfactoredChainEval M₀ g` of arbitrary growing rank `r_rank` and unconstrained ambient
dimensions `L : Fin (k + 1) → ℕ`, extracting shell divisibility directly on the `r_rank × r_rank`
Hermitian Gram matrix `A * Aᴴ` via bilinear local Gram detectors `(U_p, V_p, g_row, g_col)`. -/
structure CMIsotropicGramChainWitness (W : ScaleCalibratedCMShtukaWindow) (u : ℕ) where
  r_rank : ℕ
  r_rank_pos : 1 ≤ r_rank
  steps : ℕ
  L : Fin (steps + 1) → ℕ
  M₀ : Matrix (Fin r_rank) (Fin (L 0)) GaussianInt
  g : ∀ t : Fin steps, Matrix (Fin (L t.succ)) (Fin (L t.castSucc)) GaussianInt
  R_max : Fin steps → ℝ
  C_max : Fin steps → ℝ
  R_max_pos : ∀ t : Fin steps, 0 < R_max t
  C_max_pos : ∀ t : Fin steps, 0 < C_max t
  col_l1_le :
    ∀ (t : Fin steps) (i : Fin (L t.castSucc)),
      (∑ j : Fin (L t.succ), ‖GaussianInt.toComplex (g t j i)‖) ≤ R_max t
  row_l1_le :
    ∀ (t : Fin steps) (j : Fin (L t.succ)),
      (∑ i : Fin (L t.castSucc), ‖GaussianInt.toComplex (g t j i)‖) ≤ C_max t
  terminal_gram_pos : 0 < gaussianIntGramDetNat (unfactoredChainEval M₀ g)
  H_seed : ℝ
  H_seed_ge_one : 1 ≤ H_seed
  seed_row_l2_le :
    ∀ i : Fin r_rank,
      (∑ j : Fin (L 0), ‖GaussianInt.toComplex (M₀ i j)‖ ^ 2) ≤ H_seed ^ 2
  U_p : ℕ → Matrix (Fin r_rank) (Fin r_rank) GaussianInt
  V_p : ℕ → Matrix (Fin r_rank) (Fin r_rank) GaussianInt
  g_row : ℕ → Fin r_rank → ℕ
  g_col : ℕ → Fin r_rank → ℕ
  coprime_U : ∀ p ∈ W.primes, Nat.Coprime p (Zsqrtd.norm (U_p p).det).natAbs
  coprime_V : ∀ p ∈ W.primes, Nat.Coprime p (Zsqrtd.norm (V_p p).det).natAbs
  isotropic_gram_dvd :
    ∀ p ∈ W.primes, ∀ i j : Fin r_rank,
      (p : GaussianInt) ^ (g_row p i + g_col p j) ∣
        ((U_p p) * ((unfactoredChainEval M₀ g) * (unfactoredChainEval M₀ g).conjTranspose) *
          (V_p p)) i j
  slopeDeficit : ℝ
  schurExcess : ℝ
  slope_lower :
    ((W.q ^ u : ℕ) : ℝ) * (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) -
        slopeDeficit ≤
      ∑ p ∈ W.primes,
        ((∑ i : Fin r_rank, ((g_row p i + g_col p i : ℕ) : ℝ)) / (2 * (r_rank : ℝ))) *
          Real.log (p : ℝ)
  schur_budget :
    (∑ t : Fin steps, (1 / 2 : ℝ) * Real.log (R_max t * C_max t)) ≤
      ((W.q ^ u : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2) + schurExcess

/-- Total net loss `Real.log H_seed + slopeDeficit + schurExcess` of `CMIsotropicGramChainWitness`. -/
def CMIsotropicGramChainWitness.netLoss
    {W : ScaleCalibratedCMShtukaWindow} {u : ℕ}
    (D : CMIsotropicGramChainWitness W u) : ℝ :=
  Real.log D.H_seed + D.slopeDeficit + D.schurExcess

/-- **Isotropic-Gram Chain Margin Inequality**:
Every `D : CMIsotropicGramChainWitness W u` forces
`((W.q ^ u : ℕ) : ℝ) * W.margin ≤ Real.log D.H_seed + D.slopeDeficit + D.schurExcess`. -/
theorem cmIsotropicGramChain_margin_bound
    {W : ScaleCalibratedCMShtukaWindow} {u : ℕ}
    (D : CMIsotropicGramChainWitness W u) :
    ((W.q ^ u : ℕ) : ℝ) * W.margin ≤ D.netLoss := by
  let A := unfactoredChainEval D.M₀ D.g
  have hprimes : ∀ p ∈ W.primes, Nat.Prime p := fun p hp => (W.primes_split_gt p hp).1
  have hpos_C :
      0 < ((((A.map GaussianInt.toComplex) *
        (A.map GaussianInt.toComplex).conjTranspose).det).re) :=
    (gaussianIntGramDetNat_cast_eq_re A).2.mp D.terminal_gram_pos
  have hH_pos : 0 < D.H_seed := lt_of_lt_of_le zero_lt_one D.H_seed_ge_one
  have harak :=
    (unfactoredChainEval_gram_and_arakelov_bound D.r_rank_pos D.M₀ D.g D.R_max D.C_max
      D.R_max_pos D.C_max_pos D.col_l1_le D.row_l1_le hpos_C).2.2 hH_pos D.seed_row_l2_le
  rcases weightedHermitianGram_one_eq A with ⟨hwG, hwDet⟩
  have hw_pos : 0 < weightedGramDetNat (fun _ => 1) A := by
    rw [hwDet]; exact D.terminal_gram_pos
  have hiso :=
    ((weighted_isotropicGram_localDetector_master_bound (fun _ => 1) A).2 D.r_rank_pos hw_pos
      W.primes hprimes D.U_p D.V_p D.g_row D.g_col D.coprime_U D.coprime_V
      (fun p hp i j => by rw [hwG]; exact D.isotropic_gram_dvd p hp i j)).2
  have hdeg_match :
      (1 / (2 * (D.r_rank : ℝ))) * Real.log ((weightedGramDetNat (fun _ => 1) A : ℕ) : ℝ) =
        -euclideanArakelovDegree A / (D.r_rank : ℝ) := by
    rw [hwDet, (gaussianIntGramDetNat_cast_eq_re A).1]
    unfold euclideanArakelovDegree
    ring
  rw [hdeg_match] at hiso
  have hdwork :
      ((W.q ^ u : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2 + W.margin) ≤
        ((W.q ^ u : ℕ) : ℝ) * (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) :=
    mul_le_mul_of_nonneg_left W.dworkWeightedSum_ge (Nat.cast_nonneg _)
  unfold CMIsotropicGramChainWitness.netLoss
  linarith [D.slope_lower, hiso, harak, D.schur_budget, hdwork]

/-- **Functorial Embedding of `CMSeesawReblockedChainWitness` / `ArakelovLocalDetectorWindowWitness`
into `CMIsotropicGramChainWitness`**:
Every `D₀ : ArakelovLocalDetectorWindowWitness W (W.q ^ u)` whose rows satisfy
`∑_j ‖M_{i,j}‖² ≤ H_seed²` canonically induces a `0`-step `CMIsotropicGramChainWitness W u`
with `netLoss = Real.log H_seed - ((W.q ^ u : ℝ) * (Real.log W.q / 2))` (and zero slope deficit). -/
def arakelovLocalDetector_to_cmIsotropicGramChain
    {W : ScaleCalibratedCMShtukaWindow} {u : ℕ}
    (D₀ : ArakelovLocalDetectorWindowWitness W (W.q ^ u))
    (H_seed : ℝ) (hH : 1 ≤ H_seed)
    (hrows : ∀ i : Fin D₀.dim,
      (∑ j : Fin D₀.dim, ‖GaussianInt.toComplex (D₀.globalMatrix i j)‖ ^ 2) ≤ H_seed ^ 2) :
    CMIsotropicGramChainWitness W u where
  r_rank := D₀.dim
  r_rank_pos := D₀.dim_pos
  steps := 0
  L := fun _ => D₀.dim
  M₀ := D₀.globalMatrix
  g := Fin.elim0
  R_max := Fin.elim0
  C_max := Fin.elim0
  R_max_pos := fun t => t.elim0
  C_max_pos := fun t => t.elim0
  col_l1_le := fun t => t.elim0
  row_l1_le := fun t => t.elim0
  terminal_gram_pos := by
    change 0 < gaussianIntGramDetNat D₀.globalMatrix
    rw [(gaussianIntGramDetNat_cast_eq_re D₀.globalMatrix).2]
    let M_C := D₀.globalMatrix.map GaussianInt.toComplex
    have hdet_C : M_C.det = GaussianInt.toComplex D₀.globalMatrix.det :=
      (RingHom.map_det GaussianInt.toComplex D₀.globalMatrix).symm
    have hgram_det : (M_C * M_C.conjTranspose).det = ((‖M_C.det‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    rw [hgram_det]
    have hne : M_C.det ≠ 0 := by
      rw [hdet_C]
      intro hz
      have hz0 : GaussianInt.toComplex 0 = 0 := map_zero _
      exact D₀.det_ne_zero (GaussianInt.toComplex_injective (hz.trans hz0.symm))
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  H_seed := H_seed
  H_seed_ge_one := hH
  seed_row_l2_le := hrows
  U_p := D₀.leftDetector
  V_p := fun p => (D₀.leftDetector p).conjTranspose
  g_row := D₀.rowExponent
  g_col := D₀.rowExponent
  coprime_U := D₀.left_coprime
  coprime_V := fun p hp =>
    (linearRowDetector_induces_isotropicGramDetector D₀.globalMatrix
      (D₀.leftDetector p) (D₀.rightDetector p) (D₀.rowExponent p)
      (D₀.left_coprime p hp) (D₀.right_coprime p hp) (D₀.row_divisibility p hp)).2.1
  isotropic_gram_dvd := fun p hp i j => by
    change (p : GaussianInt) ^ (D₀.rowExponent p i + D₀.rowExponent p j) ∣
      ((D₀.leftDetector p) * (D₀.globalMatrix * D₀.globalMatrix.conjTranspose) *
        (D₀.leftDetector p).conjTranspose) i j
    rw [← (weightedHermitianGram_one_eq D₀.globalMatrix).1]
    exact (linearRowDetector_induces_isotropicGramDetector D₀.globalMatrix
      (D₀.leftDetector p) (D₀.rightDetector p) (D₀.rowExponent p)
      (D₀.left_coprime p hp) (D₀.right_coprime p hp) (D₀.row_divisibility p hp)).2.2 i j
  slopeDeficit := 0
  schurExcess := -(((W.q ^ u : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2))
  slope_lower := by
    rw [sub_zero, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime : Nat.Prime p := (W.primes_split_gt p hp).1
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
    have hdim_pos : (0 : ℝ) < (D₀.dim : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one D₀.dim_pos)
    have hgain := D₀.slope_gain p hp
    have hdouble :
        (∑ i : Fin D₀.dim, ((D₀.rowExponent p i + D₀.rowExponent p i : ℕ) : ℝ)) /
          (2 * (D₀.dim : ℝ)) =
        (∑ i : Fin D₀.dim, (D₀.rowExponent p i : ℝ)) / (D₀.dim : ℝ) := by
      have h1 :
          (∑ i : Fin D₀.dim, ((D₀.rowExponent p i + D₀.rowExponent p i : ℕ) : ℝ)) =
            2 * (∑ i : Fin D₀.dim, (D₀.rowExponent p i : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; ring
      rw [h1]
      field_simp [hdim_pos.ne']
    rw [hdouble]
    have hdiv : ((W.q ^ u : ℕ) : ℝ) * dworkSecondGhostSlope p ≤
        (∑ i : Fin D₀.dim, (D₀.rowExponent p i : ℝ)) / (D₀.dim : ℝ) := by
      rw [le_div_iff₀ hdim_pos]
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdiv hlog_nn
  schur_budget := by simp

/-- **Endgame Polylog-Loss Isotropic-Gram Chain Reducer for Standalone Dirichlet `β`-GRH
(`IntrinsicBetaCompletedRH`)**:
If on pure split-prime shells `(W, u)` (`q^u ≤ X^(1/2 - ε)`), an unfactored isotropic-Gram chain
witness `D : CMIsotropicGramChainWitness W u` exists with `D.netLoss ≤ B₀ * (1 + Real.log W.scaleX)^K`,
then `IntrinsicBetaCompletedRH` (`β`-GRH) holds unconditionally. -/
theorem polylog_isotropicGramChain_implies_standalone_betaGRH
    (h_iso :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ K : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ D : CMIsotropicGramChainWitness W u,
              D.netLoss ≤ B₀ * (1 + Real.log W.scaleX) ^ K) :
    IntrinsicBetaCompletedRH := by
  by_contra hnot
  rcases not_betaGRH_forces_powerSaving_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_iso hε_pos hε_lt with ⟨q₀, K, B₀, hB₀_nn, hdw⟩
  let C_poly : ℝ := (1 + ((max K 1 : ℕ) : ℝ) / ε) ^ K
  rcases polylog_le_const_mul_rpow hε_pos K with ⟨_, hpoly_le⟩
  let R₀ : ℝ := B₀ * C_poly + 1
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, _, hscale, hlt_p, hsurp⟩
  rcases hdw W u hu hq hscale hlt_p with ⟨D, hD_le⟩
  have hmargin := cmIsotropicGramChain_margin_bound D
  have hX_eps_pos : 0 < W.scaleX ^ ε :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one W.scaleX_ge_one) ε
  have hupper : D.netLoss < max R₀ 1 * W.scaleX ^ ε := by
    calc D.netLoss
        ≤ B₀ * (1 + Real.log W.scaleX) ^ K := hD_le
      _ ≤ B₀ * (C_poly * W.scaleX ^ ε) :=
          mul_le_mul_of_nonneg_left (hpoly_le W.scaleX_ge_one) hB₀_nn
      _ = (B₀ * C_poly) * W.scaleX ^ ε := by ring
      _ < R₀ * W.scaleX ^ ε :=
          mul_lt_mul_of_pos_right (by dsimp [R₀]; linarith) hX_eps_pos
      _ ≤ max R₀ 1 * W.scaleX ^ ε :=
          mul_le_mul_of_nonneg_right (le_max_left R₀ 1) hX_eps_pos.le
  linarith

/-- **Endgame Polylog-Loss Isotropic-Gram Chain Reducer for Standalone `RiemannHypothesis` (`ζ`-RH)**. -/
theorem polylog_isotropicGramChain_implies_standalone_zetaRH
    (h_iso :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ K : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ D : CMIsotropicGramChainWitness W u,
              D.netLoss ≤ B₀ * (1 + Real.log W.scaleX) ^ K) :
    RiemannHypothesis := by
  by_contra hnot
  rcases not_zetaRH_forces_powerSaving_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_iso hε_pos hε_lt with ⟨q₀, K, B₀, hB₀_nn, hdw⟩
  let C_poly : ℝ := (1 + ((max K 1 : ℕ) : ℝ) / ε) ^ K
  rcases polylog_le_const_mul_rpow hε_pos K with ⟨_, hpoly_le⟩
  let R₀ : ℝ := B₀ * C_poly + 1
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, _, hscale, hlt_p, hsurp⟩
  rcases hdw W u hu hq hscale hlt_p with ⟨D, hD_le⟩
  have hmargin := cmIsotropicGramChain_margin_bound D
  have hX_eps_pos : 0 < W.scaleX ^ ε :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one W.scaleX_ge_one) ε
  have hupper : D.netLoss < max R₀ 1 * W.scaleX ^ ε := by
    calc D.netLoss
        ≤ B₀ * (1 + Real.log W.scaleX) ^ K := hD_le
      _ ≤ B₀ * (C_poly * W.scaleX ^ ε) :=
          mul_le_mul_of_nonneg_left (hpoly_le W.scaleX_ge_one) hB₀_nn
      _ = (B₀ * C_poly) * W.scaleX ^ ε := by ring
      _ < R₀ * W.scaleX ^ ε :=
          mul_lt_mul_of_pos_right (by dsimp [R₀]; linarith) hX_eps_pos
      _ ≤ max R₀ 1 * W.scaleX ^ ε :=
          mul_le_mul_of_nonneg_right (le_max_left R₀ 1) hX_eps_pos.le
  linarith

/-- **Endgame Polylog-Loss Isotropic-Gram Chain Reducer for Coupled Dedekind `ζ_ℚ(i)`
(`RiemannHypothesis ∧ IntrinsicBetaCompletedRH`)**. -/
theorem polylog_isotropicGramChain_implies_RH_and_betaGRH
    (h_iso :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ K : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ D : CMIsotropicGramChainWitness W u,
              D.netLoss ≤ B₀ * (1 + Real.log W.scaleX) ^ K) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH :=
  ⟨polylog_isotropicGramChain_implies_standalone_zetaRH h_iso,
    polylog_isotropicGramChain_implies_standalone_betaGRH h_iso⟩

end

end F1.ThetaLinkModel
