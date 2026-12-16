import ShtukaMultiplicity.GaussianDedekindExplicitOscillation_candidate

/-!
# Decoupled Unconditional Explicit Prime Oscillation & Standalone Comparators for `β(s)` and `ζ(s)`

> **STATUS: ACTIVE FRONTIER (Decoupled `β`-GRH vs. `ζ`-RH vs. Hurwitz Rail Synthesis)**

While `GaussianDedekindExplicitOscillation_candidate` and `CalibratedShtukaRHComparator_candidate`
couple `ζ(s)` and `β(s) = L(s, χ₄)` into the Gaussian Dedekind zeta function
`ζ_ℚ(i)(s) = ζ(s) β(s)` so that `Λ_ℚ(i)(n) = (1 + χ₄(n)) Λ(n) ≥ 0` becomes non-negative for the
Arakelov product formula, it is equally important to know **exactly what is required for
`β`-GRH (`IntrinsicBetaCompletedRH`) alone** and **for `ζ`-RH (`RiemannHypothesis`) alone**, and
how the two Hurwitz rails `ζ(s, 1/4) ± ζ(s, 3/4)` separate and recombine the prime sums.

## Main Unconditional Results

1. **Hurwitz Prime-Rail Decomposition (`hurwitz_primeTheta_rail_identities`)**:
   Defines the signed `χ₄`-Chebyshev sum `ψ_χ₄(N) = ∑_{1 ≤ n ≤ N} χ₄(n) Λ(n)`, the pure first-power
   signed split-minus-inert prime sum
   `ϑ_χ₄(N) = ∑_{p ≤ N, p prime} χ₄(p) log p = ∑_{p ≡ 1 (4)} log p - ∑_{p ≡ 3 (4)} log p`,
   the classical Chebyshev sum `ψ(N) = ∑_{1 ≤ n ≤ N} Λ(n)`, the classical prime sum
   `ϑ(N) = ∑_{p ≤ N, p prime} log p`, and the inert-prime sum `ϑ_inert(N)`, proving for all `N ≥ 2`:
   - `ϑ(N) = log 2 + Θ_split(N) / 2 + ϑ_inert(N)`
   - `ϑ_χ₄(N) = Θ_split(N) / 2 - ϑ_inert(N)`
   - `Θ_split(N) = ϑ(N) + ϑ_χ₄(N) - log 2`.

2. **Decoupled Right-Half-Strip Equivalences & Non-Real Zero Theorems**
   (`intrinsicBetaCompletedRH_iff_rightStripFree`, `riemannHypothesis_iff_rightStripFree`,
   `intrinsicBetaL_offLineZero_im_ne_zero`, `riemannZeta_offLineZero_im_ne_zero`):
   Exposes standalone right-half-strip nonvanishing equivalences for `IntrinsicBetaCompletedRH`
   and `RiemannHypothesis` separately, and proves that every strip zero `0 < Re ρ₀ < 1` of `β(s)`
   alone or of `ζ(s)` alone satisfies `Im ρ₀ ≠ 0`.

3. **Unconditional Standalone `β`-GRH Oscillation & Single-Hypothesis Reduction**
   (`betaOffLineZero_forces_chi4Chebyshev_oscillation`,
   `betaOffLineZero_forces_splitMinusInert_prime_oscillation`,
   `unconditional_splitMinusInert_prime_implies_betaGRH`):
   Because `β(s) = L(s, χ₄)` is **entire** on `ℂ` (no pole at `s = 1` and no main term `N`),
   any zero `β(ρ₀) = 0` with `1 / 2 < σ₁ < Re ρ₀` unconditionally forces
   `|ψ_χ₄(N)| > C · N^σ₁` and `|ϑ_χ₄(N)| > C · N^σ₁` for arbitrarily large `N`.
   Consequently, **`IntrinsicBetaCompletedRH` (`β`-GRH) alone**—with zero dependence on `ζ(s)`—follows
   unconditionally from pure split-minus-inert prime cancellation `|ϑ_χ₄(N)| ≤ C_σ N^σ` (`σ ∈ (1/2, 1)`).

4. **Unconditional Standalone `ζ`-RH Oscillation & Single-Hypothesis Reduction**
   (`zetaOffLineZero_forces_classicalChebyshev_oscillation`,
   `zetaOffLineZero_forces_primeTheta_oscillation`,
   `unconditional_primeTheta_implies_zetaRH`):
   Proves unconditionally that any zero `ζ(ρ₀) = 0` with `Re ρ₀ < 1` and `1 / 2 < σ₁ < Re ρ₀`
   forces `|ψ(N) - N| > C · N^σ₁` and `|ϑ(N) - N| > C · N^σ₁`, reducing `RiemannHypothesis`
   alone to `|ϑ(N) - N| ≤ C_σ N^σ` (`σ ∈ (1/2, 1)`).
-/

namespace F1.ThetaLinkModel

open Complex Filter Topology MeasureTheory Set Finset ArithmeticFunction
open scoped ZMod

noncomputable section

/-! ## Section 1. Decoupled Prime Observables & Hurwitz Rail Identities -/

/-- The signed `χ₄`-twisted von Mangoldt function `Λ_χ₄(n) = χ₄(n) Λ(n)` (`0` at `n = 0`). -/
def chi4VonMangoldt (n : ℕ) : ℝ :=
  if n = 0 then 0 else (ZMod.χ₄ (n : ZMod 4) : ℝ) * ArithmeticFunction.vonMangoldt n

/-- The signed `χ₄`-Chebyshev prime-power sum `ψ_χ₄(N) = ∑_{1 ≤ n ≤ N} χ₄(n) Λ(n)`. -/
def chi4ChebyshevPsi (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, chi4VonMangoldt n

/-- The pure first-power signed split-minus-inert prime sum
`ϑ_χ₄(N) = ∑_{p ≤ N, p prime} χ₄(p) log p = ∑_{p ≡ 1 (4)} log p - ∑_{p ≡ 3 (4)} log p`. -/
def splitMinusInertPrimeTheta (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (ZMod.χ₄ (p : ZMod 4) : ℝ) * Real.log (p : ℝ)

/-- The classical Chebyshev prime-power sum `ψ(N) = ∑_{1 ≤ n ≤ N} Λ(n)`. -/
def classicalChebyshevPsi (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n

/-- The classical first-power prime logarithmic sum `ϑ(N) = ∑_{p ≤ N, p prime} log p`. -/
def classicalPrimeTheta (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)

/-- The first-power inert-prime logarithmic sum `ϑ_inert(N) = ∑_{p ≤ N, p prime, p ≡ 3 (4)} log p`. -/
def inertPrimeTheta (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p % 4 = 3), Real.log (p : ℝ)

/-- Exact point-by-point decomposition `gaussianVonMangoldt n = vonMangoldt n + chi4VonMangoldt n`. -/
theorem gaussianVonMangoldt_eq_add_chi4VonMangoldt (n : ℕ) :
    gaussianVonMangoldt n = ArithmeticFunction.vonMangoldt n + chi4VonMangoldt n := by
  unfold gaussianVonMangoldt chi4VonMangoldt
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [if_neg hn, if_neg hn]
    ring

/-- Exact Chebyshev-sum decomposition `Ψ_ℚ(i)(N) = ψ(N) + ψ_χ₄(N)`. -/
theorem gaussianChebyshevPsi_eq_classical_add_chi4 (N : ℕ) :
    gaussianChebyshevPsi N = classicalChebyshevPsi N + chi4ChebyshevPsi N := by
  unfold gaussianChebyshevPsi classicalChebyshevPsi chi4ChebyshevPsi
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => gaussianVonMangoldt_eq_add_chi4VonMangoldt n

/-- Pointwise bound `|chi4VonMangoldt n| ≤ vonMangoldt n` for all `n ∈ ℕ`. -/
theorem abs_chi4VonMangoldt_le (n : ℕ) :
    |chi4VonMangoldt n| ≤ ArithmeticFunction.vonMangoldt n := by
  unfold chi4VonMangoldt
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [if_neg hn, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 : |(ZMod.χ₄ (n : ZMod 4) : ℝ)| ≤ 1 := by
      have huniv_eq : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
      have hmem : (n : ZMod 4) ∈ ({0, 1, 2, 3} : Finset (ZMod 4)) :=
        huniv_eq ▸ Finset.mem_univ (n : ZMod 4)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have v0 : ZMod.χ₄ (0 : ZMod 4) = 0 := by decide
      have v1 : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
      have v2 : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
      have v3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
      rcases hmem with h | h | h | h <;> rw [h] <;> push_cast [v0, v1, v2, v3] <;> norm_num
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg h1

/-- **Hurwitz Prime-Rail Identities**:
For every `N ≥ 2`:
1. `ϑ(N) = log 2 + Θ_split(N) / 2 + ϑ_inert(N)` (the `ζ(s)` total-prime rail);
2. `ϑ_χ₄(N) = Θ_split(N) / 2 - ϑ_inert(N)` (the `β(s)` split-minus-inert rail);
3. `Θ_split(N) = ϑ(N) + ϑ_χ₄(N) - log 2` (the `ζ_ℚ(i) = ζ · β` unsigned split-prime channel). -/
theorem hurwitz_primeTheta_rail_identities {N : ℕ} (hN : 2 ≤ N) :
    classicalPrimeTheta N = Real.log 2 + splitPrimeTheta N / 2 + inertPrimeTheta N ∧
      splitMinusInertPrimeTheta N = splitPrimeTheta N / 2 - inertPrimeTheta N ∧
      splitPrimeTheta N = classicalPrimeTheta N + splitMinusInertPrimeTheta N - Real.log 2 := by
  have hcast4 : ∀ m : ℕ, ((m : ℕ) : ZMod 4) = ((m % 4 : ℕ) : ZMod 4) := fun m => by
    have hm := (Nat.div_add_mod m 4).symm
    conv_lhs => rw [hm]
    push_cast
    have h4 : (4 : ZMod 4) = 0 := rfl
    simp [h4]
  have v1 : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
  have v2 : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
  have v3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  let P_all := (Finset.Icc 1 N).filter Nat.Prime
  let P_split := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  let P_inert := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p % 4 = 3)
  have h2_mem : (2 : ℕ) ∈ P_all := by
    simp only [P_all, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hN⟩, Nat.prime_two⟩
  have hdisj_si : Disjoint P_split P_inert := by
    rw [Finset.disjoint_left]
    intro p h1 h3
    simp only [P_split, P_inert, Finset.mem_filter] at h1 h3
    omega
  have h2_not_si : (2 : ℕ) ∉ P_split ∪ P_inert := by
    simp [P_split, P_inert]
  have hP_union : P_all = insert (2 : ℕ) (P_split ∪ P_inert) := by
    ext p
    simp only [P_all, P_split, P_inert, Finset.mem_insert, Finset.mem_union,
      Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hIcc, hp⟩
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact Or.inl rfl
      · right
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h1 | h3
        · exact Or.inl ⟨hIcc, hp, h1⟩
        · exact Or.inr ⟨hIcc, hp, h3⟩
    · rintro (rfl | ⟨hIcc, hp, _⟩ | ⟨hIcc, hp, _⟩)
      · exact ⟨⟨by omega, hN⟩, Nat.prime_two⟩
      · exact ⟨hIcc, hp⟩
      · exact ⟨hIcc, hp⟩
  have hsplit_half : splitPrimeTheta N / 2 = ∑ p ∈ P_split, Real.log (p : ℝ) := by
    unfold splitPrimeTheta
    change (∑ p ∈ P_split, 2 * Real.log (p : ℝ)) / 2 = _
    rw [← Finset.mul_sum]
    ring
  have h1 : classicalPrimeTheta N = Real.log 2 + splitPrimeTheta N / 2 + inertPrimeTheta N := by
    unfold classicalPrimeTheta inertPrimeTheta
    change (∑ p ∈ P_all, Real.log (p : ℝ)) =
      Real.log 2 + splitPrimeTheta N / 2 + ∑ p ∈ P_inert, Real.log (p : ℝ)
    rw [hP_union, Finset.sum_insert h2_not_si, Finset.sum_union hdisj_si, hsplit_half]
    push_cast; ring
  have h2 : splitMinusInertPrimeTheta N = splitPrimeTheta N / 2 - inertPrimeTheta N := by
    unfold splitMinusInertPrimeTheta inertPrimeTheta
    change (∑ p ∈ P_all, (ZMod.χ₄ (p : ZMod 4) : ℝ) * Real.log (p : ℝ)) =
      splitPrimeTheta N / 2 - ∑ p ∈ P_inert, Real.log (p : ℝ)
    rw [hP_union, Finset.sum_insert h2_not_si, Finset.sum_union hdisj_si, hsplit_half]
    have h2_zero : (ZMod.χ₄ ((2 : ℕ) : ZMod 4) : ℝ) * Real.log ((2 : ℕ) : ℝ) = 0 := by
      push_cast [v2]; ring
    have hsum_s : ∑ p ∈ P_split, (ZMod.χ₄ (p : ZMod 4) : ℝ) * Real.log (p : ℝ) =
        ∑ p ∈ P_split, Real.log (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [P_split, Finset.mem_filter] at hp
      rw [hcast4 p, hp.2.2]; push_cast [v1]; ring
    have hsum_i : ∑ p ∈ P_inert, (ZMod.χ₄ (p : ZMod 4) : ℝ) * Real.log (p : ℝ) =
        -(∑ p ∈ P_inert, Real.log (p : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [P_inert, Finset.mem_filter] at hp
      rw [hcast4 p, hp.2.2]; push_cast [v3]; ring
    rw [h2_zero, hsum_s, hsum_i]
    ring
  refine ⟨h1, h2, ?_⟩
  linarith

/-! ## Section 2. Decoupled Strip Equivalences & Non-Real Zero Theorems -/

private lemma intrinsicChi4_odd_dec : intrinsicChi4.Odd := by
  change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
  have h : (-1 : ZMod 4) = (3 : ZMod 4) := by decide
  have v3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  rw [h, v3]; norm_num

private lemma intrinsicChi4_ne_one_dec : intrinsicChi4 ≠ 1 := by
  intro h
  have hodd := intrinsicChi4_odd_dec
  rw [h] at hodd
  change (1 : DirichletCharacter ℂ 4) (-1) = -1 at hodd
  rw [MulChar.one_apply isUnit_neg_one] at hodd
  norm_num at hodd

/-- **Standalone Right-Half-Strip Equivalence for `RiemannHypothesis` (`ζ`-RH alone)**:
`RiemannHypothesis ↔ ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0`. -/
theorem riemannHypothesis_iff_rightStripFree :
    RiemannHypothesis ↔ ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  constructor
  · intro hRH s hhalf hone hzero
    have hnot_neg_even : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hone
    have hre := hRH s hzero hnot_neg_even hs1
    linarith
  · intro hfree s hzero hnot_neg_even _hs1
    have hs0 : s ≠ 0 := by
      rintro rfl; rw [riemannZeta_zero] at hzero; norm_num at hzero
    have hgamma : Complex.Gammaℝ s ≠ 0 := by
      intro hg
      rw [Complex.Gammaℝ_eq_zero_iff] at hg
      rcases hg with ⟨m, hm⟩
      rcases m with _ | n
      · simp at hm; exact hs0 hm
      · apply hnot_neg_even
        exact ⟨n, by rw [hm]; push_cast; ring⟩
    have hcomp : completedRiemannZeta s = 0 := by
      have hdef := riemannZeta_def_of_ne_zero hs0
      rw [hzero] at hdef
      exact (div_eq_zero_iff.mp hdef.symm).resolve_right hgamma
    have hlt1 : s.re < 1 := by
      by_contra hge1
      exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hge1) hzero
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 1 / 2 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
      have hs'_ne0 : 1 - s ≠ 0 := by intro h0; rw [h0] at h1; norm_num at h1
      have hzeta' : riemannZeta (1 - s) = 0 := by
        rw [riemannZeta_def_of_ne_zero hs'_ne0, completedRiemannZeta_one_sub, hcomp, zero_div]
      by_cases h2 : (1 - s).re < 1
      · exact hfree (1 - s) h1 h2 hzeta'
      · exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt h2) hzeta'
    · exact hfree s hgt hlt1 hzero

/-- **Standalone Right-Half-Strip Equivalence for `IntrinsicBetaCompletedRH` (`β`-GRH alone)**:
`IntrinsicBetaCompletedRH ↔ ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → intrinsicBetaL s ≠ 0`. -/
theorem intrinsicBetaCompletedRH_iff_rightStripFree :
    IntrinsicBetaCompletedRH ↔ ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → intrinsicBetaL s ≠ 0 := by
  have hbeta_iff : ∀ {s : ℂ}, -1 < s.re →
      (intrinsicBetaL s = 0 ↔ intrinsicCompletedBetaL s = 0) := by
    intro s hs
    have hgamma : Complex.Gammaℝ (s + 1) ≠ 0 := by
      apply Complex.Gammaℝ_ne_zero_of_re_pos
      simp only [Complex.add_re, Complex.one_re]; linarith
    have hrel := DirichletCharacter.LFunction_eq_completed_div_gammaFactor intrinsicChi4 s
      (Or.inr (by norm_num : (4 : ℕ) ≠ 1))
    rw [intrinsicChi4_odd_dec.gammaFactor_def] at hrel
    change intrinsicBetaL s =
      DirichletCharacter.completedLFunction intrinsicChi4 s / Complex.Gammaℝ (s + 1) at hrel
    have htwo : (2 : ℂ) ^ (s + 1) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num : (2 : ℂ) ≠ 0))
    rw [hrel, div_eq_zero_iff, intrinsicCompletedBetaL]
    constructor
    · rintro (hraw | hg)
      · simp [hraw]
      · exact absurd hg hgamma
    · intro hcomp
      exact Or.inl ((mul_eq_zero.mp hcomp).resolve_left htwo)
  have hbeta_ge1 : ∀ {s : ℂ}, 1 ≤ s.re → intrinsicCompletedBetaL s ≠ 0 := by
    intro s hs hz
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re intrinsicChi4
      (.inl intrinsicChi4_ne_one_dec) hs ((hbeta_iff (by linarith)).mpr hz)
  have hrefl : ∀ s : ℂ, intrinsicCompletedBetaL (1 - s) = intrinsicCompletedBetaL s := by
    intro s
    have std1 : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
      simp only [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
      have hval : (1 : ZMod 4).val = 1 := rfl
      simp only [hval]; norm_cast
      have harg : (↑(2 * Real.pi) : ℂ) * Complex.I * 1 / 4 =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have std3 : ZMod.stdAddChar (3 : ZMod 4) = -Complex.I := by
      simp only [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
      have hval : (3 : ZMod 4).val = 3 := rfl
      simp only [hval]; norm_cast
      have harg : (↑(2 * Real.pi) : ℂ) * Complex.I * 3 / 4 =
          ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
        rw [show (3 : ℝ) * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
          Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
      have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
        rw [show (3 : ℝ) * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
          Real.sin_add_pi, Real.sin_pi_div_two]
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]; simp
    have hdft : 𝓕 (intrinsicChi4 : ZMod 4 → ℂ) =
        (-2 * Complex.I) • (intrinsicChi4 : ZMod 4 → ℂ) := by
      funext k
      simp only [Pi.smul_apply, smul_eq_mul, ZMod.dft_apply]
      have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
      rw [huniv]
      have v0 : ZMod.χ₄ (0 : ZMod 4) = 0 := by decide
      have v1 : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
      have v2 : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
      have v3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
      have h0 : intrinsicChi4 (0 : ZMod 4) = 0 := by
        change ((ZMod.χ₄ (0 : ZMod 4) : ℤ) : ℂ) = 0; rw [v0]; norm_num
      have h1 : intrinsicChi4 (1 : ZMod 4) = 1 := by
        change ((ZMod.χ₄ (1 : ZMod 4) : ℤ) : ℂ) = 1; rw [v1]; norm_num
      have h2 : intrinsicChi4 (2 : ZMod 4) = 0 := by
        change ((ZMod.χ₄ (2 : ZMod 4) : ℤ) : ℂ) = 0; rw [v2]; norm_num
      have h3 : intrinsicChi4 (3 : ZMod 4) = -1 := by
        change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = -1; rw [v3]; norm_num
      simp only [
        Finset.sum_insert (by decide : (0 : ZMod 4) ∉ ({1, 2, 3} : Finset (ZMod 4))),
        Finset.sum_insert (by decide : (1 : ZMod 4) ∉ ({2, 3} : Finset (ZMod 4))),
        Finset.sum_insert (by decide : (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4))),
        Finset.sum_singleton, h0, h1, h2, h3, mul_zero, mul_one, zero_add]
      have f0 : (⟨0, by omega⟩ : Fin 4) = (0 : ZMod 4) := rfl
      have f1 : (⟨1, by omega⟩ : Fin 4) = (1 : ZMod 4) := rfl
      have f2 : (⟨2, by omega⟩ : Fin 4) = (2 : ZMod 4) := rfl
      have f3 : (⟨3, by omega⟩ : Fin 4) = (3 : ZMod 4) := rfl
      fin_cases k <;> simp only [f0, f1, f2, f3]
      · simp [h0]
      · have e1 : -((1 : ZMod 4) * 1) = (3 : ZMod 4) := by decide
        have e3 : -((3 : ZMod 4) * 1) = (1 : ZMod 4) := by decide
        rw [e1, e3, std3, std1, h1]; ring
      · have e1 : -((1 : ZMod 4) * 2) = (2 : ZMod 4) := by decide
        have e3 : -((3 : ZMod 4) * 2) = (2 : ZMod 4) := by decide
        rw [e1, e3, h2]; ring
      · have e1 : -((1 : ZMod 4) * 3) = (1 : ZMod 4) := by decide
        have e3 : -((3 : ZMod 4) * 3) = (3 : ZMod 4) := by decide
        rw [e1, e3, std1, std3, h3]; ring
    unfold intrinsicCompletedBetaL DirichletCharacter.completedLFunction
    rw [ZMod.completedLFunction_one_sub_odd intrinsicChi4_odd_dec.to_fun s, hdft]
    have hfun : ((-2 * Complex.I) • (intrinsicChi4 : ZMod 4 → ℂ)) =
        fun j => (-2 * Complex.I) * intrinsicChi4 j := by ext j; simp [smul_eq_mul]
    rw [hfun, ZMod.completedLFunction_const_mul]
    have hI : Complex.I * (-2 * Complex.I) = 2 := by
      calc Complex.I * (-2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
        _ = 2 := by rw [Complex.I_mul_I]; ring
    have h4 : (4 : ℂ) ^ (s - 1) = (2 : ℂ) ^ (s - 1) * (2 : ℂ) ^ (s - 1) := by
      convert Complex.natCast_mul_natCast_cpow 2 2 (s - 1) using 1; norm_num
    have hpow : (2 : ℂ) ^ (1 - s + 1) * ((2 : ℂ) ^ (s - 1) * (2 : ℂ) ^ (s - 1)) * 2 =
        (2 : ℂ) ^ (s + 1) := by
      have hadd1 := (Complex.cpow_add (x := (2 : ℂ)) (y := 1 - s + 1) (z := s - 1)
        (by norm_num : (2 : ℂ) ≠ 0)).symm
      rw [show (1 - s + 1) + (s - 1) = (1 : ℂ) by ring, Complex.cpow_one] at hadd1
      have hadd2 := (Complex.cpow_add (x := (2 : ℂ)) (y := s - 1) (z := (2 : ℂ))
        (by norm_num : (2 : ℂ) ≠ 0)).symm
      have h2sq : (2 : ℂ) ^ (2 : ℂ) = 4 := by
        have := Complex.cpow_natCast (2 : ℂ) 2; norm_num at this ⊢
      rw [show (s - 1) + 2 = s + 1 by ring, h2sq] at hadd2
      calc (2 : ℂ) ^ (1 - s + 1) * ((2 : ℂ) ^ (s - 1) * (2 : ℂ) ^ (s - 1)) * 2
          = ((2 : ℂ) ^ (1 - s + 1) * (2 : ℂ) ^ (s - 1)) * (2 : ℂ) ^ (s - 1) * 2 := by ring
        _ = (2 : ℂ) ^ (s - 1) * 4 := by rw [hadd1]; ring
        _ = (2 : ℂ) ^ (s + 1) := hadd2
    calc (2 : ℂ) ^ (1 - s + 1) *
          ((4 : ℂ) ^ (s - 1) * Complex.I * ((-2 * Complex.I) * ZMod.completedLFunction intrinsicChi4 s))
        = (2 : ℂ) ^ (1 - s + 1) * (4 : ℂ) ^ (s - 1) *
            (Complex.I * (-2 * Complex.I)) * ZMod.completedLFunction intrinsicChi4 s := by ring
      _ = ((2 : ℂ) ^ (1 - s + 1) * ((2 : ℂ) ^ (s - 1) * (2 : ℂ) ^ (s - 1)) * 2) *
            ZMod.completedLFunction intrinsicChi4 s := by rw [hI, h4]
      _ = (2 : ℂ) ^ (s + 1) * ZMod.completedLFunction intrinsicChi4 s := by rw [hpow]
  constructor
  · intro hRH s hhalf _hone hzero
    have hre := hRH s ((hbeta_iff (by linarith)).mp hzero)
    linarith
  · intro hfree s hcomp
    have hlt1 : s.re < 1 := by
      by_contra hge1; exact hbeta_ge1 (le_of_not_gt hge1) hcomp
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcomp' : intrinsicCompletedBetaL (1 - s) = 0 := by rwa [hrefl]
      have h1 : 1 / 2 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
      by_cases h2 : (1 - s).re < 1
      · exact hfree (1 - s) h1 h2 ((hbeta_iff (by linarith)).mpr hcomp')
      · exact hbeta_ge1 (le_of_not_gt h2) hcomp'
    · exact hfree s hgt hlt1 ((hbeta_iff (by linarith)).mpr hcomp)

/-- Every zero `ρ₀` of `β(s) = L(s, χ₄)` with `0 < Re ρ₀` has `Im ρ₀ ≠ 0` (no real Siegel zeros). -/
theorem intrinsicBetaL_offLineZero_im_ne_zero
    {ρ₀ : ℂ} (hpos : 0 < ρ₀.re) (hzero : intrinsicBetaL ρ₀ = 0) :
    ρ₀.im ≠ 0 := by
  intro him
  have hreal : (ρ₀.re : ℂ) = ρ₀ := by apply Complex.ext <;> simp [him]
  have hpos_re := (intrinsicBetaL_real_pos hpos).1
  rw [hreal, hzero, Complex.zero_re] at hpos_re
  exact lt_irrefl 0 hpos_re

/-- Every zero `ρ₀` of `ζ(s)` in `0 < Re ρ₀ < 1` has `Im ρ₀ ≠ 0`. -/
theorem riemannZeta_offLineZero_im_ne_zero
    {ρ₀ : ℂ} (hpos : 0 < ρ₀.re) (hone : ρ₀.re < 1) (hzero : riemannZeta ρ₀ = 0) :
    ρ₀.im ≠ 0 := by
  intro him
  have hreal : (ρ₀.re : ℂ) = ρ₀ := by apply Complex.ext <;> simp [him]
  have hneg_re := (riemannZeta_real_neg_on_Ioo hpos hone).1
  rw [hreal, hzero, Complex.zero_re] at hneg_re
  exact lt_irrefl 0 hneg_re

/-! ## Section 3. Shared Analytic Helpers & Prime-Power Stripping Bounds -/

private lemma isOpen_re_gt_dec (r : ℝ) : IsOpen {s : ℂ | r < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma isPreconnected_re_gt_dec (r : ℝ) : IsPreconnected {s : ℂ | r < s.re} := by
  have hconv : Convex ℝ {s : ℂ | r < s.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    calc r = (a + b) * r := by rw [hab, one_mul]
      _ = a * r + b * r := by ring
      _ < a * x.re + b * y.re := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · simp only [zero_mul, zero_add] at hab ⊢
            rw [hab, one_mul, one_mul]; exact hy
          · linarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]
  exact hconv.isPreconnected

private lemma punctured_nhds_neBot (ρ₀ : ℂ) : (𝓝[≠] ρ₀).NeBot := by
  let zseq : ℕ → ℂ := fun n => ρ₀ + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hz_ne : ∀ n : ℕ, zseq n ≠ ρ₀ := by
    intro n h
    have h1 : ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) = 0 := by linear_combination h
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) = 0 := Complex.ofReal_eq_zero.mp h1
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hz_tend : Tendsto zseq atTop (𝓝 ρ₀) := by
    have h0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto).comp
        tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Complex.ofReal_zero] at h0
    have hadd := (tendsto_const_nhds (x := ρ₀)).add h0
    rw [add_zero] at hadd
    exact hadd
  exact (tendsto_nhdsWithin_iff.mpr
    ⟨hz_tend, Eventually.of_forall fun n => Set.mem_compl_singleton_iff.mpr (hz_ne n)⟩).neBot

private lemma aestronglyMeasurable_ofReal_cpow_Ioi_dec (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ c) (volume.restrict (Set.Ioi (1 : ℝ))) := by
  have hm : Measurable (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * c)) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).mul measurable_const)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
    Complex.ofReal_log ht0.le]

/-- Higher prime-power bound for classical `ψ(N) - ϑ(N)`:
`0 ≤ classicalChebyshevPsi N - classicalPrimeTheta N ≤ 2 * √N * (log N)^2` for all `N ≥ 1`. -/
theorem classicalChebyshevPsi_sub_primeTheta_bounds {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ classicalChebyshevPsi N - classicalPrimeTheta N ∧
      classicalChebyshevPsi N - classicalPrimeTheta N ≤
        2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  have hsplit : classicalChebyshevPsi N =
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ArithmeticFunction.vonMangoldt p) +
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬Nat.Prime n), ArithmeticFunction.vonMangoldt n) := by
    unfold classicalChebyshevPsi
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime
      ArithmeticFunction.vonMangoldt).symm
  have hprime_eq : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ArithmeticFunction.vonMangoldt p) =
      classicalPrimeTheta N := by
    unfold classicalPrimeTheta
    refine Finset.sum_congr rfl fun p hp => ?_
    exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
  rw [hprime_eq] at hsplit
  have hdiff : classicalChebyshevPsi N - classicalPrimeTheta N =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬Nat.Prime n), ArithmeticFunction.vonMangoldt n := by
    linarith
  rw [hdiff]
  refine ⟨Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg, ?_⟩
  let S_np := (Finset.Icc 1 N).filter (fun n => ¬Nat.Prime n ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have hsum_eq : (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬Nat.Prime n),
      ArithmeticFunction.vonMangoldt n) = ∑ n ∈ S_np, ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_subset (fun n hn => ?_) (fun n hn hnot => ?_)
    · simp only [S_np, Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
    · simp only [S_np, Finset.mem_filter] at hn hnot
      by_contra hne; exact hnot ⟨hn.1, hn.2, hne⟩
  rw [hsum_eq]
  let Grid := Finset.Icc 2 (Nat.sqrt N) ×ˢ Finset.Icc 2 (Nat.log 2 N)
  have hsub_img : S_np ⊆ Grid.image (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
    intro n hn
    simp only [S_np, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨_, hnN⟩, hnot_prime, hΛ_ne⟩
    have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ_ne
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, k, hp, _, hpk⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; simp at hpk; subst hpk; exact hnot_prime hp
    have hp_le_sqrt : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by
      have h2k : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      rw [sq] at h2k; linarith)
    have hk_le_log2 : k ≤ Nat.log 2 N :=
      Nat.le_log_of_pow_le (by decide : 1 < 2)
        ((Nat.pow_le_pow_left hp.two_le k).trans (hpk.le.trans hnN))
    exact Finset.mem_image.mpr ⟨(p, k),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le_sqrt⟩,
        Finset.mem_Icc.mpr ⟨hk2, hk_le_log2⟩⟩, hpk⟩
  have hcard_le : S_np.card ≤ Grid.card :=
    (Finset.card_le_card hsub_img).trans Finset.card_image_le
  have hterm_le : ∀ n ∈ S_np, ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) := by
    intro n hn
    simp only [S_np, Finset.mem_filter, Finset.mem_Icc] at hn
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hn.1.1) (by exact_mod_cast hn.1.2))
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hgrid_card : (Grid.card : ℝ) ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    dsimp [Grid]
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.cast_mul]
    have hc1 : ((Nat.sqrt N + 1 - 2 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have hsq : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
        exact_mod_cast Nat.sqrt_le N
      exact (by exact_mod_cast (by omega : Nat.sqrt N + 1 - 2 ≤ Nat.sqrt N) :
        ((Nat.sqrt N + 1 - 2 : ℕ) : ℝ) ≤ _).trans hsq
    have hc2 : ((Nat.log 2 N + 1 - 2 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      by_cases hN2 : N < 2
      · have hN1 : N = 1 := by omega
        subst hN1; simp
      · have hpow2 : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
        have hlog_pow := Real.log_le_log (pow_pos two_pos _) hpow2
        rw [Real.log_pow] at hlog_pow
        have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
          have := Real.log_two_gt_d9; linarith
        have hlog_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hlog2_gt.le (Nat.cast_nonneg (Nat.log 2 N))
          linarith
        exact (by exact_mod_cast (by omega : Nat.log 2 N + 1 - 2 ≤ Nat.log 2 N) :
          ((Nat.log 2 N + 1 - 2 : ℕ) : ℝ) ≤ _).trans hlog_le
    calc ((Nat.sqrt N + 1 - 2 : ℕ) : ℝ) * ((Nat.log 2 N + 1 - 2 : ℕ) : ℝ)
        ≤ Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) :=
          mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring
  calc ∑ n ∈ S_np, ArithmeticFunction.vonMangoldt n
      ≤ ∑ _n ∈ S_np, Real.log (N : ℝ) := Finset.sum_le_sum hterm_le
    _ = (S_np.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Grid.card : ℝ) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hlogN_nonneg
    _ ≤ (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right hgrid_card hlogN_nonneg
    _ = 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring

/-- Higher prime-power bound for signed `|ψ_χ₄(N) - ϑ_χ₄(N)| ≤ 2 * √N * (log N)^2` (`N ≥ 1`). -/
theorem abs_chi4ChebyshevPsi_sub_splitMinusInert_le {N : ℕ} (hN : 1 ≤ N) :
    |chi4ChebyshevPsi N - splitMinusInertPrimeTheta N| ≤
      2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  have hsplit : chi4ChebyshevPsi N =
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, chi4VonMangoldt p) +
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬Nat.Prime n), chi4VonMangoldt n) := by
    unfold chi4ChebyshevPsi
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime chi4VonMangoldt).symm
  have hprime_eq : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, chi4VonMangoldt p) =
      splitMinusInertPrimeTheta N := by
    unfold splitMinusInertPrimeTheta chi4VonMangoldt
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime := (Finset.mem_filter.mp hp).2
    rw [if_neg hp_prime.ne_zero, ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
  rw [hprime_eq] at hsplit
  have hdiff : chi4ChebyshevPsi N - splitMinusInertPrimeTheta N =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬Nat.Prime n), chi4VonMangoldt n := by
    linarith
  have hclass : classicalChebyshevPsi N - classicalPrimeTheta N =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬Nat.Prime n), ArithmeticFunction.vonMangoldt n := by
    have hs2 : classicalChebyshevPsi N =
        classicalPrimeTheta N +
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬Nat.Prime n), ArithmeticFunction.vonMangoldt n := by
      unfold classicalChebyshevPsi classicalPrimeTheta
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime
        ArithmeticFunction.vonMangoldt]
      congr 1
      refine Finset.sum_congr rfl fun p hp =>
        ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
    linarith
  rw [hdiff]
  calc |∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬Nat.Prime n), chi4VonMangoldt n|
      ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬Nat.Prime n), |chi4VonMangoldt n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬Nat.Prime n), ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum fun n _ => abs_chi4VonMangoldt_le n
    _ = classicalChebyshevPsi N - classicalPrimeTheta N := hclass.symm
    _ ≤ 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
        (classicalChebyshevPsi_sub_primeTheta_bounds hN).2

/-! ## Section 4. Unconditional Standalone `β`-GRH Oscillation & Single-Hypothesis Reduction -/

/-- For `Re s > 1`, `L(Λ_χ₄, s) = -deriv intrinsicBetaL s / intrinsicBetaL s`. -/
theorem LSeries_chi4VonMangoldt_eq_neg_logDeriv_beta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (chi4VonMangoldt n : ℂ)) s =
      -deriv intrinsicBetaL s / intrinsicBetaL s := by
  let fΛ : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  let fχ : ℕ → ℂ := fun n => (intrinsicChi4 n : ℂ)
  have hcongr : LSeries (fun n => (chi4VonMangoldt n : ℂ)) s = LSeries (fχ * fΛ) s := by
    refine LSeries_congr (fun {n} hn => ?_) s
    simp only [Pi.mul_apply, fΛ, fχ, chi4VonMangoldt, intrinsicChi4, if_neg hn]
    push_cast; rfl
  rw [hcongr]
  have htwist := DirichletCharacter.LSeries_twist_vonMangoldt_eq intrinsicChi4 hs
  rw [← DirichletCharacter.LFunction_eq_LSeries intrinsicChi4 hs,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries intrinsicChi4 hs] at htwist
  change LSeries (fχ * (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))) s = _
  rw [htwist]
  unfold intrinsicBetaL
  ring

/-- **Unconditional Standalone `β(s)` Chebyshev Oscillation Theorem**:
Because `β(s) = L(s, χ₄)` is entire on `ℂ`, **any** zero `β(ρ₀) = 0` with `0 ≤ σ₁ < Re ρ₀` forces
`|ψ_χ₄(N)| > C · N^σ₁` for arbitrarily large `N` (with **no** pole removal and **no** main term `N`). -/
theorem betaOffLineZero_forces_chi4Chebyshev_oscillation
    {ρ₀ : ℂ} (hzero : intrinsicBetaL ρ₀ = 0)
    {σ₁ : ℝ} (hσ₁_nonneg : 0 ≤ σ₁) (hσ₁_high : σ₁ < ρ₀.re)
    (C : ℝ) (hC : 0 ≤ C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ C * (N : ℝ) ^ σ₁ < |chi4ChebyshevPsi N| := by
  by_contra hnot
  push_neg at hnot
  let B_fin : ℝ := ∑ n ∈ Finset.Icc 1 (max N₀ 1), |chi4ChebyshevPsi n|
  let B : ℝ := C + B_fin + 1
  have hB_nonneg : 0 ≤ B := by
    have : 0 ≤ B_fin := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [B]; linarith
  have hall_bound : ∀ n : ℕ, 1 ≤ n → |chi4ChebyshevPsi n| ≤ B * (n : ℝ) ^ σ₁ := by
    intro n hn1
    by_cases hnN : N₀ ≤ n
    · have hCB : C ≤ B := by
        have : 0 ≤ B_fin := Finset.sum_nonneg fun _ _ => abs_nonneg _
        dsimp [B]; linarith
      exact (hnot n hnN hn1).trans
        (mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    · have hmem : n ∈ Finset.Icc 1 (max N₀ 1) :=
        Finset.mem_Icc.mpr ⟨hn1, le_trans (by omega : n ≤ N₀) (le_max_left _ _)⟩
      have hle_sum : |chi4ChebyshevPsi n| ≤ B_fin :=
        Finset.single_le_sum (f := fun k : ℕ => |chi4ChebyshevPsi k|)
          (fun _ _ => abs_nonneg _) hmem
      have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ σ₁ :=
        Real.one_le_rpow (by exact_mod_cast hn1) hσ₁_nonneg
      calc |chi4ChebyshevPsi n| ≤ B_fin := hle_sum
        _ ≤ B * 1 := by dsimp [B]; linarith
        _ ≤ B * (n : ℝ) ^ σ₁ := mul_le_mul_of_nonneg_left hpow_ge1 hB_nonneg
  let S : ℝ → ℂ := fun t => (chi4ChebyshevPsi ⌊t⌋₊ : ℂ)
  let I : ℂ → ℂ := fun s => s * ∫ t in Set.Ioi (1 : ℝ), S t * (t : ℂ) ^ (-(s + 1))
  have hS_meas : Measurable S :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_of_countable chi4ChebyshevPsi).comp measurable_id.nat_floor)
  have hS_bound : ∀ t : ℝ, 1 < t → ‖S t‖ ≤ B * t ^ σ₁ := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hfl1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht.le)
    have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
    dsimp [S]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hall_bound ⌊t⌋₊ hfl1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hfl_le hσ₁_nonneg) hB_nonneg)
  have hI_anal : AnalyticOnNhd ℂ I {s : ℂ | σ₁ < s.re} :=
    (differentiableOn_id.mul (differentiableOn_mellin_Ioi_of_norm_le_rpow hS_meas hB_nonneg
      hS_bound)).analyticOnNhd (isOpen_re_gt_dec σ₁)
  have hβ_entire : AnalyticOnNhd ℂ intrinsicBetaL Set.univ :=
    ((DirichletCharacter.differentiable_LFunction
      intrinsicChi4_ne_one_dec).differentiableOn).analyticOnNhd isOpen_univ
  have hβ_anal : AnalyticOnNhd ℂ intrinsicBetaL {s : ℂ | σ₁ < s.re} :=
    hβ_entire.mono (Set.subset_univ _)
  have hβ'_anal : AnalyticOnNhd ℂ (deriv intrinsicBetaL) {s : ℂ | σ₁ < s.re} :=
    hβ_entire.deriv.mono (Set.subset_univ _)
  let LHS : ℂ → ℂ := fun s => -deriv intrinsicBetaL s
  let RHS : ℂ → ℂ := fun s => I s * intrinsicBetaL s
  have hLHS_anal : AnalyticOnNhd ℂ LHS {s : ℂ | σ₁ < s.re} :=
    hβ'_anal.differentiableOn.neg.analyticOnNhd (isOpen_re_gt_dec σ₁)
  have hRHS_anal : AnalyticOnNhd ℂ RHS {s : ℂ | σ₁ < s.re} :=
    (hI_anal.differentiableOn.mul hβ_anal.differentiableOn).analyticOnNhd (isOpen_re_gt_dec σ₁)
  have heq_gt2 : ∀ s : ℂ, 2 < s.re → LHS s = RHS s := by
    intro s hs2
    have hs1 : 1 < s.re := by linarith
    -- Express `L(Λ_χ₄, s)` as `L(Λ_ℚ(i), s) - L(Λ, s)`, using `LSeries_eq_mul_integral_of_nonneg` on each
    have hψG_bigO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, gaussianVonMangoldt k) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (2 : ℝ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨2, Eventually.of_forall fun n => ?_⟩
      have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, gaussianVonMangoldt k :=
        Finset.sum_nonneg fun k _ => (gaussianVonMangoldt_nonneg_and_le k).1
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      have hterm : ∀ k ∈ Finset.Icc 1 n, gaussianVonMangoldt k ≤ 2 * (n : ℝ) := by
        intro k hk
        have h1 := (gaussianVonMangoldt_nonneg_and_le k).2
        have h2 := ArithmeticFunction.vonMangoldt_le_log (n := k)
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          exact_mod_cast (zero_lt_one.trans_le (Finset.mem_Icc.mp hk).1)
        have h3 : Real.log (k : ℝ) ≤ (k : ℝ) :=
          (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
        have h4 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        linarith
      calc ∑ k ∈ Finset.Icc 1 n, gaussianVonMangoldt k
          ≤ ∑ _k ∈ Finset.Icc 1 n, 2 * (n : ℝ) := Finset.sum_le_sum hterm
        _ = 2 * (n : ℝ) ^ (2 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hψC_bigO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (2 : ℝ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, Eventually.of_forall fun n => ?_⟩
      have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k :=
        Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        one_mul]
      have hterm : ∀ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k ≤ (n : ℝ) := by
        intro k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          exact_mod_cast (zero_lt_one.trans_le (Finset.mem_Icc.mp hk).1)
        have h3 : Real.log (k : ℝ) ≤ (k : ℝ) :=
          (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
        have h4 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        linarith [ArithmeticFunction.vonMangoldt_le_log (n := k)]
      calc ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k
          ≤ ∑ _k ∈ Finset.Icc 1 n, (n : ℝ) := Finset.sum_le_sum hterm
        _ = (n : ℝ) ^ (2 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hLG : LSeries (fun n => (gaussianVonMangoldt n : ℂ)) s =
        s * ∫ t in Set.Ioi (1 : ℝ), (gaussianChebyshevPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      rw [LSeries_eq_mul_integral_of_nonneg gaussianVonMangoldt (by norm_num : (0 : ℝ) ≤ 2)
        hs2 hψG_bigO (fun n => (gaussianVonMangoldt_nonneg_and_le n).1)]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      congr 1; unfold gaussianChebyshevPsi; push_cast; rfl
    have hLC : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s =
        s * ∫ t in Set.Ioi (1 : ℝ), (classicalChebyshevPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      rw [LSeries_eq_mul_integral_of_nonneg ArithmeticFunction.vonMangoldt
        (by norm_num : (0 : ℝ) ≤ 2) hs2 hψC_bigO (fun _ => ArithmeticFunction.vonMangoldt_nonneg)]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      congr 1; unfold classicalChebyshevPsi; push_cast; rfl
    have hintG : IntegrableOn
        (fun t : ℝ => (gaussianChebyshevPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
      have hdom : IntegrableOn (fun t : ℝ => (2 : ℝ) * t ^ (2 - (s.re + 1))) (Set.Ioi (1 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : 2 - (s.re + 1) < -1) zero_lt_one).const_mul 2
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ => (gaussianChebyshevPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)))
          (volume.restrict (Set.Ioi (1 : ℝ))) :=
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_of_countable gaussianChebyshevPsi).comp
            measurable_id.nat_floor)).aestronglyMeasurable.mul
          (aestronglyMeasurable_ofReal_cpow_Ioi_dec (-(s + 1)))
      refine hdom.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hnn : 0 ≤ gaussianChebyshevPsi ⌊t⌋₊ :=
        Finset.sum_nonneg fun k _ => (gaussianVonMangoldt_nonneg_and_le k).1
      have hle : gaussianChebyshevPsi ⌊t⌋₊ ≤ 2 * t ^ (2 : ℝ) := by
        have hterm : ∀ k ∈ Finset.Icc 1 ⌊t⌋₊, gaussianVonMangoldt k ≤ 2 * (⌊t⌋₊ : ℝ) := by
          intro k hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := by
            exact_mod_cast (zero_lt_one.trans_le (Finset.mem_Icc.mp hk).1)
          have h3 : Real.log (k : ℝ) ≤ (k : ℝ) :=
            (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
          have h4 : (k : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          linarith [(gaussianVonMangoldt_nonneg_and_le k).2,
            ArithmeticFunction.vonMangoldt_le_log (n := k)]
        calc gaussianChebyshevPsi ⌊t⌋₊
            ≤ ∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, 2 * (⌊t⌋₊ : ℝ) := Finset.sum_le_sum hterm
          _ = 2 * (⌊t⌋₊ : ℝ) ^ 2 := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
          _ ≤ 2 * t ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le ht0.le) 2) zero_le_two
          _ = 2 * t ^ (2 : ℝ) := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (-(s + 1)).re = -(s.re + 1) by simp]
      calc gaussianChebyshevPsi ⌊t⌋₊ * t ^ (-(s.re + 1))
          ≤ (2 * t ^ (2 : ℝ)) * t ^ (-(s.re + 1)) :=
            mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht0.le _)
        _ = 2 * t ^ (2 - (s.re + 1)) := by
            rw [mul_assoc, ← Real.rpow_add ht0, sub_eq_add_neg]
    have hintC : IntegrableOn
        (fun t : ℝ => (classicalChebyshevPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
      have hdom : IntegrableOn (fun t : ℝ => (1 : ℝ) * t ^ (2 - (s.re + 1))) (Set.Ioi (1 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : 2 - (s.re + 1) < -1) zero_lt_one).const_mul 1
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ => (classicalChebyshevPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)))
          (volume.restrict (Set.Ioi (1 : ℝ))) :=
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_of_countable classicalChebyshevPsi).comp
            measurable_id.nat_floor)).aestronglyMeasurable.mul
          (aestronglyMeasurable_ofReal_cpow_Ioi_dec (-(s + 1)))
      refine hdom.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hnn : 0 ≤ classicalChebyshevPsi ⌊t⌋₊ :=
        Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have hle : classicalChebyshevPsi ⌊t⌋₊ ≤ 1 * t ^ (2 : ℝ) := by
        have hterm : ∀ k ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt k ≤ (⌊t⌋₊ : ℝ) := by
          intro k hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := by
            exact_mod_cast (zero_lt_one.trans_le (Finset.mem_Icc.mp hk).1)
          have h3 : Real.log (k : ℝ) ≤ (k : ℝ) :=
            (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
          have h4 : (k : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          linarith [ArithmeticFunction.vonMangoldt_le_log (n := k)]
        calc classicalChebyshevPsi ⌊t⌋₊
            ≤ ∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (⌊t⌋₊ : ℝ) := Finset.sum_le_sum hterm
          _ = 1 * (⌊t⌋₊ : ℝ) ^ 2 := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
          _ ≤ 1 * t ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le ht0.le) 2) zero_le_one
          _ = 1 * t ^ (2 : ℝ) := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (-(s + 1)).re = -(s.re + 1) by simp]
      calc classicalChebyshevPsi ⌊t⌋₊ * t ^ (-(s.re + 1))
          ≤ (1 * t ^ (2 : ℝ)) * t ^ (-(s.re + 1)) :=
            mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht0.le _)
        _ = 1 * t ^ (2 - (s.re + 1)) := by
            rw [mul_assoc, ← Real.rpow_add ht0, sub_eq_add_neg]
    have hI_eq : I s = -deriv intrinsicBetaL s / intrinsicBetaL s := by
      dsimp [I, S]
      have hsub : ∫ t in Set.Ioi (1 : ℝ), (chi4ChebyshevPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) =
          (∫ t in Set.Ioi (1 : ℝ), (gaussianChebyshevPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) -
            (∫ t in Set.Ioi (1 : ℝ), (classicalChebyshevPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
        rw [← integral_sub hintG hintC]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        rw [gaussianChebyshevPsi_eq_classical_add_chi4 ⌊t⌋₊]
        push_cast; ring
      rw [hsub, mul_sub, ← hLG, ← hLC, LSeries_gaussianVonMangoldt_eq_neg_logDeriv hs1,
        ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1]
      ring
    have hβ_ne0 : intrinsicBetaL s ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re intrinsicChi4
        (.inl intrinsicChi4_ne_one_dec) hs1.le
    dsimp [LHS, RHS]
    rw [hI_eq]
    field_simp [hβ_ne0]
  have hev3 : LHS =ᶠ[𝓝 (3 : ℂ)] RHS := by
    filter_upwards [(isOpen_re_gt_dec 2).mem_nhds (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with s hs
    exact heq_gt2 s hs
  have hρ_lt1 : ρ₀.re < 1 := by
    by_contra hge1
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re intrinsicChi4
      (.inl intrinsicChi4_ne_one_dec) (le_of_not_gt hge1) hzero
  have heq_U := hLHS_anal.eqOn_of_preconnected_of_eventuallyEq hRHS_anal
    (isPreconnected_re_gt_dec σ₁) (by simp; linarith : (3 : ℂ) ∈ {s : ℂ | σ₁ < s.re}) hev3
  haveI : (𝓝[≠] ρ₀).NeBot := punctured_nhds_neBot ρ₀
  have hβ_at : AnalyticAt ℂ intrinsicBetaL ρ₀ := hβ_entire ρ₀ (Set.mem_univ ρ₀)
  have hnot_ev0 : ¬(intrinsicBetaL =ᶠ[𝓝 ρ₀] 0) := by
    intro hev0
    have hfreq : ∃ᶠ z in 𝓝[≠] ρ₀, intrinsicBetaL z = 0 :=
      ((hev0.mono fun z hz => by simpa using hz).filter_mono nhdsWithin_le_nhds).frequently
    have hall0 := hβ_entire.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ ρ₀) hfreq
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re intrinsicChi4
      (.inl intrinsicChi4_ne_one_dec) le_rfl (hall0 (Set.mem_univ 1))
  obtain ⟨m, G, hG_at, hG_ne0, hβ_pow⟩ :=
    (hβ_at.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hnot_ev0
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    have hval := Filter.Eventually.self_of_nhds hβ_pow
    simp only [h0, pow_zero, one_smul] at hval
    rw [hzero] at hval
    exact hG_ne0 hval.symm
  have hβ_pow_mul : intrinsicBetaL =ᶠ[𝓝 ρ₀] fun z : ℂ => (z - ρ₀) ^ m * G z := by
    simpa only [smul_eq_mul] using hβ_pow
  have hderiv_pow : deriv intrinsicBetaL =ᶠ[𝓝 ρ₀]
      fun z : ℂ => (m : ℂ) * (z - ρ₀) ^ (m - 1) * G z + (z - ρ₀) ^ m * deriv G z := by
    refine hβ_pow_mul.deriv.trans ?_
    filter_upwards [hG_at.eventually_analyticAt] with z hz
    have hd1 : HasDerivAt (fun w : ℂ => (w - ρ₀) ^ m) ((m : ℂ) * (z - ρ₀) ^ (m - 1)) z := by
      simpa using ((hasDerivAt_id z).sub_const ρ₀).pow m
    exact (hd1.mul hz.differentiableAt.hasDerivAt).deriv
  have hU_nhds : {s : ℂ | σ₁ < s.re} ∈ 𝓝 ρ₀ := (isOpen_re_gt_dec σ₁).mem_nhds hσ₁_high
  have hcancel_ev : ∀ᶠ z in 𝓝[≠] ρ₀,
      (m : ℂ) * G z = -(z - ρ₀) * deriv G z - I z * (z - ρ₀) * G z := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hU_nhds, hβ_pow_mul, hderiv_pow] with z hzU hzE hzE' hzne
    have hode : LHS z = RHS z := heq_U hzU
    dsimp [LHS, RHS] at hode
    rw [hzE, hzE'] at hode
    have hpow_split : (z - ρ₀) ^ m = (z - ρ₀) ^ (m - 1) * (z - ρ₀) := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    apply mul_left_cancel₀ (pow_ne_zero (m - 1) (sub_ne_zero.mpr hzne))
    linear_combination -hode - I z * G z * hpow_split - deriv G z * hpow_split
  have hG_cont : ContinuousAt G ρ₀ := hG_at.continuousAt
  have hG'_cont : ContinuousAt (deriv G) ρ₀ := hG_at.deriv.continuousAt
  have hI_cont : ContinuousAt I ρ₀ := (hI_anal ρ₀ hσ₁_high).continuousAt
  have htend_lhs : Tendsto (fun z : ℂ => (m : ℂ) * G z) (𝓝[≠] ρ₀) (𝓝 ((m : ℂ) * G ρ₀)) :=
    (continuousAt_const.mul hG_cont).mono_left inf_le_left
  have htend_rhs : Tendsto
      (fun z : ℂ => -(z - ρ₀) * deriv G z - I z * (z - ρ₀) * G z) (𝓝[≠] ρ₀) (𝓝 0) := by
    have hc : ContinuousAt
        (fun z : ℂ => -(z - ρ₀) * deriv G z - I z * (z - ρ₀) * G z) ρ₀ :=
      (((continuousAt_id.sub continuousAt_const).neg.mul hG'_cont).sub
        ((hI_cont.mul (continuousAt_id.sub continuousAt_const)).mul hG_cont))
    have hval0 : -(ρ₀ - ρ₀) * deriv G ρ₀ - I ρ₀ * (ρ₀ - ρ₀) * G ρ₀ = 0 := by ring
    rw [← hval0]
    exact hc.mono_left inf_le_left
  have hmG_zero : (m : ℂ) * G ρ₀ = 0 :=
    tendsto_nhds_unique htend_lhs (htend_rhs.congr' (EventuallyEq.symm hcancel_ev))
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hG_ne0 hmG_zero

/-- **Unconditional Standalone `β(s)` First-Power Split-Minus-Inert Prime Oscillation**:
If `β(ρ₀) = 0` with `1 / 2 < σ₁ < Re ρ₀`, then for every `C ≥ 0` and every `N₀ ∈ ℕ`, there exists
`N ≥ N₀` (`N ≥ 1`) such that `|splitMinusInertPrimeTheta N| > C · N^σ₁`. -/
theorem betaOffLineZero_forces_splitMinusInert_prime_oscillation
    {ρ₀ : ℂ} (hzero : intrinsicBetaL ρ₀ = 0)
    {σ₁ : ℝ} (hσ₁_low : 1 / 2 < σ₁) (hσ₁_high : σ₁ < ρ₀.re)
    (C : ℝ) (hC : 0 ≤ C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ C * (N : ℝ) ^ σ₁ < |splitMinusInertPrimeTheta N| := by
  let δ : ℝ := (σ₁ - 1 / 2) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let C_big : ℝ := C + 2 / δ ^ 2 + 1
  have hC_big : 0 ≤ C_big := by
    have : 0 ≤ 2 / δ ^ 2 := by positivity
    dsimp [C_big]; linarith
  obtain ⟨N, hNN₀, hN1, hosc⟩ := betaOffLineZero_forces_chi4Chebyshev_oscillation
    hzero (by linarith) hσ₁_high C_big hC_big N₀
  refine ⟨N, hNN₀, hN1, ?_⟩
  have hrem := abs_chi4ChebyshevPsi_sub_splitMinusInert_le hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
  have hlog_rpow : Real.log (N : ℝ) ≤ (N : ℝ) ^ δ / δ := Real.log_le_rpow_div hN_pos.le hδ
  have hlog_sq : (Real.log (N : ℝ)) ^ 2 ≤ ((N : ℝ) ^ δ) ^ 2 / δ ^ 2 := by
    have hmul := mul_le_mul hlog_rpow hlog_rpow hlogN_nonneg (by positivity)
    calc (Real.log (N : ℝ)) ^ 2 = Real.log (N : ℝ) * Real.log (N : ℝ) := sq _
      _ ≤ ((N : ℝ) ^ δ / δ) * ((N : ℝ) ^ δ / δ) := hmul
      _ = ((N : ℝ) ^ δ) ^ 2 / δ ^ 2 := by ring
  have hrpow_comb : Real.sqrt (N : ℝ) * ((N : ℝ) ^ δ) ^ 2 ≤ (N : ℝ) ^ σ₁ := by
    rw [Real.sqrt_eq_rpow, sq, ← mul_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp [δ]; linarith)
  have hrem_rpow : |chi4ChebyshevPsi N - splitMinusInertPrimeTheta N| ≤
      (2 / δ ^ 2) * (N : ℝ) ^ σ₁ := by
    calc |chi4ChebyshevPsi N - splitMinusInertPrimeTheta N|
        ≤ 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := hrem
      _ ≤ 2 * Real.sqrt (N : ℝ) * (((N : ℝ) ^ δ) ^ 2 / δ ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      _ = (2 / δ ^ 2) * (Real.sqrt (N : ℝ) * ((N : ℝ) ^ δ) ^ 2) := by ring
      _ ≤ (2 / δ ^ 2) * (N : ℝ) ^ σ₁ :=
          mul_le_mul_of_nonneg_left hrpow_comb (by positivity)
  have htri : |chi4ChebyshevPsi N| ≤
      |splitMinusInertPrimeTheta N| + |chi4ChebyshevPsi N - splitMinusInertPrimeTheta N| := by
    have heq : chi4ChebyshevPsi N =
        splitMinusInertPrimeTheta N + (chi4ChebyshevPsi N - splitMinusInertPrimeTheta N) := by ring
    conv_lhs => rw [heq]
    exact abs_add_le _ _
  have hpow_pos : 0 < (N : ℝ) ^ σ₁ := Real.rpow_pos_of_pos hN_pos _
  have hsplit_C : C_big * (N : ℝ) ^ σ₁ =
      C * (N : ℝ) ^ σ₁ + (2 / δ ^ 2) * (N : ℝ) ^ σ₁ + (N : ℝ) ^ σ₁ := by
    dsimp [C_big]; ring
  linarith

/-- **Unconditional Single-Hypothesis `β`-GRH Reduction (`IntrinsicBetaCompletedRH` alone)**:
Completely decoupled from `ζ(s)`, if the signed split-minus-inert prime sum satisfies
`|ϑ_χ₄(N)| ≤ C_σ · N^σ` eventually for every `σ ∈ (1 / 2, 1)`, then `IntrinsicBetaCompletedRH` holds. -/
theorem unconditional_splitMinusInert_prime_implies_betaGRH
    (h_beta_cheb : ∀ σ : ℝ, 1 / 2 < σ → σ < 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |splitMinusInertPrimeTheta N| ≤ C * (N : ℝ) ^ σ) :
    IntrinsicBetaCompletedRH := by
  rw [intrinsicBetaCompletedRH_iff_rightStripFree]
  intro ρ₀ hhalf hone hzero
  let σ₁ : ℝ := (1 / 2 + ρ₀.re) / 2
  have hσ₁_low : 1 / 2 < σ₁ := by dsimp [σ₁]; linarith
  have hσ₁_high : σ₁ < ρ₀.re := by dsimp [σ₁]; linarith
  obtain ⟨C, hC, N₀, hbound⟩ := h_beta_cheb σ₁ hσ₁_low (hσ₁_high.trans hone)
  obtain ⟨N, hNN₀, _, hosc⟩ :=
    betaOffLineZero_forces_splitMinusInert_prime_oscillation hzero hσ₁_low hσ₁_high C hC N₀
  exact not_lt_of_ge (hbound N hNN₀) hosc

/-! ## Section 5. Unconditional Standalone `ζ`-RH Oscillation & Single-Hypothesis Reduction -/

/-- **Unconditional Standalone `ζ(s)` Chebyshev Oscillation Theorem**:
If `ζ(ρ₀) = 0` with `Re ρ₀ < 1` and `1 / 2 < σ₁ < Re ρ₀`, then for every `C ≥ 0` and every `N₀ ∈ ℕ`,
there exists `N ≥ N₀` (`N ≥ 1`) such that `|classicalChebyshevPsi N - N| > C · N^σ₁`. -/
theorem zetaOffLineZero_forces_classicalChebyshev_oscillation
    {ρ₀ : ℂ} (hone : ρ₀.re < 1) (hzero : riemannZeta ρ₀ = 0)
    {σ₁ : ℝ} (hσ₁_low : 1 / 2 < σ₁) (hσ₁_high : σ₁ < ρ₀.re)
    (C : ℝ) (hC : 0 ≤ C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ C * (N : ℝ) ^ σ₁ < |classicalChebyshevPsi N - (N : ℝ)| := by
  by_contra hnot
  push_neg at hnot
  have hσ₁_pos : 0 ≤ σ₁ := by linarith
  let B_fin : ℝ := ∑ n ∈ Finset.Icc 1 (max N₀ 1), |classicalChebyshevPsi n - (n : ℝ)|
  let B : ℝ := C + B_fin + 1
  have hB_nonneg : 0 ≤ B := by
    have : 0 ≤ B_fin := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [B]; linarith
  have hall_bound : ∀ n : ℕ, 1 ≤ n → |classicalChebyshevPsi n - (n : ℝ)| ≤ B * (n : ℝ) ^ σ₁ := by
    intro n hn1
    by_cases hnN : N₀ ≤ n
    · have hCB : C ≤ B := by
        have : 0 ≤ B_fin := Finset.sum_nonneg fun _ _ => abs_nonneg _
        dsimp [B]; linarith
      exact (hnot n hnN hn1).trans
        (mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    · have hmem : n ∈ Finset.Icc 1 (max N₀ 1) :=
        Finset.mem_Icc.mpr ⟨hn1, le_trans (by omega : n ≤ N₀) (le_max_left _ _)⟩
      have hle_sum : |classicalChebyshevPsi n - (n : ℝ)| ≤ B_fin :=
        Finset.single_le_sum (f := fun k : ℕ => |classicalChebyshevPsi k - (k : ℝ)|)
          (fun _ _ => abs_nonneg _) hmem
      have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ σ₁ :=
        Real.one_le_rpow (by exact_mod_cast hn1) hσ₁_pos
      calc |classicalChebyshevPsi n - (n : ℝ)| ≤ B_fin := hle_sum
        _ ≤ B * 1 := by dsimp [B]; linarith
        _ ≤ B * (n : ℝ) ^ σ₁ := mul_le_mul_of_nonneg_left hpow_ge1 hB_nonneg
  let S : ℝ → ℂ := fun t => ((classicalChebyshevPsi ⌊t⌋₊ - t : ℝ) : ℂ)
  let I : ℂ → ℂ := fun s => s * ∫ t in Set.Ioi (1 : ℝ), S t * (t : ℂ) ^ (-(s + 1))
  have hS_meas : Measurable S :=
    Complex.continuous_ofReal.measurable.comp
      (((measurable_of_countable classicalChebyshevPsi).comp measurable_id.nat_floor).sub measurable_id)
  have hS_bound : ∀ t : ℝ, 1 < t → ‖S t‖ ≤ (B + 1) * t ^ σ₁ := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hfl1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht.le)
    have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
    have ht_lt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have h1 := hall_bound ⌊t⌋₊ hfl1
    have htri : |classicalChebyshevPsi ⌊t⌋₊ - t| ≤
        |classicalChebyshevPsi ⌊t⌋₊ - (⌊t⌋₊ : ℝ)| + |(⌊t⌋₊ : ℝ) - t| := by
      have : classicalChebyshevPsi ⌊t⌋₊ - t =
          (classicalChebyshevPsi ⌊t⌋₊ - (⌊t⌋₊ : ℝ)) + ((⌊t⌋₊ : ℝ) - t) := by ring
      rw [this]; exact abs_add_le _ _
    have hfrac : |(⌊t⌋₊ : ℝ) - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    dsimp [S]
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |classicalChebyshevPsi ⌊t⌋₊ - t|
        ≤ B * (⌊t⌋₊ : ℝ) ^ σ₁ + 1 := by linarith
      _ ≤ B * t ^ σ₁ + t ^ σ₁ := add_le_add
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hfl_le hσ₁_pos) hB_nonneg)
          (Real.one_le_rpow ht.le hσ₁_pos)
      _ = (B + 1) * t ^ σ₁ := by ring
  have hI_anal : AnalyticOnNhd ℂ I {s : ℂ | σ₁ < s.re} :=
    (differentiableOn_id.mul (differentiableOn_mellin_Ioi_of_norm_le_rpow hS_meas
      (by linarith) hS_bound)).analyticOnNhd (isOpen_re_gt_dec σ₁)
  let Eζ : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1
  have hE_entire : AnalyticOnNhd ℂ Eζ Set.univ :=
    ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableOn).analyticOnNhd
      isOpen_univ
  have hE_anal : AnalyticOnNhd ℂ Eζ {s : ℂ | σ₁ < s.re} := hE_entire.mono (Set.subset_univ _)
  have hE'_anal : AnalyticOnNhd ℂ (deriv Eζ) {s : ℂ | σ₁ < s.re} :=
    hE_entire.deriv.mono (Set.subset_univ _)
  let LHS : ℂ → ℂ := fun s => -deriv Eζ s - Eζ s
  let RHS : ℂ → ℂ := fun s => I s * Eζ s
  have hLHS_anal : AnalyticOnNhd ℂ LHS {s : ℂ | σ₁ < s.re} :=
    (hE'_anal.differentiableOn.neg.sub hE_anal.differentiableOn).analyticOnNhd (isOpen_re_gt_dec σ₁)
  have hRHS_anal : AnalyticOnNhd ℂ RHS {s : ℂ | σ₁ < s.re} :=
    (hI_anal.differentiableOn.mul hE_anal.differentiableOn).analyticOnNhd (isOpen_re_gt_dec σ₁)
  have heq_gt2 : ∀ s : ℂ, 2 < s.re → LHS s = RHS s := by
    intro s hs2
    have hs1 : 1 < s.re := by linarith
    have hs_ne1 : s ≠ 1 := by intro h; rw [h] at hs1; norm_num at hs1
    have hψC_bigO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (2 : ℝ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, Eventually.of_forall fun n => ?_⟩
      have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k :=
        Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        one_mul]
      have hterm : ∀ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k ≤ (n : ℝ) := by
        intro k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          exact_mod_cast (zero_lt_one.trans_le (Finset.mem_Icc.mp hk).1)
        have h3 : Real.log (k : ℝ) ≤ (k : ℝ) :=
          (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
        have h4 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        linarith [ArithmeticFunction.vonMangoldt_le_log (n := k)]
      calc ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k
          ≤ ∑ _k ∈ Finset.Icc 1 n, (n : ℝ) := Finset.sum_le_sum hterm
        _ = (n : ℝ) ^ (2 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hLC : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s =
        s * ∫ t in Set.Ioi (1 : ℝ), (classicalChebyshevPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      rw [LSeries_eq_mul_integral_of_nonneg ArithmeticFunction.vonMangoldt
        (by norm_num : (0 : ℝ) ≤ 2) hs2 hψC_bigO (fun _ => ArithmeticFunction.vonMangoldt_nonneg)]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      congr 1; unfold classicalChebyshevPsi; push_cast; rfl
    have hintC : IntegrableOn
        (fun t : ℝ => (classicalChebyshevPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
      have hdom : IntegrableOn (fun t : ℝ => (1 : ℝ) * t ^ (2 - (s.re + 1))) (Set.Ioi (1 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : 2 - (s.re + 1) < -1) zero_lt_one).const_mul 1
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ => (classicalChebyshevPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)))
          (volume.restrict (Set.Ioi (1 : ℝ))) :=
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_of_countable classicalChebyshevPsi).comp
            measurable_id.nat_floor)).aestronglyMeasurable.mul
          (aestronglyMeasurable_ofReal_cpow_Ioi_dec (-(s + 1)))
      refine hdom.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hnn : 0 ≤ classicalChebyshevPsi ⌊t⌋₊ :=
        Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have hle : classicalChebyshevPsi ⌊t⌋₊ ≤ 1 * t ^ (2 : ℝ) := by
        have hterm : ∀ k ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt k ≤ (⌊t⌋₊ : ℝ) := by
          intro k hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := by
            exact_mod_cast (zero_lt_one.trans_le (Finset.mem_Icc.mp hk).1)
          have h3 : Real.log (k : ℝ) ≤ (k : ℝ) :=
            (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
          have h4 : (k : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          linarith [ArithmeticFunction.vonMangoldt_le_log (n := k)]
        calc classicalChebyshevPsi ⌊t⌋₊
            ≤ ∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (⌊t⌋₊ : ℝ) := Finset.sum_le_sum hterm
          _ = 1 * (⌊t⌋₊ : ℝ) ^ 2 := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
          _ ≤ 1 * t ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le ht0.le) 2) zero_le_one
          _ = 1 * t ^ (2 : ℝ) := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (-(s + 1)).re = -(s.re + 1) by simp]
      calc classicalChebyshevPsi ⌊t⌋₊ * t ^ (-(s.re + 1))
          ≤ (1 * t ^ (2 : ℝ)) * t ^ (-(s.re + 1)) :=
            mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht0.le _)
        _ = 1 * t ^ (2 - (s.re + 1)) := by
            rw [mul_assoc, ← Real.rpow_add ht0, sub_eq_add_neg]
    have hf2_eq : EqOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(s + 1)))
        (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi (1 : ℝ)) := by
      intro t ht
      dsimp only
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      calc (t : ℂ) * (t : ℂ) ^ (-(s + 1))
          = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(s + 1)) := by rw [Complex.cpow_one]
        _ = (t : ℂ) ^ (-s) := by rw [← Complex.cpow_add _ _ ht_ne]; congr 1; ring
    have hf2_int : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_cpow_of_lt (by simp; linarith : (-s).re < -1) zero_lt_one).congr_fun
        (fun t ht => (hf2_eq ht).symm) measurableSet_Ioi
    have hf2_val : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = 1 / (s - 1) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hf2_eq,
        integral_Ioi_cpow_of_lt (by simp; linarith : (-s).re < -1) zero_lt_one]
      simp only [Complex.ofReal_one, Complex.one_cpow]
      have hne : -s + 1 ≠ 0 := fun h => hs_ne1 (by linear_combination -h)
      have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
      field_simp [hne, hsub]; ring
    have hI_eq : I s = -deriv riemannZeta s / riemannZeta s - s / (s - 1) := by
      dsimp [I, S]
      have hsplit : ∫ t in Set.Ioi (1 : ℝ),
          ((classicalChebyshevPsi ⌊t⌋₊ - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
          (∫ t in Set.Ioi (1 : ℝ), (classicalChebyshevPsi ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) -
            (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
        rw [← integral_sub hintC hf2_int]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        push_cast; ring
      rw [hsplit, mul_sub, ← hLC,
        ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1, hf2_val]
      ring
    have hE_eq : Eζ s = (s - 1) * riemannZeta s := by
      dsimp [Eζ]
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs_ne1,
        DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    have hE'_eq : deriv Eζ s = (s - 1) * deriv riemannZeta s + riemannZeta s := by
      dsimp [Eζ]
      rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs_ne1,
        DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    have hζ_ne0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs1
    have hs1_ne0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
    dsimp [LHS, RHS]
    rw [hE'_eq, hE_eq, hI_eq]
    field_simp [hζ_ne0, hs1_ne0]
    ring
  have hev3 : LHS =ᶠ[𝓝 (3 : ℂ)] RHS := by
    filter_upwards [(isOpen_re_gt_dec 2).mem_nhds (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with s hs
    exact heq_gt2 s hs
  have heq_U := hLHS_anal.eqOn_of_preconnected_of_eventuallyEq hRHS_anal
    (isPreconnected_re_gt_dec σ₁) (by simp; linarith : (3 : ℂ) ∈ {s : ℂ | σ₁ < s.re}) hev3
  haveI : (𝓝[≠] ρ₀).NeBot := punctured_nhds_neBot ρ₀
  have hρ_ne1 : ρ₀ ≠ 1 := by intro h; rw [h] at hone; norm_num at hone
  have hE_ρ0 : Eζ ρ₀ = 0 := by
    dsimp [Eζ]
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hρ_ne1,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq, hzero, mul_zero]
  have hE_at : AnalyticAt ℂ Eζ ρ₀ := hE_entire ρ₀ (Set.mem_univ ρ₀)
  have hnot_ev0 : ¬(Eζ =ᶠ[𝓝 ρ₀] 0) := by
    intro hev0
    have hfreq : ∃ᶠ z in 𝓝[≠] ρ₀, Eζ z = 0 :=
      ((hev0.mono fun z hz => by simpa using hz).filter_mono nhdsWithin_le_nhds).frequently
    have hall0 := hE_entire.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ ρ₀) hfreq
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1 (hall0 (Set.mem_univ 1))
  obtain ⟨m, G, hG_at, hG_ne0, hE_pow⟩ :=
    (hE_at.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hnot_ev0
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    have hval := Filter.Eventually.self_of_nhds hE_pow
    simp only [h0, pow_zero, one_smul] at hval
    rw [hE_ρ0] at hval
    exact hG_ne0 hval.symm
  have hE_pow_mul : Eζ =ᶠ[𝓝 ρ₀] fun z : ℂ => (z - ρ₀) ^ m * G z := by
    simpa only [smul_eq_mul] using hE_pow
  have hderiv_pow : deriv Eζ =ᶠ[𝓝 ρ₀]
      fun z : ℂ => (m : ℂ) * (z - ρ₀) ^ (m - 1) * G z + (z - ρ₀) ^ m * deriv G z := by
    refine hE_pow_mul.deriv.trans ?_
    filter_upwards [hG_at.eventually_analyticAt] with z hz
    have hd1 : HasDerivAt (fun w : ℂ => (w - ρ₀) ^ m) ((m : ℂ) * (z - ρ₀) ^ (m - 1)) z := by
      simpa using ((hasDerivAt_id z).sub_const ρ₀).pow m
    exact (hd1.mul hz.differentiableAt.hasDerivAt).deriv
  have hU_nhds : {s : ℂ | σ₁ < s.re} ∈ 𝓝 ρ₀ := (isOpen_re_gt_dec σ₁).mem_nhds hσ₁_high
  have hcancel_ev : ∀ᶠ z in 𝓝[≠] ρ₀,
      (m : ℂ) * G z = -(z - ρ₀) * deriv G z - (1 + I z) * (z - ρ₀) * G z := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hU_nhds, hE_pow_mul, hderiv_pow] with z hzU hzE hzE' hzne
    have hode : LHS z = RHS z := heq_U hzU
    dsimp [LHS, RHS] at hode
    rw [hzE, hzE'] at hode
    have hpow_split : (z - ρ₀) ^ m = (z - ρ₀) ^ (m - 1) * (z - ρ₀) := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    apply mul_left_cancel₀ (pow_ne_zero (m - 1) (sub_ne_zero.mpr hzne))
    linear_combination -hode - (1 + I z) * G z * hpow_split - deriv G z * hpow_split
  have hG_cont : ContinuousAt G ρ₀ := hG_at.continuousAt
  have hG'_cont : ContinuousAt (deriv G) ρ₀ := hG_at.deriv.continuousAt
  have hI_cont : ContinuousAt I ρ₀ := (hI_anal ρ₀ hσ₁_high).continuousAt
  have htend_lhs : Tendsto (fun z : ℂ => (m : ℂ) * G z) (𝓝[≠] ρ₀) (𝓝 ((m : ℂ) * G ρ₀)) :=
    (continuousAt_const.mul hG_cont).mono_left inf_le_left
  have htend_rhs : Tendsto
      (fun z : ℂ => -(z - ρ₀) * deriv G z - (1 + I z) * (z - ρ₀) * G z) (𝓝[≠] ρ₀) (𝓝 0) := by
    have hc : ContinuousAt
        (fun z : ℂ => -(z - ρ₀) * deriv G z - (1 + I z) * (z - ρ₀) * G z) ρ₀ :=
      (((continuousAt_id.sub continuousAt_const).neg.mul hG'_cont).sub
        (((continuousAt_const.add hI_cont).mul
          (continuousAt_id.sub continuousAt_const)).mul hG_cont))
    have hval0 : -(ρ₀ - ρ₀) * deriv G ρ₀ - (1 + I ρ₀) * (ρ₀ - ρ₀) * G ρ₀ = 0 := by ring
    rw [← hval0]
    exact hc.mono_left inf_le_left
  have hmG_zero : (m : ℂ) * G ρ₀ = 0 :=
    tendsto_nhds_unique htend_lhs (htend_rhs.congr' (EventuallyEq.symm hcancel_ev))
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hG_ne0 hmG_zero

/-- **Unconditional Standalone `ζ(s)` First-Power Prime Oscillation**:
If `ζ(ρ₀) = 0` with `Re ρ₀ < 1` and `1 / 2 < σ₁ < Re ρ₀`, then for every `C ≥ 0` and every `N₀ ∈ ℕ`,
there exists `N ≥ N₀` (`N ≥ 1`) such that `|classicalPrimeTheta N - N| > C · N^σ₁`. -/
theorem zetaOffLineZero_forces_primeTheta_oscillation
    {ρ₀ : ℂ} (hone : ρ₀.re < 1) (hzero : riemannZeta ρ₀ = 0)
    {σ₁ : ℝ} (hσ₁_low : 1 / 2 < σ₁) (hσ₁_high : σ₁ < ρ₀.re)
    (C : ℝ) (hC : 0 ≤ C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ C * (N : ℝ) ^ σ₁ < |classicalPrimeTheta N - (N : ℝ)| := by
  let δ : ℝ := (σ₁ - 1 / 2) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let C_big : ℝ := C + 2 / δ ^ 2 + 1
  have hC_big : 0 ≤ C_big := by
    have : 0 ≤ 2 / δ ^ 2 := by positivity
    dsimp [C_big]; linarith
  obtain ⟨N, hNN₀, hN1, hosc⟩ := zetaOffLineZero_forces_classicalChebyshev_oscillation
    hone hzero hσ₁_low hσ₁_high C_big hC_big N₀
  refine ⟨N, hNN₀, hN1, ?_⟩
  rcases classicalChebyshevPsi_sub_primeTheta_bounds hN1 with ⟨hrem_nonneg, hrem_le⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
  have hlog_rpow : Real.log (N : ℝ) ≤ (N : ℝ) ^ δ / δ := Real.log_le_rpow_div hN_pos.le hδ
  have hlog_sq : (Real.log (N : ℝ)) ^ 2 ≤ ((N : ℝ) ^ δ) ^ 2 / δ ^ 2 := by
    have hmul := mul_le_mul hlog_rpow hlog_rpow hlogN_nonneg (by positivity)
    calc (Real.log (N : ℝ)) ^ 2 = Real.log (N : ℝ) * Real.log (N : ℝ) := sq _
      _ ≤ ((N : ℝ) ^ δ / δ) * ((N : ℝ) ^ δ / δ) := hmul
      _ = ((N : ℝ) ^ δ) ^ 2 / δ ^ 2 := by ring
  have hrpow_comb : Real.sqrt (N : ℝ) * ((N : ℝ) ^ δ) ^ 2 ≤ (N : ℝ) ^ σ₁ := by
    rw [Real.sqrt_eq_rpow, sq, ← mul_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp [δ]; linarith)
  have hrem_rpow : classicalChebyshevPsi N - classicalPrimeTheta N ≤
      (2 / δ ^ 2) * (N : ℝ) ^ σ₁ := by
    calc classicalChebyshevPsi N - classicalPrimeTheta N
        ≤ 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := hrem_le
      _ ≤ 2 * Real.sqrt (N : ℝ) * (((N : ℝ) ^ δ) ^ 2 / δ ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      _ = (2 / δ ^ 2) * (Real.sqrt (N : ℝ) * ((N : ℝ) ^ δ) ^ 2) := by ring
      _ ≤ (2 / δ ^ 2) * (N : ℝ) ^ σ₁ :=
          mul_le_mul_of_nonneg_left hrpow_comb (by positivity)
  have htri : |classicalChebyshevPsi N - (N : ℝ)| ≤
      |classicalPrimeTheta N - (N : ℝ)| + (classicalChebyshevPsi N - classicalPrimeTheta N) := by
    have heq : classicalChebyshevPsi N - (N : ℝ) =
        (classicalPrimeTheta N - (N : ℝ)) + (classicalChebyshevPsi N - classicalPrimeTheta N) := by
      ring
    rw [heq]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hrem_nonneg])
  have hpow_pos : 0 < (N : ℝ) ^ σ₁ := Real.rpow_pos_of_pos hN_pos _
  have hsplit_C : C_big * (N : ℝ) ^ σ₁ =
      C * (N : ℝ) ^ σ₁ + (2 / δ ^ 2) * (N : ℝ) ^ σ₁ + (N : ℝ) ^ σ₁ := by
    dsimp [C_big]; ring
  linarith

/-- **Unconditional Single-Hypothesis `ζ`-RH Reduction (`RiemannHypothesis` alone)**:
Completely decoupled from `β(s)`, if `|ϑ(N) - N| ≤ C_σ · N^σ` eventually for every `σ ∈ (1 / 2, 1)`,
then `RiemannHypothesis` holds. -/
theorem unconditional_primeTheta_implies_zetaRH
    (h_zeta_cheb : ∀ σ : ℝ, 1 / 2 < σ → σ < 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |classicalPrimeTheta N - (N : ℝ)| ≤ C * (N : ℝ) ^ σ) :
    RiemannHypothesis := by
  rw [riemannHypothesis_iff_rightStripFree]
  intro ρ₀ hhalf hone hzero
  let σ₁ : ℝ := (1 / 2 + ρ₀.re) / 2
  have hσ₁_low : 1 / 2 < σ₁ := by dsimp [σ₁]; linarith
  have hσ₁_high : σ₁ < ρ₀.re := by dsimp [σ₁]; linarith
  obtain ⟨C, hC, N₀, hbound⟩ := h_zeta_cheb σ₁ hσ₁_low (hσ₁_high.trans hone)
  obtain ⟨N, hNN₀, _, hosc⟩ :=
    zetaOffLineZero_forces_primeTheta_oscillation hone hzero hσ₁_low hσ₁_high C hC N₀
  exact not_lt_of_ge (hbound N hNN₀) hosc

end
end F1.ThetaLinkModel
