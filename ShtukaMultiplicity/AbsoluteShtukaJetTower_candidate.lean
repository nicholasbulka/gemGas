import F1.ThetaLinkModel.DefectCocycle_candidate
import F1.ThetaLinkModel.TwoLegs_candidate
import ShtukaMultiplicity.PolyaLambdaRingMultiplicity_candidate

/-!
# Iterated Two-Leg Absolute Shtuka Towers, Buium's CM `Λ`-Ring `p`-Derivation (`𝔽_{1^4}` Constants), and Multi-Prime Siegel–Hasse Jet Sections

> **STATUS: ACTIVE FRONTIER (Native Absolute Shtuka Formulation — Zero Tensor / Radix Vocabulary)**

This module pushes the multiplicity engine directly inside the native **Absolute Shtuka**
architecture (`TwoLegs_candidate`, `WronskianDefect_candidate`, `DefectCocycle_candidate`,
`CayleyTreeTwoLegShtuka_candidate`, and `PolyaLambdaRingMultiplicity_candidate`):

1. **Iterated Two-Leg Absolute Shtuka Towers (`m`-Step Frobenius Base-Change vs. `m`-Fold Chained Hecke Modification)**:
   - On any `ℤ[i]`-module `A`, every `1`-step two-leg solution `LegSolution (gaussLeg (φ - 1)) P Q`
     lifts canonically to an `m`-step Frobenius tower solution
     `LegSolution (gaussLeg (φ^m - 1)) ((∑_{k < m} φ^k) • P) Q`.
   - On the lemniscatic period torus `ℂ / ℤ[i]`:
     * The `m`-step Frobenius-iterated two-leg shtuka `[π̄^m - 1] Q = P` at a split prime
       `p = π π̄` has exact solution count `|p^m + 1 - 2 Re(π^m)| = #E(𝔽_{p^m}) > 0`.
     * The `m`-fold chained Hecke modification `[(π̄ - 1)^m] Q = P` has exact solution count
       `|p + 1 - 2 Re(π)|^m = (#E(𝔽_p))^m` (and `(p + 1)^(2 m) = (#E(𝔽_{p^2}))^m` at inert primes).
   - **Dwork–Witt–Borger `p^r` Ghost Congruence on Shtuka Point Counts**:
     For **every** odd prime `p` (both split `p ≡ 1 (mod 4)` and inert `p ≡ 3 (mod 4)`) and
     **every** multiplicity `r ≥ 1`, the iterated two-leg shtuka point counts `N_m(p) = #E(𝔽_{p^m})`
     satisfy `p^r ∣ (N_{p^r}(p) - N_{p^(r - 1)}(p))`, certifying by Dwork's integrality criterion
     that `(N_m(p))_{m ≥ 1}` is a genuine Borger `𝔽₁` / `Λ`-ring Witt ghost vector.

2. **Buium's CM `Λ`-Ring Arithmetic Jet / `p`-Derivation `δ_p` on `ℤ[i]` & Exact `𝔽_{1^4}` Constant Locus**:
   - Whereas the untwisted integer Fermat quotient `(n - n^p) / p` in `WronskianDefect_candidate`
     fails divisibility by `p` on `ℤ[i]` at every inert prime `p ≡ 3 (mod 4)`, twisting by Borger's
     CM `Λ`-ring Frobenius lift `ψ_p = gaussianLambdaPsi p` defines Buium's arithmetic `p`-derivation
     `gaussianBuiumDeriv p : ℤ[i] → ℤ[i]` across **all odd primes** (split and inert):
     * `(p : ℤ[i]) * δ_p(z) = ψ_p(z) - z^p`;
     * `ψ_p`-twisted Leibniz rule `δ_p(w z) = ψ_p(w) δ_p(z) + z^p δ_p(w)`;
     * homogeneous degree-`p` additive Witt cocycle `p * addDefect (δ_p) w z = w^p + z^p - (w + z)^p`;
     * prime-power jet amplification `p^(r - 1) ∣ δ_p(z^(p^(r - 1)))` for all `r ≥ 1`;
     * **Exact `𝔽_{1^4}` Constant Locus**: for **every** odd prime `p` (split or inert!),
       `δ_p(z) = 0 ↔ z ∈ {0, 1, -1, i, -i}`—precisely the three finite branch points `{0, 1, -1}`
       of `v^2 = u^3 - u` together with its CM quarter-turn units `{±i}` (`{0} ∪ μ_4`).

3. **Global Multi-Prime Siegel–Hasse Auxiliary Jet Section over `ℤ[X]` (`p^m` Valuation Amplification)**:
   - For **any** finite set `S` of primes, multiplicity `m ≥ 1`, degree `D ≥ 1`, coefficient bound
     `H ≥ 1` satisfying `(∏_{p ∈ S} p)^(m (m + 1) / 2) < (H + 1)^D`, and local targets `u : ℕ → ℤ`,
     constructs **one global nonzero integer polynomial `F ∈ ℤ[X]`** with `F.natDegree < D` and
     `|F.coeff n| ≤ H` whose Taylor–Hasse jet satisfies `p^(m - k) ∣ (hasseDeriv k F).eval (u p)`
     for all `p ∈ S` and `0 ≤ k < m`, forcing **`(∏_{p ∈ S} p^m) ∣ F.eval x_0`** at every integer
     `x_0` satisfying `∀ p ∈ S, p ∣ (x_0 - u p)` (and revealing the exact `m (m + 1) / 2` 1D
     filtration cost versus `2`-leg linear-in-`m` shtuka correspondences).
-/

namespace F1.ThetaLinkModel
noncomputable section

open scoped BigOperators Classical Polynomial
open Polynomial

/-!
## 1. Iterated Two-Leg Absolute Shtuka Towers & Dwork–Witt–Borger `p^r` Ghost Congruences
-/

/-- **Two-Leg Shtuka Frobenius Tower Lift**:
On any `ℤ[i]`-module `A`, every `1`-step solution `Q` of `[φ - 1] Q = P` (`LegSolution (gaussLeg (φ - 1)) P Q`)
is canonically an `m`-step Frobenius tower solution of `[φ^m - 1] Q = (∑_{k < m} φ^k) • P`. -/
theorem legSolution_frobenius_tower_lift {A : Type*} [AddCommGroup A] [Module GaussianInt A]
    (φ : GaussianInt) (m : ℕ) {P Q : A}
    (h1 : LegSolution (gaussLeg (φ - 1)) P Q) :
    LegSolution (gaussLeg (φ ^ m - 1)) ((∑ k ∈ Finset.range m, φ ^ k) • P) Q := by
  unfold LegSolution gaussLeg at h1 ⊢
  simp only [DistribSMul.toAddMonoidHom_apply] at h1 ⊢
  have hgeom : (∑ k ∈ Finset.range m, φ ^ k) * (φ - 1) = φ ^ m - 1 :=
    geom_sum_mul φ m
  rw [← h1, ← mul_smul, hgeom]

/-- The `m`-th Frobenius-iterated two-leg shtuka point count `N(π̄^m - 1) = N(π)^m + 1 - 2 Re(π^m)`
at a split prime `p = π π̄`. -/
def splitShtukaIterCount (π : GaussianInt) (m : ℕ) : ℤ :=
  Zsqrtd.norm (star π ^ m - 1)

theorem splitShtukaIterCount_eq (π : GaussianInt) (m : ℕ) :
    splitShtukaIterCount π m = (Zsqrtd.norm π) ^ m + 1 - 2 * (π ^ m).re := by
  unfold splitShtukaIterCount
  have hnorm_pow : Zsqrtd.norm (π ^ m) = (Zsqrtd.norm π) ^ m := by
    induction m with
    | zero => simp [Zsqrtd.norm]
    | succ m ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]
  have hstar_pow : (star π) ^ m = star (π ^ m) :=
    (map_pow gaussianConjRingHom π m).symm
  rw [hstar_pow, norm_star_sub_one, hnorm_pow]

/-- **Exact Solution Counts of `m`-Step Frobenius-Iterated & `m`-Fold Chained Two-Leg Shtukas on `ℂ / ℤ[i]`**:
1. At any split prime `p = π π̄` and any `m ≥ 1`, `[π̄^m - 1] Q = P` has
   `(p^m + 1 - 2 * (π^m).re).natAbs > 0` solutions on `ℂ / ℤ[i]`.
2. The `m`-fold chained Hecke modification `[(π̄ - 1)^m] Q = P` has
   `((p + 1 - 2 * π.re).natAbs)^m` solutions on `ℂ / ℤ[i]`.
3. At any prime `p` (in particular every inert prime `p ≡ 3 (mod 4)`), the `m`-fold chained
   modification `[(-(p + 1))^m] Q = P` has `(p + 1)^(2 * m)` solutions on `ℂ / ℤ[i]`. -/
theorem natCard_iterated_and_chained_twoLegShtukaSolutions
    {p : ℕ} (hp : Nat.Prime p) (P : GaussianPeriodTorus) :
    (∀ {π : GaussianInt} {m : ℕ}, (p : GaussianInt) = π * star π → 1 ≤ m →
      Nat.card (TwoLegShtukaSolutions (star π ^ m - 1) P) =
        ((p : ℤ) ^ m + 1 - 2 * (π ^ m).re).natAbs ∧
      0 < Nat.card (TwoLegShtukaSolutions (star π ^ m - 1) P)) ∧
    (∀ {π : GaussianInt} (m : ℕ), (p : GaussianInt) = π * star π →
      Nat.card (TwoLegShtukaSolutions ((star π - 1) ^ m) P) =
        (((p : ℤ) + 1 - 2 * π.re).natAbs) ^ m) ∧
    (∀ m : ℕ,
      Nat.card (TwoLegShtukaSolutions ((-((p : GaussianInt) + 1)) ^ m) P) =
        (p + 1) ^ (2 * m)) := by
  have hnorm_pow : ∀ (α : GaussianInt) (m : ℕ), Zsqrtd.norm (α ^ m) = (Zsqrtd.norm α) ^ m := by
    intro α m
    induction m with
    | zero => simp [Zsqrtd.norm]
    | succ m ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]
  have hπ_norm : ∀ {π : GaussianInt}, (p : GaussianInt) = π * star π → Zsqrtd.norm π = (p : ℤ) := by
    intro π hfac
    have hre := congrArg Zsqrtd.re hfac
    simp only [Zsqrtd.re_natCast, Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star] at hre
    simp only [Zsqrtd.norm]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro π m hfac hm
    have hnp : Zsqrtd.norm π = (p : ℤ) := hπ_norm hfac
    have hstar_norm : Zsqrtd.norm (star π ^ m) = (p : ℤ) ^ m := by
      rw [hnorm_pow, Zsqrtd.norm_conj, hnp]
    have hp_ge2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have hpm_gt1 : (1 : ℤ) < (p : ℤ) ^ m := by
      calc (1 : ℤ) < 2 ^ 1 := by norm_num
        _ ≤ (p : ℤ) ^ 1 := by linarith
        _ ≤ (p : ℤ) ^ m := pow_le_pow_right₀ (by linarith) hm
    have hne0 : star π ^ m - 1 ≠ 0 := by
      intro h0
      have heq : star π ^ m = 1 := sub_eq_zero.mp h0
      rw [heq] at hstar_norm
      have h1 : Zsqrtd.norm (1 : GaussianInt) = 1 := by simp [Zsqrtd.norm]
      rw [h1] at hstar_norm
      linarith
    have hcard := natCard_twoLegShtukaSolutions hne0 P
    have heq_norm : (star π ^ m - 1).norm = (p : ℤ) ^ m + 1 - 2 * (π ^ m).re := by
      have := splitShtukaIterCount_eq π m
      unfold splitShtukaIterCount at this
      rwa [hnp] at this
    rw [heq_norm] at hcard
    refine ⟨hcard, ?_⟩
    rw [hcard]
    have hnorm_pos : 0 < (star π ^ m - 1).norm := by
      have hsq : (star π ^ m - 1).norm = (star π ^ m - 1).re ^ 2 + (star π ^ m - 1).im ^ 2 := by
        simp only [Zsqrtd.norm]; ring
      rw [hsq]
      by_contra hle
      have hr0 : (star π ^ m - 1).re = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (star π ^ m - 1).re, sq_nonneg (star π ^ m - 1).im])
      have hi0 : (star π ^ m - 1).im = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (star π ^ m - 1).re, sq_nonneg (star π ^ m - 1).im])
      apply hne0
      ext <;> simp [hr0, hi0]
    rw [heq_norm] at hnorm_pos
    exact Int.natAbs_pos.mpr (ne_of_gt hnorm_pos)
  · intro π m hfac
    have hnp : Zsqrtd.norm π = (p : ℤ) := hπ_norm hfac
    have hne1 : star π - 1 ≠ 0 := by
      intro h0
      have heq : star π = 1 := sub_eq_zero.mp h0
      have hn : Zsqrtd.norm (star π) = 1 := by rw [heq]; simp [Zsqrtd.norm]
      rw [Zsqrtd.norm_conj, hnp] at hn
      have hp2 := hp.two_le
      omega
    have hne_m : (star π - 1) ^ m ≠ 0 := by
      intro h0
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at h0
      · have hnorm0 : Zsqrtd.norm ((star π - 1) ^ m) = 0 := by rw [h0]; simp [Zsqrtd.norm]
        rw [hnorm_pow] at hnorm0
        have hbase0 : Zsqrtd.norm (star π - 1) = 0 := eq_zero_of_pow_eq_zero hnorm0
        apply hne1
        have hsq : Zsqrtd.norm (star π - 1) = (star π - 1).re ^ 2 + (star π - 1).im ^ 2 := by
          simp only [Zsqrtd.norm]; ring
        rw [hsq] at hbase0
        ext
        · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (star π - 1).re, sq_nonneg (star π - 1).im])
        · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (star π - 1).re, sq_nonneg (star π - 1).im])
    rw [natCard_twoLegShtukaSolutions hne_m P, hnorm_pow, norm_star_sub_one_of_norm_eq hnp,
      Int.natAbs_pow]
  · intro m
    have hbase_norm : Zsqrtd.norm (-((p : GaussianInt) + 1)) = ((p : ℤ) + 1) ^ 2 := by
      simp only [Zsqrtd.norm]
      simp
      ring
    have hne_m : (-((p : GaussianInt) + 1)) ^ m ≠ 0 := by
      intro h0
      have hnorm0 : Zsqrtd.norm ((-((p : GaussianInt) + 1)) ^ m) = 0 := by
        rw [h0]; simp [Zsqrtd.norm]
      rw [hnorm_pow, hbase_norm, ← pow_mul] at hnorm0
      have hp_pos : (0 : ℤ) < (p : ℤ) + 1 := by positivity
      exact ne_of_gt (pow_pos hp_pos (2 * m)) hnorm0
    rw [natCard_twoLegShtukaSolutions hne_m P, hnorm_pow, hbase_norm, ← pow_mul]
    have hcast : (((p : ℤ) + 1) ^ (2 * m)).natAbs = (p + 1) ^ (2 * m) := by
      have h1 : ((p : ℤ) + 1) = ((p + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [h1, ← Int.natCast_pow, Int.natAbs_natCast]
    exact hcast

/-- The `m`-th Frobenius shtuka point count `#E(𝔽_{p^m})` of `v^2 = u^3 - u` at an inert prime
`p ≡ 3 (mod 4)` (where `Frob_p^2 = -p`, so trace is `0` for odd `m` and `2 (-p)^(m / 2)` for even `m`). -/
def inertShtukaIterCount (p m : ℕ) : ℤ :=
  (p : ℤ) ^ m + 1 - if m % 2 = 0 then 2 * (-(p : ℤ)) ^ (m / 2) else 0

private lemma le_pow_pred_of_two_le {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r) :
    r ≤ p ^ (r - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
      have ih' := ih (by omega)
      calc m + 1 + 1 ≤ 2 * (m + 1) := by omega
        _ ≤ p * p ^ m := Nat.mul_le_mul hp ih'
        _ = p ^ (m + 1) := by rw [pow_succ']

/-- **Dwork–Witt–Borger `p^r` Ghost Congruence on Iterated Two-Leg Shtuka Point Counts**:
1. At **every** split prime `p ≡ 1 (mod 4)` (`p = π π̄`) and **every** `r ≥ 1`,
   `p^r ∣ (splitShtukaIterCount π (p^r) - splitShtukaIterCount π (p^(r - 1)))`.
2. At **every** inert prime `p ≡ 3 (mod 4)` and **every** `r ≥ 1`,
   `p^r ∣ (inertShtukaIterCount p (p^r) - inertShtukaIterCount p (p^(r - 1)))`.
By Dwork's integrality criterion, `(N_m(p))_{m ≥ 1}` is a genuine Borger `𝔽₁` / `Λ`-ring
Witt ghost vector at every odd prime `p`. -/
theorem lemniscatic_shtuka_weil_ghost_prime_pow_dvd :
    (∀ {p r : ℕ} {π : GaussianInt}, Nat.Prime p → p % 4 = 1 →
      Zsqrtd.norm π = (p : ℤ) → 1 ≤ r →
      (p : ℤ) ^ r ∣
        splitShtukaIterCount π (p ^ r) - splitShtukaIterCount π (p ^ (r - 1))) ∧
    (∀ {p r : ℕ}, Nat.Prime p → p % 4 = 3 → 1 ≤ r →
      (p : ℤ) ^ r ∣
        inertShtukaIterCount p (p ^ r) - inertShtukaIterCount p (p ^ (r - 1))) := by
  have hpow_diff_dvd : ∀ {p r : ℕ}, Nat.Prime p → 1 ≤ r →
      (p : ℤ) ^ r ∣ (p : ℤ) ^ (p ^ r) - (p : ℤ) ^ (p ^ (r - 1)) := by
    intro p r hp hr
    have hr_le1 : r ≤ p ^ (r - 1) := le_pow_pred_of_two_le hp.two_le hr
    have hr_le2 : r ≤ p ^ r := le_trans hr_le1 (Nat.pow_le_pow_right hp.pos (by omega))
    exact dvd_sub (pow_dvd_pow (p : ℤ) hr_le2) (pow_dvd_pow (p : ℤ) hr_le1)
  refine ⟨?_, ?_⟩
  · intro p r π hp hp1 hnorm hr
    rw [splitShtukaIterCount_eq, splitShtukaIterCount_eq, hnorm]
    have hp2 : p ≠ 2 := by omega
    have hpsi_id : gaussianLambdaPsi p = RingHom.id GaussianInt := by
      unfold gaussianLambdaPsi
      rw [if_neg (by omega : p % 4 ≠ 3)]
    have hdvd_gauss :=
      gaussianLambdaPsi_lambdaRing_and_prime_pow_multiplicity.2.2.1 p hp hp2 hr π
    rw [hpsi_id, RingHom.id_apply] at hdvd_gauss
    rcases hdvd_gauss with ⟨q, hq⟩
    have hpr_cast : ((p : GaussianInt) ^ r) = ((p ^ r : ℕ) : GaussianInt) :=
      (Nat.cast_pow p r).symm
    rw [hpr_cast] at hq
    have hre_eq := congrArg Zsqrtd.re hq
    simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast,
      neg_mul, one_mul, zero_mul] at hre_eq
    push_cast at hre_eq
    have htrace_dvd : (p : ℤ) ^ r ∣ 2 * ((π ^ (p ^ r)).re - (π ^ (p ^ (r - 1))).re) := by
      refine ⟨-2 * q.re, ?_⟩
      linear_combination -2 * hre_eq
    have hdiff_eq :
        ((p : ℤ) ^ (p ^ r) + 1 - 2 * (π ^ (p ^ r)).re) -
          ((p : ℤ) ^ (p ^ (r - 1)) + 1 - 2 * (π ^ (p ^ (r - 1))).re) =
        ((p : ℤ) ^ (p ^ r) - (p : ℤ) ^ (p ^ (r - 1))) -
          2 * ((π ^ (p ^ r)).re - (π ^ (p ^ (r - 1))).re) := by
      ring
    rw [hdiff_eq]
    exact dvd_sub (hpow_diff_dvd hp hr) htrace_dvd
  · intro p r hp hp3 hr
    unfold inertShtukaIterCount
    have hodd_pow : ∀ n : ℕ, p ^ n % 2 ≠ 0 := by
      intro n
      have hodd_p : Odd p := ⟨p / 2, by omega⟩
      rcases hodd_p.pow (n := n) with ⟨k, hk⟩
      omega
    rw [if_neg (hodd_pow r), if_neg (hodd_pow (r - 1))]
    have hsimp : ((p : ℤ) ^ (p ^ r) + 1 - 0) - ((p : ℤ) ^ (p ^ (r - 1)) + 1 - 0) =
        (p : ℤ) ^ (p ^ r) - (p : ℤ) ^ (p ^ (r - 1)) := by ring
    rw [hsimp]
    exact hpow_diff_dvd hp hr

/-!
## 2. Buium's CM `Λ`-Ring Arithmetic Jet / `p`-Derivation `δ_p` on `ℤ[i]` & `𝔽_{1^4}` Constants
-/

/-- **Buium's CM `Λ`-Ring Arithmetic `p`-Derivation on `ℤ[i]`**:
`δ_p(z) = (ψ_p(z) - z^p) / p`, where `ψ_p = gaussianLambdaPsi p` (`id` at split primes,
`conj` at inert primes). Extends `fermatQuot` from `ℤ` (`WronskianDefect_candidate`) to `ℤ[i]`
across **all** odd primes. -/
def gaussianBuiumDeriv (p : ℕ) (z : GaussianInt) : GaussianInt :=
  ⟨(gaussianLambdaPsi p z - z ^ p).re / (p : ℤ),
   (gaussianLambdaPsi p z - z ^ p).im / (p : ℤ)⟩

/-- Exact lifting identity `(p : ℤ[i]) * δ_p(z) = ψ_p(z) - z^p` for **every** odd prime `p`
(both split and inert) and every `z ∈ ℤ[i]`. -/
theorem mul_gaussianBuiumDeriv {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (z : GaussianInt) :
    (p : GaussianInt) * gaussianBuiumDeriv p z = gaussianLambdaPsi p z - z ^ p := by
  have hdvd : (p : GaussianInt) ∣ gaussianLambdaPsi p z - z ^ p := by
    have h := gaussianLambdaPsi_lambdaRing_and_prime_pow_multiplicity.2.2.1 p hp hp2
      (r := 1) (by omega) z
    simpa using h
  rcases hdvd with ⟨q, hq⟩
  have hre_dvd : (p : ℤ) ∣ (gaussianLambdaPsi p z - z ^ p).re := by
    refine ⟨q.re, ?_⟩
    have h := congrArg Zsqrtd.re hq
    simpa using h
  have him_dvd : (p : ℤ) ∣ (gaussianLambdaPsi p z - z ^ p).im := by
    refine ⟨q.im, ?_⟩
    have h := congrArg Zsqrtd.im hq
    simpa using h
  ext
  · simp [gaussianBuiumDeriv]
    exact Int.mul_ediv_cancel' hre_dvd
  · simp [gaussianBuiumDeriv]
    exact Int.mul_ediv_cancel' him_dvd

private lemma gaussianInt_natCast_mul_cancel {p : ℕ} (hp0 : p ≠ 0) {x y : GaussianInt}
    (h : (p : GaussianInt) * x = (p : GaussianInt) * y) : x = y := by
  have hre := congrArg Zsqrtd.re h
  have him := congrArg Zsqrtd.im h
  simp at hre him
  ext
  · exact hre.resolve_right hp0
  · exact him.resolve_right hp0

/-- **Buium's Twisted Leibniz Rule, Degree-`p` Witt Cocycle, and `p^(r - 1)` Jet Amplification**:
For **every** odd prime `p` (both split and inert) and all `l, w, z ∈ ℤ[i]`:
1. `δ_p(w * z) = ψ_p(w) * δ_p(z) + z^p * δ_p(w)`;
2. `(p : ℤ[i]) * addDefect (δ_p) w z = w^p + z^p - (w + z)^p`;
3. `addDefect (δ_p) (l * w) (l * z) = l^p * addDefect (δ_p) w z`;
4. For every `r ≥ 1`, `(p : ℤ[i])^(r - 1) ∣ δ_p(z^(p^(r - 1)))`. -/
theorem gaussianBuiumDeriv_leibniz_cocycle_and_jet_tower {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (∀ w z : GaussianInt,
      gaussianBuiumDeriv p (w * z) =
        gaussianLambdaPsi p w * gaussianBuiumDeriv p z + z ^ p * gaussianBuiumDeriv p w) ∧
    (∀ w z : GaussianInt,
      (p : GaussianInt) * addDefect (gaussianBuiumDeriv p) w z =
        w ^ p + z ^ p - (w + z) ^ p) ∧
    (∀ l w z : GaussianInt,
      addDefect (gaussianBuiumDeriv p) (l * w) (l * z) =
        l ^ p * addDefect (gaussianBuiumDeriv p) w z) ∧
    (∀ {r : ℕ}, 1 ≤ r → ∀ z : GaussianInt,
      (p : GaussianInt) ^ (r - 1) ∣ gaussianBuiumDeriv p (z ^ (p ^ (r - 1)))) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hcocycle : ∀ w z : GaussianInt,
      (p : GaussianInt) * addDefect (gaussianBuiumDeriv p) w z =
        w ^ p + z ^ p - (w + z) ^ p := by
    intro w z
    have hw := mul_gaussianBuiumDeriv hp hp2 w
    have hz := mul_gaussianBuiumDeriv hp hp2 z
    have hwz := mul_gaussianBuiumDeriv hp hp2 (w + z)
    rw [map_add] at hwz
    unfold addDefect
    linear_combination hwz - hw - hz
  refine ⟨?_, hcocycle, ?_, ?_⟩
  · intro w z
    apply gaussianInt_natCast_mul_cancel hp0
    have hw := mul_gaussianBuiumDeriv hp hp2 w
    have hz := mul_gaussianBuiumDeriv hp hp2 z
    have hwz := mul_gaussianBuiumDeriv hp hp2 (w * z)
    rw [map_mul, mul_pow] at hwz
    linear_combination hwz - gaussianLambdaPsi p w * hz - z ^ p * hw
  · intro l w z
    apply gaussianInt_natCast_mul_cancel hp0
    have h1 := hcocycle (l * w) (l * z)
    have h2 := hcocycle w z
    have hadd : l * w + l * z = l * (w + z) := by ring
    rw [hadd, mul_pow, mul_pow, mul_pow] at h1
    linear_combination h1 - l ^ p * h2
  · intro r hr z
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hdvd := gaussianLambdaPsi_lambdaRing_and_prime_pow_multiplicity.2.2.1 p hp hp2
      (r := m + 1) (by omega) z
    simp only [Nat.add_sub_cancel] at hdvd
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    apply gaussianInt_natCast_mul_cancel hp0
    have hpow_m : (z ^ (p ^ m)) ^ p = z ^ (p ^ (m + 1)) := by
      rw [← pow_mul, ← pow_succ]
    rw [mul_gaussianBuiumDeriv hp hp2 (z ^ (p ^ m)), hpow_m, hq, pow_succ']
    ring

/-- **Exact `𝔽_{1^4}` Constant Locus of Buium's CM `p`-Derivation (`ker δ_p = {0} ∪ μ_4`)**:
For **every** odd prime `p` (both split `p ≡ 1 (mod 4)` and inert `p ≡ 3 (mod 4)`!) and
every `z ∈ ℤ[i]`,
`gaussianBuiumDeriv p z = 0 ↔ z ∈ ({0, 1, -1, ⟨0, 1⟩, ⟨0, -1⟩} : Finset GaussianInt)`—
precisely the three finite branch points `{0, 1, -1}` of the lemniscatic curve `v^2 = u^3 - u`
together with its CM quarter-turn automorphisms `{±i}`. -/
theorem gaussianBuiumDeriv_eq_zero_iff_mem_F14 {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (z : GaussianInt) :
    gaussianBuiumDeriv p z = 0 ↔
      z ∈ ({0, 1, -1, (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)} : Finset GaussianInt) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hzero_iff : gaussianBuiumDeriv p z = 0 ↔ gaussianLambdaPsi p z = z ^ p := by
    constructor
    · intro h0
      have hmul := mul_gaussianBuiumDeriv hp hp2 z
      rw [h0, mul_zero] at hmul
      exact sub_eq_zero.mp hmul.symm
    · intro heq
      apply gaussianInt_natCast_mul_cancel hp0
      rw [mul_gaussianBuiumDeriv hp hp2 z, heq, sub_self, mul_zero]
  rw [hzero_iff]
  have hnorm_pow : ∀ (α : GaussianInt) (m : ℕ), Zsqrtd.norm (α ^ m) = (Zsqrtd.norm α) ^ m := by
    intro α m
    induction m with
    | zero => simp [Zsqrtd.norm]
    | succ m ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]
  have hnorm_psi : ∀ α : GaussianInt, Zsqrtd.norm (gaussianLambdaPsi p α) = Zsqrtd.norm α := by
    intro α
    unfold gaussianLambdaPsi
    by_cases h3 : p % 4 = 3
    · rw [if_pos h3]
      exact Zsqrtd.norm_conj α
    · rw [if_neg h3, RingHom.id_apply]
  constructor
  · intro heq
    have hnorm_eq : Zsqrtd.norm z = (Zsqrtd.norm z) ^ p := by
      calc Zsqrtd.norm z = Zsqrtd.norm (gaussianLambdaPsi p z) := (hnorm_psi z).symm
        _ = Zsqrtd.norm (z ^ p) := by rw [heq]
        _ = (Zsqrtd.norm z) ^ p := hnorm_pow z p
    have hnorm_nonneg : 0 ≤ Zsqrtd.norm z := by
      have hsq : Zsqrtd.norm z = z.re ^ 2 + z.im ^ 2 := by simp only [Zsqrtd.norm]; ring
      rw [hsq]
      positivity
    have hnorm_le1 : Zsqrtd.norm z ≤ 1 := by
      by_contra hgt1
      push_neg at hgt1
      have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
      have hpow_gt : Zsqrtd.norm z < (Zsqrtd.norm z) ^ p := by
        calc Zsqrtd.norm z < Zsqrtd.norm z * 2 := by omega
          _ ≤ Zsqrtd.norm z * Zsqrtd.norm z := by nlinarith
          _ = (Zsqrtd.norm z) ^ 2 := by ring
          _ ≤ (Zsqrtd.norm z) ^ p := pow_le_pow_right₀ (by omega) (by omega)
      linarith
    have hsq : z.re ^ 2 + z.im ^ 2 = Zsqrtd.norm z := by simp only [Zsqrtd.norm]; ring
    have hcases : Zsqrtd.norm z = 0 ∨ Zsqrtd.norm z = 1 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with hn0 | hn1
    · left
      rw [hn0] at hsq
      ext
      · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg z.re, sq_nonneg z.im])
      · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg z.re, sq_nonneg z.im])
    · right
      rw [hn1] at hsq
      have hre2_le : z.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.im]
      have hre_cases : z.re = 0 ∨ z.re = 1 ∨ z.re = -1 := by
        have h1 : -1 ≤ z.re := by nlinarith
        have h2 : z.re ≤ 1 := by nlinarith
        omega
      rcases hre_cases with hr0 | hr1 | hrm1
      · rw [hr0] at hsq
        have him2 : z.im ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp him2 with hi1 | him1
        · right; right; left; ext <;> simp [hr0, hi1]
        · right; right; right; ext <;> simp [hr0, him1]
      · rw [hr1] at hsq
        have him0 : z.im = 0 := sq_eq_zero_iff.mp (by linarith)
        left; ext <;> simp [hr1, him0]
      · rw [hrm1] at hsq
        have him0 : z.im = 0 := sq_eq_zero_iff.mp (by linarith)
        right; left; ext <;> simp [hrm1, him0]
  · intro hmem
    have hp_odd : Odd p := hp.eq_two_or_odd.resolve_left hp2 |> Nat.odd_iff.mpr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · rw [map_zero, zero_pow hp0]
    · rw [map_one, one_pow]
    · rw [map_neg, map_one, hp_odd.neg_one_pow]
    · have hi_sq : (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 := by rw [sq]; ext <;> simp
      have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by
        rcases hp_odd with ⟨k, rfl⟩
        omega
      rcases hp_mod4 with hp1 | hp3
      · unfold gaussianLambdaPsi
        rw [if_neg (by omega : p % 4 ≠ 3), RingHom.id_apply]
        have hp_decomp : p = 4 * (p / 4) + 1 := by omega
        conv_rhs => rw [hp_decomp]
        have h4 : (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 := by
          calc (⟨0, 1⟩ : GaussianInt) ^ 4 = ((⟨0, 1⟩ : GaussianInt) ^ 2) ^ 2 := by ring
            _ = (-1) ^ 2 := by rw [hi_sq]
            _ = 1 := by norm_num
        rw [pow_add, pow_mul, h4, one_pow, one_mul, pow_one]
      · unfold gaussianLambdaPsi
        rw [if_pos hp3]
        have hp_decomp : p = 4 * (p / 4) + 3 := by omega
        conv_rhs => rw [hp_decomp]
        have h4 : (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 := by
          calc (⟨0, 1⟩ : GaussianInt) ^ 4 = ((⟨0, 1⟩ : GaussianInt) ^ 2) ^ 2 := by ring
            _ = (-1) ^ 2 := by rw [hi_sq]
            _ = 1 := by norm_num
        have h3 : (⟨0, 1⟩ : GaussianInt) ^ 3 = ⟨0, -1⟩ := by
          calc (⟨0, 1⟩ : GaussianInt) ^ 3 = (⟨0, 1⟩ : GaussianInt) ^ 2 * ⟨0, 1⟩ := by ring
            _ = -1 * ⟨0, 1⟩ := by rw [hi_sq]
            _ = ⟨0, -1⟩ := by ext <;> simp
        rw [pow_add, pow_mul, h4, one_pow, one_mul, h3]
        ext <;> simp [gaussianConjRingHom]
    · have hneg : (⟨0, -1⟩ : GaussianInt) = -(⟨0, 1⟩ : GaussianInt) := by ext <;> simp
      rw [hneg, map_neg, hp_odd.neg_pow]
      congr 1
      -- Reduce to the `+i` case just proved:
      have hi_sq : (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 := by rw [sq]; ext <;> simp
      have h4 : (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 := by
        calc (⟨0, 1⟩ : GaussianInt) ^ 4 = ((⟨0, 1⟩ : GaussianInt) ^ 2) ^ 2 := by ring
          _ = (-1) ^ 2 := by rw [hi_sq]
          _ = 1 := by norm_num
      have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by
        rcases hp_odd with ⟨k, rfl⟩
        omega
      rcases hp_mod4 with hp1 | hp3
      · unfold gaussianLambdaPsi
        rw [if_neg (by omega : p % 4 ≠ 3), RingHom.id_apply]
        conv_rhs => rw [show p = 4 * (p / 4) + 1 by omega]
        rw [pow_add, pow_mul, h4, one_pow, one_mul, pow_one]
      · unfold gaussianLambdaPsi
        rw [if_pos hp3]
        conv_rhs => rw [show p = 4 * (p / 4) + 3 by omega]
        have h3 : (⟨0, 1⟩ : GaussianInt) ^ 3 = ⟨0, -1⟩ := by
          calc (⟨0, 1⟩ : GaussianInt) ^ 3 = (⟨0, 1⟩ : GaussianInt) ^ 2 * ⟨0, 1⟩ := by ring
            _ = -1 * ⟨0, 1⟩ := by rw [hi_sq]
            _ = ⟨0, -1⟩ := by ext <;> simp
        rw [pow_add, pow_mul, h4, one_pow, one_mul, h3]
        ext <;> simp [gaussianConjRingHom]

/-!
## 3. Global Multi-Prime Siegel–Hasse Auxiliary Jet Section over `ℤ[X]`
-/

private lemma sum_fin_sub_eq_triangular (m : ℕ) :
    ∑ k : Fin m, (m - k.1) = m * (m + 1) / 2 := by
  have htwo_mul : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, (n - k) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        linarith
  rw [Fin.sum_univ_eq_sum_range (fun k => m - k) m, ← htwo_mul m,
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

private lemma finset_prod_prime_pow_dvd_int (S : Finset ℕ) (hprimes : ∀ p ∈ S, Nat.Prime p)
    (m : ℕ) {N : ℤ} (heach : ∀ p ∈ S, (p : ℤ) ^ m ∣ N) :
    (∏ p ∈ S, (p : ℤ) ^ m) ∣ N := by
  have hnat_dvd : (∏ p ∈ S, p ^ m) ∣ N.natAbs := by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons q T hq ih =>
        rw [Finset.prod_cons]
        have hq_prime : Nat.Prime q := hprimes q (Finset.mem_cons_self q T)
        have hT_primes : ∀ p ∈ T, Nat.Prime p :=
          fun p hp => hprimes p (Finset.mem_cons_of_mem hp)
        have hq_nat : q ^ m ∣ N.natAbs := by
          rw [← Int.natCast_dvd]
          simpa [Nat.cast_pow] using heach q (Finset.mem_cons_self q T)
        have hT_nat : (∏ p ∈ T, p ^ m) ∣ N.natAbs :=
          ih hT_primes (fun p hp => heach p (Finset.mem_cons_of_mem hp))
        have hcop : Nat.Coprime (q ^ m) (∏ p ∈ T, p ^ m) := by
          apply Nat.Coprime.prod_right
          intro p hp
          have hne : q ≠ p := fun heq => hq (heq ▸ hp)
          exact ((Nat.coprime_primes hq_prime (hT_primes p hp)).mpr hne).pow m m
        exact hcop.mul_dvd_of_dvd_of_dvd hq_nat hT_nat
  have hint_dvd : ((∏ p ∈ S, p ^ m : ℕ) : ℤ) ∣ N := Int.natCast_dvd.mpr hnat_dvd
  simpa [Nat.cast_prod, Nat.cast_pow] using hint_dvd

/-- **Global Multi-Prime Siegel–Hasse Auxiliary Jet Section Theorem (`ℤ[X]`)**:
For **any** finite set `S` of primes, multiplicity `m : ℕ`, degree `D ≥ 1`, integer height bound
`H ≥ 1` satisfying `(∏_{p ∈ S} p)^(m * (m + 1) / 2) < (H + 1)^D`, and residue targets `u : ℕ → ℤ`,
there exists a **single global nonzero integer polynomial `F ∈ ℤ[X]`** such that:
1. `F ≠ 0` and `F.natDegree < D`;
2. Every integer coefficient satisfies `|F.coeff n| ≤ H`;
3. For every prime `p ∈ S` and every `0 ≤ k < m`, `(p : ℤ)^(m - k) ∣ (hasseDeriv k F).eval (u p)`;
4. Modulo every `p ∈ S`, `(X - C (u p : ZMod p))^m ∣ F.map (Int.castRingHom (ZMod p))`;
5. At every global integer `x_0 ∈ ℤ` satisfying `∀ p ∈ S, (p : ℤ) ∣ (x_0 - u p)`,
   **`(∏_{p ∈ S} (p : ℤ)^m) ∣ F.eval x_0`**. -/
theorem siegel_hasse_multiPrime_auxiliary_jet
    (S : Finset ℕ) (hprimes : ∀ p ∈ S, Nat.Prime p)
    (m D H : ℕ) (hD : 1 ≤ D)
    (hcard_bound : (∏ p ∈ S, p) ^ (m * (m + 1) / 2) < (H + 1) ^ D)
    (u : ℕ → ℤ) :
    ∃ F : ℤ[X],
      F ≠ 0 ∧
      F.natDegree < D ∧
      (∀ n : ℕ, |F.coeff n| ≤ (H : ℤ)) ∧
      (∀ p ∈ S, ∀ k < m, (p : ℤ) ^ (m - k) ∣ (hasseDeriv k F).eval (u p)) ∧
      (∀ p ∈ S, (X - C (u p : ZMod p)) ^ m ∣ F.map (Int.castRingHom (ZMod p))) ∧
      (∀ x₀ : ℤ, (∀ p ∈ S, (p : ℤ) ∣ x₀ - u p) →
        (∏ p ∈ S, (p : ℤ) ^ m) ∣ F.eval x₀) := by
  let Box := Fin D → Fin (H + 1)
  haveI instNeZeroTarget : ∀ (p : S) (k : Fin m), NeZero (p.1 ^ (m - k.1)) := by
    intro p k
    exact ⟨pow_ne_zero _ (hprimes p.1 p.2).ne_zero⟩
  let Target := ∀ (p : S) (k : Fin m), ZMod (p.1 ^ (m - k.1))
  let polyOf (b : Box) : ℤ[X] :=
    ∑ j : Fin D, monomial j.1 ((b j).1 : ℤ)
  let Φ : Box → Target :=
    fun b p k => (((hasseDeriv k.1 (polyOf b)).eval (u p.1) : ℤ) : ZMod (p.1 ^ (m - k.1)))
  have hcard_target : Fintype.card Target = (∏ p ∈ S, p) ^ (m * (m + 1) / 2) := by
    dsimp [Target]
    rw [Fintype.card_pi]
    have hinner : ∀ p : S,
        Fintype.card (∀ k : Fin m, ZMod (p.1 ^ (m - k.1))) = p.1 ^ (m * (m + 1) / 2) := by
      intro p
      rw [Fintype.card_pi]
      simp only [ZMod.card]
      rw [Finset.prod_pow_eq_pow_sum, sum_fin_sub_eq_triangular]
    simp_rw [hinner]
    rw [Finset.univ_eq_attach, Finset.prod_attach S (fun p => p ^ (m * (m + 1) / 2)),
      ← Finset.prod_pow]
  have hcard_box : Fintype.card Box = (H + 1) ^ D := by
    simp [Box, Fintype.card_pi, Fintype.card_fin]
  have hlt : Fintype.card Target < Fintype.card Box := by
    rw [hcard_target, hcard_box]
    exact hcard_bound
  obtain ⟨b₁, b₂, hb_ne, hΦ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hlt
  let F : ℤ[X] := ∑ j : Fin D, monomial j.1 (((b₁ j).1 : ℤ) - ((b₂ j).1 : ℤ))
  have hF_sub : F = polyOf b₁ - polyOf b₂ := by
    dsimp [F, polyOf]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact map_sub (monomial j.1) ((b₁ j).1 : ℤ) ((b₂ j).1 : ℤ)
  have hF_coeff : ∀ n : ℕ,
      F.coeff n = if hn : n < D then (((b₁ ⟨n, hn⟩).1 : ℤ) - ((b₂ ⟨n, hn⟩).1 : ℤ)) else 0 := by
    intro n
    dsimp [F]
    rw [finset_sum_coeff]
    simp only [coeff_monomial]
    by_cases hn : n < D
    · rw [dif_pos hn, Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro heq
        exact hj (Fin.ext heq)
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · rw [dif_neg hn]
      refine Finset.sum_eq_zero fun j _ => if_neg ?_
      have := j.2
      omega
  have hF_ne : F ≠ 0 := by
    intro h0
    apply hb_ne
    ext j
    have hc : F.coeff j.1 = 0 := by rw [h0, coeff_zero]
    rw [hF_coeff j.1, dif_pos j.2] at hc
    have hval : ((b₁ j).1 : ℤ) = ((b₂ j).1 : ℤ) := sub_eq_zero.mp hc
    exact_mod_cast hval
  have hF_deg : F.natDegree < D := by
    dsimp [F]
    refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨hD, fun j _ => lt_of_le_of_lt (natDegree_monomial_le _) j.2⟩
  have hF_height : ∀ n : ℕ, |F.coeff n| ≤ (H : ℤ) := by
    intro n
    rw [hF_coeff n]
    by_cases hn : n < D
    · rw [dif_pos hn, abs_le]
      have h1 : (b₁ ⟨n, hn⟩).1 < H + 1 := (b₁ ⟨n, hn⟩).2
      have h2 : (b₂ ⟨n, hn⟩).1 < H + 1 := (b₂ ⟨n, hn⟩).2
      omega
    · rw [dif_neg hn, abs_zero]
      exact Nat.cast_nonneg H
  have hjet_dvd : ∀ p ∈ S, ∀ k < m, (p : ℤ) ^ (m - k) ∣ (hasseDeriv k F).eval (u p) := by
    intro p hp k hk
    have happ := congrFun (congrFun hΦ_eq ⟨p, hp⟩) ⟨k, hk⟩
    dsimp [Φ] at happ
    have hdiff_zmod :
        ((((hasseDeriv k (polyOf b₁)).eval (u p) -
          (hasseDeriv k (polyOf b₂)).eval (u p) : ℤ)) : ZMod (p ^ (m - k))) = 0 := by
      rw [Int.cast_sub, happ, sub_self]
    have hdvd_nat := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (m - k))).mp hdiff_zmod
    rw [Nat.cast_pow] at hdvd_nat
    have hlin : (hasseDeriv k F).eval (u p) =
        (hasseDeriv k (polyOf b₁)).eval (u p) - (hasseDeriv k (polyOf b₂)).eval (u p) := by
      rw [hF_sub, map_sub, eval_sub]
    rwa [hlin]
  have hmod_dvd : ∀ p ∈ S,
      (X - C (u p : ZMod p)) ^ m ∣ F.map (Int.castRingHom (ZMod p)) := by
    intro p hp
    apply pow_X_sub_C_dvd_of_hasseDeriv_eval_eq_zero
    intro k hk
    have hmap_hd : hasseDeriv k (F.map (Int.castRingHom (ZMod p))) =
        (hasseDeriv k F).map (Int.castRingHom (ZMod p)) := by
      ext d
      simp only [hasseDeriv_coeff, coeff_map, map_mul, map_natCast]
    rw [hmap_hd, eval_map]
    have heval_cast :
        eval₂ (Int.castRingHom (ZMod p)) (u p : ZMod p) (hasseDeriv k F) =
          (((hasseDeriv k F).eval (u p) : ℤ) : ZMod p) := by
      have h := (Polynomial.hom_eval₂ (hasseDeriv k F) (RingHom.id ℤ)
        (Int.castRingHom (ZMod p)) (u p)).symm
      rw [RingHom.comp_id] at h
      exact h
    rw [heval_cast]
    have hdvd_mk := hjet_dvd p hp k hk
    have h1_le : 1 ≤ m - k := by omega
    have hdvd_p : (p : ℤ) ∣ (hasseDeriv k F).eval (u p) :=
      dvd_trans (by simpa using pow_dvd_pow (p : ℤ) h1_le) hdvd_mk
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_p
  refine ⟨F, hF_ne, hF_deg, hF_height, hjet_dvd, hmod_dvd, fun x₀ hx₀ => ?_⟩
  have hprime_pow_each : ∀ p ∈ S, (p : ℤ) ^ m ∣ F.eval x₀ := by
    intro p hp
    have htaylor_id : (taylor (u p) F).comp (X - C (u p)) = F := by
      rw [taylor_apply, comp_assoc]
      have hlin : (X + C (u p) : ℤ[X]).comp (X - C (u p)) = X := by simp [add_comp]
      rw [hlin, comp_X]
    have heval_eq : F.eval x₀ = (taylor (u p) F).eval (x₀ - u p) := by
      conv_lhs => rw [← htaylor_id]
      rw [eval_comp, eval_sub, eval_X, eval_C]
    rw [heval_eq, eval_eq_sum_range]
    apply Finset.dvd_sum
    intro k _
    rw [taylor_coeff]
    by_cases hk : k < m
    · have h1 : (p : ℤ) ^ (m - k) ∣ (hasseDeriv k F).eval (u p) := hjet_dvd p hp k hk
      have h2 : (p : ℤ) ^ k ∣ (x₀ - u p) ^ k := pow_dvd_pow_of_dvd (hx₀ p hp) k
      have hprod := mul_dvd_mul h1 h2
      rwa [← pow_add, Nat.sub_add_cancel (le_of_lt hk)] at hprod
    · have hmk : m ≤ k := le_of_not_gt hk
      have h2 : (p : ℤ) ^ m ∣ (x₀ - u p) ^ k :=
        dvd_trans (pow_dvd_pow (p : ℤ) hmk) (pow_dvd_pow_of_dvd (hx₀ p hp) k)
      exact dvd_mul_of_dvd_right h2 _
  exact finset_prod_prime_pow_dvd_int S hprimes m hprime_pow_each

end
end F1.ThetaLinkModel
