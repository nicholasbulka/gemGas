import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import F1.ThetaLinkModel.LemniscateHeightTwo_candidate
import ShtukaMultiplicity.LemniscatePrimePlacement_candidate

/-!
# Cayley rooted trees, forced branching at `-1`, and the two-leg shtuka point count

This module formalizes the interaction between Cayley's rooted labelled trees, the
lemniscatic curve `E : v^2 = u^3 - u`, the archimedean yellow point `P_p`, and the
two-leg shtuka modification equation across all primes:

1. **Why branching at `u = -1` (`v^2 = u^3 - u`) is forced by the primes**:
   - Under the prime power map `a ↦ a^p`, the prime `p = 2` maps the exponential
     fixed-point parameter `a = -1` (`g = +1`) to `a = +1` (`g = -1`), forcing `-1` into
     any prime-power-closed branch locus containing `{0, ∞, +1}`.
   - Among integer fourth branch points `λ ∈ ℤ \ {0, 1}` for `E_λ : v^2 = u (u - 1) (u - λ)`,
     good reduction at every odd prime `p ≥ 3` holds **if and only if** `λ ∈ {-1, 2}`
     (both having `j = 1728`), and `λ = -1` is the **unique** choice making the cubic
     odd (`f(-u) = -f(u)`), enabling the CM quarter-turn `[i](u, v) = (-u, i v)`.

2. **Cayley rooted-tree power residues and the lemniscatic point-count congruences**:
   With `cayleyTreeCount n = n^(n - 1)` and `treeSeriesCoeffMod p n = n^(n - 1) / n! ∈ ZMod p`:
   - **Quarter-way (`d = 4`)**: For **every** split prime `p ≡ 1 (mod 4)`,
     `(cayleyTreeCount ((p - 1) / 4) : ZMod p) = -4`, proved via `-4 = (1 + i)^4`.
   - **Half-way (`d = 2`)**: For **every** odd prime `p`,
     `(cayleyTreeCount ((p - 1) / 2) : ZMod p) = -2 * legendreSym p (-2)`.
   - **Two-coefficient trace ratio**: For **every** split prime `p ≡ 1 (mod 4)` with
     `m = (p - 1) / 4`, `-c_m^2 / (8 * c_{2m}) = legendreSym p 2 * choose (2m) m` in `ZMod p`.
   - **Inert-prime point count**: For **every** inert prime `p ≡ 3 (mod 4)`, an explicit
     bijection `lemniscaticPoints p ≃ ZMod p` proves `Fintype.card (lemniscaticPoints p) = p`,
     giving projective count `#E(𝔽_p) = p + 1` and Frobenius trace `a_p = 0`.

3. **Shared archimedean / `p`-adic Cayley Tree boundary and idele rescaling**:
   - At `a_p = log p / (p - 1)`, `exp(-a_p) = p^(-1 / (p - 1))` (the `p`-adic size of Dwork's
     uniformizer `π_p`), while `τ_p` scales both numerator `exp(a_p)` and denominator `a_p`
     linearly by the principal idele factor `p` (`exp(p * a_p) = p * exp(a_p)`), leaving their
     projective ratio `u_p = g(a_p)` fixed.
   - Using Legendre's digit-sum formula, the `p`-adic valuation of `c_n = n^(n - 1) / n!`
     satisfies `(p - 1) * v_p(n!) ≤ (p - 1) * (n - 1) * v_p(n) + (n - 1)` for **all** `n ≥ 1`
     (`c_n * π_p^(n - 1)` is `p`-adically integral everywhere) and achieves
     `(p - 1) * v_p((p^k + 1)!) = (p^k + 1) - 2` with `v_p((p^k + 1)^(p^k)) = 0` for all `k ≥ 1`,
     pinning the `p`-adic valuation slope to `-1 / (p - 1)` and radius to `p^(-1 / (p - 1)) = e^(-a_p)`.

4. **Two-leg shtuka `(O, P_p)` on `ℂ / ℤ[i]`, exact solution count, and infinite-order recentring**:
   - Defines `GaussianPeriodTorus = ℂ ⧸ gaussianLatticeSubgroup` and the two-leg shtuka solution
     space `TwoLegShtukaSolutions α P = { Q // α • Q = P }`.
   - Proves an explicit bijection `TwoLegShtukaSolutions α P ≃ (GaussianInt ⧸ Ideal.span {α})`
     for every `α ≠ 0` and every `P`, showing that the solutions form one `ker [α]`-orbit of exact
     cardinality `Nat.card (TwoLegShtukaSolutions α P) = α.norm.natAbs`:
     `p + 1 - 2 * π.re` for `α = star π - 1` at split primes `p = π * star π`, and
     `(p + 1)^2 = (Fintype.card (lemniscaticPoints p) + 1)^2` for `α = -p - 1` at inert primes `p ≡ 3 (mod 4)`.
   - Proves that for any irrational bottom-edge coordinate `θ ∈ ℝ \ ℚ`, both `P = [θ]` and
     **every** solution `Q` of `α • Q = P` have infinite additive order on `ℂ / ℤ[i]`, and
     recentring by `-P` shifts the entire torsion grid `ℚ(i) / ℤ[i]` off the origin.
-/

namespace F1.ThetaLinkModel
noncomputable section

open scoped Classical BigOperators Matrix
open F1.ExponentialCoverFlow

/-!
## 1. Why branching at `λ = -1` (`v^2 = u^3 - u`) is forced by the primes
-/

/-- The prime `p = 2` power link maps the exponential fixed-point parameter `a = -1`
(`g(z) = +1`, `exp z = z`) to the opposite parameter `a = +1` (`g(z) = -1`, `exp z = -z`). -/
theorem powerLink_two_sends_fixedPoint_rail_to_neg_one_rail :
    powerLink 2 (-1 : ℂ) = 1 ∧
      (∀ z : ℂ, z ≠ 0 → (IsTwistFixed (-1) z ↔ comparison z = 1)) ∧
      (∀ z : ℂ, z ≠ 0 → (IsTwistFixed 1 z ↔ comparison z = -1)) := by
  refine ⟨by norm_num [powerLink], fun z hz => ?_, fun z hz => ?_⟩
  · rw [isTwistFixed_neg_one_iff]
    unfold comparison
    rw [div_eq_iff hz, one_mul]
  · rw [isTwistFixed_one_iff]
    unfold comparison
    rw [div_eq_iff hz, neg_one_mul]

/-- Among integer fourth branch points `λ ∈ ℤ` (`λ ≠ 0`, `λ ≠ 1`) for the Legendre curve
`v^2 = u (u - 1) (u - λ)`, the discriminant factor `λ * (λ - 1)` is unramified at every odd
prime `p ≥ 3` **if and only if** `λ = -1` or `λ = 2`. Moreover, `λ = -1` is the unique choice
for which `f_λ(u) = u (u - 1) (u - λ)` is an odd polynomial (`f_λ(-u) = -f_λ(u)`). -/
theorem integer_fourth_branch_unramified_away_from_two_iff (lam : ℤ)
    (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    ((∀ p : ℕ, Nat.Prime p → p ≠ 2 → ¬ ((p : ℤ) ∣ lam * (lam - 1))) ↔
      (lam = -1 ∨ lam = 2)) ∧
    ((∀ u : ℤ, (-u) * (-u - 1) * (-u - lam) = -(u * (u - 1) * (u - lam))) ↔
      lam = -1) := by
  constructor
  · constructor
    · intro hunram
      have hodd_factor : ∀ x : ℤ, Odd x → x ≠ 0 →
          (∀ p : ℕ, Nat.Prime p → p ≠ 2 → ¬ ((p : ℤ) ∣ x)) → (x = 1 ∨ x = -1) := by
        intro x hx_odd hx0 hno_odd
        by_cases hunit : x.natAbs = 1
        · exact Int.natAbs_eq_iff.mp hunit
        · exfalso
          let p := x.natAbs.minFac
          have hp_prime : Nat.Prime p := Nat.minFac_prime hunit
          have hp_dvd_nat : p ∣ x.natAbs := Nat.minFac_dvd x.natAbs
          have hp_dvd_int : (p : ℤ) ∣ x := Int.natCast_dvd.mpr hp_dvd_nat
          have hp_ne2 : p ≠ 2 := by
            intro hp2
            rw [hp2] at hp_dvd_int
            rcases hx_odd with ⟨k, rfl⟩
            rcases hp_dvd_int with ⟨q, hq⟩
            omega
          exact hno_odd p hp_prime hp_ne2 hp_dvd_int
      rcases Int.even_or_odd lam with heven | hodd
      · have hodd_sub : Odd (lam - 1) := by
          rcases heven with ⟨k, rfl⟩
          exact ⟨k - 1, by ring⟩
        have hpm := hodd_factor (lam - 1) hodd_sub (by omega) fun p hp hp2 hdvd =>
          hunram p hp hp2 (dvd_mul_of_dvd_right hdvd lam)
        omega
      · have hpm := hodd_factor lam hodd h0 fun p hp hp2 hdvd =>
          hunram p hp hp2 (dvd_mul_of_dvd_left hdvd (lam - 1))
        omega
    · rintro (rfl | rfl) p hp hp2 hdvd
      · have h2 : (-1 : ℤ) * (-1 - 1) = 2 := by norm_num
        rw [h2] at hdvd
        have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hdvd)
        have hp_ge2 : 2 ≤ p := hp.two_le
        omega
      · have h2 : (2 : ℤ) * (2 - 1) = 2 := by norm_num
        rw [h2] at hdvd
        have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hdvd)
        have hp_ge2 : 2 ≤ p := hp.two_le
        omega
  · constructor
    · intro hodd_poly
      have h2 := hodd_poly 2
      linarith
    · rintro rfl u
      ring

/-!
## 2. Cayley rooted-tree power residues and lemniscatic point counts for all primes
-/

/-- Cayley's count `R(n) = n^(n - 1)` of rooted labelled trees on `n` vertices. -/
def cayleyTreeCount (n : ℕ) : ℕ := n ^ (n - 1)

/-- The `n`-th coefficient `c_n = n^(n - 1) / n!` of the Cayley Tree series modulo `p`. -/
def treeSeriesCoeffMod (p n : ℕ) : ZMod p :=
  (cayleyTreeCount n : ZMod p) * ((n.factorial : ZMod p))⁻¹

/-- **Cayley Quarter-Prime Theorem**:
For **every** split prime `p ≡ 1 (mod 4)`, the number of rooted labelled trees on
`(p - 1) / 4` vertices is congruent to `-4` modulo `p` (via `-4 = (1 + i)^4`). -/
theorem cayleyTreeCount_quarter_mod_prime (p : ℕ) [hp : Fact p.Prime] (hp1 : p % 4 = 1) :
    (cayleyTreeCount ((p - 1) / 4) : ZMod p) = -4 := by
  let m : ℕ := (p - 1) / 4
  have hm_ge1 : 1 ≤ m := by
    have := hp.out.two_le
    dsimp [m]; omega
  have h4m : 4 * m = p - 1 := by dsimp [m]; omega
  have hneg4m : (-4 : ZMod p) * (m : ZMod p) = 1 := by
    have hcast : ((4 * m : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := congrArg Nat.cast h4m
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self] at hcast
    push_cast at hcast ⊢
    linear_combination -hcast
  have hex_i : IsSquare (-1 : ZMod p) :=
    (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  rcases hex_i with ⟨i, hi_sq⟩
  have h1i_pow4 : (1 + i) ^ 4 = (-4 : ZMod p) := by
    have hi2 : i ^ 2 = -1 := by rw [sq, ← hi_sq]
    calc (1 + i) ^ 4 = ((1 + i) ^ 2) ^ 2 := by ring
      _ = (1 + 2 * i + i ^ 2) ^ 2 := by ring
      _ = (2 * i) ^ 2 := by rw [hi2]; ring
      _ = 4 * i ^ 2 := by ring
      _ = -4 := by rw [hi2]; ring
  have hneg4_ne0 : (-4 : ZMod p) ≠ 0 := by
    intro h0
    have : (-4 : ZMod p) * (m : ZMod p) = 0 := by rw [h0, zero_mul]
    rw [hneg4m] at this
    exact one_ne_zero this
  have h1i_ne0 : (1 + i : ZMod p) ≠ 0 := by
    intro h0
    apply hneg4_ne0
    rw [← h1i_pow4, h0, zero_pow (by norm_num)]
  have hneg4_pow_m : (-4 : ZMod p) ^ m = 1 := by
    rw [← h1i_pow4, ← pow_mul, h4m]
    exact ZMod.pow_card_sub_one_eq_one h1i_ne0
  have hm_pow_m : (m : ZMod p) ^ m = 1 := by
    have hprod_pow : ((-4 : ZMod p) * (m : ZMod p)) ^ m = 1 := by rw [hneg4m, one_pow]
    rw [mul_pow, hneg4_pow_m, one_mul] at hprod_pow
    exact hprod_pow
  change ((m ^ (m - 1) : ℕ) : ZMod p) = -4
  rw [Nat.cast_pow]
  have hsplit_pow : (m : ZMod p) * (m : ZMod p) ^ (m - 1) = (m : ZMod p) ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm_ge1]
  calc (m : ZMod p) ^ (m - 1)
      = ((-4 : ZMod p) * (m : ZMod p)) * (m : ZMod p) ^ (m - 1) := by rw [hneg4m, one_mul]
    _ = (-4 : ZMod p) * ((m : ZMod p) * (m : ZMod p) ^ (m - 1)) := by ring
    _ = (-4 : ZMod p) * (m : ZMod p) ^ m := by rw [hsplit_pow]
    _ = -4 := by rw [hm_pow_m, mul_one]

/-- **Cayley Half-Prime Theorem**:
For **every** odd prime `p`, the number of rooted labelled trees on `(p - 1) / 2` vertices
satisfies `(cayleyTreeCount ((p - 1) / 2) : ZMod p) = -2 * legendreSym p (-2)`. -/
theorem cayleyTreeCount_half_mod_prime (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (cayleyTreeCount ((p - 1) / 2) : ZMod p) =
      (-2 : ZMod p) * (legendreSym p (-2) : ZMod p) := by
  let k : ℕ := (p - 1) / 2
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)
  have hk_ge1 : 1 ≤ k := by dsimp [k]; omega
  have hodd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  have h2k : 2 * k = p - 1 := by dsimp [k]; omega
  have hneg2k : (-2 : ZMod p) * (k : ZMod p) = 1 := by
    have hcast : ((2 * k : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := congrArg Nat.cast h2k
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self] at hcast
    push_cast at hcast ⊢
    linear_combination -hcast
  have hkp2 : k = p / 2 := by dsimp [k]; omega
  have hneg2_ne0 : ((-2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have : (-2 : ZMod p) * (k : ZMod p) = 0 := by
      have h0' : (-2 : ZMod p) = 0 := by simpa using h0
      rw [h0', zero_mul]
    rw [hneg2k] at this
    exact one_ne_zero this
  have hleg_sq : (legendreSym p (-2) : ZMod p) * (legendreSym p (-2) : ZMod p) = 1 := by
    have hsq1 := legendreSym.sq_one p hneg2_ne0
    have hcast := congrArg (Int.cast : ℤ → ZMod p) hsq1
    simpa [sq] using hcast
  have hneg2_pow : (-2 : ZMod p) ^ k = (legendreSym p (-2) : ZMod p) := by
    rw [hkp2, legendreSym.eq_pow p (-2)]
    push_cast
    rfl
  have hk_pow : (k : ZMod p) ^ k = (legendreSym p (-2) : ZMod p) := by
    have hprod_pow : ((-2 : ZMod p) * (k : ZMod p)) ^ k = 1 := by rw [hneg2k, one_pow]
    rw [mul_pow, hneg2_pow] at hprod_pow
    calc (k : ZMod p) ^ k
        = ((legendreSym p (-2) : ZMod p) * (legendreSym p (-2) : ZMod p)) * (k : ZMod p) ^ k := by
            rw [hleg_sq, one_mul]
      _ = (legendreSym p (-2) : ZMod p) *
            ((legendreSym p (-2) : ZMod p) * (k : ZMod p) ^ k) := by ring
      _ = (legendreSym p (-2) : ZMod p) := by rw [hprod_pow, mul_one]
  change ((k ^ (k - 1) : ℕ) : ZMod p) = (-2 : ZMod p) * (legendreSym p (-2) : ZMod p)
  rw [Nat.cast_pow]
  have hsplit_pow : (k : ZMod p) * (k : ZMod p) ^ (k - 1) = (k : ZMod p) ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk_ge1]
  calc (k : ZMod p) ^ (k - 1)
      = ((-2 : ZMod p) * (k : ZMod p)) * (k : ZMod p) ^ (k - 1) := by rw [hneg2k, one_mul]
    _ = (-2 : ZMod p) * ((k : ZMod p) * (k : ZMod p) ^ (k - 1)) := by ring
    _ = (-2 : ZMod p) * (k : ZMod p) ^ k := by rw [hsplit_pow]
    _ = (-2 : ZMod p) * (legendreSym p (-2) : ZMod p) := by rw [hk_pow]

/-- **Two-Coefficient Cayley-Tree Trace Identity**:
For **every** split prime `p ≡ 1 (mod 4)` with `m = (p - 1) / 4` and Tree-series coefficients
`c_n = n^(n - 1) / n! ∈ ZMod p`,
`-c_m^2 / (8 * c_{2m}) = legendreSym p 2 * choose (2m) m` in `ZMod p`. -/
theorem cayleyTreeCoeff_ratio_eq_gauss_binomial (p : ℕ) [hp : Fact p.Prime] (hp1 : p % 4 = 1) :
    let m : ℕ := (p - 1) / 4;
    -(treeSeriesCoeffMod p m ^ 2) / (8 * treeSeriesCoeffMod p (2 * m)) =
      (legendreSym p 2 : ZMod p) * (Nat.choose (2 * m) m : ZMod p) := by
  intro m
  have hp2 : p ≠ 2 := by omega
  have h2m : 2 * m = (p - 1) / 2 := by dsimp [m]; omega
  have hm_lt : m < p := by dsimp [m]; omega
  have h2m_lt : 2 * m < p := by omega
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  have hnot_dvd_fac : ∀ k : ℕ, k < p → ¬ p ∣ k.factorial := by
    intro k
    induction k with
    | zero =>
      intro _ hdvd
      exact hp.out.not_dvd_one hdvd
    | succ k ih =>
      intro hk hdvd
      rcases hp.out.dvd_mul.mp (by rw [Nat.factorial_succ] at hdvd; exact hdvd) with h1 | h2
      · exact Nat.not_le_of_gt hk (Nat.le_of_dvd (Nat.succ_pos k) h1)
      · exact ih (Nat.lt_of_succ_lt hk) h2
  have hfac_m_ne0 : (m.factorial : ZMod p) ≠ 0 := by
    intro h0
    exact hnot_dvd_fac m hm_lt ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  have hfac_2m_ne0 : ((2 * m).factorial : ZMod p) ≠ 0 := by
    intro h0
    exact hnot_dvd_fac (2 * m) h2m_lt ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  have hRm : (cayleyTreeCount m : ZMod p) = -4 :=
    cayleyTreeCount_quarter_mod_prime p hp1
  have hR2m : (cayleyTreeCount (2 * m) : ZMod p) =
      (-2 : ZMod p) * (legendreSym p (-2) : ZMod p) := by
    rw [h2m]
    exact cayleyTreeCount_half_mod_prime p hp2
  have hleg_neg1 : legendreSym p (-1) = 1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four hp1]
  have hleg_neg2 : legendreSym p (-2) = legendreSym p 2 := by
    have hmul : (-2 : ℤ) = (-1) * 2 := by norm_num
    rw [hmul, legendreSym.mul, hleg_neg1, one_mul]
  rw [hleg_neg2] at hR2m
  have h2_ne0 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h16_ne0 : (16 : ZMod p) ≠ 0 := by
    have : (16 : ZMod p) = ((2 : ℤ) : ZMod p) ^ 4 := by norm_num
    rw [this]
    exact pow_ne_zero 4 h2_ne0
  have hleg2_sq : (legendreSym p 2 : ZMod p) * (legendreSym p 2 : ZMod p) = 1 := by
    have hsq := legendreSym.sq_one p h2_ne0
    have hcast := congrArg (Int.cast : ℤ → ZMod p) hsq
    simpa [sq] using hcast
  have hleg2_ne0 : (legendreSym p 2 : ZMod p) ≠ 0 :=
    left_ne_zero_of_mul_eq_one hleg2_sq
  have hchoose : (Nat.choose (2 * m) m : ZMod p) * (m.factorial : ZMod p) ^ 2 =
      ((2 * m).factorial : ZMod p) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    have hsub : 2 * m - m = m := by omega
    rw [hsub] at hnat
    have hcast := congrArg (Nat.cast : ℕ → ZMod p) hnat
    push_cast at hcast
    linear_combination hcast
  unfold treeSeriesCoeffMod
  rw [hRm, hR2m]
  have hden_ne0 :
      (8 : ZMod p) * ((-2 : ZMod p) * (legendreSym p 2 : ZMod p) *
        (((2 * m).factorial : ZMod p))⁻¹) ≠ 0 := by
    have h82 : (8 : ZMod p) * ((-2 : ZMod p) * (legendreSym p 2 : ZMod p)) =
        -(16 : ZMod p) * (legendreSym p 2 : ZMod p) := by ring
    rw [← mul_assoc, h82]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h16_ne0) hleg2_ne0)
      (inv_ne_zero hfac_2m_ne0)
  rw [div_eq_iff hden_ne0]
  field_simp [hfac_m_ne0, hfac_2m_ne0]
  have hleg2_sq' : (legendreSym p 2 : ZMod p) ^ 2 = 1 := by
    rw [sq]; exact hleg2_sq
  rw [hleg2_sq', ← hchoose]
  ring

/-- Explicit principal square-root helper at `p ≡ 3 (mod 4)`:
when `IsSquare w` in `ZMod p`, `r = w^((p + 1) / 4)` satisfies `r^2 = w` and `IsSquare r`;
moreover, if `v^2 = w`, then `v = r` when `IsSquare v` and `v = -r` when `¬ IsSquare v`. -/
private theorem zmod_inert_principal_sqrt (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 4 = 3) :
    (¬ IsSquare (-1 : ZMod p)) ∧
    (∀ y : ZMod p, y ≠ 0 → (IsSquare y ↔ ¬ IsSquare (-y))) ∧
    (∀ v : ZMod p, IsSquare v → (v ^ 2) ^ ((p + 1) / 4) = v) := by
  have hnot_neg1 : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hp2 : p ≠ 2 := by omega
  refine ⟨hnot_neg1, fun y hy => ?_, fun v hv => ?_⟩
  · constructor
    · rintro ⟨a, rfl⟩ ⟨b, hb⟩
      have ha : a ≠ 0 := by
        rintro rfl; simp at hy
      apply hnot_neg1
      refine ⟨b * a⁻¹, ?_⟩
      have hmul : (b * a⁻¹) * (b * a⁻¹) = (b * b) * (a * a)⁻¹ := by ring
      rw [hmul, ← hb, neg_mul, mul_inv_cancel₀ hy]
    · intro hnot_neg
      by_contra hnot_y
      have hleg_y : legendreSym p (y.val : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff]
        simpa [ZMod.natCast_zmod_val] using hnot_y
      have hleg_neg1 : legendreSym p (-1) = -1 := by
        rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp3]
      have hprod : legendreSym p ((-1 : ℤ) * (y.val : ℤ)) = 1 := by
        rw [legendreSym.mul, hleg_neg1, hleg_y]
        norm_num
      have hne0 : (((-1 : ℤ) * (y.val : ℤ) : ℤ) : ZMod p) ≠ 0 := by
        simpa [ZMod.natCast_zmod_val] using hy
      have hsq := (legendreSym.eq_one_iff p hne0).mp hprod
      apply hnot_neg
      simpa [ZMod.natCast_zmod_val] using hsq
  · rcases hv with ⟨z, rfl⟩
    by_cases hz : z = 0
    · subst hz
      have hpos : (p + 1) / 4 ≠ 0 := by omega
      simp [zero_pow hpos]
    · have h4 : 4 * ((p + 1) / 4) = p + 1 := by omega
      calc ((z * z) ^ 2) ^ ((p + 1) / 4)
          = z ^ (4 * ((p + 1) / 4)) := by rw [← sq, ← pow_mul, ← pow_mul]; ring_nf
        _ = z ^ (p + 1) := by rw [h4]
        _ = z ^ p * z := by rw [pow_succ]
        _ = z * z := by rw [ZMod.pow_card]

/-- **Inert-Prime Lemniscatic Point-Count Bijection (`lemniscaticPoints p ≃ ZMod p`)**:
For **every** inert prime `p ≡ 3 (mod 4)`, the affine curve `v^2 = u^3 - u` over `ZMod p`
is in explicit bijection with `ZMod p`, proving `Fintype.card (lemniscaticPoints p) = p`
(projective count `#E(𝔽_p) = p + 1`, Frobenius trace `a_p = 0`). -/
def lemniscaticPointsInertEquiv (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 4 = 3) :
    lemniscaticPoints p ≃ ZMod p where
  toFun q := if IsSquare q.1.2 then q.1.1 else -q.1.1
  invFun x :=
    if h : IsSquare (x ^ 3 - x) then
      ⟨(x, (x ^ 3 - x) ^ ((p + 1) / 4)), by
        rcases h with ⟨y, hy⟩
        by_cases hy0 : y = 0
        · subst hy0; simp at hy; rw [hy]
          have hpos : (p + 1) / 4 ≠ 0 := by omega
          simp [zero_pow hpos]
        · have h2 : 2 * ((p + 1) / 4) = (p - 1) / 2 + 1 := by omega
          have hy_ne : x ^ 3 - x ≠ 0 := by rw [hy]; exact mul_ne_zero hy0 hy0
          have heul : (x ^ 3 - x) ^ (p / 2) = 1 :=
            (ZMod.euler_criterion p hy_ne).mp ⟨y, hy⟩
          have hp_div : (p - 1) / 2 = p / 2 := by omega
          rw [← pow_mul, mul_comm ((p + 1) / 4) 2, h2, hp_div, pow_succ, heul, one_mul]⟩
    else
      ⟨(-x, -(((-x) ^ 3 - (-x)) ^ ((p + 1) / 4))), by
        have hfx_ne0 : x ^ 3 - x ≠ 0 := by
          intro h0; apply h; rw [h0]; exact ⟨0, by ring⟩
        have hodd_poly : (-x) ^ 3 - (-x) = -(x ^ 3 - x) := by ring
        have hsq_neg : IsSquare ((-x) ^ 3 - (-x)) := by
          rw [hodd_poly]
          exact not_not.mp (((zmod_inert_principal_sqrt p hp3).2.1 _ hfx_ne0).not.mp h)
        rcases hsq_neg with ⟨y, hy⟩
        have hy0 : y ≠ 0 := by
          rintro rfl; rw [mul_zero, hodd_poly, neg_eq_zero] at hy; exact hfx_ne0 hy
        have h2 : 2 * ((p + 1) / 4) = p / 2 + 1 := by omega
        have hneg_ne : (-x) ^ 3 - (-x) ≠ 0 := by
          rw [hodd_poly]; exact neg_ne_zero.mpr hfx_ne0
        have heul : ((-x) ^ 3 - (-x)) ^ (p / 2) = 1 :=
          (ZMod.euler_criterion p hneg_ne).mp ⟨y, hy⟩
        rw [neg_sq, ← pow_mul, mul_comm ((p + 1) / 4) 2, h2, pow_succ, heul, one_mul]⟩
  left_inv := by
    rintro ⟨⟨u, v⟩, huv⟩
    dsimp at huv ⊢
    obtain ⟨_hnot_neg1, hsplit_sq, hprin⟩ := zmod_inert_principal_sqrt p hp3
    by_cases hv_sq : IsSquare v
    · rw [if_pos hv_sq]
      have hfu_sq : IsSquare (u ^ 3 - u) := ⟨v, by rw [← sq, huv]⟩
      rw [dif_pos hfu_sq]
      apply Subtype.ext
      dsimp
      rw [← huv, hprin v hv_sq]
    · rw [if_neg hv_sq]
      have hv_ne0 : v ≠ 0 := by
        intro hv0
        apply hv_sq
        rw [hv0]
        exact ⟨0, by ring⟩
      have hneg_v_sq : IsSquare (-v) := not_not.mp ((hsplit_sq v hv_ne0).not.mp hv_sq)
      have hfu_ne0 : u ^ 3 - u ≠ 0 := by
        rw [← huv]; exact pow_ne_zero 2 hv_ne0
      have hfu_sq : IsSquare (u ^ 3 - u) := ⟨v, by rw [← sq, huv]⟩
      have hodd_poly : (-u) ^ 3 - (-u) = -(u ^ 3 - u) := by ring
      have hnot_neg_fu : ¬ IsSquare ((-u) ^ 3 - (-u)) := by
        rw [hodd_poly]
        exact (hsplit_sq _ hfu_ne0).mp hfu_sq
      rw [dif_neg hnot_neg_fu]
      apply Subtype.ext
      dsimp
      have hneg_neg_poly : (- -u) ^ 3 - - -u = v ^ 2 := by rw [neg_neg, huv]
      rw [hneg_neg_poly, ← neg_sq v, hprin (-v) hneg_v_sq, neg_neg, neg_neg]
  right_inv := by
    intro x
    obtain ⟨_hnot_neg1, hsplit_sq, _hprin⟩ := zmod_inert_principal_sqrt p hp3
    dsimp only
    by_cases h : IsSquare (x ^ 3 - x)
    · rw [dif_pos h]
      dsimp
      have hr_sq : IsSquare ((x ^ 3 - x) ^ ((p + 1) / 4)) := h.pow ((p + 1) / 4)
      rw [if_pos hr_sq]
    · rw [dif_neg h]
      dsimp
      have hfx_ne0 : x ^ 3 - x ≠ 0 := by
        intro h0; apply h; rw [h0]; exact ⟨0, by ring⟩
      have hodd_poly : (-x) ^ 3 - (-x) = -(x ^ 3 - x) := by ring
      have hsq_neg : IsSquare ((-x) ^ 3 - (-x)) := by
        rw [hodd_poly]
        exact not_not.mp ((hsplit_sq _ hfx_ne0).not.mp h)
      have hr_sq : IsSquare (((-x) ^ 3 - (-x)) ^ ((p + 1) / 4)) := hsq_neg.pow ((p + 1) / 4)
      have hr_ne0 : ((-x) ^ 3 - (-x)) ^ ((p + 1) / 4) ≠ 0 := by
        apply pow_ne_zero
        rw [hodd_poly]
        exact neg_ne_zero.mpr hfx_ne0
      have hnot_neg_r : ¬ IsSquare (-(((-x) ^ 3 - (-x)) ^ ((p + 1) / 4))) :=
        (hsplit_sq _ hr_ne0).mp hr_sq
      rw [if_neg hnot_neg_r, neg_neg]

/-- **Universal Inert-Prime Point Count**:
For **every** inert prime `p ≡ 3 (mod 4)`, `v^2 = u^3 - u` has exactly `p` affine points
modulo `p` (projective count `p + 1`, Frobenius trace `a_p = 0`). -/
theorem card_lemniscaticPoints_inert_prime (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    Fintype.card (lemniscaticPoints p) = p := by
  rw [Fintype.card_congr (lemniscaticPointsInertEquiv p hp3), ZMod.card]

/-!
## 3. Shared archimedean / `p`-adic Cayley Tree boundary and idele rescaling
-/

/-- **Archimedean / `p`-adic Boundary & Projective Idele Rescaling Identity**:
For every integer `n ≥ 2` (and prime `p`) with `a_n = primeWeight n = log n / (n - 1)`:
1. `exp(-a_n) = n^(-1 / (n - 1))` (at a prime `p`, the exact `p`-adic norm of Dwork's `π_p`);
2. `exp(a_n) * n^(-1 / (n - 1)) = 1` (product balance at the `(n - 1)`-st root level);
3. Under `τ_n(a_n) = n * a_n`, `exp(n * a_n) = n * exp(a_n)`: `τ_n` scales both numerator
   `exp(a_n)` and denominator `a_n` linearly by the idele factor `n`, cancelling in the
   projective ratio `g(n * a_n) = g(a_n) = primeEdgeU n`. -/
theorem cayley_radius_and_idele_rescaling {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-primeWeight n) = (n : ℝ) ^ (-((1 : ℝ) / ((n : ℝ) - 1))) ∧
      Real.exp (primeWeight n) * (n : ℝ) ^ (-((1 : ℝ) / ((n : ℝ) - 1))) = 1 ∧
      Real.exp ((n : ℝ) * primeWeight n) = (n : ℝ) * Real.exp (primeWeight n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 : Real.exp (-primeWeight n) = (n : ℝ) ^ (-((1 : ℝ) / ((n : ℝ) - 1))) := by
    rw [Real.rpow_def_of_pos hn_pos]
    unfold primeWeight
    congr 1
    ring
  refine ⟨h1, ?_, ?_⟩
  · rw [← h1, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · rw [mul_primeWeight_eq_add_log hn, Real.exp_add, Real.exp_log hn_pos, mul_comm]

/-- **Exact `p`-adic Valuation Slope & Radius of Cayley's Tree Series (`c_n = n^(n - 1) / n!`)**:
For **every** prime `p`:
1. For **all** `n ≥ 1`, `(p - 1) * v_p(n!) ≤ (p - 1) * (n - 1) * v_p(n) + (n - 1)`
   (equivalently `v_p(c_n) ≥ -(n - 1) / (p - 1)`, so `c_n * π_p^(n - 1)` is `p`-adically integral
   for every `n ≥ 1`);
2. Along the infinite subsequence `n = p^k + 1` (`k ≥ 1`), `v_p(n^(n - 1)) = 0` and
   `(p - 1) * v_p((p^k + 1)!) = (p^k + 1) - 2`, certifying that the asymptotic `p`-adic
   valuation slope of `c_n` is `-1 / (p - 1)` and its `p`-adic convergence radius is
   `p^(-1 / (p - 1)) = exp(-primeWeight p)`. -/
theorem cayley_treeSeries_padic_radius_bounds (p : ℕ) [hp : Fact p.Prime] :
    (∀ n : ℕ, 1 ≤ n →
      (p - 1) * padicValNat p n.factorial ≤
        (p - 1) * ((n - 1) * padicValNat p n) + (n - 1)) ∧
    (∀ k : ℕ, 1 ≤ k →
      padicValNat p ((p ^ k + 1) ^ (p ^ k)) = 0 ∧
        (p - 1) * padicValNat p (p ^ k + 1).factorial = (p ^ k + 1) - 2) := by
  have hp_gt1 : 1 < p := hp.out.one_lt
  constructor
  · intro n hn
    have hleg := sub_one_mul_padicValNat_factorial (p := p) n
    have hdig_pos : 1 ≤ (p.digits n).sum := by
      have hne : p.digits n ≠ [] :=
        Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
      have hlast_pos : 0 < (p.digits n).getLast hne :=
        Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p (by omega))
      exact le_trans hlast_pos (List.le_sum_of_mem (List.getLast_mem hne))
    omega
  · intro k hk
    have hnot_dvd : ¬ (p ∣ p ^ k + 1) := by
      intro hdvd
      have hdvd_pow : p ∣ p ^ k := dvd_pow_self p (by omega : k ≠ 0)
      have hdvd1 : p ∣ 1 := (Nat.dvd_add_right hdvd_pow).mp hdvd
      exact Nat.not_le_of_gt hp_gt1 (Nat.le_of_dvd one_pos hdvd1)
    have hval0 : padicValNat p ((p ^ k + 1) ^ (p ^ k)) = 0 := by
      rw [padicValNat.pow _ (by positivity), padicValNat.eq_zero_of_not_dvd hnot_dvd, mul_zero]
    have hdig_sum : (p.digits (p ^ k + 1)).sum = 2 := by
      have hmod : (p ^ k + 1) % p = 1 := by
        rcases k with _ | k'
        · omega
        · rw [pow_succ', Nat.mul_add_mod, Nat.mod_eq_of_lt hp_gt1]
      have hdiv : (p ^ k + 1) / p = p ^ (k - 1) := by
        rcases k with _ | k'
        · omega
        · simp only [Nat.add_sub_cancel]
          rw [pow_succ', Nat.mul_add_div (by omega : 0 < p),
            Nat.div_eq_of_lt hp_gt1, add_zero]
      rw [Nat.digits_eq_cons_digits_div hp_gt1 (by positivity), hmod, hdiv]
      have hpow_sum : ∀ m : ℕ, (p.digits (p ^ m)).sum = 1 := by
        intro m
        induction m with
        | zero =>
            simp [Nat.digits_of_lt p 1 one_ne_zero hp_gt1]
        | succ m ih =>
            rw [Nat.digits_eq_cons_digits_div hp_gt1 (by positivity)]
            have hm_mod : p ^ (m + 1) % p = 0 :=
              Nat.mod_eq_zero_of_dvd (dvd_pow_self p (Nat.succ_ne_zero m))
            have hm_div : p ^ (m + 1) / p = p ^ m := by
              rw [pow_succ, Nat.mul_div_cancel _ (by omega : 0 < p)]
            rw [hm_mod, hm_div, List.sum_cons, zero_add, ih]
      rw [List.sum_cons, hpow_sum (k - 1)]
    have hleg := sub_one_mul_padicValNat_factorial (p := p) (p ^ k + 1)
    rw [hdig_sum] at hleg
    exact ⟨hval0, by omega⟩

/-!
## 4. Two-leg shtuka `(O, P_p)` on `ℂ / ℤ[i]`, exact solution count, and infinite-order recentring
-/

/-- The Gaussian-integer period lattice `ℤ[i] ⊂ ℂ` as an additive subgroup. -/
def gaussianLatticeSubgroup : AddSubgroup ℂ :=
  (GaussianInt.toComplex : GaussianInt →+* ℂ).toAddMonoidHom.range

/-- The normalized lemniscatic period torus `ℂ / ℤ[i]`. -/
abbrev GaussianPeriodTorus : Type := ℂ ⧸ gaussianLatticeSubgroup

/-- CM multiplication `[α]` (`α ∈ ℤ[i]`) on `ℂ / ℤ[i]`. -/
def cmTorusMul (α : GaussianInt) : GaussianPeriodTorus →+ GaussianPeriodTorus :=
  QuotientAddGroup.map gaussianLatticeSubgroup gaussianLatticeSubgroup
    { toFun := fun z : ℂ => (α : ℂ) * z
      map_zero' := mul_zero _
      map_add' := mul_add _ }
    (by
      rintro _ ⟨γ, rfl⟩
      exact ⟨α * γ, by simp [GaussianInt.toComplex_mul]⟩)

@[simp]
theorem cmTorusMul_mk (α : GaussianInt) (z : ℂ) :
    cmTorusMul α (QuotientAddGroup.mk z) = QuotientAddGroup.mk ((α : ℂ) * z) := rfl

/-- The space of solutions `Q ∈ ℂ / ℤ[i]` to the two-leg shtuka equation `[α] Q = P`
with legs at the origin `O = [0]` and the marked point `P`. -/
def TwoLegShtukaSolutions (α : GaussianInt) (P : GaussianPeriodTorus) : Type :=
  { Q : GaussianPeriodTorus // cmTorusMul α Q = P }

private noncomputable def twoLegSolToQuot {α : GaussianInt} (zP : ℂ)
    (Q : TwoLegShtukaSolutions α (QuotientAddGroup.mk zP)) :
    GaussianInt ⧸ Ideal.span ({α} : Set GaussianInt) :=
  Quotient.liftOn' Q.1
    (fun w : ℂ =>
      if h : ∃ γ : GaussianInt, (α : ℂ) * w - zP = (γ : ℂ) then
        Ideal.Quotient.mk (Ideal.span ({α} : Set GaussianInt)) (Classical.choose h)
      else 0)
    (by
      intro w₁ w₂ hw
      have hw_sub : -w₁ + w₂ ∈ gaussianLatticeSubgroup :=
        QuotientAddGroup.leftRel_apply.mp hw
      rcases hw_sub with ⟨δ, hδ⟩
      change (δ : ℂ) = -w₁ + w₂ at hδ
      dsimp only
      by_cases h₁ : ∃ γ : GaussianInt, (α : ℂ) * w₁ - zP = (γ : ℂ)
      · have h₂ : ∃ γ : GaussianInt, (α : ℂ) * w₂ - zP = (γ : ℂ) := by
          rcases h₁ with ⟨γ₁, hγ₁⟩
          refine ⟨γ₁ + α * δ, ?_⟩
          rw [GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
          linear_combination hγ₁ - (α : ℂ) * hδ
        rw [dif_pos h₁, dif_pos h₂, Ideal.Quotient.eq]
        rw [Ideal.mem_span_singleton]
        refine ⟨-δ, ?_⟩
        apply GaussianInt.toComplex_injective
        rw [GaussianInt.toComplex_sub, GaussianInt.toComplex_mul, GaussianInt.toComplex_neg]
        have hc₁ := Classical.choose_spec h₁
        have hc₂ := Classical.choose_spec h₂
        linear_combination -hc₁ + hc₂ + (α : ℂ) * hδ
      · have h₂ : ¬ ∃ γ : GaussianInt, (α : ℂ) * w₂ - zP = (γ : ℂ) := by
          rintro ⟨γ₂, hγ₂⟩
          apply h₁
          refine ⟨γ₂ - α * δ, ?_⟩
          rw [GaussianInt.toComplex_sub, GaussianInt.toComplex_mul]
          linear_combination hγ₂ + (α : ℂ) * hδ
        rw [dif_neg h₁, dif_neg h₂])

private noncomputable def twoLegQuotToSol {α : GaussianInt} (hα : α ≠ 0) (zP : ℂ)
    (q : GaussianInt ⧸ Ideal.span ({α} : Set GaussianInt)) :
    TwoLegShtukaSolutions α (QuotientAddGroup.mk zP) :=
  Quotient.liftOn' q
    (fun γ : GaussianInt =>
      ⟨QuotientAddGroup.mk ((zP + (γ : ℂ)) / (α : ℂ)), by
        have hαC : (α : ℂ) ≠ 0 := (GaussianInt.toComplex_eq_zero.not).mpr hα
        rw [cmTorusMul_mk, mul_div_cancel₀ _ hαC]
        apply QuotientAddGroup.eq.mpr
        refine ⟨-γ, ?_⟩
        change ((-γ : GaussianInt) : ℂ) = -(zP + (γ : ℂ)) + zP
        rw [GaussianInt.toComplex_neg]
        ring⟩)
    (by
      intro γ₁ γ₂ hrel
      apply Subtype.ext
      have hmem : γ₁ - γ₂ ∈ Ideal.span ({α} : Set GaussianInt) :=
        (Submodule.quotientRel_def _).mp hrel
      rcases Ideal.mem_span_singleton.mp hmem with ⟨δ, hδ⟩
      have hαC : (α : ℂ) ≠ 0 := (GaussianInt.toComplex_eq_zero.not).mpr hα
      apply QuotientAddGroup.eq.mpr
      refine ⟨-δ, ?_⟩
      change ((-δ : GaussianInt) : ℂ) =
        -((zP + (γ₁ : ℂ)) / (α : ℂ)) + (zP + (γ₂ : ℂ)) / (α : ℂ)
      rw [GaussianInt.toComplex_neg]
      have hδC := congrArg (GaussianInt.toComplex) hδ
      rw [GaussianInt.toComplex_sub, GaussianInt.toComplex_mul] at hδC
      field_simp [hαC]
      linear_combination hδC)

/-- Canonical bijection between solutions `Q ∈ ℂ / ℤ[i]` of `[α] Q = [z_P]` (`α ≠ 0`)
and the finite quotient ring `ℤ[i] / (α)`, sending `[γ]` to `[(z_P + γ) / α]`. -/
def twoLegShtukaSolutionsEquivQuotient {α : GaussianInt} (hα : α ≠ 0) (zP : ℂ) :
    TwoLegShtukaSolutions α (QuotientAddGroup.mk zP) ≃
      (GaussianInt ⧸ Ideal.span ({α} : Set GaussianInt)) where
  toFun := twoLegSolToQuot zP
  invFun := twoLegQuotToSol hα zP
  left_inv := by
    rintro ⟨Q, hQ⟩
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective Q
    have hQ' : cmTorusMul α (QuotientAddGroup.mk w) = QuotientAddGroup.mk zP := hQ
    rw [cmTorusMul_mk] at hQ'
    have hrel : -((α : ℂ) * w) + zP ∈ gaussianLatticeSubgroup :=
      QuotientAddGroup.eq.mp hQ'
    rcases hrel with ⟨δ, hδ⟩
    change (δ : ℂ) = -((α : ℂ) * w) + zP at hδ
    have hex : ∃ γ : GaussianInt, (α : ℂ) * w - zP = (γ : ℂ) :=
      ⟨-δ, by rw [GaussianInt.toComplex_neg]; linear_combination hδ⟩
    have hto : twoLegSolToQuot zP ⟨QuotientAddGroup.mk w, hQ⟩ =
        Ideal.Quotient.mk (Ideal.span ({α} : Set GaussianInt)) (Classical.choose hex) := by
      change (if h : ∃ γ : GaussianInt, (α : ℂ) * w - zP = (γ : ℂ) then
        Ideal.Quotient.mk (Ideal.span ({α} : Set GaussianInt)) (Classical.choose h) else 0) = _
      exact dif_pos hex
    rw [hto]
    apply Subtype.ext
    change QuotientAddGroup.mk ((zP + ((Classical.choose hex : GaussianInt) : ℂ)) / (α : ℂ)) =
      QuotientAddGroup.mk w
    have hc := Classical.choose_spec hex
    have hαC : (α : ℂ) ≠ 0 := (GaussianInt.toComplex_eq_zero.not).mpr hα
    have heq : (zP + ((Classical.choose hex : GaussianInt) : ℂ)) / (α : ℂ) = w := by
      field_simp [hαC]
      linear_combination -hc
    rw [heq]
  right_inv := by
    intro q
    obtain ⟨γ, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hαC : (α : ℂ) ≠ 0 := (GaussianInt.toComplex_eq_zero.not).mpr hα
    have hcancel : (α : ℂ) * ((zP + (γ : ℂ)) / (α : ℂ)) - zP = (γ : ℂ) := by
      rw [mul_div_cancel₀ _ hαC]
      ring
    have hex : ∃ γ' : GaussianInt,
        (α : ℂ) * ((zP + (γ : ℂ)) / (α : ℂ)) - zP = (γ' : ℂ) :=
      ⟨γ, hcancel⟩
    change (if h : ∃ γ' : GaussianInt,
        (α : ℂ) * ((zP + (γ : ℂ)) / (α : ℂ)) - zP = (γ' : ℂ) then
      Ideal.Quotient.mk (Ideal.span ({α} : Set GaussianInt)) (Classical.choose h) else 0) =
        Ideal.Quotient.mk (Ideal.span ({α} : Set GaussianInt)) γ
    rw [dif_pos hex]
    have hc := Classical.choose_spec hex
    have hc' : (γ : ℂ) = ((Classical.choose hex : GaussianInt) : ℂ) :=
      hcancel.symm.trans hc
    have hγ_eq : Classical.choose hex = γ := GaussianInt.toComplex_injective hc'.symm
    rw [hγ_eq]

/-- Explicit `2`-element `ℤ`-basis `{1, i}` of `ℤ[i]`. -/
private def gaussianIntLinearEquiv : GaussianInt ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun z := ![z.re, z.im]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> simp
  invFun v := ⟨v 0, v 1⟩
  left_inv z := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl

private def gaussianIntBasis : Module.Basis (Fin 2) ℤ GaussianInt :=
  Module.Basis.ofEquivFun gaussianIntLinearEquiv

private theorem algebra_norm_gaussianInt_eq (α : GaussianInt) :
    Algebra.norm ℤ α = α.norm := by
  letI : Module.Free ℤ GaussianInt := Module.Free.of_basis gaussianIntBasis
  letI : Module.Finite ℤ GaussianInt := Module.Finite.of_basis gaussianIntBasis
  rw [Algebra.norm_eq_matrix_det gaussianIntBasis, Matrix.det_fin_two]
  have hb0 : gaussianIntBasis 0 = ⟨1, 0⟩ := by
    ext <;> simp [gaussianIntBasis, gaussianIntLinearEquiv]
  have hb1 : gaussianIntBasis 1 = ⟨0, 1⟩ := by
    ext <;> simp [gaussianIntBasis, gaussianIntLinearEquiv]
  have hrepr0 : ∀ z : GaussianInt, gaussianIntBasis.repr z 0 = z.re := by
    intro z
    simp [gaussianIntBasis, gaussianIntLinearEquiv]
  have hrepr1 : ∀ z : GaussianInt, gaussianIntBasis.repr z 1 = z.im := by
    intro z
    simp [gaussianIntBasis, gaussianIntLinearEquiv]
  have h00 : Algebra.leftMulMatrix gaussianIntBasis α 0 0 = α.re := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb0, hrepr0]
    simp
  have h01 : Algebra.leftMulMatrix gaussianIntBasis α 0 1 = -α.im := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb1, hrepr0]
    simp
  have h10 : Algebra.leftMulMatrix gaussianIntBasis α 1 0 = α.im := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb0, hrepr1]
    simp
  have h11 : Algebra.leftMulMatrix gaussianIntBasis α 1 1 = α.re := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb1, hrepr1]
    simp
  rw [h00, h01, h10, h11]
  simp only [Zsqrtd.norm]
  ring

/-- **Exact Two-Leg Shtuka Solution Count Theorem**:
For **every** nonzero CM multiplier `α ∈ ℤ[i]` and **every** marked point `P ∈ ℂ / ℤ[i]`
(including the transcendental archimedean point `P_p`), the equation `[α] Q = P` has
exactly `α.norm.natAbs = (α.re^2 + α.im^2).natAbs` solutions in `ℂ / ℤ[i]`. -/
theorem natCard_twoLegShtukaSolutions {α : GaussianInt} (hα : α ≠ 0)
    (P : GaussianPeriodTorus) :
    Nat.card (TwoLegShtukaSolutions α P) = α.norm.natAbs := by
  letI : Module.Free ℤ GaussianInt := Module.Free.of_basis gaussianIntBasis
  letI : Module.Finite ℤ GaussianInt := Module.Finite.of_basis gaussianIntBasis
  obtain ⟨zP, rfl⟩ := QuotientAddGroup.mk_surjective P
  rw [Nat.card_congr (twoLegShtukaSolutionsEquivQuotient hα zP)]
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
    Ideal.absNorm_span_singleton, algebra_norm_gaussianInt_eq]

/-- **Split-Prime Two-Leg Shtuka Count (`N(π̄ - 1) = p + 1 - 2 a`)**:
At any split prime `p = π * star π` (`π ∈ ℤ[i]`), the two-leg shtuka equation
`[star π - 1] Q = P` has `((p : ℤ) + 1 - 2 * π.re).natAbs` solutions. -/
theorem natCard_twoLegShtukaSolutions_split {p : ℕ} [hp : Fact p.Prime]
    {π : GaussianInt} (hfac : (p : GaussianInt) = π * star π)
    (P : GaussianPeriodTorus) :
    star π - 1 ≠ 0 ∧
      Nat.card (TwoLegShtukaSolutions (star π - 1) P) =
        ((p : ℤ) + 1 - 2 * π.re).natAbs := by
  have hp_re : (p : ℤ) = π.re ^ 2 + π.im ^ 2 := by
    have hre := congrArg Zsqrtd.re hfac
    simp only [Zsqrtd.re_natCast, star, Zsqrtd.re_mul] at hre
    linear_combination hre
  have hnorm_formula : (star π - 1).norm = (p : ℤ) + 1 - 2 * π.re := by
    simp only [Zsqrtd.norm, star, Zsqrtd.re_sub, Zsqrtd.im_sub,
      Zsqrtd.re_one, Zsqrtd.im_one]
    linear_combination -hp_re
  have hne0 : star π - 1 ≠ 0 := by
    intro h0
    have h1 : star π = 1 := sub_eq_zero.mp h0
    have hre1 : π.re = 1 := by
      have := congrArg Zsqrtd.re h1
      simpa [star] using this
    have him0 : π.im = 0 := by
      have := congrArg Zsqrtd.im h1
      simp [star] at this
      exact this
    rw [hre1, him0] at hp_re
    have : p = 1 := by omega
    exact hp.out.ne_one this
  exact ⟨hne0, (natCard_twoLegShtukaSolutions hne0 P).trans (congrArg Int.natAbs hnorm_formula)⟩

/-- **Inert-Prime Two-Leg Shtuka Count (`(-p - 1) Q = P` gives `(p + 1)^2 = #E(𝔽_p)^2`)**:
At every inert prime `p ≡ 3 (mod 4)`, the two-leg shtuka equation `[-(p + 1)] Q = P`
has `(p + 1)^2 = (Fintype.card (lemniscaticPoints p) + 1)^2` solutions on `ℂ / ℤ[i]`. -/
theorem natCard_twoLegShtukaSolutions_inert (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3)
    (P : GaussianPeriodTorus) :
    Nat.card (TwoLegShtukaSolutions (-(p : GaussianInt) - 1) P) = (p + 1) ^ 2 ∧
      (p + 1) ^ 2 = (Fintype.card (lemniscaticPoints p) + 1) ^ 2 := by
  have hne0 : (-(p : GaussianInt) - 1) ≠ 0 := by
    intro h0
    have hre := congrArg Zsqrtd.re h0
    simp at hre
    omega
  have hnorm : (-(p : GaussianInt) - 1).norm.natAbs = (p + 1) ^ 2 := by
    simp only [Zsqrtd.norm, Zsqrtd.re_sub, Zsqrtd.re_neg, Zsqrtd.re_natCast,
      Zsqrtd.re_one, Zsqrtd.im_sub, Zsqrtd.im_neg, Zsqrtd.im_natCast, Zsqrtd.im_one]
    have hval : (-(p : ℤ) - 1) * (-(p : ℤ) - 1) - (-1) * (-0 - 0) * (-0 - 0) =
        (((p + 1) ^ 2 : ℕ) : ℤ) := by
      push_cast; ring
    rw [hval, Int.natAbs_natCast]
  refine ⟨(natCard_twoLegShtukaSolutions hne0 P).trans hnorm, ?_⟩
  rw [card_lemniscaticPoints_inert_prime p hp3]

/-- **Infinite Order of Irrational Bottom-Edge Points and Every Two-Leg Solution `Q`**:
If `θ ∈ ℝ \ ℚ` (`∀ q : ℚ, (q : ℝ) ≠ θ`), then:
1. `P = [(θ : ℂ)] ∈ ℂ / ℤ[i]` has infinite additive order (`∀ m : ℕ, 0 < m → m • P ≠ 0`),
   so recentring at `P` (`x ↦ x - P`) moves every finite-order torsion point strictly away
   from the new origin `0`;
2. For **every** nonzero `α ∈ ℤ[i]`, **every** solution `Q` of `[α] Q = P` also has infinite
   additive order (`∀ m : ℕ, 0 < m → m • Q ≠ 0`). -/
theorem irrational_edge_and_twoLeg_solutions_infinite_order
    {θ : ℝ} (hirr : ∀ q : ℚ, (q : ℝ) ≠ θ) :
    let P : GaussianPeriodTorus := QuotientAddGroup.mk (θ : ℂ)
    (∀ m : ℕ, 0 < m → m • P ≠ 0) ∧
    (∀ (T : GaussianPeriodTorus) (n : ℕ), 0 < n → n • T = 0 → T - P ≠ 0) ∧
    (∀ (α : GaussianInt) (Q : TwoLegShtukaSolutions α P) (m : ℕ),
      0 < m → m • Q.1 ≠ 0) := by
  intro P
  have hP_inf : ∀ m : ℕ, 0 < m → m • P ≠ 0 := by
    intro m hm hzero
    have hmem : (m : ℂ) * (θ : ℂ) ∈ gaussianLatticeSubgroup := by
      have hnsmul : m • P = QuotientAddGroup.mk ((m : ℂ) * (θ : ℂ)) := by
        dsimp [P]
        rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      rw [hnsmul] at hzero
      exact (QuotientAddGroup.eq_zero_iff _).mp hzero
    rcases hmem with ⟨γ, hγ⟩
    change (γ : ℂ) = (m : ℂ) * (θ : ℂ) at hγ
    have hre := congrArg Complex.re hγ
    rw [← GaussianInt.intCast_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
    let q : ℚ := (γ.re : ℚ) / (m : ℚ)
    have hθ_eq : (q : ℝ) = θ := by
      dsimp [q]
      push_cast
      field_simp [hm_ne]
      linarith [hre]
    exact hirr q hθ_eq
  refine ⟨hP_inf, fun T n hn hT hdiff => ?_, fun α Q m hm hmQ => ?_⟩
  · have hTP : T = P := sub_eq_zero.mp hdiff
    rw [hTP] at hT
    exact hP_inf n hn hT
  · have hmap : cmTorusMul α (m • Q.1) = m • P := by
      rw [map_nsmul, Q.2]
    rw [hmQ, map_zero] at hmap
    exact hP_inf m hm hmap.symm

end
end F1.ThetaLinkModel
