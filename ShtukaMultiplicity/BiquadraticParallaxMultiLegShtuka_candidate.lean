import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import ShtukaMultiplicity.AbsoluteShtukaJetTower_candidate

/-!
# Conductor-12 Biquadratic CM Parallax, Yun–Zhang Balanced `r`-Leg Signed Shtukas, `(d - 2j)^r` Flip Derivatives, and BSD Base-Change Taylor Isolation

> **STATUS: ACTIVE FRONTIER (Intrinsic Shtuka, CM Parallax & Multi-Leg BSD Geometry — Zero Tensor Vocabulary)**

This module develops the multi-curve parallax and multi-leg Taylor-derivative architecture linking
our two unit-circle CM elliptic curves (`E_lem : v^2 = u^3 - u`, `ℤ[i]`, `χ_4`, `Γ(1/4)` and
`E_eq : v^2 + v = u^3` / `v^2 = u^3 + 1`, `ℤ[ω]`, `χ_3`, `Γ(1/3)`) to the multi-leg shtuka
central-derivative framework of Yun–Zhang (*Shtukas and the Taylor expansion of L-functions*,
Annals of Math. 186, 2017):

1. **Conductor-12 Biquadratic Character Parallax (`{1, χ_4, χ_3, χ_12}`) & Ordinary-vs.-Supersingular Toggle**:
   - The CM quadratic characters `biquadChi4` (`ℚ(i)`) and `biquadChi3` (`ℚ(√-3)`) generate the
     conductor-`12` biquadratic group `{1, χ_4, χ_3, χ_12 = χ_4 χ_3}` of `ℚ(i, √-3) = ℚ(ζ_12)` with
     real quadratic subfield `ℚ(√3)` (`χ_12`).
   - Exact complete multiplicativity on `ℤ`, quadratic-reciprocity identifications
     `legendreSym p (-1) = χ_4(p)`, `legendreSym p (-3) = χ_3(p)`, and `legendreSym p 3 = χ_12(p)`
     for every prime `p ≥ 5`, character orthogonality on `(ℤ/12ℤ)ˣ = {1, 5, 7, 11}`, and four
     orthogonal projectors `biquadProjector ε_4 ε_3` partitioning all integers coprime to `6`.
   - **Ordinary `↔` supersingular toggle**: primes `p ≡ 5 (mod 12)` split in `ℚ(i)` (ordinary on
     `E_lem`) while supersingular on `E_eq` (`#equianharmonicPoints p = p`); primes `p ≡ 7 (mod 12)`
     reverse the two roles (`#lemniscaticPoints p = p`, split in `ℚ(√-3)`); primes `p ≡ 11 (mod 12)`
     are supersingular on both imaginary CM curves while splitting in the real partner `ℚ(√3)`.

2. **All-Primes Eisenstein `Λ`-Ring Lift (`p ≠ 3`), Buium `p`-Derivation `δ_{p,ω}` (`𝔽_{1^6}` & `W(𝔽_4)` Constants), and Joint `Spec ℤ` Coverage**:
   - Extends `eisensteinLambdaPsi` from `p = 2` to **all** primes `p ≠ 3` (both `p = 2` and every
     odd prime `p ≡ 1, 2 (mod 3)`), giving `(p : ℤ[ω])^r ∣ (ψ_{p,ω}(z^(p^(r-1))) - z^(p^r))` for
     every `r ≥ 1`.
   - Constructs Buium's Eisenstein CM arithmetic `p`-derivation `eisensteinCMBuiumDeriv p` on `ℤ[ω]`
     across **all** primes `p ≠ 3` (**including `p = 2`**), proving its twisted Leibniz rule,
     degree-`p` Witt additive defect cocycle, `p^(r-1)` jet amplification, exact `𝔽_{1^6}` constant
     locus `{0} ∪ μ_6` (7 elements) at every odd prime `p ≠ 3`, and exact `W(𝔽_4)` Teichmüller
     constant locus `{0} ∪ μ_3` (4 elements) at `p = 2`.
   - **Joint `Spec ℤ` parallax theorem**: **every** prime `p ≥ 2` (with zero exceptions) has smooth
     reduction, arbitrary `p^r` `Λ`-ring Frobenius lifting, and a live integral Buium `p`-derivation
     on at least one of `{E_lem, E_eq}`.

3. **Yun–Zhang Balanced `r`-Leg Signed CM Shtukas & `(d - 2j)^r` Involution-Flip Taylor Derivatives**:
   - Generalizes the frozen 2-leg pair `(O, P)` of `TwoLegs_candidate` to balanced `r`-leg signed
     divisors `signedLegDivisor μ P = ∑_{i=1}^r μ_i • P_i` (`μ_i ∈ {±1}`, `∑ μ_i = 0`, forcing
     `Even r`), proving origin-shift invariance (intrinsic recentring), exact `#E(𝔽_p)` (split) and
     `#E(𝔽_{p^2})` (inert) torsor fiber counts on `ℂ / ℤ[i]`, and multi-leg superposition.
   - Formalizes Yun–Zhang's geometric single-leg `σ`-flip correspondence `yunZhangSheetFlipOp d` on the
     `2^d`-sheeted quadratic-cover fiber `(Fin d → Bool) → R`, proving that on every weight-`j`
     Walsh character `walshChar S` (`|S| = j`), `r` independent shtuka legs act with exact
     eigenvalue `(d - 2j)^r`, matching the `r`-th central analytic orbital derivative
     `(d/ds)^r|_{s=0} ∑_{j=0}^d c_j exp((d - 2j)(log q) s)` and enforcing root-number parity vanishing.

4. **Quadratic Base-Change BSD Taylor Isolation & Critical-Line Super-Positivity**:
   - Proves that for any analytic central `L`-function `L_E` vanishing to order `r` at `s₀`, base-change
     factorization `L_{E/K} = L_E · L_{E ⊗ χ}` satisfies `(L_E · L_{E ⊗ χ})^(r)(s₀) = L_E^(r)(s₀) · L_{E ⊗ χ}(s₀)`
     (and similarly across the four-fold biquadratic product over `ℚ(ζ_12)`), isolating `L_E^(r)(s₀)`
     whenever the parallax partner `L_{E ⊗ χ}(s₀) ≠ 0`.
   - Proves Yun–Zhang Appendix B's algebraic super-positivity propagation for critical-line factor
     models `u^(r₀) ∏ (γ_m^2 + u^2)`: every `(r₀ + 2i)`-th central Taylor coefficient (`0 ≤ i ≤ #γ`)
     is strictly positive whenever `γ_m ≠ 0`.
-/

namespace F1.ThetaLinkModel
noncomputable section

open scoped Polynomial
open Polynomial

/-!
## 1. Conductor-12 Biquadratic Character Parallax (`{1, χ_4, χ_3, χ_12}`) & Mod-12 Projectors
-/

/-- The primitive conductor-`4` quadratic character `χ_4 : ℤ → ℤ` of the lemniscatic CM field `ℚ(i)`. -/
def biquadChi4 (n : ℤ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- The primitive conductor-`3` quadratic character `χ_3 : ℤ → ℤ` of the equianharmonic CM field `ℚ(√-3)`. -/
def biquadChi3 (n : ℤ) : ℤ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- The primitive conductor-`12` real quadratic character `χ_12 = χ_4 χ_3 : ℤ → ℤ` of `ℚ(√3) ⊂ ℚ(i, √-3)`. -/
def biquadChi12 (n : ℤ) : ℤ :=
  biquadChi4 n * biquadChi3 n

/-- Complete multiplicativity of `χ_4`, `χ_3`, and `χ_12` on all of `ℤ`. -/
theorem biquadCharacters_mul :
    (∀ a b : ℤ, biquadChi4 (a * b) = biquadChi4 a * biquadChi4 b) ∧
    (∀ a b : ℤ, biquadChi3 (a * b) = biquadChi3 a * biquadChi3 b) ∧
    (∀ a b : ℤ, biquadChi12 (a * b) = biquadChi12 a * biquadChi12 b) := by
  have h4 : ∀ a b : ℤ, biquadChi4 (a * b) = biquadChi4 a * biquadChi4 b := by
    intro a b
    unfold biquadChi4
    rw [Int.mul_emod]
    have ha0 : 0 ≤ a % 4 := Int.emod_nonneg a (by norm_num)
    have ha4 : a % 4 < 4 := Int.emod_lt_of_pos a (by norm_num)
    have hb0 : 0 ≤ b % 4 := Int.emod_nonneg b (by norm_num)
    have hb4 : b % 4 < 4 := Int.emod_lt_of_pos b (by norm_num)
    have ha_cases : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    have hb_cases : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases ha_cases with ha | ha | ha | ha <;>
      rcases hb_cases with hb | hb | hb | hb <;>
      simp [ha, hb]
  have h3 : ∀ a b : ℤ, biquadChi3 (a * b) = biquadChi3 a * biquadChi3 b := by
    intro a b
    unfold biquadChi3
    rw [Int.mul_emod]
    have ha0 : 0 ≤ a % 3 := Int.emod_nonneg a (by norm_num)
    have ha3 : a % 3 < 3 := Int.emod_lt_of_pos a (by norm_num)
    have hb0 : 0 ≤ b % 3 := Int.emod_nonneg b (by norm_num)
    have hb3 : b % 3 < 3 := Int.emod_lt_of_pos b (by norm_num)
    have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb_cases : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases ha_cases with ha | ha | ha <;>
      rcases hb_cases with hb | hb | hb <;>
      simp [ha, hb]
  refine ⟨h4, h3, fun a b => ?_⟩
  unfold biquadChi12
  rw [h4, h3]
  ring

/-- The four orthogonal biquadratic mod-`12` projectors `P_{ε_4, ε_3}(n) = (1 + ε_4 χ_4(n))(1 + ε_3 χ_3(n)) / 4`. -/
def biquadProjector (ε4 ε3 n : ℤ) : ℚ :=
  (((1 + ε4 * biquadChi4 n) * (1 + ε3 * biquadChi3 n) : ℤ) : ℚ) / 4

/-- **Character Orthogonality on `(ℤ / 12 ℤ)ˣ = {1, 5, 7, 11}` & Four-Way Residue Isolation**:
1. Over `{1, 5, 7, 11}`, the non-principal characters `χ_4`, `χ_3`, `χ_12` each sum to `0`.
2. For every integer `n` coprime to `6` (`n % 2 ≠ 0` and `n % 3 ≠ 0`), the four projectors sum to `1`
   and isolate `n % 12 ∈ {1, 5, 7, 11}` one-to-one. -/
theorem biquadProjector_orthogonality_and_mod12_partition :
    ((∑ r ∈ ({1, 5, 7, 11} : Finset ℤ), biquadChi4 r) = 0 ∧
     (∑ r ∈ ({1, 5, 7, 11} : Finset ℤ), biquadChi3 r) = 0 ∧
     (∑ r ∈ ({1, 5, 7, 11} : Finset ℤ), biquadChi12 r) = 0) ∧
    (∀ n : ℤ, n % 2 ≠ 0 → n % 3 ≠ 0 →
      biquadProjector 1 1 n + biquadProjector 1 (-1) n +
        biquadProjector (-1) 1 n + biquadProjector (-1) (-1) n = 1 ∧
      biquadProjector 1 1 n = (if n % 12 = 1 then 1 else 0) ∧
      biquadProjector 1 (-1) n = (if n % 12 = 5 then 1 else 0) ∧
      biquadProjector (-1) 1 n = (if n % 12 = 7 then 1 else 0) ∧
      biquadProjector (-1) (-1) n = (if n % 12 = 11 then 1 else 0)) := by
  refine ⟨by decide, ?_⟩
  intro n hn2 hn3
  have h12_0 : 0 ≤ n % 12 := Int.emod_nonneg n (by norm_num)
  have h12_lt : n % 12 < 12 := Int.emod_lt_of_pos n (by norm_num)
  have hmod2 : (n % 12) % 2 = n % 2 := Int.emod_emod_of_dvd n (by norm_num)
  have hmod3 : (n % 12) % 3 = n % 3 := Int.emod_emod_of_dvd n (by norm_num)
  have hmod4 : (n % 12) % 4 = n % 4 := Int.emod_emod_of_dvd n (by norm_num)
  have hcases : n % 12 = 1 ∨ n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11 := by omega
  unfold biquadProjector biquadChi4 biquadChi3
  rw [← hmod4, ← hmod3]
  rcases hcases with h | h | h | h <;> simp [h]

private lemma legendreSym_three_one :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    legendreSym 3 1 = 1 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  decide

private lemma legendreSym_three_two :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    legendreSym 3 2 = -1 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  decide

/-- **Quadratic-Reciprocity Identifications of `(χ_4, χ_3, χ_12)` with `(-1/p)`, `(-3/p)`, `(3/p)`**:
For **every** prime `p ≥ 5` (`p ≠ 2`, `p ≠ 3`):
1. `legendreSym p (-1) = biquadChi4 p`;
2. `legendreSym p 3 = biquadChi12 p` (splitting character of the real biquadratic subfield `ℚ(√3)`);
3. `legendreSym p (-3) = biquadChi3 p` (splitting character of the equianharmonic CM field `ℚ(√-3)`). -/
theorem biquadCharacters_eq_legendreSym {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    legendreSym p (-1) = biquadChi4 p ∧
    legendreSym p 3 = biquadChi12 p ∧
    legendreSym p (-3) = biquadChi3 p := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hp_mod3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have hnot3 : ¬ (3 ∣ p) := by
      intro hdvd
      rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | h3
      · omega
      · exact hp3 h3.symm
    omega
  have hchi4_leg : legendreSym p (-1) = biquadChi4 p := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_mod_four]
    unfold biquadChi4
    have hcast4 : (p : ℤ) % 4 = ((p % 4 : ℕ) : ℤ) := by exact_mod_cast (Int.natCast_emod p 4)
    rw [hcast4]
    rcases hp_mod4 with h1 | h3
    · simp [h1]
    · simp [h3]; rfl
  have hleg3_p : legendreSym 3 p = biquadChi3 p := by
    have hmod_cast : ((p : ℤ) : ZMod 3) = (((p % 3 : ℕ) : ℤ) : ZMod 3) := by
      rw [Int.cast_natCast, Int.cast_natCast, ← ZMod.natCast_mod p 3]
    have hleg_eq : legendreSym 3 (p : ℤ) = legendreSym 3 ((p % 3 : ℕ) : ℤ) := by
      simp only [legendreSym, hmod_cast]
    rw [hleg_eq]
    unfold biquadChi3
    have hcast3 : (p : ℤ) % 3 = ((p % 3 : ℕ) : ℤ) := by exact_mod_cast (Int.natCast_emod p 3)
    rw [hcast3]
    rcases hp_mod3 with h1 | h2
    · rw [h1]; simp
    · rw [h2]; simpa using legendreSym_three_two
  have hpow_half : (-1 : ℤ) ^ (p / 2 * (3 / 2)) = biquadChi4 p := by
    have h32 : 3 / 2 = 1 := by decide
    rw [h32, mul_one]
    unfold biquadChi4
    have hcast4 : (p : ℤ) % 4 = ((p % 4 : ℕ) : ℤ) := by exact_mod_cast (Int.natCast_emod p 4)
    rw [hcast4]
    rcases hp_mod4 with h1 | h3
    · have heven : Even (p / 2) := ⟨p / 4, by omega⟩
      rw [heven.neg_one_pow]
      simp [h1]
    · have hodd : Odd (p / 2) := ⟨p / 4, by omega⟩
      rw [hodd.neg_one_pow]
      simp [h3]
  have hqr := legendreSym.quadratic_reciprocity (p := p) (q := 3) hp2 (by decide) hp3
  rw [hleg3_p, hpow_half] at hqr
  have hqr' : biquadChi3 p * legendreSym p 3 = biquadChi4 p := by simpa using hqr
  have hchi3_sq : (biquadChi3 p) ^ 2 = 1 := by
    unfold biquadChi3
    have hcast3 : (p : ℤ) % 3 = ((p % 3 : ℕ) : ℤ) := by exact_mod_cast (Int.natCast_emod p 3)
    rw [hcast3]
    rcases hp_mod3 with h1 | h2
    · simp [h1]
    · simp [h2]
  have hchi4_sq : (biquadChi4 p) ^ 2 = 1 := by
    unfold biquadChi4
    have hcast4 : (p : ℤ) % 4 = ((p % 4 : ℕ) : ℤ) := by exact_mod_cast (Int.natCast_emod p 4)
    rw [hcast4]
    rcases hp_mod4 with h1 | h3
    · simp [h1]
    · simp [h3]
  have hchi12_leg : legendreSym p 3 = biquadChi12 p := by
    unfold biquadChi12
    calc legendreSym p 3 = (biquadChi3 p) ^ 2 * legendreSym p 3 := by rw [hchi3_sq, one_mul]
      _ = biquadChi3 p * (biquadChi3 p * legendreSym p 3) := by ring
      _ = biquadChi3 p * biquadChi4 p := by rw [hqr']
      _ = biquadChi4 p * biquadChi3 p := by ring
  have hchi3_neg3 : legendreSym p (-3) = biquadChi3 p := by
    have hmul : (-3 : ℤ) = (-1) * 3 := by ring
    rw [hmul, legendreSym.mul, hchi4_leg, hchi12_leg]
    unfold biquadChi12
    calc biquadChi4 p * (biquadChi4 p * biquadChi3 p)
        = (biquadChi4 p) ^ 2 * biquadChi3 p := by ring
      _ = biquadChi3 p := by rw [hchi4_sq, one_mul]
  exact ⟨hchi4_leg, hchi12_leg, hchi3_neg3⟩

/-- **Two-Curve Ordinary `↔` Supersingular Mod-12 Parallax Theorem**:
For every prime `p ≥ 5`:
1. If `p % 12 = 5`: `p` splits in `ℚ(i)` (`IsSquare (-1 : ZMod p)`) while supersingular on `E_eq`
   (`#equianharmonicPoints p = p`, Frobenius trace `0`);
2. If `p % 12 = 7`: `E_lem` is supersingular (`#lemniscaticPoints p = p`, Frobenius trace `0`)
   while `p` splits in `ℚ(√-3)` (`IsSquare (-3 : ZMod p)`);
3. If `p % 12 = 11`: both `E_lem` and `E_eq` are supersingular over `𝔽_p`, while `p` splits in the
   real quadratic partner `ℚ(√3)` (`IsSquare (3 : ZMod p)`). -/
theorem twoCurve_ordinary_supersingular_mod12_parallax {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (p % 12 = 5 → IsSquare (-1 : ZMod p) ∧ Fintype.card (equianharmonicPoints p) = p) ∧
    (p % 12 = 7 → Fintype.card (lemniscaticPoints p) = p ∧ IsSquare (-3 : ZMod p)) ∧
    (p % 12 = 11 →
      Fintype.card (lemniscaticPoints p) = p ∧
      Fintype.card (equianharmonicPoints p) = p ∧
      IsSquare (3 : ZMod p)) := by
  haveI : Fact (1 < p) := ⟨hp.out.one_lt⟩
  rcases biquadCharacters_eq_legendreSym (p := p) hp2 hp3 with ⟨hleg_m1, hleg_3, hleg_m3⟩
  have hne0_m1 : ((-1 : ℤ) : ZMod p) ≠ 0 := by
    simp only [Int.cast_neg, Int.cast_one, neg_ne_zero]
    exact one_ne_zero
  have hne0_3 : ((3 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · exact hp.out.ne_one h1
    · exact hp3 h3
  have hne0_m3 : ((-3 : ℤ) : ZMod p) ≠ 0 := by
    simpa only [Int.cast_neg, neg_ne_zero] using hne0_3
  refine ⟨?_, ?_, ?_⟩
  · intro hp5
    have hsq : IsSquare (-1 : ZMod p) := by
      have h1 : legendreSym p (-1) = 1 := by
        rw [hleg_m1]; unfold biquadChi4
        have : (p : ℤ) % 4 = 1 := by omega
        simp [this]
      simpa using (legendreSym.eq_one_iff p hne0_m1).mp h1
    exact ⟨hsq, card_equianharmonicPoints_inert_prime p (by omega)⟩
  · intro hp7
    have hsq : IsSquare (-3 : ZMod p) := by
      have h1 : legendreSym p (-3) = 1 := by
        rw [hleg_m3]; unfold biquadChi3
        have : (p : ℤ) % 3 = 1 := by omega
        simp [this]
      simpa using (legendreSym.eq_one_iff p hne0_m3).mp h1
    exact ⟨card_lemniscaticPoints_inert_prime p (by omega), hsq⟩
  · intro hp11
    have hsq : IsSquare (3 : ZMod p) := by
      have h1 : legendreSym p 3 = 1 := by
        rw [hleg_3]; unfold biquadChi12 biquadChi4 biquadChi3
        have h4 : (p : ℤ) % 4 = 3 := by omega
        have h3 : (p : ℤ) % 3 = 2 := by omega
        simp [h4, h3]
      simpa using (legendreSym.eq_one_iff p hne0_3).mp h1
    exact ⟨card_lemniscaticPoints_inert_prime p (by omega),
      card_equianharmonicPoints_inert_prime p (by omega), hsq⟩

/-!
## 2. All-Primes Eisenstein `Λ`-Ring Lift (`p ≠ 3`), Buium `p`-Derivation on `ℤ[ω]`, & `Spec ℤ` Coverage
-/

/-- The pure imaginary generator `τ = 2 ω - 1 = √-3` inside `ℤ[ω] = HalfQuadInt 1` (`τ^2 = -3`). -/
def eisensteinSqrtNegThree : HalfQuadInt 1 := ⟨-1, 2⟩

theorem eisensteinSqrtNegThree_sq :
    eisensteinSqrtNegThree ^ 2 = (-3 : HalfQuadInt 1) := by
  rw [sq]
  ext <;> rfl

/-- The Eisenstein norm `N(a + b ω) = a^2 + a b + b^2` on `HalfQuadInt 1 = ℤ[ω]`. -/
def eisensteinQuadNorm (z : HalfQuadInt 1) : ℤ :=
  z.re ^ 2 + z.re * z.im + z.im ^ 2

theorem eisensteinQuadNorm_mul (w z : HalfQuadInt 1) :
    eisensteinQuadNorm (w * z) = eisensteinQuadNorm w * eisensteinQuadNorm z := by
  unfold eisensteinQuadNorm
  simp
  ring

theorem eisensteinQuadNorm_conj (z : HalfQuadInt 1) :
    eisensteinQuadNorm (HalfQuadInt.conj z) = eisensteinQuadNorm z := by
  unfold eisensteinQuadNorm HalfQuadInt.conj
  simp
  ring

/-- **All-Unramified-Primes Eisenstein `Λ`-Ring `p^r` Frobenius Lifting (`∀ p ≠ 3`, Including `p = 2`)**:
For **every** prime `p ≠ 3` (covering both `p = 2` and every odd prime `p ≥ 5`, split `p ≡ 1 (mod 3)`
or inert `p ≡ 2 (mod 3)`), **every** `r ≥ 1`, and **every** `z ∈ ℤ[ω]`,
`(p : HalfQuadInt 1)^r ∣ (eisensteinLambdaPsi p (z^(p^(r - 1))) - z^(p^r))`. -/
theorem eisensteinLambdaPsi_all_unramified_prime_pow_dvd {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3)
    {r : ℕ} (hr : 1 ≤ r) (z : HalfQuadInt 1) :
    (p : HalfQuadInt 1) ^ r ∣ eisensteinLambdaPsi p (z ^ (p ^ (r - 1))) - z ^ (p ^ r) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact eisensteinLambdaPsi_repairs_two_and_ramifies_at_three.2.1 hr z
  · haveI : Fact p.Prime := ⟨hp⟩
    apply frobLift_pow_prime_dvd p (eisensteinLambdaPsi p) _ hr z
    intro x
    let A : ℤ := 2 * x.re + x.im
    let B : ℤ := x.im
    have h2x : (2 : HalfQuadInt 1) * x =
        (A : HalfQuadInt 1) + (B : HalfQuadInt 1) * eisensteinSqrtNegThree := by
      ext
      · simp [A, B, eisensteinSqrtNegThree]
      · simp [A, B, eisensteinSqrtNegThree]; ring
    obtain ⟨rem, hrem⟩ := exists_add_pow_prime_eq hp
      (A : HalfQuadInt 1) ((B : HalfQuadInt 1) * eisensteinSqrtNegThree)
    have hdvd_A : (p : ℤ) ∣ A ^ p - A := int_prime_dvd_pow_sub p A
    have hdvd_B : (p : ℤ) ∣ B ^ p - B := int_prime_dvd_pow_sub p B
    have hdvd_2 : (p : ℤ) ∣ (2 : ℤ) ^ p - 2 := int_prime_dvd_pow_sub p 2
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hodd_decomp : p = 2 * (p / 2) + 1 := by omega
    have htau_pow : eisensteinSqrtNegThree ^ p =
        (((-3 : ℤ) ^ (p / 2) : ℤ) : HalfQuadInt 1) * eisensteinSqrtNegThree := by
      conv_lhs => rw [hodd_decomp]
      rw [pow_add, pow_mul, eisensteinSqrtNegThree_sq, pow_one]
      push_cast
      rfl
    have hleg_m3 := (biquadCharacters_eq_legendreSym (p := p) hp2 hp3).2.2
    have hdvd_L' : (p : ℤ) ∣ (-3 : ℤ) ^ (p / 2) - biquadChi3 p := by
      have hL := int_prime_dvd_pow_half_sub_legendreSym p 3
      rw [hleg_m3] at hL
      exact hL
    have hcast_dvd : ∀ {u v : ℤ}, (p : ℤ) ∣ u - v →
        ∃ q : HalfQuadInt 1, (u : HalfQuadInt 1) - (v : HalfQuadInt 1) = (p : HalfQuadInt 1) * q := by
      intro u v huv
      rcases huv with ⟨c, hc⟩
      refine ⟨(c : HalfQuadInt 1), ?_⟩
      ext
      · simp; omega
      · simp
    rcases hcast_dvd hdvd_A with ⟨qA, hqA⟩
    rcases hcast_dvd hdvd_B with ⟨qB, hqB⟩
    rcases hcast_dvd hdvd_2 with ⟨q2, hq2⟩
    rcases hcast_dvd hdvd_L' with ⟨qL, hqL⟩
    push_cast at hqA hqB hq2 htau_pow
    have hmul_B : ((B : HalfQuadInt 1) * eisensteinSqrtNegThree) ^ p =
        (B : HalfQuadInt 1) ^ p * eisensteinSqrtNegThree ^ p := mul_pow _ _ _
    have h2pow_x : ((2 : HalfQuadInt 1) * x) ^ p = (2 : HalfQuadInt 1) ^ p * x ^ p := mul_pow _ _ _
    have hp_mod3 : p % 3 = 1 ∨ p % 3 = 2 := by
      have hnot3 : ¬ (3 ∣ p) := by
        intro hdvd
        rcases (Nat.dvd_prime hp).mp hdvd with h1 | h3
        · omega
        · exact hp3 h3.symm
      omega
    have h2_dvd_step : (p : HalfQuadInt 1) ∣
        (2 : HalfQuadInt 1) ^ p * (eisensteinLambdaPsi p x - x ^ p) := by
      rcases hp_mod3 with hm1 | hm2
      · have hchi : biquadChi3 p = 1 := by
          unfold biquadChi3
          have : (p : ℤ) % 3 = 1 := by omega
          simp [this]
        rw [hchi] at hqL
        push_cast at hqL
        unfold eisensteinLambdaPsi
        rw [if_neg (by omega : p % 3 ≠ 2), RingHom.id_apply]
        refine ⟨q2 * x - qA - qB * eisensteinSqrtNegThree -
            (B : HalfQuadInt 1) ^ p * qL * eisensteinSqrtNegThree -
            (A : HalfQuadInt 1) * ((B : HalfQuadInt 1) * eisensteinSqrtNegThree) * rem, ?_⟩
        have hsum := h2x
        linear_combination
          h2pow_x - (congrArg (fun t => t ^ p) h2x) - hrem - hmul_B -
          (B : HalfQuadInt 1) ^ p * htau_pow -
          (B : HalfQuadInt 1) ^ p * eisensteinSqrtNegThree * hqL -
          eisensteinSqrtNegThree * hqB - hqA + x * hq2 + hsum
      · have hchi : biquadChi3 p = -1 := by
          unfold biquadChi3
          have : (p : ℤ) % 3 = 2 := by omega
          simp [this]
        rw [hchi] at hqL
        push_cast at hqL
        unfold eisensteinLambdaPsi
        rw [if_pos hm2]
        change (p : HalfQuadInt 1) ∣ (2 : HalfQuadInt 1) ^ p * (HalfQuadInt.conj x - x ^ p)
        have h2conj : (2 : HalfQuadInt 1) * HalfQuadInt.conj x =
            (A : HalfQuadInt 1) - (B : HalfQuadInt 1) * eisensteinSqrtNegThree := by
          ext <;> simp [A, B, HalfQuadInt.conj, eisensteinSqrtNegThree] <;> ring
        refine ⟨q2 * HalfQuadInt.conj x - qA + qB * eisensteinSqrtNegThree -
            (B : HalfQuadInt 1) ^ p * qL * eisensteinSqrtNegThree -
            (A : HalfQuadInt 1) * ((B : HalfQuadInt 1) * eisensteinSqrtNegThree) * rem, ?_⟩
        linear_combination
          h2pow_x - (congrArg (fun t => t ^ p) h2x) - hrem - hmul_B -
          (B : HalfQuadInt 1) ^ p * htau_pow -
          (B : HalfQuadInt 1) ^ p * eisensteinSqrtNegThree * hqL +
          eisensteinSqrtNegThree * hqB - hqA + HalfQuadInt.conj x * hq2 + h2conj
    rcases h2_dvd_step with ⟨Q, hQ⟩
    have h2p_re_im : ∀ m : ℕ,
        ((2 : HalfQuadInt 1) ^ m).re = ((2 ^ m : ℕ) : ℤ) ∧
        ((2 : HalfQuadInt 1) ^ m).im = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ, pow_succ]
          simp [ih.1, ih.2]
    let D := eisensteinLambdaPsi p x - x ^ p
    have hre_dvd : (p : ℤ) ∣ ((2 ^ p : ℕ) : ℤ) * D.re := by
      refine ⟨Q.re, ?_⟩
      have h : ((2 : HalfQuadInt 1) ^ p * D).re = ((p : HalfQuadInt 1) * Q).re :=
        congrArg HalfQuadInt.re hQ
      rw [HalfQuadInt.mul_re, HalfQuadInt.mul_re, (h2p_re_im p).1, (h2p_re_im p).2] at h
      simpa using h
    have him_dvd : (p : ℤ) ∣ ((2 ^ p : ℕ) : ℤ) * D.im := by
      refine ⟨Q.im, ?_⟩
      have h : ((2 : HalfQuadInt 1) ^ p * D).im = ((p : HalfQuadInt 1) * Q).im :=
        congrArg HalfQuadInt.im hQ
      rw [HalfQuadInt.mul_im, HalfQuadInt.mul_im, (h2p_re_im p).1, (h2p_re_im p).2] at h
      simpa using h
    have h2_ne0 : ((2 ^ p : ℕ) : ZMod p) ≠ 0 := by
      rw [Nat.cast_pow]
      apply pow_ne_zero
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
    have cancel_2p : ∀ {m : ℤ}, (p : ℤ) ∣ ((2 ^ p : ℕ) : ℤ) * m → (p : ℤ) ∣ m := by
      intro m hm
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hm ⊢
      rw [Int.cast_mul, Int.cast_natCast] at hm
      exact (mul_eq_zero.mp hm).resolve_left h2_ne0
    rcases cancel_2p hre_dvd with ⟨cr, hcr⟩
    rcases cancel_2p him_dvd with ⟨ci, hci⟩
    refine ⟨⟨cr, ci⟩, ?_⟩
    change D = (p : HalfQuadInt 1) * ⟨cr, ci⟩
    ext
    · simpa using hcr
    · simpa using hci

/-- **Buium's Eisenstein CM `Λ`-Ring Arithmetic `p`-Derivation on `ℤ[ω] = HalfQuadInt 1`**:
`δ_{p,ω}(z) = (ψ_{p,ω}(z) - z^p) / p`, defined across **every** prime `p ≠ 3` (including `p = 2`!). -/
def eisensteinCMBuiumDeriv (p : ℕ) (z : HalfQuadInt 1) : HalfQuadInt 1 :=
  ⟨(eisensteinLambdaPsi p z - z ^ p).re / (p : ℤ),
   (eisensteinLambdaPsi p z - z ^ p).im / (p : ℤ)⟩

/-- Exact lifting identity `(p : ℤ[ω]) * δ_{p,ω}(z) = ψ_{p,ω}(z) - z^p` for **every** prime `p ≠ 3`
(**including `p = 2`**) and every `z ∈ ℤ[ω]`. -/
theorem mul_eisensteinCMBuiumDeriv {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (z : HalfQuadInt 1) :
    (p : HalfQuadInt 1) * eisensteinCMBuiumDeriv p z = eisensteinLambdaPsi p z - z ^ p := by
  have hdvd : (p : HalfQuadInt 1) ∣ eisensteinLambdaPsi p z - z ^ p := by
    have h := eisensteinLambdaPsi_all_unramified_prime_pow_dvd hp hp3 (r := 1) (by omega) z
    simpa using h
  rcases hdvd with ⟨q, hq⟩
  have hre_dvd : (p : ℤ) ∣ (eisensteinLambdaPsi p z - z ^ p).re :=
    ⟨q.re, by simpa using congrArg HalfQuadInt.re hq⟩
  have him_dvd : (p : ℤ) ∣ (eisensteinLambdaPsi p z - z ^ p).im :=
    ⟨q.im, by simpa using congrArg HalfQuadInt.im hq⟩
  ext
  · simp [eisensteinCMBuiumDeriv]
    exact Int.mul_ediv_cancel' hre_dvd
  · simp [eisensteinCMBuiumDeriv]
    exact Int.mul_ediv_cancel' him_dvd

private lemma halfQuadInt_natCast_mul_cancel {p : ℕ} (hp0 : p ≠ 0) {x y : HalfQuadInt 1}
    (h : (p : HalfQuadInt 1) * x = (p : HalfQuadInt 1) * y) : x = y := by
  have hre := congrArg HalfQuadInt.re h
  have him := congrArg HalfQuadInt.im h
  simp at hre him
  ext
  · exact hre.resolve_right hp0
  · exact him.resolve_right hp0

/-- **Eisenstein Buium Twisted Leibniz Rule, Witt Cocycle, & `p^(r - 1)` Jet Tower (`∀ p ≠ 3`, Incl. `p = 2`)**:
For **every** prime `p ≠ 3` (**including `p = 2`**!) and all `l, w, z ∈ ℤ[ω]`:
1. `δ_{p,ω}(w * z) = ψ_{p,ω}(w) * δ_{p,ω}(z) + z^p * δ_{p,ω}(w)`;
2. `(p : ℤ[ω]) * addDefect (δ_{p,ω}) w z = w^p + z^p - (w + z)^p`;
3. `addDefect (δ_{p,ω}) (l * w) (l * z) = l^p * addDefect (δ_{p,ω}) w z`;
4. For every `r ≥ 1`, `(p : ℤ[ω])^(r - 1) ∣ δ_{p,ω}(z^(p^(r - 1)))`. -/
theorem eisensteinCMBuiumDeriv_leibniz_cocycle_and_jet_tower {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) :
    (∀ w z : HalfQuadInt 1,
      eisensteinCMBuiumDeriv p (w * z) =
        eisensteinLambdaPsi p w * eisensteinCMBuiumDeriv p z + z ^ p * eisensteinCMBuiumDeriv p w) ∧
    (∀ w z : HalfQuadInt 1,
      (p : HalfQuadInt 1) * addDefect (eisensteinCMBuiumDeriv p) w z =
        w ^ p + z ^ p - (w + z) ^ p) ∧
    (∀ l w z : HalfQuadInt 1,
      addDefect (eisensteinCMBuiumDeriv p) (l * w) (l * z) =
        l ^ p * addDefect (eisensteinCMBuiumDeriv p) w z) ∧
    (∀ {r : ℕ}, 1 ≤ r → ∀ z : HalfQuadInt 1,
      (p : HalfQuadInt 1) ^ (r - 1) ∣ eisensteinCMBuiumDeriv p (z ^ (p ^ (r - 1)))) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hcocycle : ∀ w z : HalfQuadInt 1,
      (p : HalfQuadInt 1) * addDefect (eisensteinCMBuiumDeriv p) w z =
        w ^ p + z ^ p - (w + z) ^ p := by
    intro w z
    have hw := mul_eisensteinCMBuiumDeriv hp hp3 w
    have hz := mul_eisensteinCMBuiumDeriv hp hp3 z
    have hwz := mul_eisensteinCMBuiumDeriv hp hp3 (w + z)
    rw [map_add] at hwz
    unfold addDefect
    linear_combination hwz - hw - hz
  refine ⟨?_, hcocycle, ?_, ?_⟩
  · intro w z
    apply halfQuadInt_natCast_mul_cancel hp0
    have hw := mul_eisensteinCMBuiumDeriv hp hp3 w
    have hz := mul_eisensteinCMBuiumDeriv hp hp3 z
    have hwz := mul_eisensteinCMBuiumDeriv hp hp3 (w * z)
    rw [map_mul, mul_pow] at hwz
    linear_combination hwz - eisensteinLambdaPsi p w * hz - z ^ p * hw
  · intro l w z
    apply halfQuadInt_natCast_mul_cancel hp0
    have h1 := hcocycle (l * w) (l * z)
    have h2 := hcocycle w z
    have hadd : l * w + l * z = l * (w + z) := by ring
    rw [hadd, mul_pow, mul_pow, mul_pow] at h1
    linear_combination h1 - l ^ p * h2
  · intro r hr z
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hdvd := eisensteinLambdaPsi_all_unramified_prime_pow_dvd hp hp3
      (r := m + 1) (by omega) z
    simp only [Nat.add_sub_cancel] at hdvd
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    apply halfQuadInt_natCast_mul_cancel hp0
    have hpow_m : (z ^ (p ^ m)) ^ p = z ^ (p ^ (m + 1)) := by
      rw [← pow_mul, ← pow_succ]
    rw [mul_eisensteinCMBuiumDeriv hp hp3 (z ^ (p ^ m)), hpow_m, hq, pow_succ']
    ring

/-- Classification of norm-`≤ 1` elements of `ℤ[ω] = HalfQuadInt 1`:
`eisensteinQuadNorm z ≤ 1 ↔ z ∈ {0, 1, -1, ω, -ω, ω - 1, 1 - ω}` (`{0} ∪ μ_6`). -/
theorem eisensteinQuadNorm_le_one_iff_mem_F16 (z : HalfQuadInt 1) :
    eisensteinQuadNorm z ≤ 1 ↔
      z ∈ ({0, 1, -1, (⟨0, 1⟩ : HalfQuadInt 1), (⟨0, -1⟩ : HalfQuadInt 1),
            (⟨-1, 1⟩ : HalfQuadInt 1), (⟨1, -1⟩ : HalfQuadInt 1)} : Finset (HalfQuadInt 1)) := by
  have h4 : 4 * eisensteinQuadNorm z = (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 := by
    unfold eisensteinQuadNorm
    ring
  constructor
  · intro hle
    have him2 : z.im ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (2 * z.re + z.im)]
    have him_cases : z.im = 0 ∨ z.im = 1 ∨ z.im = -1 := by
      have : -1 ≤ z.im := by nlinarith
      have : z.im ≤ 1 := by nlinarith
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases him_cases with hb0 | hb1 | hbm1
    · rw [hb0] at h4
      have hre2 : z.re ^ 2 ≤ 1 := by nlinarith
      have hre_cases : z.re = 0 ∨ z.re = 1 ∨ z.re = -1 := by
        have : -1 ≤ z.re := by nlinarith
        have : z.re ≤ 1 := by nlinarith
        omega
      rcases hre_cases with ha0 | ha1 | ham1
      · left; ext <;> simp [ha0, hb0]
      · right; left; ext <;> simp [ha1, hb0]
      · right; right; left; ext <;> simp [ham1, hb0]
    · rw [hb1] at h4
      have hlin : (2 * z.re + 1) ^ 2 ≤ 1 := by nlinarith
      have hre_cases : z.re = 0 ∨ z.re = -1 := by
        have : -1 ≤ 2 * z.re + 1 := by nlinarith
        have : 2 * z.re + 1 ≤ 1 := by nlinarith
        omega
      rcases hre_cases with ha0 | ham1
      · right; right; right; left; ext <;> simp [ha0, hb1]
      · right; right; right; right; right; left; ext <;> simp [ham1, hb1]
    · rw [hbm1] at h4
      have hlin : (2 * z.re - 1) ^ 2 ≤ 1 := by nlinarith
      have hre_cases : z.re = 0 ∨ z.re = 1 := by
        have : -1 ≤ 2 * z.re - 1 := by nlinarith
        have : 2 * z.re - 1 ≤ 1 := by nlinarith
        omega
      rcases hre_cases with ha0 | ha1
      · right; right; right; right; left; ext <;> simp [ha0, hbm1]
      · right; right; right; right; right; right; ext <;> simp [ha1, hbm1]
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [eisensteinQuadNorm]

/-- **Exact Constant Locus of Buium's Eisenstein `p`-Derivation (`W(𝔽_4)` at `p = 2`, `𝔽_{1^6}` for Odd `p ≠ 3`)**:
1. At **`p = 2`** (inert in `ℤ[ω]`, residue field `𝔽_4`): `δ_{2,ω}(z) = 0 ↔ z ∈ {0, 1, -ω, ω - 1}`
   (`{0} ∪ μ_3`, the 4 Teichmüller lifts of `𝔽_4` inside `W(𝔽_4) = ℤ_2[ω]`).
2. For **every odd prime `p ≠ 3`** (`p ≥ 5`): `δ_{p,ω}(z) = 0 ↔ z ∈ {0} ∪ μ_6` (all 7 hexagonal
   roots-of-unity-or-zero constants of `𝔽_{1^6}`). -/
theorem eisensteinCMBuiumDeriv_constant_locus :
    (∀ z : HalfQuadInt 1,
      eisensteinCMBuiumDeriv 2 z = 0 ↔
        z ∈ ({0, 1, (⟨0, -1⟩ : HalfQuadInt 1), (⟨-1, 1⟩ : HalfQuadInt 1)} : Finset (HalfQuadInt 1))) ∧
    (∀ {p : ℕ}, Nat.Prime p → p ≠ 2 → p ≠ 3 → ∀ z : HalfQuadInt 1,
      eisensteinCMBuiumDeriv p z = 0 ↔
        z ∈ ({0, 1, -1, (⟨0, 1⟩ : HalfQuadInt 1), (⟨0, -1⟩ : HalfQuadInt 1),
              (⟨-1, 1⟩ : HalfQuadInt 1), (⟨1, -1⟩ : HalfQuadInt 1)} : Finset (HalfQuadInt 1))) := by
  have hnorm_pow : ∀ (α : HalfQuadInt 1) (m : ℕ), eisensteinQuadNorm (α ^ m) = (eisensteinQuadNorm α) ^ m := by
    intro α m
    induction m with
    | zero => simp [eisensteinQuadNorm]
    | succ m ih => rw [pow_succ, eisensteinQuadNorm_mul, ih, pow_succ]
  have hnorm_psi : ∀ (p : ℕ) (α : HalfQuadInt 1),
      eisensteinQuadNorm (eisensteinLambdaPsi p α) = eisensteinQuadNorm α := by
    intro p α
    unfold eisensteinLambdaPsi
    by_cases h2 : p % 3 = 2
    · rw [if_pos h2]
      exact eisensteinQuadNorm_conj α
    · rw [if_neg h2, RingHom.id_apply]
  have hnorm_nonneg : ∀ α : HalfQuadInt 1, 0 ≤ eisensteinQuadNorm α := by
    intro α
    have h4 : 4 * eisensteinQuadNorm α = (2 * α.re + α.im) ^ 2 + 3 * α.im ^ 2 := by
      unfold eisensteinQuadNorm; ring
    nlinarith [sq_nonneg (2 * α.re + α.im), sq_nonneg α.im]
  have hnorm_le_one_of_zero : ∀ {p : ℕ}, Nat.Prime p → p ≠ 3 → ∀ {z : HalfQuadInt 1},
      eisensteinCMBuiumDeriv p z = 0 → eisensteinQuadNorm z ≤ 1 := by
    intro p hp hp3 z hz0
    have heq : eisensteinLambdaPsi p z = z ^ p := by
      have hmul := mul_eisensteinCMBuiumDeriv hp hp3 z
      rw [hz0, mul_zero] at hmul
      exact sub_eq_zero.mp hmul.symm
    have hnorm_eq : eisensteinQuadNorm z = (eisensteinQuadNorm z) ^ p := by
      calc eisensteinQuadNorm z = eisensteinQuadNorm (eisensteinLambdaPsi p z) := (hnorm_psi p z).symm
        _ = eisensteinQuadNorm (z ^ p) := by rw [heq]
        _ = (eisensteinQuadNorm z) ^ p := hnorm_pow z p
    by_contra hgt1
    push_neg at hgt1
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hnn := hnorm_nonneg z
    have hpow_gt : eisensteinQuadNorm z < (eisensteinQuadNorm z) ^ p := by
      calc eisensteinQuadNorm z < eisensteinQuadNorm z * 2 := by omega
        _ ≤ eisensteinQuadNorm z * eisensteinQuadNorm z := by nlinarith
        _ = (eisensteinQuadNorm z) ^ 2 := by ring
        _ ≤ (eisensteinQuadNorm z) ^ p := pow_le_pow_right₀ (by omega) hp_ge2
    linarith
  refine ⟨?_, ?_⟩
  · intro z
    constructor
    · intro hz0
      have hmem7 := (eisensteinQuadNorm_le_one_iff_mem_F16 z).mp
        (hnorm_le_one_of_zero Nat.prime_two (by decide) hz0)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem7 ⊢
      rcases hmem7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · exfalso
        have : (eisensteinCMBuiumDeriv 2 (-1)).re = 0 := by rw [hz0]; rfl
        simp [eisensteinCMBuiumDeriv, eisensteinLambdaPsi, HalfQuadInt.conjRingHom,
          HalfQuadInt.conj, sq] at this
      · exfalso
        have : (eisensteinCMBuiumDeriv 2 ⟨0, 1⟩).im = 0 := by rw [hz0]; rfl
        simp [eisensteinCMBuiumDeriv, eisensteinLambdaPsi, HalfQuadInt.conjRingHom,
          HalfQuadInt.conj, sq] at this
      · right; right; left; rfl
      · right; right; right; rfl
      · exfalso
        have : (eisensteinCMBuiumDeriv 2 ⟨1, -1⟩).im = 0 := by rw [hz0]; rfl
        simp [eisensteinCMBuiumDeriv, eisensteinLambdaPsi, HalfQuadInt.conjRingHom,
          HalfQuadInt.conj, sq] at this
    · intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;>
        (ext <;> simp [eisensteinCMBuiumDeriv, eisensteinLambdaPsi, HalfQuadInt.conjRingHom,
          HalfQuadInt.conj, sq])
  · intro p hp hp2 hp3 z
    have hp0 : p ≠ 0 := hp.ne_zero
    have hzero_iff : eisensteinCMBuiumDeriv p z = 0 ↔ eisensteinLambdaPsi p z = z ^ p := by
      constructor
      · intro h0
        have hmul := mul_eisensteinCMBuiumDeriv hp hp3 z
        rw [h0, mul_zero] at hmul
        exact sub_eq_zero.mp hmul.symm
      · intro heq
        apply halfQuadInt_natCast_mul_cancel hp0
        rw [mul_eisensteinCMBuiumDeriv hp hp3 z, heq, sub_self, mul_zero]
    constructor
    · intro hz0
      exact (eisensteinQuadNorm_le_one_iff_mem_F16 z).mp (hnorm_le_one_of_zero hp hp3 hz0)
    · intro hmem
      rw [hzero_iff]
      have hp_odd : Odd p := hp.eq_two_or_odd.resolve_left hp2 |> Nat.odd_iff.mpr
      have hp_mod6 : p % 6 = 1 ∨ p % 6 = 5 := by
        have hnot3 : ¬ (3 ∣ p) := by
          intro hdvd
          rcases (Nat.dvd_prime hp).mp hdvd with h1 | h3
          · omega
          · exact hp3 h3.symm
        rcases hp_odd with ⟨k, rfl⟩
        omega
      let w : HalfQuadInt 1 := ⟨0, 1⟩
      have hw2 : w ^ 2 = ⟨-1, 1⟩ := by rw [sq]; ext <;> simp [w]
      have hw3 : w ^ 3 = -1 := by
        calc w ^ 3 = w ^ 2 * w := by ring
          _ = -1 := by rw [hw2]; ext <;> simp [w]
      have hw6 : w ^ 6 = 1 := by
        calc w ^ 6 = (w ^ 3) ^ 2 := by ring
          _ = (-1) ^ 2 := by rw [hw3]
          _ = 1 := by norm_num
      have hunit_pow6 : ∀ u ∈ ({1, -1, (⟨0, 1⟩ : HalfQuadInt 1), (⟨0, -1⟩ : HalfQuadInt 1),
          (⟨-1, 1⟩ : HalfQuadInt 1), (⟨1, -1⟩ : HalfQuadInt 1)} : Finset (HalfQuadInt 1)),
          u ^ 6 = 1 := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact hw6
        · have : (⟨0, -1⟩ : HalfQuadInt 1) = -w := by ext <;> simp [w]
          rw [this]; calc (-w) ^ 6 = w ^ 6 := by ring
            _ = 1 := hw6
        · rw [← hw2]; calc (w ^ 2) ^ 6 = (w ^ 6) ^ 2 := by ring
            _ = 1 := by rw [hw6]; norm_num
        · have : (⟨1, -1⟩ : HalfQuadInt 1) = -(w ^ 2) := by rw [hw2]; ext <;> simp
          rw [this]; calc (-(w ^ 2)) ^ 6 = (w ^ 6) ^ 2 := by ring
            _ = 1 := by rw [hw6]; norm_num
      have hunit_pow5_eq_conj : ∀ u ∈ ({1, -1, (⟨0, 1⟩ : HalfQuadInt 1), (⟨0, -1⟩ : HalfQuadInt 1),
          (⟨-1, 1⟩ : HalfQuadInt 1), (⟨1, -1⟩ : HalfQuadInt 1)} : Finset (HalfQuadInt 1)),
          u ^ 5 = HalfQuadInt.conj u := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp [pow_succ, HalfQuadInt.conj]; try ext <;> simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | hu6
      · rw [map_zero, zero_pow hp0]
      · have hu_set : z ∈ ({1, -1, (⟨0, 1⟩ : HalfQuadInt 1), (⟨0, -1⟩ : HalfQuadInt 1),
            (⟨-1, 1⟩ : HalfQuadInt 1), (⟨1, -1⟩ : HalfQuadInt 1)} : Finset (HalfQuadInt 1)) := by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hu6
        rcases hp_mod6 with hp1 | hp5
        · unfold eisensteinLambdaPsi
          rw [if_neg (by omega : p % 3 ≠ 2), RingHom.id_apply]
          have hp_eq : p = 6 * (p / 6) + 1 := by omega
          conv_rhs => rw [hp_eq]
          rw [pow_add, pow_mul, hunit_pow6 z hu_set, one_pow, one_mul, pow_one]
        · unfold eisensteinLambdaPsi
          rw [if_pos (by omega : p % 3 = 2)]
          change HalfQuadInt.conj z = z ^ p
          have hp_eq : p = 6 * (p / 6) + 5 := by omega
          conv_rhs => rw [hp_eq]
          rw [pow_add, pow_mul, hunit_pow6 z hu_set, one_pow, one_mul,
            hunit_pow5_eq_conj z hu_set]

/-- **Joint `Spec ℤ` All-Primes CM Shtuka Parallax Coverage (`∀ p : Prime`, Zero Exceptions)**:
For **every** prime `p ≥ 2` in `Spec ℤ`, at least one of the two unit-circle CM curves
(`E_lem` over `ℤ[i]` or `E_eq` over `ℤ[ω]`) simultaneously admits:
1. Smooth good reduction modulo `p` (`Δ ≠ 0 ∈ ZMod p`),
2. Arbitrary prime-power `p^r` Borger `Λ`-ring Frobenius lifting, and
3. An exact integral Buium `p`-derivation `δ_p` lifting `(ψ_p(z) - z^p) / p`. -/
theorem all_primes_specZ_cm_buium_parallax (p : ℕ) (hp : Nat.Prime p) :
    ((lemniscaticCurve (ZMod p)).Δ ≠ 0 ∧
      (∀ r : ℕ, 1 ≤ r → ∀ z : GaussianInt,
        (p : GaussianInt) ^ r ∣ gaussianLambdaPsi p (z ^ (p ^ (r - 1))) - z ^ (p ^ r)) ∧
      (∀ z : GaussianInt,
        (p : GaussianInt) * gaussianBuiumDeriv p z = gaussianLambdaPsi p z - z ^ p)) ∨
    ((minimalEquianharmonicCurve (ZMod p)).Δ ≠ 0 ∧
      (∀ r : ℕ, 1 ≤ r → ∀ z : HalfQuadInt 1,
        (p : HalfQuadInt 1) ^ r ∣ eisensteinLambdaPsi p (z ^ (p ^ (r - 1))) - z ^ (p ^ r)) ∧
      (∀ z : HalfQuadInt 1,
        (p : HalfQuadInt 1) * eisensteinCMBuiumDeriv p z = eisensteinLambdaPsi p z - z ^ p)) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · right
    refine ⟨lemniscate_and_equianharmonic_cover_all_primes.2.1, ?_, ?_⟩
    · intro r hr z
      exact eisensteinLambdaPsi_all_unramified_prime_pow_dvd Nat.prime_two (by decide) hr z
    · intro z
      exact mul_eisensteinCMBuiumDeriv Nat.prime_two (by decide) z
  · left
    have hΔ : (lemniscaticCurve (ZMod p)).Δ ≠ 0 := by
      rw [lemniscaticCurve_discriminant]
      intro h0
      have hdvd : p ∣ 64 := by
        have hcast : ((64 : ℕ) : ZMod p) = 0 := neg_eq_zero.mp (by simpa using h0)
        exact (ZMod.natCast_eq_zero_iff 64 p).mp hcast
      have hdvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 6 by simpa using hdvd)
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd2 |>.resolve_left hp.ne_one)
    refine ⟨hΔ, ?_, fun z => mul_gaussianBuiumDeriv hp hp2 z⟩
    intro r hr z
    exact gaussianLambdaPsi_lambdaRing_and_prime_pow_multiplicity.2.2.1 p hp hp2 hr z

/-!
## 3. Yun–Zhang Balanced `r`-Leg Signed CM Shtukas & `(d - 2j)^r` Involution-Flip Derivatives
-/

/-- A balanced `r`-leg shtuka coweight sign tuple `μ ∈ {±1}^r` with `∑_{i=1}^r μ_i = 0`
(Yun–Zhang 2017, Section 5.1 & Lemma 5.13). -/
def IsBalancedSignTuple {r : ℕ} (μ : Fin r → ℤ) : Prop :=
  (∀ i : Fin r, μ i = 1 ∨ μ i = -1) ∧ ∑ i : Fin r, μ i = 0

/-- Every balanced `r`-leg shtuka sign tuple has **even** leg count `r`. -/
theorem even_of_isBalancedSignTuple {r : ℕ} {μ : Fin r → ℤ} (hμ : IsBalancedSignTuple μ) :
    Even r := by
  have hdvd_each : ∀ i ∈ (Finset.univ : Finset (Fin r)), (2 : ℤ) ∣ (μ i + 1) := by
    intro i _
    rcases hμ.1 i with h1 | hm1
    · rw [h1]; exact ⟨1, by ring⟩
    · rw [hm1]; exact ⟨0, by ring⟩
  have hdvd_sum : (2 : ℤ) ∣ ∑ i : Fin r, (μ i + 1) := Finset.dvd_sum hdvd_each
  have hsum_eq : (∑ i : Fin r, (μ i + 1)) = (r : ℤ) := by
    rw [Finset.sum_add_distrib, hμ.2, zero_add, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one]
  rw [hsum_eq] at hdvd_sum
  rcases hdvd_sum with ⟨k, hk⟩
  have hk_nn : 0 ≤ k := by omega
  exact ⟨k.toNat, by omega⟩

/-- The degree-zero `r`-leg signed modification `∑_{i=1}^r μ_i • P_i` in any additive group `A`. -/
def signedLegDivisor {A : Type*} [AddCommGroup A] {r : ℕ} (μ : Fin r → ℤ) (P : Fin r → A) : A :=
  ∑ i : Fin r, μ i • P i

/-- **Intrinsic Recentring (Origin-Shift Invariance) of Balanced `r`-Leg Shtukas**:
Whenever `∑_{i=1}^r μ_i = 0`, translating every marked leg `P_i ↦ recentre O' (P_i) = P_i - O'`
by **any** choice of origin `O' ∈ A` leaves `signedLegDivisor μ P` strictly unchanged, and
taking `r = 2`, `μ = ![1, -1]`, `P = ![P₀, 0]` recovers the 2-leg divisor `P₀` of `TwoLegs_candidate`. -/
theorem signedLegDivisor_recentre_invariant_and_twoLeg_recovery {A : Type*} [AddCommGroup A] :
    (∀ {r : ℕ} {μ : Fin r → ℤ}, (∑ i : Fin r, μ i) = 0 →
      ∀ (P : Fin r → A) (O' : A),
        signedLegDivisor μ (fun i => recentre O' (P i)) = signedLegDivisor μ P) ∧
    (∀ P₀ : A, signedLegDivisor ![1, -1] ![P₀, 0] = P₀) := by
  refine ⟨?_, ?_⟩
  · intro r μ hsum P O'
    unfold signedLegDivisor
    simp only [recentre_apply, smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, hsum, zero_smul, sub_zero]
  · intro P₀
    unfold signedLegDivisor
    simp [Fin.sum_univ_two]

/-- Solutions `Q ∈ ℂ / ℤ[i]` of Yun–Zhang's `r`-leg CM torus shtuka equation
`[α] Q = ∑_{i=1}^r μ_i • P_i` (Lemma 5.13 on the lemniscatic period torus). -/
def MultiLegShtukaSolutions (α : GaussianInt) {r : ℕ} (μ : Fin r → ℤ)
    (P : Fin r → GaussianPeriodTorus) : Type :=
  TwoLegShtukaSolutions α (signedLegDivisor μ P)

/-- **Balanced `r`-Leg CM Torus Shtuka Fiber Count & Superposition Theorem**:
For **every** leg count `r`, **every** sign tuple `μ : Fin r → ℤ`, and **every** `r`-tuple of
independently varying legs `P : Fin r → ℂ / ℤ[i]`:
1. At any split prime `p = π * star π`, `[star π - 1] Q = ∑ μ_i • P_i` is a finite torsor of
   exact cardinality `|p + 1 - 2 Re(π)| = #E(𝔽_p)`;
2. At any inert prime `p ≡ 3 (mod 4)`, `[-(p + 1)] Q = ∑ μ_i • P_i` has exact cardinality
   `(p + 1)^2 = #E(𝔽_{p^2})`;
3. Multi-leg superposition: solutions add linearly across leg tuples `(P₁, P₂) ↦ P₁ + P₂`. -/
theorem multiLeg_cm_shtuka_fiber_counts_and_superposition {r : ℕ} (μ : Fin r → ℤ) :
    (∀ {p : ℕ} [Fact p.Prime] {π : GaussianInt}, (p : GaussianInt) = π * star π →
      ∀ P : Fin r → GaussianPeriodTorus,
        Nat.card (MultiLegShtukaSolutions (star π - 1) μ P) =
          ((p : ℤ) + 1 - 2 * π.re).natAbs) ∧
    (∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
      ∀ P : Fin r → GaussianPeriodTorus,
        Nat.card (MultiLegShtukaSolutions (-(p : GaussianInt) - 1) μ P) = (p + 1) ^ 2) ∧
    (∀ (α : GaussianInt) (P₁ P₂ : Fin r → GaussianPeriodTorus) {Q₁ Q₂ : GaussianPeriodTorus},
      cmTorusMul α Q₁ = signedLegDivisor μ P₁ →
      cmTorusMul α Q₂ = signedLegDivisor μ P₂ →
      cmTorusMul α (Q₁ + Q₂) = signedLegDivisor μ (fun i => P₁ i + P₂ i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _ π hfac P
    exact (natCard_twoLegShtukaSolutions_split hfac (signedLegDivisor μ P)).2
  · intro p _ hp3 P
    exact (natCard_twoLegShtukaSolutions_inert p hp3 (signedLegDivisor μ P)).1
  · intro α P₁ P₂ Q₁ Q₂ h₁ h₂
    rw [map_add, h₁, h₂]
    unfold signedLegDivisor
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_add]

/-- Coordinate Galois involution `x_k^+ ↔ x_k^-` at slot `k ∈ Fin d` on the `2^d`-sheeted fiber
of `(X')^d → X^d` for a quadratic double cover `X' → X`. -/
def bitToggle {d : ℕ} (k : Fin d) (x : Fin d → Bool) : Fin d → Bool :=
  Function.update x k (!x k)

/-- Weight-`j` (`j = S.card`) quadratic-character Walsh basis element `w_S(x) = ∏_{k ∈ S} (-1)^(x_k)`,
modeling the isotypic summands `K_j` of `R ν_{d,*} ℚ_ℓ = ⨁_{j=0}^d K_j` (Yun–Zhang Section 6.4). -/
def walshChar {R : Type*} [CommRing R] {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) : R :=
  ∏ k ∈ S, if x k then (-1 : R) else 1

/-- **Yun–Zhang's Single-Leg `σ`-Flip Correspondence Operator `H^⋄`**:
Sums the local sheet-flip involutions across the `d` divisor coordinates. -/
def yunZhangSheetFlipOp {R : Type*} [CommRing R] (d : ℕ)
    (f : (Fin d → Bool) → R) (x : Fin d → Bool) : R :=
  ∑ k : Fin d, f (bitToggle k x)

theorem walshChar_bitToggle {R : Type*} [CommRing R] {d : ℕ} (S : Finset (Fin d))
    (k : Fin d) (x : Fin d → Bool) :
    walshChar (R := R) S (bitToggle k x) =
      (if k ∈ S then (-1 : R) else 1) * walshChar S x := by
  by_cases hk : k ∈ S
  · rw [if_pos hk]
    unfold walshChar
    rw [← Finset.mul_prod_erase S _ hk, ← Finset.mul_prod_erase S _ hk]
    have hhead : (if bitToggle k x k then (-1 : R) else 1) =
        (-1 : R) * (if x k then (-1 : R) else 1) := by
      simp only [bitToggle, Function.update_self]
      cases x k <;> simp
    have htail : (∏ i ∈ S.erase k, if bitToggle k x i then (-1 : R) else 1) =
        ∏ i ∈ S.erase k, if x i then (-1 : R) else 1 := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ k := Finset.ne_of_mem_erase hi
      simp [bitToggle, Function.update_of_ne hne]
    rw [hhead, htail, mul_assoc]
  · rw [if_neg hk, one_mul]
    unfold walshChar
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ k := fun h => hk (h ▸ hi)
    simp [bitToggle, Function.update_of_ne hne]

/-- **Single-Leg Flip Eigenvalue `(d - 2j)` & `r`-Leg Iterated Eigenvalue `(d - 2j)^r`**:
On every weight-`j` (`j = S.card`) symmetric-power character `walshChar S`:
1. One shtuka leg (`yunZhangSheetFlipOp d`) acts by scalar multiplication by `(d - 2j)`;
2. Iterating `r` independent shtuka legs (`(yunZhangSheetFlipOp d)^[r]`) acts by exact scalar
   multiplication by **`(d - 2j)^r`**! -/
theorem yunZhangSheetFlipOp_iterate_walshChar {R : Type*} [CommRing R] {d : ℕ}
    (S : Finset (Fin d)) :
    (∀ x : Fin d → Bool,
      yunZhangSheetFlipOp d (walshChar (R := R) S) x =
        (((d : ℤ) - 2 * (S.card : ℤ) : ℤ) : R) * walshChar S x) ∧
    (∀ (r : ℕ) (x : Fin d → Bool),
      ((yunZhangSheetFlipOp (R := R) d)^[r] (walshChar S)) x =
        ((((d : ℤ) - 2 * (S.card : ℤ)) ^ r : ℤ) : R) * walshChar S x) := by
  have h1 : ∀ x : Fin d → Bool,
      yunZhangSheetFlipOp d (walshChar (R := R) S) x =
        (((d : ℤ) - 2 * (S.card : ℤ) : ℤ) : R) * walshChar S x := by
    intro x
    unfold yunZhangSheetFlipOp
    simp_rw [walshChar_bitToggle, ← Finset.sum_mul]
    congr 1
    have hite : ∀ k : Fin d,
        (if k ∈ S then (-1 : R) else 1) = (1 : R) - (if k ∈ S then (2 : R) else 0) := by
      intro k
      by_cases hk : k ∈ S
      · simp [hk]; ring
      · simp [hk]
    simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  have hsmul : ∀ (c : R) (f : (Fin d → Bool) → R),
      yunZhangSheetFlipOp d (fun y => c * f y) = fun y => c * yunZhangSheetFlipOp d f y := by
    intro c f
    ext y
    unfold yunZhangSheetFlipOp
    rw [Finset.mul_sum]
  refine ⟨h1, ?_⟩
  intro r
  induction r with
  | zero =>
      intro x
      simp
  | succ r ih =>
      intro x
      rw [Function.iterate_succ_apply']
      have hfun : ((yunZhangSheetFlipOp (R := R) d)^[r] (walshChar S)) =
          fun y => ((((d : ℤ) - 2 * (S.card : ℤ)) ^ r : ℤ) : R) * walshChar S y := by
        ext y
        exact ih y
      rw [hfun, hsmul]
      dsimp only
      rw [h1 x]
      push_cast
      ring

/-- Degree-`d` analytic orbital exponential polynomial
`I_d(s) = ∑_{j=0}^d c_j exp((d - 2j)(log q) s)` (Yun–Zhang Section 3.4, where `2 d₁₂ - d = d - 2j`). -/
def analyticOrbitalPoly (d : ℕ) (logq : ℂ) (c : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (d + 1),
    c j * Complex.exp ((((d : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) * logq * s)

theorem analyticOrbitalPoly_iteratedDeriv (d : ℕ) (logq : ℂ) (c : ℕ → ℂ) (r : ℕ) :
    iteratedDeriv r (analyticOrbitalPoly d logq c) =
      fun s : ℂ =>
        ∑ j ∈ Finset.range (d + 1),
          c j * (((((d : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) * logq) ^ r *
            Complex.exp ((((d : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) * logq * s)) := by
  induction r with
  | zero =>
      ext s
      simp [analyticOrbitalPoly]
  | succ r ih =>
      rw [iteratedDeriv_succ, ih]
      ext s
      have hsum : HasDerivAt
          (fun w : ℂ => ∑ j ∈ Finset.range (d + 1),
            c j * (((((d : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) * logq) ^ r *
              Complex.exp ((((d : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) * logq * w)))
          (∑ j ∈ Finset.range (d + 1),
            c j * (((((d : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) * logq) ^ (r + 1) *
              Complex.exp ((((d : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) * logq * s))) s := by
        have hsum' := HasDerivAt.sum
          (u := Finset.range (d + 1))
          (A := fun (j : ℕ) (w : ℂ) =>
            c j * (((((d : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) * logq) ^ r *
              Complex.exp ((((d : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) * logq * w)))
          (A' := fun (j : ℕ) =>
            c j * (((((d : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) * logq) ^ (r + 1) *
              Complex.exp ((((d : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) * logq * s)))
          (x := s)
          (by
            intro j _
            let α : ℂ := (((d : ℤ) - 2 * (j : ℤ) : ℤ) : ℂ) * logq
            have hlin : HasDerivAt (fun w : ℂ => α * w) α s := by
              simpa using (hasDerivAt_id s).const_mul α
            have hexp : HasDerivAt (fun w : ℂ => Complex.exp (α * w))
                (Complex.exp (α * s) * α) s := hlin.cexp
            have hterm := (hexp.const_mul (α ^ r)).const_mul (c j)
            convert hterm using 1
            dsimp [α]
            ring)
        convert hsum' using 1
        ext w
        simp [Finset.sum_apply]
      exact hsum.deriv

/-- **Analytic-to-Geometric `r`-Leg Orbital Derivative Matching & Root-Number Parity Vanishing**:
1. The `r`-th central derivative `(d/ds)^r|_{s=0}` of `analyticOrbitalPoly d logq c` equals
   `(log q)^r * ∑_{j=0}^d (d - 2j)^r c_j`—matching the exact `(d - 2j)^r` eigenvalues of the
   `r`-fold shtuka flip operator `(yunZhangSheetFlipOp d)^[r]`.
2. Under functional-equation symmetry `c (d - j) = (-1)^ε * c j` (`∀ j ≤ d`), whenever `r + ε`
   is odd (leg count `r` has opposite parity to the root-number sign `(-1)^ε`), the `r`-th central
   orbital derivative vanishes identically. -/
theorem analyticOrbital_iteratedDeriv_zero_and_parity_vanishing (d : ℕ) (logq : ℂ) (c : ℕ → ℂ)
    (r : ℕ) :
    (iteratedDeriv r (analyticOrbitalPoly d logq c) 0 =
      logq ^ r *
        ∑ j ∈ Finset.range (d + 1), ((((d : ℤ) - 2 * (j : ℤ)) ^ r : ℤ) : ℂ) * c j) ∧
    (∀ ε : ℕ, Odd (r + ε) → (∀ j ≤ d, c (d - j) = (-1 : ℂ) ^ ε * c j) →
      (∑ j ∈ Finset.range (d + 1), ((((d : ℤ) - 2 * (j : ℤ)) ^ r : ℤ) : ℂ) * c j) = 0) := by
  refine ⟨?_, ?_⟩
  · rw [analyticOrbitalPoly_iteratedDeriv]
    simp only [mul_zero, Complex.exp_zero, mul_one]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]
    push_cast
    ring
  · intro ε hodd hsym
    let S : ℂ := ∑ j ∈ Finset.range (d + 1), ((((d : ℤ) - 2 * (j : ℤ)) ^ r : ℤ) : ℂ) * c j
    change S = 0
    have hrefl : S = ∑ j ∈ Finset.range (d + 1),
        ((((d : ℤ) - 2 * ((d - j : ℕ) : ℤ)) ^ r : ℤ) : ℂ) * c (d - j) := by
      unfold S
      conv_lhs => rw [← Finset.sum_range_reflect]
      simp only [Nat.add_sub_cancel]
    have hsign_prod : (-1 : ℂ) ^ r * (-1 : ℂ) ^ ε = -1 := by
      rw [← pow_add]
      exact hodd.neg_one_pow
    have hnegS : S = -S := by
      conv_lhs => rw [hrefl]
      change (∑ j ∈ Finset.range (d + 1),
          ((((d : ℤ) - 2 * ((d - j : ℕ) : ℤ)) ^ r : ℤ) : ℂ) * c (d - j)) =
        -(∑ j ∈ Finset.range (d + 1), ((((d : ℤ) - 2 * (j : ℤ)) ^ r : ℤ) : ℂ) * c j)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcast_sub : ((d - j : ℕ) : ℤ) = (d : ℤ) - (j : ℤ) := Int.ofNat_sub hj_le
      rw [hcast_sub, hsym j hj_le]
      have hflip : ((d : ℤ) - 2 * ((d : ℤ) - (j : ℤ))) = -((d : ℤ) - 2 * (j : ℤ)) := by ring
      rw [hflip]
      push_cast
      have hneg_pow : (-((d : ℂ) - 2 * (j : ℂ))) ^ r =
          (-1 : ℂ) ^ r * ((d : ℂ) - 2 * (j : ℂ)) ^ r := by
        rw [show -((d : ℂ) - 2 * (j : ℂ)) = (-1 : ℂ) * ((d : ℂ) - 2 * (j : ℂ)) by ring, mul_pow]
      calc (-((d : ℂ) - 2 * (j : ℂ))) ^ r * ((-1 : ℂ) ^ ε * c j)
          = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ ε) * (((d : ℂ) - 2 * (j : ℂ)) ^ r * c j) := by
              rw [hneg_pow]; ring
        _ = -1 * (((d : ℂ) - 2 * (j : ℂ)) ^ r * c j) := by rw [hsign_prod]
        _ = -(((d : ℂ) - 2 * (j : ℂ)) ^ r * c j) := by ring
    have h2S : (2 : ℂ) * S = 0 := by linear_combination hnegS
    exact (mul_eq_zero.mp h2S).resolve_left two_ne_zero

/-!
## 4. Quadratic Base-Change BSD Taylor Isolation & Critical-Line Super-Positivity
-/

/-- **Quadratic Base-Change BSD Central Derivative Isolation Theorem**:
For any central `L`-function `L_E : 𝕜 → 𝕜` vanishing to order at least `r` at `s₀`
(`∀ j < r, iteratedDeriv j L_E s₀ = 0`) and any quadratic-twist partner `L_twist : 𝕜 → 𝕜`
(both `C^r` at `s₀`):
1. The `r`-th central derivative of the base-change product `s ↦ L_E s * L_twist s` collapses
   to a single factored term: `iteratedDeriv r (L_E * L_twist) s₀ = iteratedDeriv r L_E s₀ * L_twist s₀`;
2. Whenever the parallax twist is nonvanishing (`L_twist s₀ ≠ 0`), `iteratedDeriv r L_E s₀` is
   uniquely recovered by dividing the `r`-leg base-change derivative by `L_twist s₀`, and vanishes
   if and only if the base-change `r`-th derivative vanishes. -/
theorem bsd_baseChange_iteratedDeriv_isolation {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {L_E L_twist : 𝕜 → 𝕜} {r : ℕ} {s₀ : 𝕜}
    (hE : ContDiffAt 𝕜 (r : ℕ∞) L_E s₀) (hT : ContDiffAt 𝕜 (r : ℕ∞) L_twist s₀)
    (hvanish : ∀ j < r, iteratedDeriv j L_E s₀ = 0) :
    iteratedDeriv r (fun s => L_E s * L_twist s) s₀ = iteratedDeriv r L_E s₀ * L_twist s₀ ∧
    (L_twist s₀ ≠ 0 →
      iteratedDeriv r L_E s₀ =
        iteratedDeriv r (fun s => L_E s * L_twist s) s₀ / L_twist s₀ ∧
      (iteratedDeriv r L_E s₀ = 0 ↔
        iteratedDeriv r (fun s => L_E s * L_twist s) s₀ = 0)) := by
  have hprod_eq : (fun s => L_E s * L_twist s) = L_E * L_twist := rfl
  have hmain : iteratedDeriv r (fun s => L_E s * L_twist s) s₀ =
      iteratedDeriv r L_E s₀ * L_twist s₀ := by
    rw [hprod_eq, iteratedDeriv_mul (𝕜 := 𝕜) (𝕜' := 𝕜) hE hT, Finset.sum_range_succ]
    have hlow : (∑ i ∈ Finset.range r,
        (r.choose i : 𝕜) * iteratedDeriv i L_E s₀ * iteratedDeriv (r - i) L_twist s₀) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hvanish i (Finset.mem_range.mp hi), mul_zero, zero_mul]
    rw [hlow, zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero]
  refine ⟨hmain, fun hne => ⟨?_, ?_⟩⟩
  · rw [hmain, mul_div_cancel_right₀ _ hne]
  · rw [hmain, mul_eq_zero, or_iff_left hne]

/-- **Four-Fold Biquadratic Base-Change Derivative Isolation (`ℚ(i, √-3) = ℚ(ζ_12)`)**:
Across the full biquadratic base change `L(E/ℚ(ζ_12), s) = L(E, s) L(E ⊗ χ_4, s) L(E ⊗ χ_3, s) L(E ⊗ χ_12, s)`,
if `L_E` vanishes to order at least `r` at `s₀`, then the `r`-th central derivative factors cleanly as
`L_E^(r)(s₀) · (L_{E ⊗ χ_4}(s₀) · L_{E ⊗ χ_3}(s₀) · L_{E ⊗ χ_12}(s₀))`. -/
theorem bsd_biquadratic_fourfold_iteratedDeriv_isolation {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {L_E L4 L3 L12 : 𝕜 → 𝕜} {r : ℕ} {s₀ : 𝕜}
    (hE : ContDiffAt 𝕜 (r : ℕ∞) L_E s₀)
    (h4 : ContDiffAt 𝕜 (r : ℕ∞) L4 s₀)
    (h3 : ContDiffAt 𝕜 (r : ℕ∞) L3 s₀)
    (h12 : ContDiffAt 𝕜 (r : ℕ∞) L12 s₀)
    (hvanish : ∀ j < r, iteratedDeriv j L_E s₀ = 0) :
    iteratedDeriv r (fun s => L_E s * L4 s * L3 s * L12 s) s₀ =
      iteratedDeriv r L_E s₀ * (L4 s₀ * L3 s₀ * L12 s₀) := by
  have hrewrite : (fun s => L_E s * L4 s * L3 s * L12 s) =
      fun s => L_E s * (L4 s * L3 s * L12 s) := by
    ext s; ring
  rw [hrewrite]
  exact (bsd_baseChange_iteratedDeriv_isolation hE ((h4.mul h3).mul h12) hvanish).1

/-- Even critical-line conjugate-zero product `∏_{γ_m ∈ γ} (γ_m^2 + u^2)` in the real spectral
variable `u = -i (s - 1/2)` (Yun–Zhang Appendix B, Theorem B.2 algebraic core). -/
def criticalLineEvenFactorProd (γ : List ℝ) : ℝ[X] :=
  (γ.map (fun t : ℝ => Polynomial.C (t ^ 2) + X ^ 2)).prod

/-- Critical-line self-dual factor polynomial `u^(r₀) ∏_{γ_m ∈ γ} (γ_m^2 + u^2)` with central
vanishing order `r₀`. -/
def criticalLineModelPoly (r₀ : ℕ) (γ : List ℝ) : ℝ[X] :=
  X ^ r₀ * criticalLineEvenFactorProd γ

private lemma criticalLineEvenFactorProd_properties (γ : List ℝ) :
    (∀ k : ℕ, 0 ≤ (criticalLineEvenFactorProd γ).coeff k) ∧
    (∀ k : ℕ, k % 2 = 1 → (criticalLineEvenFactorProd γ).coeff k = 0) ∧
    ((∀ t ∈ γ, t ≠ 0) →
      ∀ i ≤ γ.length, 0 < (criticalLineEvenFactorProd γ).coeff (2 * i)) := by
  induction γ with
  | nil =>
      refine ⟨?_, ?_, ?_⟩
      · intro k
        simp only [criticalLineEvenFactorProd, List.map_nil, List.prod_nil, coeff_one]
        split_ifs <;> norm_num
      · intro k hk
        simp only [criticalLineEvenFactorProd, List.map_nil, List.prod_nil, coeff_one]
        rw [if_neg (by omega)]
      · intro _ i hi
        have hi0 : i = 0 := by simpa using hi
        subst hi0
        simp [criticalLineEvenFactorProd]
  | cons t γ' ih =>
      rcases ih with ⟨hnn, hodd, hpos⟩
      let P := criticalLineEvenFactorProd γ'
      have hstep_coeff : ∀ k : ℕ,
          (criticalLineEvenFactorProd (t :: γ')).coeff k =
            t ^ 2 * P.coeff k + (if 2 ≤ k then P.coeff (k - 2) else 0) := by
        intro k
        simp only [criticalLineEvenFactorProd, List.map_cons, List.prod_cons]
        change ((Polynomial.C (t ^ 2) + X ^ 2) * P).coeff k = _
        rw [add_mul, coeff_add, coeff_C_mul, coeff_X_pow_mul']
      refine ⟨?_, ?_, ?_⟩
      · intro k
        rw [hstep_coeff k]
        have h1 : 0 ≤ t ^ 2 * P.coeff k := mul_nonneg (sq_nonneg t) (hnn k)
        have h2 : 0 ≤ (if 2 ≤ k then P.coeff (k - 2) else 0) := by
          split_ifs
          · exact hnn (k - 2)
          · exact le_rfl
        linarith
      · intro k hk
        rw [hstep_coeff k, hodd k hk, mul_zero, zero_add]
        split_ifs with h2
        · exact hodd (k - 2) (by omega)
        · rfl
      · intro hnz i hi
        have ht0 : t ≠ 0 := hnz t List.mem_cons_self
        have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
        have hpos' : ∀ j ≤ γ'.length, 0 < P.coeff (2 * j) :=
          hpos (fun u hu => hnz u (List.mem_cons_of_mem t hu))
        rw [hstep_coeff (2 * i)]
        rcases i with _ | j
        · simp only [Nat.mul_zero, show ¬(2 ≤ 0) by decide, ↓reduceIte, add_zero]
          exact mul_pos ht2 (hpos' 0 (Nat.zero_le _))
        · have h2le : 2 ≤ 2 * (j + 1) := by omega
          have hsub : 2 * (j + 1) - 2 = 2 * j := by omega
          rw [if_pos h2le, hsub]
          have hj_le : j ≤ γ'.length := by simpa using hi
          have hfirst_nn : 0 ≤ t ^ 2 * P.coeff (2 * (j + 1)) :=
            mul_nonneg (sq_nonneg t) (hnn (2 * (j + 1)))
          have hsecond_pos : 0 < P.coeff (2 * j) := hpos' j hj_le
          linarith

/-- **Yun–Zhang Appendix B Critical-Line Super-Positivity Theorem**:
For `criticalLineModelPoly r₀ γ = u^(r₀) ∏_{γ_m ∈ γ} (γ_m^2 + u^2)`:
1. Every Taylor coefficient is non-negative (`0 ≤ coeff k`);
2. Every coefficient below `r₀` or of opposite parity to `r₀` vanishes (`coeff k = 0`);
3. Whenever all non-central zero heights satisfy `γ_m ≠ 0`, **every** higher same-parity Taylor
   coefficient at index `r₀ + 2 i` (`0 ≤ i ≤ γ.length`) is **strictly positive** (`0 < coeff (r₀ + 2 i)`),
   ruling out accidental vanishing of higher `(r₀ + 2 i)`-leg shtuka derivatives! -/
theorem criticalLine_hadamardPoly_superPositivity (r₀ : ℕ) (γ : List ℝ) :
    (∀ k : ℕ, 0 ≤ (criticalLineModelPoly r₀ γ).coeff k) ∧
    (∀ k : ℕ, k < r₀ → (criticalLineModelPoly r₀ γ).coeff k = 0) ∧
    (∀ k : ℕ, k % 2 ≠ r₀ % 2 → (criticalLineModelPoly r₀ γ).coeff k = 0) ∧
    ((∀ t ∈ γ, t ≠ 0) →
      ∀ i ≤ γ.length, 0 < (criticalLineModelPoly r₀ γ).coeff (r₀ + 2 * i)) := by
  rcases criticalLineEvenFactorProd_properties γ with ⟨hnn, hodd, hpos⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    unfold criticalLineModelPoly
    rw [coeff_X_pow_mul']
    split_ifs
    · exact hnn (k - r₀)
    · exact le_rfl
  · intro k hk
    unfold criticalLineModelPoly
    rw [coeff_X_pow_mul', if_neg (by omega)]
  · intro k hpar
    unfold criticalLineModelPoly
    rw [coeff_X_pow_mul']
    split_ifs with hle
    · exact hodd (k - r₀) (by omega)
    · rfl
  · intro hnz i hi
    unfold criticalLineModelPoly
    have hshift : r₀ + 2 * i = 2 * i + r₀ := by omega
    rw [hshift, coeff_X_pow_mul]
    exact hpos hnz i hi

end
end F1.ThetaLinkModel

