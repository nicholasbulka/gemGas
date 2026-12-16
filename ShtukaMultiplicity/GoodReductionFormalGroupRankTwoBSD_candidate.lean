import ShtukaMultiplicity.BuiumLogCharacterRankTwoBSDTest_candidate

/-!
# Good-Prime Reduction Homomorphisms `E(ℚ) →+ E(𝔽_p)`, Elliptic Formal-Group Torsion Injectivity, Buium Formal-Log Differential Characters, Unconditional Rational Rank-2 Proofs (`389a1` & `E_lem^(17)`), & Balanced 4-Leg Regulator Factorization

> **STATUS: ACTIVE FRONTIER (End-to-End Rational Elliptic Reduction, Formal-Group Buium Characters & Rank-2 BSD — Zero Tensor Vocabulary)**

This module closes **Open Steps 1 and 2** of our Rank-2 Absolute Shtuka BSD program:

1. **General Good-Prime Rational-to-`𝔽_p` Reduction Homomorphism `E(ℚ) →+ E(𝔽_p)` (`weierstrassGoodReductionHom`)**:
   - Proves the universal Weierstrass denominator valuation balance
     `3 * padicValNat p x.den = 2 * padicValNat p y.den` (`padicValNat p x.den = 2 e`,
     `padicValNat p y.den = 3 e`) for every rational point `(x, y)` on any integral Weierstrass
     model `W : WeierstrassCurve ℤ` at every prime `p`.
   - Constructs the exact Mathlib `AddMonoidHom`:
     `weierstrassGoodReductionHom W p hΔ : (W.map (Int.castRingHom ℚ)).toAffine.Point →+ (W.map (Int.castRingHom (ZMod p))).toAffine.Point`
     for **every** integral Weierstrass curve `W` and **every** prime `p` of good reduction
     (`(W.map (Int.castRingHom (ZMod p))).Δ ≠ 0`), proving `map_add'` across all secant-to-tangent,
     vertical-line, and line-at-infinity specializations modulo `p`.

2. **Elliptic Formal-Group Additive Law, Formal-Group Torsion Injectivity, & Buium Elliptic Differential Characters**:
   - Defines the local formal-group parameter `formalGroupParam P = -x / y` (`0` at `O`) on the
     kernel of reduction `ker(red_p)` and proves the exact `ℤ_(p)` formal-group linearizations:
     * `z(P₁ + P₂) ≡ z(P₁) + z(P₂) (mod p^(2 m))` for arbitrary `W : WeierstrassCurve ℤ` and all
       primes `p ≥ 2` whenever `z(P₁), z(P₂) ∈ p^m ℤ_(p)` (`m ≥ 1`);
     * `z(P₁ + P₂) ≡ z(P₁) + z(P₂) (mod p^(3 m))` whenever `W.a₁ = 0` (vanishing quadratic
       formal-group coefficient across all primes `p ≥ 2`).
   - Proves **formal-group torsion-freeness** (`formalGroupKernel_torsionFree_of_a1_zero`): for
     every integral Weierstrass curve `W` with `W.a₁ = 0` and every good prime `p ≥ 2`, `ker(red_p)`
     contains **no nonzero torsion points**, so `red_p` injects `E(ℚ)_tors` into `E(𝔽_p)`.
   - Constructs **Buium's mod-`p` and mod-`p^2` elliptic formal-logarithm differential characters**:
     * `ellipticBuiumModChar W p hΔ : E(ℚ) →+ ZMod p` (for arbitrary `W` and every good prime `p`);
     * `ellipticBuiumModSqChar W p hΔ ha₁ : E(ℚ) →+ ZMod (p ^ 2)` (second-order jet character when `W.a₁ = 0`);
     both commuting linearly with origin-invariant balanced `r`-leg signed shtuka divisors and
     annihilating `E(ℚ)_tors`.

3. **Unconditional End-to-End Rational Rank `≥ 2` on Non-CM `389a1` & CM `E_lem^(17)`**:
   - **`curve389a1_unconditional_torsionFree_and_rational_rank_two`**:
     Discharges all hypotheses on `(curve389a1 ℚ).toAffine.Point` — proving unconditionally that
     `E_389(ℚ)_tors = {0}` (via `red_5` and `red_7`, `gcd(9, 13) = 1`) and that the rational points
     `P₁ = (0, 0)` and `P₂ = (-1, 1)` satisfy `LinearIndependent ℤ ![P₁, P₂]` (`rk E_389(ℚ) ≥ 2`),
     together with explicit nonzero second-order Buium character values on `P₁, P₂` at `p = 2, 3`.
   - **`lemniscaticTwist17_unconditional_twoTorsion_and_rational_rank_two`**:
     Proves unconditionally on `(lemniscaticTwistCurve (17 : ℚ)).toAffine.Point` that every rational
     torsion point satisfies `2 • T = 0` (via `red_3` and `red_5`, `gcd(4, 10) = 2`) and that
     `Q₁ = (-1, 4)` and `Q₂ = (-4, -2)` satisfy `LinearIndependent ℤ ![Q₁, Q₂]` (`rk E_lem^(17)(ℚ) ≥ 2`,
     via `2 • red_41 : E(ℚ) →+ 2 E(𝔽_41)` into the exponent-`5` subgroup `2 E(𝔽_41)`).

4. **Balanced `4`-Leg Height / `p`-Adic Regulator Factorization & Simultaneous Jet Nonvanishing**:
   - Proves `balancedFourLeg_bilinearGram_eq_transitionDet_sq`: for **any** bilinear height pairing
     `B` over any commutative ring `K` (simultaneously covering the real Néron–Tate height over `ℝ`
     and the Coleman / Perrin–Riou `p`-adic height over `ℚ_p`), the `2 × 2` height Gram determinant
     of two balanced `4`-leg shtuka cycles `(Z_A, Z_B)` is strictly origin-shift invariant and
     factors as `(det M)^2 * det Gram_B(P₁, P₂)`, achieving simultaneous Mordell–Weil transition
     nonvanishing (`det M ≠ 0`) and `4`-leg Buium `2`-jet nonvanishing on both `389a1` and `E_lem^(17)`.
-/

namespace F1.ThetaLinkModel
noncomputable section

open Matrix Polynomial

/-!
## 1. Local `ℤ_(M)` Reduction `ratModNat` & Weierstrass Denominator Valuation Balance
-/

/-- Local modular reduction `q.num * (q.den)⁻¹` of a rational number `q ∈ ℚ` in `ZMod M`,
forming a ring homomorphism on `{q : ℚ | Nat.Coprime q.den M}`. -/
def ratModNat (M : ℕ) (q : ℚ) : ZMod M :=
  (q.num : ZMod M) * ((q.den : ZMod M))⁻¹

lemma ratModNat_intCast (M : ℕ) [NeZero M] (n : ℤ) :
    ratModNat M (n : ℚ) = (n : ZMod M) := by
  have h1 : ((1 : ℕ) : ZMod M) * ((1 : ℕ) : ZMod M)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 1 (Nat.coprime_one_left M)
  unfold ratModNat
  rw [Rat.num_intCast, Rat.den_intCast]
  calc (n : ZMod M) * ((1 : ℕ) : ZMod M)⁻¹
      = (n : ZMod M) * (((1 : ℕ) : ZMod M) * ((1 : ℕ) : ZMod M)⁻¹) := by simp
    _ = (n : ZMod M) := by rw [h1, mul_one]

lemma ratModNat_divInt_nat {M : ℕ} [NeZero M] (a : ℤ) {b : ℕ} (hb0 : b ≠ 0) (hcop : Nat.Coprime b M) :
    Nat.Coprime ((a : ℚ) / (b : ℚ)).den M ∧
    ratModNat M ((a : ℚ) / (b : ℚ)) = (a : ZMod M) * ((b : ZMod M))⁻¹ := by
  let q : ℚ := (a : ℚ) / (b : ℚ)
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hcross_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := q.num_div_den
    exact (div_eq_div_iff hqd_ne hbq).mp hq_eq
  have hcross : q.num * (b : ℤ) = a * (q.den : ℤ) := by
    exact_mod_cast hcross_q
  have hdvd_den : q.den ∣ b := by
    have hdvd_int : (q.den : ℤ) ∣ q.num * (b : ℤ) := ⟨a, by linarith⟩
    have hdvd_nat : q.den ∣ q.num.natAbs * b := by
      have h1 : q.den ∣ (q.num * (b : ℤ)).natAbs := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hdvd_int)
      simpa [Int.natAbs_mul] using h1
    exact q.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
  have hq_cop : Nat.Coprime q.den M := hcop.coprime_dvd_left hdvd_den
  refine ⟨hq_cop, ?_⟩
  have hbu : (b : ZMod M) * (b : ZMod M)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one b hcop
  have hqu : (q.den : ZMod M) * (q.den : ZMod M)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one q.den hq_cop
  have hcast : (q.num : ZMod M) * (b : ZMod M) = (a : ZMod M) * (q.den : ZMod M) := by
    have hc := congr_arg (Int.cast : ℤ → ZMod M) hcross
    simpa only [Int.cast_mul, Int.cast_natCast] using hc
  unfold ratModNat
  change (q.num : ZMod M) * (q.den : ZMod M)⁻¹ = (a : ZMod M) * (b : ZMod M)⁻¹
  calc (q.num : ZMod M) * (q.den : ZMod M)⁻¹
      = (q.num : ZMod M) * ((b : ZMod M) * (b : ZMod M)⁻¹) * (q.den : ZMod M)⁻¹ := by
          rw [hbu, mul_one]
    _ = ((q.num : ZMod M) * (b : ZMod M)) * (b : ZMod M)⁻¹ * (q.den : ZMod M)⁻¹ := by ring
    _ = ((a : ZMod M) * (q.den : ZMod M)) * (b : ZMod M)⁻¹ * (q.den : ZMod M)⁻¹ := by
          rw [hcast]
    _ = (a : ZMod M) * (b : ZMod M)⁻¹ * ((q.den : ZMod M) * (q.den : ZMod M)⁻¹) := by ring
    _ = (a : ZMod M) * (b : ZMod M)⁻¹ := by rw [hqu, mul_one]

lemma ratModNat_neg {M : ℕ} (q : ℚ) :
    Nat.Coprime (-q).den M ↔ Nat.Coprime q.den M := by
  rw [Rat.neg_den]

lemma ratModNat_map_neg {M : ℕ} (q : ℚ) :
    ratModNat M (-q) = -ratModNat M q := by
  unfold ratModNat
  rw [Rat.neg_num, Rat.neg_den, Int.cast_neg, neg_mul]

lemma ratModNat_add {M : ℕ} [NeZero M] {q₁ q₂ : ℚ}
    (h₁ : Nat.Coprime q₁.den M) (h₂ : Nat.Coprime q₂.den M) :
    Nat.Coprime (q₁ + q₂).den M ∧
    ratModNat M (q₁ + q₂) = ratModNat M q₁ + ratModNat M q₂ := by
  have hsum_eq : q₁ + q₂ =
      (((q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ) : ℤ)) : ℚ) /
        (((q₁.den * q₂.den : ℕ)) : ℚ) := by
    have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.pos.ne'
    have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.pos.ne'
    have hq1_eq : q₁ = (q₁.num : ℚ) / (q₁.den : ℚ) := q₁.num_div_den.symm
    have hq2_eq : q₂ = (q₂.num : ℚ) / (q₂.den : ℚ) := q₂.num_div_den.symm
    conv_lhs => rw [hq1_eq, hq2_eq]
    rw [div_add_div _ _ hd1 hd2]
    push_cast
    ring
  have hb0 : q₁.den * q₂.den ≠ 0 := Nat.mul_ne_zero q₁.pos.ne' q₂.pos.ne'
  have hbcop : Nat.Coprime (q₁.den * q₂.den) M := h₁.mul_left h₂
  rcases ratModNat_divInt_nat (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)) hb0 hbcop with
    ⟨hcop_sum, hval_sum⟩
  rw [← hsum_eq] at hcop_sum hval_sum
  refine ⟨hcop_sum, ?_⟩
  rw [hval_sum]
  have hu1 : (q₁.den : ZMod M) * (q₁.den : ZMod M)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one _ h₁
  have hu2 : (q₂.den : ZMod M) * (q₂.den : ZMod M)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one _ h₂
  have hinv_mul : (((q₁.den * q₂.den : ℕ) : ZMod M))⁻¹ =
      (q₁.den : ZMod M)⁻¹ * (q₂.den : ZMod M)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    push_cast
    calc ((q₁.den : ZMod M) * (q₂.den : ZMod M)) * ((q₁.den : ZMod M)⁻¹ * (q₂.den : ZMod M)⁻¹)
        = ((q₁.den : ZMod M) * (q₁.den : ZMod M)⁻¹) *
            ((q₂.den : ZMod M) * (q₂.den : ZMod M)⁻¹) := by ring
      _ = 1 := by rw [hu1, hu2, mul_one]
  rw [hinv_mul]
  push_cast
  unfold ratModNat
  calc ((q₁.num : ZMod M) * (q₂.den : ZMod M) + (q₂.num : ZMod M) * (q₁.den : ZMod M)) *
        ((q₁.den : ZMod M)⁻¹ * (q₂.den : ZMod M)⁻¹)
      = (q₁.num : ZMod M) * (q₁.den : ZMod M)⁻¹ * ((q₂.den : ZMod M) * (q₂.den : ZMod M)⁻¹) +
        (q₂.num : ZMod M) * (q₂.den : ZMod M)⁻¹ * ((q₁.den : ZMod M) * (q₁.den : ZMod M)⁻¹) := by
          ring
    _ = (q₁.num : ZMod M) * (q₁.den : ZMod M)⁻¹ + (q₂.num : ZMod M) * (q₂.den : ZMod M)⁻¹ := by
          rw [hu1, hu2, mul_one, mul_one]

lemma ratModNat_sub {M : ℕ} [NeZero M] {q₁ q₂ : ℚ}
    (h₁ : Nat.Coprime q₁.den M) (h₂ : Nat.Coprime q₂.den M) :
    Nat.Coprime (q₁ - q₂).den M ∧
    ratModNat M (q₁ - q₂) = ratModNat M q₁ - ratModNat M q₂ := by
  rw [sub_eq_add_neg]
  have h₂' : Nat.Coprime (-q₂).den M := (ratModNat_neg q₂).mpr h₂
  rcases ratModNat_add h₁ h₂' with ⟨hc, hv⟩
  refine ⟨hc, ?_⟩
  rw [hv, ratModNat_map_neg, sub_eq_add_neg]

lemma ratModNat_mul {M : ℕ} [NeZero M] {q₁ q₂ : ℚ}
    (h₁ : Nat.Coprime q₁.den M) (h₂ : Nat.Coprime q₂.den M) :
    Nat.Coprime (q₁ * q₂).den M ∧
    ratModNat M (q₁ * q₂) = ratModNat M q₁ * ratModNat M q₂ := by
  have hmul_eq : q₁ * q₂ =
      (((q₁.num * q₂.num : ℤ)) : ℚ) / (((q₁.den * q₂.den : ℕ)) : ℚ) := by
    have hq1_eq : q₁ = (q₁.num : ℚ) / (q₁.den : ℚ) := q₁.num_div_den.symm
    have hq2_eq : q₂ = (q₂.num : ℚ) / (q₂.den : ℚ) := q₂.num_div_den.symm
    conv_lhs => rw [hq1_eq, hq2_eq]
    rw [div_mul_div_comm]
    push_cast
    ring
  have hb0 : q₁.den * q₂.den ≠ 0 := Nat.mul_ne_zero q₁.pos.ne' q₂.pos.ne'
  have hbcop : Nat.Coprime (q₁.den * q₂.den) M := h₁.mul_left h₂
  rcases ratModNat_divInt_nat (q₁.num * q₂.num) hb0 hbcop with ⟨hcop_mul, hval_mul⟩
  rw [← hmul_eq] at hcop_mul hval_mul
  refine ⟨hcop_mul, ?_⟩
  rw [hval_mul]
  have hu1 : (q₁.den : ZMod M) * (q₁.den : ZMod M)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one _ h₁
  have hu2 : (q₂.den : ZMod M) * (q₂.den : ZMod M)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one _ h₂
  have hinv_mul : (((q₁.den * q₂.den : ℕ) : ZMod M))⁻¹ =
      (q₁.den : ZMod M)⁻¹ * (q₂.den : ZMod M)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    push_cast
    calc ((q₁.den : ZMod M) * (q₂.den : ZMod M)) * ((q₁.den : ZMod M)⁻¹ * (q₂.den : ZMod M)⁻¹)
        = ((q₁.den : ZMod M) * (q₁.den : ZMod M)⁻¹) *
            ((q₂.den : ZMod M) * (q₂.den : ZMod M)⁻¹) := by ring
      _ = 1 := by rw [hu1, hu2, mul_one]
  rw [hinv_mul]
  push_cast
  unfold ratModNat
  ring

lemma ratModNat_pow {M : ℕ} [NeZero M] {q : ℚ} (hq : Nat.Coprime q.den M) (n : ℕ) :
    Nat.Coprime (q ^ n).den M ∧ ratModNat M (q ^ n) = (ratModNat M q) ^ n := by
  induction n with
  | zero =>
      simp only [pow_zero]
      have h1 : ((1 : ℚ)).den = 1 := rfl
      rw [h1]
      exact ⟨Nat.coprime_one_left M, by simpa using ratModNat_intCast M 1⟩
  | succ n ih =>
      rw [pow_succ, pow_succ]
      rcases ratModNat_mul ih.1 hq with ⟨hc, hv⟩
      exact ⟨hc, by rw [hv, ih.2]⟩

lemma coprime_prime_iff_not_dvd {p d : ℕ} (hp : Nat.Prime p) :
    Nat.Coprime d p ↔ ¬ (p ∣ d) := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]

lemma coprime_prime_pow_iff_not_dvd {p d k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    Nat.Coprime d (p ^ k) ↔ ¬ (p ∣ d) := by
  constructor
  · intro hcop hdvd
    have hd1 : p ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hdvd (dvd_pow_self p (by omega))
    exact hp.not_dvd_one hd1
  · intro hnd
    exact ((coprime_prime_iff_not_dvd hp).mpr hnd).pow_right k

/-- Helper extracting `q.den = p^(padicValNat p q.den) * d'` with `¬ (p ∣ d')`. -/
lemma nat_eq_prime_pow_mul_not_dvd {p n : ℕ} (hp : Nat.Prime p) (hn : n ≠ 0) :
    ∃ d : ℕ, n = p ^ (padicValNat p n) * d ∧ d ≠ 0 ∧ ¬ (p ∣ d) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hdvd : p ^ (padicValNat p n) ∣ n := pow_padicValNat_dvd
  rcases hdvd with ⟨d, hd⟩
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hd
    exact hn hd
  refine ⟨d, hd, hd0, ?_⟩
  intro hpd
  rcases hpd with ⟨c, hc⟩
  have hdvd_succ : p ^ (padicValNat p n + 1) ∣ n := by
    refine ⟨c, ?_⟩
    calc n = p ^ padicValNat p n * d := hd
      _ = p ^ (padicValNat p n + 1) * c := by rw [hc, pow_succ]; ring
  have hle : padicValNat p n + 1 ≤ padicValNat p n :=
    (padicValNat_dvd_iff_le hn).mp hdvd_succ
  omega

lemma prime_not_dvd_rat_num_of_dvd_den {p : ℕ} (hp : Nat.Prime p) {q : ℚ} (hd : p ∣ q.den) :
    ¬ ((p : ℤ) ∣ q.num) := by
  intro hnum
  have hnat : p ∣ q.num.natAbs := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hnum)
  have hp1 : p ∣ 1 := by
    rw [← q.reduced.gcd_eq_one]
    exact Nat.dvd_gcd hnat hd
  exact hp.not_dvd_one hp1

/-- **Universal Weierstrass Denominator Valuation Balance**:
For every integral Weierstrass curve `W : WeierstrassCurve ℤ`, every prime `p`, and every rational
point `(x, y) ∈ ℚ²` satisfying `(W.map (Int.castRingHom ℚ)).toAffine.Equation x y`:
`3 * padicValNat p x.den = 2 * padicValNat p y.den`, so `padicValNat p x.den = 2 * e` and
`padicValNat p y.den = 3 * e` with `e = padicValNat p y.den - padicValNat p x.den` (`p ∣ x.den ↔ p ∣ y.den`). -/
theorem weierstrass_rat_denom_padicVal_balance (W : WeierstrassCurve ℤ) {p : ℕ} (hp : Nat.Prime p)
    {x y : ℚ} (heq : (W.map (Int.castRingHom ℚ)).toAffine.Equation x y) :
    3 * padicValNat p x.den = 2 * padicValNat p y.den ∧
    padicValNat p x.den = 2 * (padicValNat p y.den - padicValNat p x.den) ∧
    padicValNat p y.den = 3 * (padicValNat p y.den - padicValNat p x.den) ∧
    (p ∣ x.den ↔ p ∣ y.den) := by
  have heq_rat : y ^ 2 + (W.a₁ : ℚ) * x * y + (W.a₃ : ℚ) * y =
      x ^ 3 + (W.a₂ : ℚ) * x ^ 2 + (W.a₄ : ℚ) * x + (W.a₆ : ℚ) := by
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simpa [WeierstrassCurve.map] using heq
  let u := padicValNat p x.den
  let v := padicValNat p y.den
  rcases nat_eq_prime_pow_mul_not_dvd hp x.pos.ne' with ⟨dx, hdx_eq, hdx0, hdx_nd⟩
  rcases nat_eq_prime_pow_mul_not_dvd hp y.pos.ne' with ⟨dy, hdy_eq, hdy0, hdy_nd⟩
  have hdx_q : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
  have hdy_q : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.pos.ne'
  -- Clear denominators `(x.den)^3 * (y.den)^2` in `ℤ`
  have hint_eq :
      y.num ^ 2 * (x.den : ℤ) ^ 3 +
        W.a₁ * x.num * y.num * (x.den : ℤ) ^ 2 * (y.den : ℤ) +
        W.a₃ * y.num * (x.den : ℤ) ^ 3 * (y.den : ℤ) =
      x.num ^ 3 * (y.den : ℤ) ^ 2 +
        W.a₂ * x.num ^ 2 * (x.den : ℤ) * (y.den : ℤ) ^ 2 +
        W.a₄ * x.num * (x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 2 +
        W.a₆ * (x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 2 := by
    have hq_clear :
        (y ^ 2 + (W.a₁ : ℚ) * x * y + (W.a₃ : ℚ) * y) * ((x.den : ℚ) ^ 3 * (y.den : ℚ) ^ 2) =
        (x ^ 3 + (W.a₂ : ℚ) * x ^ 2 + (W.a₄ : ℚ) * x + (W.a₆ : ℚ)) *
          ((x.den : ℚ) ^ 3 * (y.den : ℚ) ^ 2) := by
      rw [heq_rat]
    have hx_num : x * (x.den : ℚ) = (x.num : ℚ) := by
      calc x * (x.den : ℚ) = ((x.num : ℚ) / (x.den : ℚ)) * (x.den : ℚ) := by
            rw [x.num_div_den]
        _ = (x.num : ℚ) := div_mul_cancel₀ _ hdx_q
    have hy_num : y * (y.den : ℚ) = (y.num : ℚ) := by
      calc y * (y.den : ℚ) = ((y.num : ℚ) / (y.den : ℚ)) * (y.den : ℚ) := by
            rw [y.num_div_den]
        _ = (y.num : ℚ) := div_mul_cancel₀ _ hdy_q
    have hq_poly :
        (y.num : ℚ) ^ 2 * (x.den : ℚ) ^ 3 +
          (W.a₁ : ℚ) * (x.num : ℚ) * (y.num : ℚ) * (x.den : ℚ) ^ 2 * (y.den : ℚ) +
          (W.a₃ : ℚ) * (y.num : ℚ) * (x.den : ℚ) ^ 3 * (y.den : ℚ) =
        (x.num : ℚ) ^ 3 * (y.den : ℚ) ^ 2 +
          (W.a₂ : ℚ) * (x.num : ℚ) ^ 2 * (x.den : ℚ) * (y.den : ℚ) ^ 2 +
          (W.a₄ : ℚ) * (x.num : ℚ) * (x.den : ℚ) ^ 2 * (y.den : ℚ) ^ 2 +
          (W.a₆ : ℚ) * (x.den : ℚ) ^ 3 * (y.den : ℚ) ^ 2 := by
      calc (y.num : ℚ) ^ 2 * (x.den : ℚ) ^ 3 +
            (W.a₁ : ℚ) * (x.num : ℚ) * (y.num : ℚ) * (x.den : ℚ) ^ 2 * (y.den : ℚ) +
            (W.a₃ : ℚ) * (y.num : ℚ) * (x.den : ℚ) ^ 3 * (y.den : ℚ)
          = (y * (y.den : ℚ)) ^ 2 * (x.den : ℚ) ^ 3 +
            (W.a₁ : ℚ) * (x * (x.den : ℚ)) * (y * (y.den : ℚ)) * (x.den : ℚ) ^ 2 * (y.den : ℚ) +
            (W.a₃ : ℚ) * (y * (y.den : ℚ)) * (x.den : ℚ) ^ 3 * (y.den : ℚ) := by
              rw [hx_num, hy_num]
        _ = (y ^ 2 + (W.a₁ : ℚ) * x * y + (W.a₃ : ℚ) * y) * ((x.den : ℚ) ^ 3 * (y.den : ℚ) ^ 2) := by
              ring
        _ = (x ^ 3 + (W.a₂ : ℚ) * x ^ 2 + (W.a₄ : ℚ) * x + (W.a₆ : ℚ)) *
              ((x.den : ℚ) ^ 3 * (y.den : ℚ) ^ 2) := hq_clear
        _ = (x * (x.den : ℚ)) ^ 3 * (y.den : ℚ) ^ 2 +
            (W.a₂ : ℚ) * (x * (x.den : ℚ)) ^ 2 * (x.den : ℚ) * (y.den : ℚ) ^ 2 +
            (W.a₄ : ℚ) * (x * (x.den : ℚ)) * (x.den : ℚ) ^ 2 * (y.den : ℚ) ^ 2 +
            (W.a₆ : ℚ) * (x.den : ℚ) ^ 3 * (y.den : ℚ) ^ 2 := by ring
        _ = _ := by rw [hx_num]
    exact_mod_cast hq_poly
  have h3u_eq_2v : 3 * u = 2 * v := by
    by_contra hne
    have hpow_dvd : ∀ (a b k : ℕ), k ≤ a * u + b * v →
        ((p : ℤ) ^ k) ∣ ((x.den : ℤ) ^ a * (y.den : ℤ) ^ b) := by
      intro a b k hk
      have h1 : p ^ (a * u + b * v) ∣ x.den ^ a * y.den ^ b := by
        rw [hdx_eq, hdy_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm u a, mul_comm v b]
        refine ⟨dx ^ a * dy ^ b, ?_⟩
        rw [pow_add]
        ring
      have h2 : p ^ k ∣ x.den ^ a * y.den ^ b := dvd_trans (Nat.pow_dvd_pow p hk) h1
      have h3 : ((p ^ k : ℕ) : ℤ) ∣ (((x.den ^ a * y.den ^ b : ℕ)) : ℤ) := Int.ofNat_dvd.mpr h2
      simpa [Nat.cast_pow, Nat.cast_mul] using h3
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- Case `3 * u < 2 * v`: then `v ≥ 1`, so `p ∣ y.den` and `p ∤ y.num`, while `p^(3*u + 1)` divides `y.num^2 * x.den^3`
      have hv_pos : 1 ≤ v := by omega
      have hp_dvd_yden : p ∣ y.den := by
        rw [hdy_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) dy
      have hp_nd_ynum : ¬ ((p : ℤ) ∣ y.num) := prime_not_dvd_rat_num_of_dvd_den hp hp_dvd_yden
      have hd1 : ((p : ℤ) ^ (3 * u + 1)) ∣ (x.num ^ 3 * ((x.den : ℤ) ^ 0 * (y.den : ℤ) ^ 2)) :=
        dvd_mul_of_dvd_right (hpow_dvd 0 2 (3 * u + 1) (by omega)) _
      have hd2 : ((p : ℤ) ^ (3 * u + 1)) ∣ (W.a₂ * x.num ^ 2 * ((x.den : ℤ) ^ 1 * (y.den : ℤ) ^ 2)) :=
        dvd_mul_of_dvd_right (hpow_dvd 1 2 (3 * u + 1) (by omega)) _
      have hd3 : ((p : ℤ) ^ (3 * u + 1)) ∣ (W.a₄ * x.num * ((x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 2)) :=
        dvd_mul_of_dvd_right (hpow_dvd 2 2 (3 * u + 1) (by omega)) _
      have hd4 : ((p : ℤ) ^ (3 * u + 1)) ∣ (W.a₆ * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 2)) :=
        dvd_mul_of_dvd_right (hpow_dvd 3 2 (3 * u + 1) (by omega)) _
      have hd5 : ((p : ℤ) ^ (3 * u + 1)) ∣ (W.a₁ * x.num * y.num * ((x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 1)) :=
        dvd_mul_of_dvd_right (hpow_dvd 2 1 (3 * u + 1) (by omega)) _
      have hd6 : ((p : ℤ) ^ (3 * u + 1)) ∣ (W.a₃ * y.num * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 1)) :=
        dvd_mul_of_dvd_right (hpow_dvd 3 1 (3 * u + 1) (by omega)) _
      have hd_lead : ((p : ℤ) ^ (3 * u + 1)) ∣ (y.num ^ 2 * (x.den : ℤ) ^ 3) := by
        have hrew : y.num ^ 2 * (x.den : ℤ) ^ 3 =
            (x.num ^ 3 * ((x.den : ℤ) ^ 0 * (y.den : ℤ) ^ 2) +
              W.a₂ * x.num ^ 2 * ((x.den : ℤ) ^ 1 * (y.den : ℤ) ^ 2)) +
            (W.a₄ * x.num * ((x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 2) +
              W.a₆ * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 2)) -
            (W.a₁ * x.num * y.num * ((x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 1) +
              W.a₃ * y.num * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 1)) := by
          linear_combination hint_eq
        rw [hrew]
        exact dvd_sub (dvd_add (dvd_add hd1 hd2) (dvd_add hd3 hd4)) (dvd_add hd5 hd6)
      rcases hd_lead with ⟨k, hk⟩
      have hcancel : y.num ^ 2 * (dx : ℤ) ^ 3 = (p : ℤ) * k := by
        have hpu_ne : ((p : ℤ) ^ (3 * u)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
        apply mul_left_cancel₀ hpu_ne
        have hsub : (x.den : ℤ) ^ 3 = (p : ℤ) ^ (3 * u) * (dx : ℤ) ^ 3 := by
          rw [hdx_eq]
          push_cast
          rw [mul_pow, ← pow_mul, mul_comm u 3]
        calc (p : ℤ) ^ (3 * u) * (y.num ^ 2 * (dx : ℤ) ^ 3)
            = y.num ^ 2 * ((p : ℤ) ^ (3 * u) * (dx : ℤ) ^ 3) := by ring
          _ = y.num ^ 2 * (x.den : ℤ) ^ 3 := by rw [← hsub]
          _ = (p : ℤ) ^ (3 * u + 1) * k := hk
          _ = (p : ℤ) ^ (3 * u) * ((p : ℤ) * k) := by rw [pow_succ]; ring
      have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_dvd_prod : (p : ℤ) ∣ y.num ^ 2 * (dx : ℤ) ^ 3 := ⟨k, hcancel⟩
      rcases hp_prime_int.dvd_mul.mp hp_dvd_prod with hy2 | hdx3
      · exact hp_nd_ynum (hp_prime_int.dvd_of_dvd_pow hy2)
      · exact hdx_nd (Int.ofNat_dvd.mp (hp_prime_int.dvd_of_dvd_pow hdx3))
    · -- Case `2 * v < 3 * u`: then `u ≥ 1`, so `p ∣ x.den` and `p ∤ x.num`, while `p^(2*v + 1)` divides `x.num^3 * y.den^2`
      have hu_pos : 1 ≤ u := by omega
      have hp_dvd_xden : p ∣ x.den := by
        rw [hdx_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) dx
      have hp_nd_xnum : ¬ ((p : ℤ) ∣ x.num) := prime_not_dvd_rat_num_of_dvd_den hp hp_dvd_xden
      have hd1 : ((p : ℤ) ^ (2 * v + 1)) ∣ (y.num ^ 2 * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 0)) :=
        dvd_mul_of_dvd_right (hpow_dvd 3 0 (2 * v + 1) (by omega)) _
      have hd2 : ((p : ℤ) ^ (2 * v + 1)) ∣ (W.a₁ * x.num * y.num * ((x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 1)) :=
        dvd_mul_of_dvd_right (hpow_dvd 2 1 (2 * v + 1) (by omega)) _
      have hd3 : ((p : ℤ) ^ (2 * v + 1)) ∣ (W.a₃ * y.num * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 1)) :=
        dvd_mul_of_dvd_right (hpow_dvd 3 1 (2 * v + 1) (by omega)) _
      have hd4 : ((p : ℤ) ^ (2 * v + 1)) ∣ (W.a₂ * x.num ^ 2 * ((x.den : ℤ) ^ 1 * (y.den : ℤ) ^ 2)) :=
        dvd_mul_of_dvd_right (hpow_dvd 1 2 (2 * v + 1) (by omega)) _
      have hd5 : ((p : ℤ) ^ (2 * v + 1)) ∣ (W.a₄ * x.num * ((x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 2)) :=
        dvd_mul_of_dvd_right (hpow_dvd 2 2 (2 * v + 1) (by omega)) _
      have hd6 : ((p : ℤ) ^ (2 * v + 1)) ∣ (W.a₆ * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 2)) :=
        dvd_mul_of_dvd_right (hpow_dvd 3 2 (2 * v + 1) (by omega)) _
      have hd_lead : ((p : ℤ) ^ (2 * v + 1)) ∣ (x.num ^ 3 * (y.den : ℤ) ^ 2) := by
        have hrew : x.num ^ 3 * (y.den : ℤ) ^ 2 =
            (y.num ^ 2 * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 0) +
              W.a₁ * x.num * y.num * ((x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 1) +
              W.a₃ * y.num * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 1)) -
            (W.a₂ * x.num ^ 2 * ((x.den : ℤ) ^ 1 * (y.den : ℤ) ^ 2) +
              W.a₄ * x.num * ((x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 2) +
              W.a₆ * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 2)) := by
          linear_combination -hint_eq
        rw [hrew]
        exact dvd_sub (dvd_add (dvd_add hd1 hd2) hd3) (dvd_add (dvd_add hd4 hd5) hd6)
      rcases hd_lead with ⟨k, hk⟩
      have hcancel : x.num ^ 3 * (dy : ℤ) ^ 2 = (p : ℤ) * k := by
        have hpv_ne : ((p : ℤ) ^ (2 * v)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
        apply mul_left_cancel₀ hpv_ne
        have hsub : (y.den : ℤ) ^ 2 = (p : ℤ) ^ (2 * v) * (dy : ℤ) ^ 2 := by
          rw [hdy_eq]
          push_cast
          rw [mul_pow, ← pow_mul, mul_comm v 2]
        calc (p : ℤ) ^ (2 * v) * (x.num ^ 3 * (dy : ℤ) ^ 2)
            = x.num ^ 3 * ((p : ℤ) ^ (2 * v) * (dy : ℤ) ^ 2) := by ring
          _ = x.num ^ 3 * (y.den : ℤ) ^ 2 := by rw [← hsub]
          _ = (p : ℤ) ^ (2 * v + 1) * k := hk
          _ = (p : ℤ) ^ (2 * v) * ((p : ℤ) * k) := by rw [pow_succ]; ring
      have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_dvd_prod : (p : ℤ) ∣ x.num ^ 3 * (dy : ℤ) ^ 2 := ⟨k, hcancel⟩
      rcases hp_prime_int.dvd_mul.mp hp_dvd_prod with hx3 | hdy2
      · exact hp_nd_xnum (hp_prime_int.dvd_of_dvd_pow hx3)
      · exact hdy_nd (Int.ofNat_dvd.mp (hp_prime_int.dvd_of_dvd_pow hdy2))
  have hu_eq : u = 2 * (v - u) := by omega
  have hv_eq : v = 3 * (v - u) := by omega
  refine ⟨h3u_eq_2v, hu_eq, hv_eq, ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hux : p ∣ x.den ↔ u ≠ 0 := by
    rw [← pow_one p, padicValNat_dvd_iff_le x.pos.ne']
    change 1 ≤ u ↔ u ≠ 0
    omega
  have hvy : p ∣ y.den ↔ v ≠ 0 := by
    rw [← pow_one p, padicValNat_dvd_iff_le y.pos.ne']
    change 1 ≤ v ↔ v ≠ 0
    omega
  rw [hux, hvy]
  omega

/-!
## 2. The General Good-Reduction Homomorphism `E(ℚ) →+ E(𝔽_p)` (`weierstrassGoodReductionHom`)
-/

private lemma weierstrass_mod_equation_of_not_dvd (W : WeierstrassCurve ℤ) {p : ℕ} [hp : Fact p.Prime]
    {x y : ℚ} (heq : (W.map (Int.castRingHom ℚ)).toAffine.Equation x y) (hnd : ¬ (p ∣ x.den)) :
    (W.map (Int.castRingHom (ZMod p))).toAffine.Equation (ratModNat p x) (ratModNat p y) := by
  have hnd_y : ¬ (p ∣ y.den) :=
    fun hy => hnd ((weierstrass_rat_denom_padicVal_balance W hp.out heq).2.2.2.mpr hy)
  have hx : Nat.Coprime x.den p := (coprime_prime_iff_not_dvd hp.out).mpr hnd
  have hy : Nat.Coprime y.den p := (coprime_prime_iff_not_dvd hp.out).mpr hnd_y
  have heq_q : y ^ 2 + (W.a₁ : ℚ) * x * y + (W.a₃ : ℚ) * y -
      (x ^ 3 + (W.a₂ : ℚ) * x ^ 2 + (W.a₄ : ℚ) * x + (W.a₆ : ℚ)) = 0 := by
    rw [WeierstrassCurve.Affine.equation_iff'] at heq
    simpa [WeierstrassCurve.map] using heq
  rw [WeierstrassCurve.Affine.equation_iff']
  dsimp [WeierstrassCurve.map]
  have h0 : ratModNat p 0 = 0 := by simpa using ratModNat_intCast p 0
  have ha1 : Nat.Coprime ((W.a₁ : ℚ)).den p := by rw [Rat.den_intCast]; exact Nat.coprime_one_left p
  have ha2 : Nat.Coprime ((W.a₂ : ℚ)).den p := by rw [Rat.den_intCast]; exact Nat.coprime_one_left p
  have ha3 : Nat.Coprime ((W.a₃ : ℚ)).den p := by rw [Rat.den_intCast]; exact Nat.coprime_one_left p
  have ha4 : Nat.Coprime ((W.a₄ : ℚ)).den p := by rw [Rat.den_intCast]; exact Nat.coprime_one_left p
  have ha6 : Nat.Coprime ((W.a₆ : ℚ)).den p := by rw [Rat.den_intCast]; exact Nat.coprime_one_left p
  rcases ratModNat_pow hy 2 with ⟨hy2_c, hy2_v⟩
  rcases ratModNat_pow hx 2 with ⟨hx2_c, hx2_v⟩
  rcases ratModNat_pow hx 3 with ⟨hx3_c, hx3_v⟩
  rcases ratModNat_mul (ratModNat_mul ha1 hx).1 hy with ⟨h1_c, h1_v⟩
  rcases ratModNat_mul ha3 hy with ⟨h3_c, h3_v⟩
  rcases ratModNat_mul ha2 hx2_c with ⟨h2_c, h2_v⟩
  rcases ratModNat_mul ha4 hx with ⟨h4_c, h4_v⟩
  rcases ratModNat_add (ratModNat_add hy2_c h1_c).1 h3_c with ⟨hL_c, hL_v⟩
  rcases ratModNat_add (ratModNat_add (ratModNat_add hx3_c h2_c).1 h4_c).1 ha6 with ⟨hR_c, hR_v⟩
  have hsub := (ratModNat_sub hL_c hR_c).2
  rw [heq_q, h0] at hsub
  rw [hL_v, (ratModNat_add hy2_c h1_c).2, hy2_v, h1_v, (ratModNat_mul ha1 hx).2, h3_v] at hsub
  rw [hR_v, (ratModNat_add (ratModNat_add hx3_c h2_c).1 h4_c).2,
    (ratModNat_add hx3_c h2_c).2, hx3_v, h2_v, hx2_v, h4_v] at hsub
  simp only [ratModNat_intCast] at hsub
  exact hsub.symm

/-- Raw map underlying `weierstrassGoodReductionHom`. -/
def weierstrassGoodReductionFun (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0) :
    (W.map (Int.castRingHom ℚ)).toAffine.Point →
      (W.map (Int.castRingHom (ZMod p))).toAffine.Point
  | 0 => 0
  | .some (x := x) hP =>
      if hnd : ¬ (p ∣ x.den) then
        WeierstrassCurve.Affine.Point.some
          (((W.map (Int.castRingHom (ZMod p))).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
            (weierstrass_mod_equation_of_not_dvd W hP.1 hnd))
      else 0

lemma weierstrassGoodReductionFun_zero (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0) :
    weierstrassGoodReductionFun W p hΔ 0 = 0 := rfl

lemma weierstrassGoodReductionFun_neg (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0)
    (P : (W.map (Int.castRingHom ℚ)).toAffine.Point) :
    weierstrassGoodReductionFun W p hΔ (-P) = -weierstrassGoodReductionFun W p hΔ P := by
  cases P with
  | zero =>
      change weierstrassGoodReductionFun W p hΔ (-0) = -0
      simp [weierstrassGoodReductionFun_zero]
  | @some x y hP =>
      rw [WeierstrassCurve.Affine.Point.neg_some]
      have hnd_y_iff : ¬ (p ∣ y.den) ↔ ¬ (p ∣ x.den) :=
        not_iff_not.mpr (weierstrass_rat_denom_padicVal_balance W hp.out hP.1).2.2.2.symm
      let ny := (W.map (Int.castRingHom ℚ)).toAffine.negY x y
      by_cases hnd : ¬ (p ∣ x.den)
      · simp only [weierstrassGoodReductionFun, dif_pos hnd, WeierstrassCurve.Affine.Point.neg_some,
          WeierstrassCurve.Affine.Point.some.injEq, true_and]
        have hx : Nat.Coprime x.den p := (coprime_prime_iff_not_dvd hp.out).mpr hnd
        have hy : Nat.Coprime y.den p := (coprime_prime_iff_not_dvd hp.out).mpr (hnd_y_iff.mpr hnd)
        have ha1 : Nat.Coprime ((W.a₁ : ℚ)).den p := by rw [Rat.den_intCast]; exact Nat.coprime_one_left p
        have ha3 : Nat.Coprime ((W.a₃ : ℚ)).den p := by rw [Rat.den_intCast]; exact Nat.coprime_one_left p
        have hny : Nat.Coprime (-y).den p := (ratModNat_neg y).mpr hy
        dsimp [WeierstrassCurve.Affine.negY, WeierstrassCurve.map]
        rcases ratModNat_mul ha1 hx with ⟨h1c, h1v⟩
        rcases ratModNat_sub hny h1c with ⟨h2c, h2v⟩
        rw [(ratModNat_sub h2c ha3).2, h2v, ratModNat_map_neg, h1v,
          ratModNat_intCast, ratModNat_intCast]
      · simp only [weierstrassGoodReductionFun, dif_neg hnd, neg_zero]

/-- Integer projective representative `(X, Y, Z) ∈ ℤ³` cleared of `p`-powers for any `P ∈ E(ℚ)`. -/
private def modPrimeProjTriple (p : ℕ) [Fact p.Prime] {W : WeierstrassCurve ℤ} :
    (W.map (Int.castRingHom ℚ)).toAffine.Point → ℤ × ℤ × ℤ
  | 0 => (0, 1, 0)
  | .some (x := x) (y := y) _ =>
      let u := padicValNat p x.den
      let v := padicValNat p y.den
      let e := v - u
      let dx := x.den / (p ^ (2 * e))
      let dy := y.den / (p ^ (3 * e))
      (x.num * ((p : ℤ) ^ e) * (dy : ℤ), y.num * (dx : ℤ), ((p : ℤ) ^ (3 * e)) * (dx : ℤ) * (dy : ℤ))

private lemma modPrimeProjTriple_props (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0)
    {x y : ℚ} (hP : (W.map (Int.castRingHom ℚ)).toAffine.Nonsingular x y) :
    let T := modPrimeProjTriple p (WeierstrassCurve.Affine.Point.some hP)
    let X := T.1; let Y := T.2.1; let Z := T.2.2
    0 < Z ∧
    x = (X : ℚ) / (Z : ℚ) ∧
    y = (Y : ℚ) / (Z : ℚ) ∧
    (Y ^ 2 * Z + W.a₁ * X * Y * Z + W.a₃ * Y * Z ^ 2 -
      (X ^ 3 + W.a₂ * X ^ 2 * Z + W.a₄ * X * Z ^ 2 + W.a₆ * Z ^ 3) = 0) ∧
    (((Z : ZMod p) = 0 → (Y : ZMod p) ≠ 0 ∧ weierstrassGoodReductionFun W p hΔ (.some hP) = 0) ∧
      ((Z : ZMod p) ≠ 0 → ¬ (p ∣ x.den) ∧
        ratModNat p x = (X : ZMod p) / (Z : ZMod p) ∧
        ratModNat p y = (Y : ZMod p) / (Z : ZMod p))) := by
  rcases weierstrass_rat_denom_padicVal_balance W hp.out hP.1 with ⟨_, hu_eq, hv_eq, hdvd_iff⟩
  let u := padicValNat p x.den
  let v := padicValNat p y.den
  let e := v - u
  change u = 2 * e at hu_eq
  change v = 3 * e at hv_eq
  rcases nat_eq_prime_pow_mul_not_dvd hp.out x.pos.ne' with ⟨dx0, hdx0_eq, hdx0_ne, hdx0_nd⟩
  rcases nat_eq_prime_pow_mul_not_dvd hp.out y.pos.ne' with ⟨dy0, hdy0_eq, hdy0_ne, hdy0_nd⟩
  change x.den = p ^ u * dx0 at hdx0_eq
  change y.den = p ^ v * dy0 at hdy0_eq
  rw [hu_eq] at hdx0_eq
  rw [hv_eq] at hdy0_eq
  have hdx_div : x.den / (p ^ (2 * e)) = dx0 := by
    rw [hdx0_eq, Nat.mul_div_right _ (Nat.pos_of_ne_zero (pow_ne_zero _ hp.out.ne_zero))]
  have hdy_div : y.den / (p ^ (3 * e)) = dy0 := by
    rw [hdy0_eq, Nat.mul_div_right _ (Nat.pos_of_ne_zero (pow_ne_zero _ hp.out.ne_zero))]
  have hdx_div' : x.den / p ^ (2 * (padicValNat p y.den - padicValNat p x.den)) = dx0 := hdx_div
  have hdy_div' : y.den / p ^ (3 * (padicValNat p y.den - padicValNat p x.den)) = dy0 := hdy_div
  dsimp only [modPrimeProjTriple]
  rw [hdx_div', hdy_div']
  have he_def : padicValNat p y.den - padicValNat p x.den = e := rfl
  rw [he_def]
  have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.out.pos
  have hdx_pos : (0 : ℤ) < (dx0 : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdx0_ne)
  have hdy_pos : (0 : ℤ) < (dy0 : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdy0_ne)
  have hZ_pos : (0 : ℤ) < (p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ) := by positivity
  have hZq_ne : (((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ) : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (ne_of_gt hZ_pos)
  have hxq : x = ((x.num * (p : ℤ) ^ e * (dy0 : ℤ) : ℤ) : ℚ) /
      (((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ) : ℤ) : ℚ) := by
    have hx_div : x = (x.num : ℚ) / ((p ^ (2 * e) * dx0 : ℕ) : ℚ) := by
      rw [← hdx0_eq, x.num_div_den]
    conv_lhs => rw [hx_div]
    have hpe : (p : ℚ) ^ (3 * e) = (p : ℚ) ^ e * (p : ℚ) ^ (2 * e) := by
      rw [← pow_add]; congr 1; omega
    have hpe_ne : (p : ℚ) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hpe2_ne : (p : ℚ) ^ (2 * e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hdxq_ne : (dx0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdx0_ne
    have hdyq_ne : (dy0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdy0_ne
    push_cast
    rw [hpe, div_eq_div_iff (mul_ne_zero hpe2_ne hdxq_ne)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hpe_ne hpe2_ne) hdxq_ne) hdyq_ne)]
    ring
  have hyq : y = ((y.num * (dx0 : ℤ) : ℤ) : ℚ) /
      (((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ) : ℤ) : ℚ) := by
    have hy_div : y = (y.num : ℚ) / ((p ^ (3 * e) * dy0 : ℕ) : ℚ) := by
      rw [← hdy0_eq, y.num_div_den]
    conv_lhs => rw [hy_div]
    have hpe3_ne : (p : ℚ) ^ (3 * e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hdxq_ne : (dx0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdx0_ne
    have hdyq_ne : (dy0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdy0_ne
    push_cast
    rw [div_eq_div_iff (mul_ne_zero hpe3_ne hdyq_ne)
      (mul_ne_zero (mul_ne_zero hpe3_ne hdxq_ne) hdyq_ne)]
    ring
  have heq_hom :
      (y.num * (dx0 : ℤ)) ^ 2 * ((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ)) +
        W.a₁ * (x.num * (p : ℤ) ^ e * (dy0 : ℤ)) * (y.num * (dx0 : ℤ)) *
          ((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ)) +
        W.a₃ * (y.num * (dx0 : ℤ)) * ((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ)) ^ 2 -
      ((x.num * (p : ℤ) ^ e * (dy0 : ℤ)) ^ 3 +
        W.a₂ * (x.num * (p : ℤ) ^ e * (dy0 : ℤ)) ^ 2 * ((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ)) +
        W.a₄ * (x.num * (p : ℤ) ^ e * (dy0 : ℤ)) * ((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ)) ^ 2 +
        W.a₆ * ((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ)) ^ 3) = 0 := by
    have heq_q := hP.1
    rw [WeierstrassCurve.Affine.equation_iff'] at heq_q
    dsimp [WeierstrassCurve.map] at heq_q
    rw [hxq, hyq] at heq_q
    have hmul := congr_arg (fun t : ℚ => t * (((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ) : ℤ) : ℚ) ^ 3) heq_q
    dsimp only at hmul
    rw [zero_mul] at hmul
    have hsimp :
        ((((y.num * (dx0 : ℤ) : ℤ) : ℚ) / (((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ) : ℤ) : ℚ)) ^ 2 +
          (W.a₁ : ℚ) * (((x.num * (p : ℤ) ^ e * (dy0 : ℤ) : ℤ) : ℚ) /
            (((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ) : ℤ) : ℚ)) *
            (((y.num * (dx0 : ℤ) : ℤ) : ℚ) / (((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ) : ℤ) : ℚ)) +
          (W.a₃ : ℚ) * (((y.num * (dx0 : ℤ) : ℤ) : ℚ) /
            (((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ) : ℤ) : ℚ)) -
          ((((x.num * (p : ℤ) ^ e * (dy0 : ℤ) : ℤ) : ℚ) /
              (((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ) : ℤ) : ℚ)) ^ 3 +
            (W.a₂ : ℚ) * (((x.num * (p : ℤ) ^ e * (dy0 : ℤ) : ℤ) : ℚ) /
              (((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ) : ℤ) : ℚ)) ^ 2 +
            (W.a₄ : ℚ) * (((x.num * (p : ℤ) ^ e * (dy0 : ℤ) : ℤ) : ℚ) /
              (((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ) : ℤ) : ℚ)) +
            (W.a₆ : ℚ))) * (((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ) : ℤ) : ℚ) ^ 3 =
        (((y.num * (dx0 : ℤ)) ^ 2 * ((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ)) +
          W.a₁ * (x.num * (p : ℤ) ^ e * (dy0 : ℤ)) * (y.num * (dx0 : ℤ)) *
            ((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ)) +
          W.a₃ * (y.num * (dx0 : ℤ)) * ((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ)) ^ 2 -
        ((x.num * (p : ℤ) ^ e * (dy0 : ℤ)) ^ 3 +
          W.a₂ * (x.num * (p : ℤ) ^ e * (dy0 : ℤ)) ^ 2 * ((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ)) +
          W.a₄ * (x.num * (p : ℤ) ^ e * (dy0 : ℤ)) * ((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ)) ^ 2 +
          W.a₆ * ((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ)) ^ 3) : ℤ) : ℚ) := by
      field_simp [hZq_ne]
      push_cast
      ring
    rw [hsimp] at hmul
    exact_mod_cast hmul
  have hdx_zmod : (dx0 : ZMod p) ≠ 0 := fun h0 => hdx0_nd ((ZMod.natCast_eq_zero_iff dx0 p).mp h0)
  have hdy_zmod : (dy0 : ZMod p) ≠ 0 := fun h0 => hdy0_nd ((ZMod.natCast_eq_zero_iff dy0 p).mp h0)
  refine ⟨hZ_pos, hxq, hyq, heq_hom, ?_, ?_⟩
  · intro hZ0
    have he_pos : 1 ≤ e := by
      by_contra he0
      have he_zero : e = 0 := by omega
      rw [he_zero] at hZ0
      simp only [Nat.mul_zero, pow_zero, one_mul, Int.cast_mul, Int.cast_natCast] at hZ0
      exact mul_ne_zero hdx_zmod hdy_zmod hZ0
    have hp_dvd_x : p ∣ x.den := by
      rw [hdx0_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) dx0
    have hp_dvd_y : p ∣ y.den := hdvd_iff.mp hp_dvd_x
    have hynum_zmod : (y.num : ZMod p) ≠ 0 := fun h0 =>
      prime_not_dvd_rat_num_of_dvd_den hp.out hp_dvd_y
        ((ZMod.intCast_zmod_eq_zero_iff_dvd y.num p).mp h0)
    refine ⟨?_, ?_⟩
    · rw [Int.cast_mul, Int.cast_natCast]
      exact mul_ne_zero hynum_zmod hdx_zmod
    · simp only [weierstrassGoodReductionFun, dif_neg (not_not.mpr hp_dvd_x)]
  · intro hZ_ne
    have he_zero : e = 0 := by
      by_contra he_ne
      have : (((p : ℤ) ^ (3 * e) * (dx0 : ℤ) * (dy0 : ℤ) : ℤ) : ZMod p) = 0 := by
        push_cast
        rw [ZMod.natCast_self, zero_pow (by omega), zero_mul, zero_mul]
      exact hZ_ne this
    have hnd_x : ¬ (p ∣ x.den) := by
      rw [hdx0_eq, he_zero, Nat.mul_zero, pow_zero, one_mul]
      exact hdx0_nd
    refine ⟨hnd_x, ?_, ?_⟩
    · rw [he_zero]
      simp only [pow_zero, mul_one, Nat.mul_zero, one_mul]
      unfold ratModNat
      rw [hdx0_eq, he_zero, Nat.mul_zero, pow_zero, one_mul]
      push_cast
      rw [div_eq_mul_inv]
      field_simp [hdx_zmod, hdy_zmod]
    · rw [he_zero]
      simp only [Nat.mul_zero, pow_zero, one_mul]
      unfold ratModNat
      rw [hdy0_eq, he_zero, Nat.mul_zero, pow_zero, one_mul]
      push_cast
      rw [div_eq_mul_inv]
      field_simp [hdx_zmod, hdy_zmod]

/-- Collinear Vieta and polynomial evaluation identities for three non-opposite affine rational points
`P₁ = (x₁, y₁)`, `P₂ = (x₂, y₂)`, `P₃ = -(P₁ + P₂) = (x₃, y₃)` on `W.map (Int.castRingHom ℚ)`. -/
private lemma weierstrass_collinear_vieta (W : WeierstrassCurve ℤ)
    {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : (W.map (Int.castRingHom ℚ)).toAffine.Nonsingular x₁ y₁)
    (h₂ : (W.map (Int.castRingHom ℚ)).toAffine.Nonsingular x₂ y₂)
    (hxy : ¬ (x₁ = x₂ ∧ y₁ = (W.map (Int.castRingHom ℚ)).toAffine.negY x₂ y₂)) :
    let WQ := (W.map (Int.castRingHom ℚ)).toAffine
    let ℓ : ℚ := WQ.slope x₁ x₂ y₁ y₂
    let d : ℚ := y₁ - ℓ * x₁
    let x₃ : ℚ := WQ.addX x₁ x₂ ℓ
    let y₃ : ℚ := WQ.negAddY x₁ x₂ y₁ ℓ
    y₁ = ℓ * x₁ + d ∧
    y₂ = ℓ * x₂ + d ∧
    y₃ = ℓ * x₃ + d ∧
    x₁ + x₂ + x₃ = ℓ ^ 2 + (W.a₁ : ℚ) * ℓ - (W.a₂ : ℚ) ∧
    2 * ℓ * d + (W.a₁ : ℚ) * d + (W.a₃ : ℚ) * ℓ - (W.a₄ : ℚ) =
      -(x₁ * x₂ + x₂ * x₃ + x₃ * x₁) ∧
    d ^ 2 + (W.a₃ : ℚ) * d - (W.a₆ : ℚ) = x₁ * x₂ * x₃ ∧
    (∀ Xq : ℚ,
      (ℓ * (Xq - x₁) + y₁) ^ 2 + (W.a₁ : ℚ) * Xq * (ℓ * (Xq - x₁) + y₁) +
        (W.a₃ : ℚ) * (ℓ * (Xq - x₁) + y₁) -
        (Xq ^ 3 + (W.a₂ : ℚ) * Xq ^ 2 + (W.a₄ : ℚ) * Xq + (W.a₆ : ℚ)) =
      -((Xq - x₁) * (Xq - x₂) * (Xq - x₃))) := by
  intro WQ ℓ d x₃ y₃
  have hline1 : y₁ = ℓ * x₁ + d := by dsimp [d]; ring
  have hline3 : y₃ = ℓ * x₃ + d := by
    dsimp [y₃, x₃, d, WeierstrassCurve.Affine.negAddY]
    ring
  have hline2 : y₂ = ℓ * x₂ + d := by
    by_cases hx12 : x₁ = x₂
    · have hy_ne : y₁ ≠ WQ.negY x₂ y₂ := fun h => hxy ⟨hx12, h⟩
      have hy12 : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx12 hy_ne
      rw [← hx12, ← hy12, hline1]
    · dsimp [ℓ, d]
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx12]
      field_simp [sub_ne_zero.mpr hx12]
      ring
  have hC2 : x₁ + x₂ + x₃ = ℓ ^ 2 + (W.a₁ : ℚ) * ℓ - (W.a₂ : ℚ) := by
    dsimp [x₃, WQ, WeierstrassCurve.Affine.addX, WeierstrassCurve.map]
    ring
  have hpoly : WQ.addPolynomial x₁ y₁ ℓ =
      -((Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) *
        (Polynomial.X - Polynomial.C x₃)) :=
    WeierstrassCurve.Affine.addPolynomial_slope h₁.1 h₂.1 hxy
  have heval : ∀ Xq : ℚ,
      (ℓ * (Xq - x₁) + y₁) ^ 2 + (W.a₁ : ℚ) * Xq * (ℓ * (Xq - x₁) + y₁) +
        (W.a₃ : ℚ) * (ℓ * (Xq - x₁) + y₁) -
        (Xq ^ 3 + (W.a₂ : ℚ) * Xq ^ 2 + (W.a₄ : ℚ) * Xq + (W.a₆ : ℚ)) =
      -((Xq - x₁) * (Xq - x₂) * (Xq - x₃)) := by
    intro Xq
    have hev := congr_arg (fun P : ℚ[X] => P.eval Xq) hpoly
    clear_value ℓ x₃
    dsimp [WQ] at hev
    simp only [WeierstrassCurve.Affine.addPolynomial,
      WeierstrassCurve.Affine.linePolynomial, WeierstrassCurve.Affine.polynomial,
      WeierstrassCurve.map, eq_intCast, eval_add, eval_sub, eval_mul, eval_pow,
      eval_C, eval_X, eval_neg] at hev
    linear_combination hev
  have hC0 : d ^ 2 + (W.a₃ : ℚ) * d - (W.a₆ : ℚ) = x₁ * x₂ * x₃ := by
    have hev0 := heval 0
    dsimp [d]
    clear_value ℓ x₃
    linear_combination hev0
  have hC1 : 2 * ℓ * d + (W.a₁ : ℚ) * d + (W.a₃ : ℚ) * ℓ - (W.a₄ : ℚ) =
      -(x₁ * x₂ + x₂ * x₃ + x₃ * x₁) := by
    have hev1 := heval 1
    have hevm1 := heval (-1)
    dsimp [d]
    clear_value ℓ x₃
    linear_combination (hev1 - hevm1) / 2
  exact ⟨hline1, hline2, hline3, hC2, hC1, hC0, heval⟩

/-- Case 1 of good reduction additivity: non-vertical line modulo `p` (`(B : ZMod p) ≠ 0`). -/
private lemma weierstrassGoodReductionFun_case_nonvertical
    (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0)
    {x₁ y₁ x₂ y₂ x₃ y₃ ℓ d : ℚ}
    (h₁ : (W.map (Int.castRingHom ℚ)).toAffine.Nonsingular x₁ y₁)
    (h₂ : (W.map (Int.castRingHom ℚ)).toAffine.Nonsingular x₂ y₂)
    (h₃ : (W.map (Int.castRingHom ℚ)).toAffine.Nonsingular x₃ y₃)
    (hline1 : y₁ = ℓ * x₁ + d) (hline2 : y₂ = ℓ * x₂ + d) (hline3 : y₃ = ℓ * x₃ + d)
    (hC2 : x₁ + x₂ + x₃ = ℓ ^ 2 + (W.a₁ : ℚ) * ℓ - (W.a₂ : ℚ))
    (hC1 : 2 * ℓ * d + (W.a₁ : ℚ) * d + (W.a₃ : ℚ) * ℓ - (W.a₄ : ℚ) =
      -(x₁ * x₂ + x₂ * x₃ + x₃ * x₁))
    {A B C : ℤ} (hB_pos : 0 < B)
    (hℓ_AB : ℓ = -(A : ℚ) / (B : ℚ)) (hd_CB : d = -(C : ℚ) / (B : ℚ))
    (hL1 : A * (modPrimeProjTriple p (.some h₁)).1 +
      B * (modPrimeProjTriple p (.some h₁)).2.1 +
      C * (modPrimeProjTriple p (.some h₁)).2.2 = 0)
    (hL2 : A * (modPrimeProjTriple p (.some h₂)).1 +
      B * (modPrimeProjTriple p (.some h₂)).2.1 +
      C * (modPrimeProjTriple p (.some h₂)).2.2 = 0)
    (hL3 : A * (modPrimeProjTriple p (.some h₃)).1 +
      B * (modPrimeProjTriple p (.some h₃)).2.1 +
      C * (modPrimeProjTriple p (.some h₃)).2.2 = 0)
    (hB_mod : (B : ZMod p) ≠ 0) :
    weierstrassGoodReductionFun W p hΔ (.some h₁) +
      weierstrassGoodReductionFun W p hΔ (.some h₂) +
      weierstrassGoodReductionFun W p hΔ (.some h₃) = 0 := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  let Wp := (W.map (Int.castRingHom (ZMod p))).toAffine
  let T₁ := modPrimeProjTriple p (.some h₁)
  let T₂ := modPrimeProjTriple p (.some h₂)
  let T₃ := modPrimeProjTriple p (.some h₃)
  rcases modPrimeProjTriple_props W p hΔ h₁ with ⟨_, _, _, hW1, hZ1_0, hZ1_ne⟩
  rcases modPrimeProjTriple_props W p hΔ h₂ with ⟨_, _, _, hW2, hZ2_0, hZ2_ne⟩
  rcases modPrimeProjTriple_props W p hΔ h₃ with ⟨_, _, _, hW3, hZ3_0, hZ3_ne⟩
  have hX0_of_Z0 : ∀ {X Y Z : ℤ},
      Y ^ 2 * Z + W.a₁ * X * Y * Z + W.a₃ * Y * Z ^ 2 -
        (X ^ 3 + W.a₂ * X ^ 2 * Z + W.a₄ * X * Z ^ 2 + W.a₆ * Z ^ 3) = 0 →
      (Z : ZMod p) = 0 → (X : ZMod p) = 0 := by
    intro X Y Z hWeq hz0
    have hWm := congr_arg (Int.cast : ℤ → ZMod p) hWeq
    push_cast at hWm
    rw [hz0] at hWm
    have hX3 : (X : ZMod p) ^ 3 = 0 := by linear_combination -hWm
    exact eq_zero_of_pow_eq_zero hX3
  have hZ1_m : (T₁.2.2 : ZMod p) ≠ 0 := by
    intro hz0
    have hy_ne := (hZ1_0 hz0).1
    have hLm := congr_arg (Int.cast : ℤ → ZMod p) hL1
    have hX0 := hX0_of_Z0 hW1 hz0
    push_cast at hLm
    rw [hX0, hz0] at hLm
    simp only [mul_zero, zero_add, add_zero] at hLm
    exact mul_ne_zero hB_mod hy_ne hLm
  have hZ2_m : (T₂.2.2 : ZMod p) ≠ 0 := by
    intro hz0
    have hy_ne := (hZ2_0 hz0).1
    have hLm := congr_arg (Int.cast : ℤ → ZMod p) hL2
    have hX0 := hX0_of_Z0 hW2 hz0
    push_cast at hLm
    rw [hX0, hz0] at hLm
    simp only [mul_zero, zero_add, add_zero] at hLm
    exact mul_ne_zero hB_mod hy_ne hLm
  have hZ3_m : (T₃.2.2 : ZMod p) ≠ 0 := by
    intro hz0
    have hy_ne := (hZ3_0 hz0).1
    have hLm := congr_arg (Int.cast : ℤ → ZMod p) hL3
    have hX0 := hX0_of_Z0 hW3 hz0
    push_cast at hLm
    rw [hX0, hz0] at hLm
    simp only [mul_zero, zero_add, add_zero] at hLm
    exact mul_ne_zero hB_mod hy_ne hLm
  have hnd1 : ¬ (p ∣ x₁.den) := (hZ1_ne hZ1_m).1
  have hnd2 : ¬ (p ∣ x₂.den) := (hZ2_ne hZ2_m).1
  have hnd3 : ¬ (p ∣ x₃.den) := (hZ3_ne hZ3_m).1
  have hB_nat_eq : ((B.toNat : ℕ) : ℤ) = B := Int.toNat_of_nonneg (le_of_lt hB_pos)
  have hB_toNat_ne : B.toNat ≠ 0 := fun h0 => by rw [h0] at hB_nat_eq; omega
  have hB_cop : Nat.Coprime B.toNat p := by
    rw [coprime_prime_iff_not_dvd hp.out]
    intro hdvd
    apply hB_mod
    rw [← hB_nat_eq, Int.cast_natCast]
    exact (ZMod.natCast_eq_zero_iff B.toNat p).mpr hdvd
  have hB_q : ((B.toNat : ℕ) : ℚ) = (B : ℚ) := by exact_mod_cast hB_nat_eq
  have hℓ_cop : Nat.Coprime ℓ.den p := by
    have hdiv : ℓ = ((-A : ℤ) : ℚ) / ((B.toNat : ℕ) : ℚ) := by
      rw [hℓ_AB, ← hB_q]; push_cast; ring
    rw [hdiv]
    exact (ratModNat_divInt_nat (-A) hB_toNat_ne hB_cop).1
  have hd_cop : Nat.Coprime d.den p := by
    have hdiv : d = ((-C : ℤ) : ℚ) / ((B.toNat : ℕ) : ℚ) := by
      rw [hd_CB, ← hB_q]; push_cast; ring
    rw [hdiv]
    exact (ratModNat_divInt_nat (-C) hB_toNat_ne hB_cop).1
  let xb₁ := ratModNat p x₁; let yb₁ := ratModNat p y₁
  let xb₂ := ratModNat p x₂; let yb₂ := ratModNat p y₂
  let xb₃ := ratModNat p x₃; let yb₃ := ratModNat p y₃
  let lb := ratModNat p ℓ; let db := ratModNat p d
  have hx1c : Nat.Coprime x₁.den p := (coprime_prime_iff_not_dvd hp.out).mpr hnd1
  have hx2c : Nat.Coprime x₂.den p := (coprime_prime_iff_not_dvd hp.out).mpr hnd2
  have hx3c : Nat.Coprime x₃.den p := (coprime_prime_iff_not_dvd hp.out).mpr hnd3
  have hy1_bar : yb₁ = lb * xb₁ + db := by
    dsimp [yb₁, lb, xb₁, db]
    rw [hline1, (ratModNat_add (ratModNat_mul hℓ_cop hx1c).1 hd_cop).2,
      (ratModNat_mul hℓ_cop hx1c).2]
  have hy2_bar : yb₂ = lb * xb₂ + db := by
    dsimp [yb₂, lb, xb₂, db]
    rw [hline2, (ratModNat_add (ratModNat_mul hℓ_cop hx2c).1 hd_cop).2,
      (ratModNat_mul hℓ_cop hx2c).2]
  have hy3_bar : yb₃ = lb * xb₃ + db := by
    dsimp [yb₃, lb, xb₃, db]
    rw [hline3, (ratModNat_add (ratModNat_mul hℓ_cop hx3c).1 hd_cop).2,
      (ratModNat_mul hℓ_cop hx3c).2]
  have ha1c : Nat.Coprime ((W.a₁ : ℚ)).den p := by rw [Rat.den_intCast]; exact Nat.coprime_one_left p
  have ha2c : Nat.Coprime ((W.a₂ : ℚ)).den p := by rw [Rat.den_intCast]; exact Nat.coprime_one_left p
  have ha3c : Nat.Coprime ((W.a₃ : ℚ)).den p := by rw [Rat.den_intCast]; exact Nat.coprime_one_left p
  have ha4c : Nat.Coprime ((W.a₄ : ℚ)).den p := by rw [Rat.den_intCast]; exact Nat.coprime_one_left p
  have hC2_bar : xb₁ + xb₂ + xb₃ = lb ^ 2 + (W.a₁ : ZMod p) * lb - (W.a₂ : ZMod p) := by
    have hL := (ratModNat_add (ratModNat_add hx1c hx2c).1 hx3c).2
    rw [(ratModNat_add hx1c hx2c).2] at hL
    rcases ratModNat_pow hℓ_cop 2 with ⟨hl2c, hl2v⟩
    rcases ratModNat_mul ha1c hℓ_cop with ⟨ha1lc, ha1lv⟩
    rcases ratModNat_add hl2c ha1lc with ⟨hsumc, hsumv⟩
    have hR := (ratModNat_sub hsumc ha2c).2
    rw [hsumv, hl2v, ha1lv, ratModNat_intCast, ratModNat_intCast] at hR
    dsimp [xb₁, xb₂, xb₃, lb]
    rw [← hL, hC2, hR]
  have hC1_bar :
      2 * lb * db + (W.a₁ : ZMod p) * db + (W.a₃ : ZMod p) * lb - (W.a₄ : ZMod p) =
      -(xb₁ * xb₂ + xb₂ * xb₃ + xb₃ * xb₁) := by
    have h2c : Nat.Coprime ((2 : ℚ)).den p := by
      change Nat.Coprime ((2 : ℤ) : ℚ).den p
      rw [Rat.den_intCast]; exact Nat.coprime_one_left p
    rcases ratModNat_mul (ratModNat_mul h2c hℓ_cop).1 hd_cop with ⟨ht1c, ht1v⟩
    rcases ratModNat_mul ha1c hd_cop with ⟨ht2c, ht2v⟩
    rcases ratModNat_mul ha3c hℓ_cop with ⟨ht3c, ht3v⟩
    rcases ratModNat_add (ratModNat_add ht1c ht2c).1 ht3c with ⟨hs1c, hs1v⟩
    have hL := (ratModNat_sub hs1c ha4c).2
    have h2v : ratModNat p (2 : ℚ) = 2 := by simpa using ratModNat_intCast p 2
    rw [hs1v, (ratModNat_add ht1c ht2c).2, ht1v, (ratModNat_mul h2c hℓ_cop).2,
      h2v, ht2v, ht3v, ratModNat_intCast, ratModNat_intCast, ratModNat_intCast] at hL
    rcases ratModNat_mul hx1c hx2c with ⟨hm1c, hm1v⟩
    rcases ratModNat_mul hx2c hx3c with ⟨hm2c, hm2v⟩
    rcases ratModNat_mul hx3c hx1c with ⟨hm3c, hm3v⟩
    rcases ratModNat_add (ratModNat_add hm1c hm2c).1 hm3c with ⟨hsmc, hsmv⟩
    rw [(ratModNat_add hm1c hm2c).2, hm1v, hm2v, hm3v] at hsmv
    dsimp [xb₁, xb₂, xb₃, lb, db]
    rw [← hL, hC1, ratModNat_map_neg, hsmv]
  have hns_p1 := ((Wp.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    (weierstrass_mod_equation_of_not_dvd W h₁.1 hnd1))
  have hns_p2 := ((Wp.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    (weierstrass_mod_equation_of_not_dvd W h₂.1 hnd2))
  have hns_p3 := ((Wp.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    (weierstrass_mod_equation_of_not_dvd W h₃.1 hnd3))
  simp only [weierstrassGoodReductionFun, dif_pos hnd1, dif_pos hnd2, dif_pos hnd3]
  have hslope_and_not_opp :
      ¬ (xb₁ = xb₂ ∧ yb₁ = Wp.negY xb₂ yb₂) ∧ lb = Wp.slope xb₁ xb₂ yb₁ yb₂ := by
    by_cases hx_bar : xb₁ = xb₂
    · have hy_eq_bar : yb₁ = yb₂ := by rw [hy1_bar, hy2_bar, hx_bar]
      have htan : lb * (2 * yb₁ + (W.a₁ : ZMod p) * xb₁ + (W.a₃ : ZMod p)) =
          3 * xb₁ ^ 2 + 2 * (W.a₂ : ZMod p) * xb₁ + (W.a₄ : ZMod p) -
            (W.a₁ : ZMod p) * yb₁ := by
        have hd_sub : db = yb₁ - lb * xb₁ := by linear_combination -hy1_bar
        have hx3_sub : xb₃ = lb ^ 2 + (W.a₁ : ZMod p) * lb - (W.a₂ : ZMod p) - 2 * xb₁ := by
          have hc2' := hC2_bar
          rw [← hx_bar] at hc2'
          linear_combination hc2'
        have hc1' := hC1_bar
        rw [← hx_bar] at hc1'
        rw [hd_sub, hx3_sub] at hc1'
        linear_combination hc1'
      have hden_ne : 2 * yb₁ + (W.a₁ : ZMod p) * xb₁ + (W.a₃ : ZMod p) ≠ 0 := by
        intro hden0
        rw [hden0, mul_zero] at htan
        rcases (WeierstrassCurve.Affine.nonsingular_iff' xb₁ yb₁).mp hns_p1 with ⟨_, hns_or⟩
        dsimp [Wp, WeierstrassCurve.map] at hns_or
        rcases hns_or with hX_ne | hY_ne
        · apply hX_ne
          linear_combination htan
        · exact hY_ne hden0
      have hy_not_neg : yb₁ ≠ Wp.negY xb₂ yb₂ := by
        rw [← hx_bar, ← hy_eq_bar]
        intro hbad
        apply hden_ne
        dsimp [Wp, WeierstrassCurve.Affine.negY, WeierstrassCurve.map] at hbad
        linear_combination hbad
      refine ⟨fun h => hy_not_neg h.2, ?_⟩
      rw [WeierstrassCurve.Affine.slope_of_Y_ne hx_bar hy_not_neg]
      dsimp [Wp, WeierstrassCurve.Affine.negY, WeierstrassCurve.map]
      have hden_eq : yb₁ - (-yb₁ - (W.a₁ : ZMod p) * xb₁ - (W.a₃ : ZMod p)) =
          2 * yb₁ + (W.a₁ : ZMod p) * xb₁ + (W.a₃ : ZMod p) := by ring
      rw [hden_eq, eq_div_iff hden_ne]
      exact htan
    · refine ⟨fun h => hx_bar h.1, ?_⟩
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx_bar,
        eq_div_iff (sub_ne_zero.mpr hx_bar)]
      linear_combination hy2_bar - hy1_bar
  have hadd_p :
      (WeierstrassCurve.Affine.Point.some hns_p1 : Wp.Point) + .some hns_p2 =
      -(WeierstrassCurve.Affine.Point.some hns_p3) := by
    rw [WeierstrassCurve.Affine.Point.add_some hslope_and_not_opp.1,
      WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    have hx3_match : Wp.addX xb₁ xb₂ (Wp.slope xb₁ xb₂ yb₁ yb₂) = xb₃ := by
      rw [← hslope_and_not_opp.2]
      dsimp [Wp, WeierstrassCurve.Affine.addX, WeierstrassCurve.map]
      linear_combination -hC2_bar
    refine ⟨hx3_match, ?_⟩
    rw [← hslope_and_not_opp.2]
    dsimp [Wp, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.map]
    have hx3_m' : lb ^ 2 + (W.a₁ : ZMod p) * lb - (W.a₂ : ZMod p) - xb₁ - xb₂ = xb₃ := by
      linear_combination -hC2_bar
    rw [hx3_m']
    have hy3_diff : lb * (xb₃ - xb₁) + yb₁ = yb₃ := by
      linear_combination hy1_bar - hy3_bar
    rw [hy3_diff]
  rw [hadd_p, neg_add_cancel]

/-- Four-coefficient homogeneous integer identity `Zp_int * L_j = B^3 * R_j` (`j = 3, 2, 1, 0`)
when `A ≠ 0` on the collinear line `A * X + B * Y + C * Z = 0`. -/
private lemma weierstrass_vertical_homog_identities
    (W : WeierstrassCurve ℤ)
    {x₁ y₁ x₂ x₃ ℓ d : ℚ}
    (hd_def : d = y₁ - ℓ * x₁)
    (heval : ∀ Xq : ℚ,
      (ℓ * (Xq - x₁) + y₁) ^ 2 + (W.a₁ : ℚ) * Xq * (ℓ * (Xq - x₁) + y₁) +
        (W.a₃ : ℚ) * (ℓ * (Xq - x₁) + y₁) -
        (Xq ^ 3 + (W.a₂ : ℚ) * Xq ^ 2 + (W.a₄ : ℚ) * Xq + (W.a₆ : ℚ)) =
      -((Xq - x₁) * (Xq - x₂) * (Xq - x₃)))
    {A B C : ℤ} (hA_ne0 : A ≠ 0) (hB_pos : 0 < B)
    (hℓ_AB : ℓ = -(A : ℚ) / (B : ℚ)) (hd_CB : d = -(C : ℚ) / (B : ℚ))
    {T₁ T₂ T₃ : ℤ × ℤ × ℤ}
    (hZ1_pos : 0 < T₁.2.2) (hZ2_pos : 0 < T₂.2.2) (hZ3_pos : 0 < T₃.2.2)
    (hx1_eq : x₁ = (T₁.1 : ℚ) / (T₁.2.2 : ℚ))
    (hx2_eq : x₂ = (T₂.1 : ℚ) / (T₂.2.2 : ℚ))
    (hx3_eq : x₃ = (T₃.1 : ℚ) / (T₃.2.2 : ℚ))
    (hL1 : A * T₁.1 + B * T₁.2.1 + C * T₁.2.2 = 0)
    (hL2 : A * T₂.1 + B * T₂.2.1 + C * T₂.2.2 = 0)
    (hL3 : A * T₃.1 + B * T₃.2.1 + C * T₃.2.2 = 0) :
    let Zp_int : ℤ := T₁.2.2 * T₂.2.2 * T₃.2.2
    let L₃ : ℤ := B ^ 3
    let L₂ : ℤ := A ^ 3 - W.a₁ * A ^ 2 * B + 3 * B ^ 2 * C - W.a₂ * A * B ^ 2
    let L₁ : ℤ := -W.a₁ * A ^ 2 * C + W.a₃ * A ^ 3 + 3 * B * C ^ 2 -
        2 * W.a₂ * A * B * C + W.a₄ * A ^ 2 * B
    let L₀ : ℤ := C ^ 3 - W.a₂ * A * C ^ 2 + W.a₄ * A ^ 2 * C - W.a₆ * A ^ 3
    let R₃ : ℤ := T₁.2.2 * T₂.2.2 * T₃.2.2
    let R₂ : ℤ := -(T₁.2.1 * T₂.2.2 * T₃.2.2 + T₁.2.2 * T₂.2.1 * T₃.2.2 +
        T₁.2.2 * T₂.2.2 * T₃.2.1)
    let R₁ : ℤ := T₁.2.1 * T₂.2.1 * T₃.2.2 + T₁.2.1 * T₂.2.2 * T₃.2.1 +
        T₁.2.2 * T₂.2.1 * T₃.2.1
    let R₀ : ℤ := -(T₁.2.1 * T₂.2.1 * T₃.2.1)
    Zp_int * L₃ = B ^ 3 * R₃ ∧
    Zp_int * L₂ = B ^ 3 * R₂ ∧
    Zp_int * L₁ = B ^ 3 * R₁ ∧
    Zp_int * L₀ = B ^ 3 * R₀ := by
  intro Zp_int L₃ L₂ L₁ L₀ R₃ R₂ R₁ R₀
  have hAq_ne : (A : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hA_ne0
  have hBq_ne : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hB_pos)
  have hhom_eval : ∀ (u : ℚ),
      (Zp_int : ℚ) * ((L₃ : ℚ) * u ^ 3 + (L₂ : ℚ) * u ^ 2 + (L₁ : ℚ) * u + (L₀ : ℚ)) =
      (B : ℚ) ^ 3 * ((R₃ : ℚ) * u ^ 3 + (R₂ : ℚ) * u ^ 2 + (R₁ : ℚ) * u + (R₀ : ℚ)) := by
    intro u
    let Xq : ℚ := (-(B : ℚ) * u - (C : ℚ)) / (A : ℚ)
    have hev' := heval Xq
    have hY_line : ℓ * (Xq - x₁) + y₁ = u := by
      calc ℓ * (Xq - x₁) + y₁ = ℓ * Xq + (y₁ - ℓ * x₁) := by ring
        _ = ℓ * Xq + d := by rw [← hd_def]
        _ = (-(A : ℚ) / (B : ℚ)) * ((-(B : ℚ) * u - (C : ℚ)) / (A : ℚ)) +
            (-(C : ℚ) / (B : ℚ)) := by rw [hℓ_AB, hd_CB]
        _ = u := by field_simp [hAq_ne, hBq_ne]; ring
    rw [hY_line] at hev'
    have hfac : ∀ {x : ℚ} {X Y Z : ℤ},
        0 < Z → x = (X : ℚ) / (Z : ℚ) → A * X + B * Y + C * Z = 0 →
        (A : ℚ) * (Z : ℚ) * (Xq - x) = -(B : ℚ) * ((Z : ℚ) * u - (Y : ℚ)) := by
      intro x X Y Z hZpos hxe hLeq
      have hZq : (Z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hZpos)
      have hAX : (A : ℚ) * (X : ℚ) = -(B : ℚ) * (Y : ℚ) - (C : ℚ) * (Z : ℚ) := by
        have hq : ((A * X + B * Y + C * Z : ℤ) : ℚ) = 0 := by exact_mod_cast hLeq
        push_cast at hq
        linarith
      dsimp [Xq]
      rw [hxe]
      field_simp [hAq_ne, hZq]
      linarith
    have hf1 := hfac hZ1_pos hx1_eq hL1
    have hf2 := hfac hZ2_pos hx2_eq hL2
    have hf3 := hfac hZ3_pos hx3_eq hL3
    have hmul := congr_arg (fun t : ℚ => (A : ℚ) ^ 3 * (Zp_int : ℚ) * t) hev'
    dsimp only [Zp_int, L₃, L₂, L₁, L₀, R₃, R₂, R₁, R₀] at hmul ⊢
    push_cast
    have hL_simp : (A : ℚ) ^ 3 * ((T₁.2.2 : ℚ) * (T₂.2.2 : ℚ) * (T₃.2.2 : ℚ)) *
        (u ^ 2 + (W.a₁ : ℚ) * Xq * u + (W.a₃ : ℚ) * u -
          (Xq ^ 3 + (W.a₂ : ℚ) * Xq ^ 2 + (W.a₄ : ℚ) * Xq + (W.a₆ : ℚ))) =
        ((T₁.2.2 : ℚ) * (T₂.2.2 : ℚ) * (T₃.2.2 : ℚ)) *
          (((B : ℚ) ^ 3) * u ^ 3 +
            ((A : ℚ) ^ 3 - (W.a₁ : ℚ) * (A : ℚ) ^ 2 * (B : ℚ) +
              3 * (B : ℚ) ^ 2 * (C : ℚ) - (W.a₂ : ℚ) * (A : ℚ) * (B : ℚ) ^ 2) * u ^ 2 +
            (-(W.a₁ : ℚ) * (A : ℚ) ^ 2 * (C : ℚ) + (W.a₃ : ℚ) * (A : ℚ) ^ 3 +
              3 * (B : ℚ) * (C : ℚ) ^ 2 -
              2 * (W.a₂ : ℚ) * (A : ℚ) * (B : ℚ) * (C : ℚ) +
              (W.a₄ : ℚ) * (A : ℚ) ^ 2 * (B : ℚ)) * u +
            ((C : ℚ) ^ 3 - (W.a₂ : ℚ) * (A : ℚ) * (C : ℚ) ^ 2 +
              (W.a₄ : ℚ) * (A : ℚ) ^ 2 * (C : ℚ) - (W.a₆ : ℚ) * (A : ℚ) ^ 3)) := by
      dsimp [Xq]
      field_simp [hAq_ne]
      ring
    have hR_simp : (A : ℚ) ^ 3 * ((T₁.2.2 : ℚ) * (T₂.2.2 : ℚ) * (T₃.2.2 : ℚ)) *
        (-((Xq - x₁) * (Xq - x₂) * (Xq - x₃))) =
        -((A : ℚ) * (T₁.2.2 : ℚ) * (Xq - x₁)) *
          ((A : ℚ) * (T₂.2.2 : ℚ) * (Xq - x₂)) *
          ((A : ℚ) * (T₃.2.2 : ℚ) * (Xq - x₃)) := by ring
    push_cast at hmul
    rw [hL_simp, hR_simp, hf1, hf2, hf3] at hmul
    linear_combination hmul
  have heq3 : Zp_int * L₃ = B ^ 3 * R₃ := by dsimp [Zp_int, L₃, R₃]; ring
  have heq0 : Zp_int * L₀ = B ^ 3 * R₀ := by
    have h0 := hhom_eval 0
    simp only [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_add] at h0
    exact_mod_cast h0
  have heq1 : Zp_int * L₁ = B ^ 3 * R₁ := by
    have hp1 := hhom_eval 1
    have hm1 := hhom_eval (-1)
    have h3 : (Zp_int : ℚ) * (L₃ : ℚ) = (B : ℚ) ^ 3 * (R₃ : ℚ) := by exact_mod_cast heq3
    have hq : (Zp_int : ℚ) * (L₁ : ℚ) = (B : ℚ) ^ 3 * (R₁ : ℚ) := by
      linear_combination (hp1 - hm1) / 2 - h3
    exact_mod_cast hq
  have heq2 : Zp_int * L₂ = B ^ 3 * R₂ := by
    have hp1 := hhom_eval 1
    have hm1 := hhom_eval (-1)
    have h0 : (Zp_int : ℚ) * (L₀ : ℚ) = (B : ℚ) ^ 3 * (R₀ : ℚ) := by exact_mod_cast heq0
    have hq : (Zp_int : ℚ) * (L₂ : ℚ) = (B : ℚ) ^ 3 * (R₂ : ℚ) := by
      linear_combination (hp1 + hm1) / 2 - h0
    exact_mod_cast hq
  exact ⟨heq3, heq2, heq1, heq0⟩

/-- Case 2 of good reduction additivity: vertical line modulo `p` (`(B : ZMod p) = 0` and `(A : ZMod p) ≠ 0`). -/
private lemma weierstrassGoodReductionFun_case_vertical
    (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0)
    {x₁ y₁ x₂ y₂ x₃ y₃ ℓ d : ℚ}
    (h₁ : (W.map (Int.castRingHom ℚ)).toAffine.Nonsingular x₁ y₁)
    (h₂ : (W.map (Int.castRingHom ℚ)).toAffine.Nonsingular x₂ y₂)
    (h₃ : (W.map (Int.castRingHom ℚ)).toAffine.Nonsingular x₃ y₃)
    (hd_def : d = y₁ - ℓ * x₁)
    (heval : ∀ Xq : ℚ,
      (ℓ * (Xq - x₁) + y₁) ^ 2 + (W.a₁ : ℚ) * Xq * (ℓ * (Xq - x₁) + y₁) +
        (W.a₃ : ℚ) * (ℓ * (Xq - x₁) + y₁) -
        (Xq ^ 3 + (W.a₂ : ℚ) * Xq ^ 2 + (W.a₄ : ℚ) * Xq + (W.a₆ : ℚ)) =
      -((Xq - x₁) * (Xq - x₂) * (Xq - x₃)))
    {A B C : ℤ} (hB_pos : 0 < B)
    (hℓ_AB : ℓ = -(A : ℚ) / (B : ℚ)) (hd_CB : d = -(C : ℚ) / (B : ℚ))
    (hL1 : A * (modPrimeProjTriple p (.some h₁)).1 +
      B * (modPrimeProjTriple p (.some h₁)).2.1 +
      C * (modPrimeProjTriple p (.some h₁)).2.2 = 0)
    (hL2 : A * (modPrimeProjTriple p (.some h₂)).1 +
      B * (modPrimeProjTriple p (.some h₂)).2.1 +
      C * (modPrimeProjTriple p (.some h₂)).2.2 = 0)
    (hL3 : A * (modPrimeProjTriple p (.some h₃)).1 +
      B * (modPrimeProjTriple p (.some h₃)).2.1 +
      C * (modPrimeProjTriple p (.some h₃)).2.2 = 0)
    (hB_mod : (B : ZMod p) = 0) (hA_mod : (A : ZMod p) ≠ 0) :
    weierstrassGoodReductionFun W p hΔ (.some h₁) +
      weierstrassGoodReductionFun W p hΔ (.some h₂) +
      weierstrassGoodReductionFun W p hΔ (.some h₃) = 0 := by
  let WQ := (W.map (Int.castRingHom ℚ)).toAffine
  let Wp := (W.map (Int.castRingHom (ZMod p))).toAffine
  let T₁ := modPrimeProjTriple p (.some h₁)
  let T₂ := modPrimeProjTriple p (.some h₂)
  let T₃ := modPrimeProjTriple p (.some h₃)
  rcases modPrimeProjTriple_props W p hΔ h₁ with ⟨hZ1_pos, hx1_eq, _, _, hZ1_0, hZ1_ne⟩
  rcases modPrimeProjTriple_props W p hΔ h₂ with ⟨hZ2_pos, hx2_eq, _, _, hZ2_0, hZ2_ne⟩
  rcases modPrimeProjTriple_props W p hΔ h₃ with ⟨hZ3_pos, hx3_eq, _, _, hZ3_0, hZ3_ne⟩
  have hA_ne0 : A ≠ 0 := fun h0 => hA_mod (by rw [h0, Int.cast_zero])
  let Zp_int : ℤ := T₁.2.2 * T₂.2.2 * T₃.2.2
  let L₃ : ℤ := B ^ 3
  let L₂ : ℤ := A ^ 3 - W.a₁ * A ^ 2 * B + 3 * B ^ 2 * C - W.a₂ * A * B ^ 2
  let L₁ : ℤ := -W.a₁ * A ^ 2 * C + W.a₃ * A ^ 3 + 3 * B * C ^ 2 -
      2 * W.a₂ * A * B * C + W.a₄ * A ^ 2 * B
  let L₀ : ℤ := C ^ 3 - W.a₂ * A * C ^ 2 + W.a₄ * A ^ 2 * C - W.a₆ * A ^ 3
  let R₃ : ℤ := T₁.2.2 * T₂.2.2 * T₃.2.2
  let R₂ : ℤ := -(T₁.2.1 * T₂.2.2 * T₃.2.2 + T₁.2.2 * T₂.2.1 * T₃.2.2 +
      T₁.2.2 * T₂.2.2 * T₃.2.1)
  let R₁ : ℤ := T₁.2.1 * T₂.2.1 * T₃.2.2 + T₁.2.1 * T₂.2.2 * T₃.2.1 +
      T₁.2.2 * T₂.2.1 * T₃.2.1
  let R₀ : ℤ := -(T₁.2.1 * T₂.2.1 * T₃.2.1)
  rcases weierstrass_vertical_homog_identities W hd_def heval hA_ne0 hB_pos hℓ_AB hd_CB
    hZ1_pos hZ2_pos hZ3_pos hx1_eq hx2_eq hx3_eq hL1 hL2 hL3 with
    ⟨heq3, heq2, heq1, heq0⟩
  change Zp_int * L₃ = B ^ 3 * R₃ at heq3
  change Zp_int * L₂ = B ^ 3 * R₂ at heq2
  change Zp_int * L₁ = B ^ 3 * R₁ at heq1
  change Zp_int * L₀ = B ^ 3 * R₀ at heq0
  have hZp_pos : 0 < Zp_int := mul_pos (mul_pos hZ1_pos hZ2_pos) hZ3_pos
  have hB3_pos : 0 < B ^ 3 := pow_pos hB_pos 3
  have hZp_toNat : ((Zp_int.toNat : ℕ) : ℤ) = Zp_int := Int.toNat_of_nonneg (le_of_lt hZp_pos)
  have hB3_toNat : (((B ^ 3).toNat : ℕ) : ℤ) = B ^ 3 := Int.toNat_of_nonneg (le_of_lt hB3_pos)
  have hZp_tn_ne : Zp_int.toNat ≠ 0 := fun h0 => by rw [h0] at hZp_toNat; omega
  have hB3_tn_ne : (B ^ 3).toNat ≠ 0 := fun h0 => by rw [h0] at hB3_toNat; omega
  rcases nat_eq_prime_pow_mul_not_dvd hp.out hZp_tn_ne with ⟨z', hz'_eq, _, hz'_nd⟩
  rcases nat_eq_prime_pow_mul_not_dvd hp.out hB3_tn_ne with ⟨b', hb'_eq, _, hb'_nd⟩
  let a_val := padicValNat p Zp_int.toNat
  let b_val := padicValNat p (B ^ 3).toNat
  have hZp_fac : Zp_int = (p : ℤ) ^ a_val * (z' : ℤ) := by
    rw [← hZp_toNat, hz'_eq]; push_cast; rfl
  have hB3_fac : B ^ 3 = (p : ℤ) ^ b_val * (b' : ℤ) := by
    rw [← hB3_toNat, hb'_eq]; push_cast; rfl
  have hz'_mod : (z' : ZMod p) ≠ 0 := fun h0 => hz'_nd ((ZMod.natCast_eq_zero_iff z' p).mp h0)
  have hb'_mod : (b' : ZMod p) ≠ 0 := fun h0 => hb'_nd ((ZMod.natCast_eq_zero_iff b' p).mp h0)
  have hL2_mod : (L₂ : ZMod p) = (A : ZMod p) ^ 3 := by
    dsimp [L₂]; push_cast; rw [hB_mod]; ring
  have hL2_ne0 : (L₂ : ZMod p) ≠ 0 := by rw [hL2_mod]; exact pow_ne_zero 3 hA_mod
  have hR_some_ne0 : (R₃ : ZMod p) ≠ 0 ∨ (R₂ : ZMod p) ≠ 0 ∨
      (R₁ : ZMod p) ≠ 0 ∨ (R₀ : ZMod p) ≠ 0 := by
    by_cases hz1 : (T₁.2.2 : ZMod p) = 0
    · have hy1n := (hZ1_0 hz1).1
      by_cases hz2 : (T₂.2.2 : ZMod p) = 0
      · have hy2n := (hZ2_0 hz2).1
        by_cases hz3 : (T₃.2.2 : ZMod p) = 0
        · have hy3n := (hZ3_0 hz3).1
          refine Or.inr (Or.inr (Or.inr ?_))
          dsimp [R₀]; push_cast
          exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hy1n hy2n) hy3n)
        · refine Or.inr (Or.inr (Or.inl ?_))
          dsimp [R₁]; push_cast; rw [hz1, hz2]; simp only [mul_zero, zero_mul, add_zero]
          exact mul_ne_zero (mul_ne_zero hy1n hy2n) hz3
      · by_cases hz3 : (T₃.2.2 : ZMod p) = 0
        · have hy3n := (hZ3_0 hz3).1
          refine Or.inr (Or.inr (Or.inl ?_))
          dsimp [R₁]; push_cast; rw [hz1, hz3]; simp only [mul_zero, zero_mul, add_zero, zero_add]
          exact mul_ne_zero (mul_ne_zero hy1n hz2) hy3n
        · refine Or.inr (Or.inl ?_)
          dsimp [R₂]; push_cast; rw [hz1]; simp only [zero_mul, add_zero]
          exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hy1n hz2) hz3)
    · by_cases hz2 : (T₂.2.2 : ZMod p) = 0
      · have hy2n := (hZ2_0 hz2).1
        by_cases hz3 : (T₃.2.2 : ZMod p) = 0
        · have hy3n := (hZ3_0 hz3).1
          refine Or.inr (Or.inr (Or.inl ?_))
          dsimp [R₁]; push_cast; rw [hz2, hz3]; simp only [mul_zero, zero_mul, zero_add]
          exact mul_ne_zero (mul_ne_zero hz1 hy2n) hy3n
        · refine Or.inr (Or.inl ?_)
          dsimp [R₂]; push_cast; rw [hz2]; simp only [mul_zero, zero_mul, zero_add, add_zero]
          exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hz1 hy2n) hz3)
      · by_cases hz3 : (T₃.2.2 : ZMod p) = 0
        · have hy3n := (hZ3_0 hz3).1
          refine Or.inr (Or.inl ?_)
          dsimp [R₂]; push_cast; rw [hz3]; simp only [mul_zero, zero_add]
          exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hz1 hz2) hy3n)
        · refine Or.inl ?_
          dsimp [R₃]; push_cast
          exact mul_ne_zero (mul_ne_zero hz1 hz2) hz3
  have hab_eq : a_val = b_val := by
    by_contra hab_ne
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · have hcancel : (z' : ℤ) * L₂ = (p : ℤ) ^ (b_val - a_val) * (b' : ℤ) * R₂ := by
        have hpa_ne : ((p : ℤ) ^ a_val) ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        apply mul_left_cancel₀ hpa_ne
        have hpow : (p : ℤ) ^ a_val * (p : ℤ) ^ (b_val - a_val) = (p : ℤ) ^ b_val := by
          rw [← pow_add]; congr 1; omega
        calc (p : ℤ) ^ a_val * ((z' : ℤ) * L₂)
            = Zp_int * L₂ := by rw [hZp_fac]; ring
          _ = B ^ 3 * R₂ := heq2
          _ = (p : ℤ) ^ b_val * (b' : ℤ) * R₂ := by rw [hB3_fac]
          _ = (p : ℤ) ^ a_val * ((p : ℤ) ^ (b_val - a_val) * (b' : ℤ) * R₂) := by
                rw [← hpow]; ring
      have hm := congr_arg (Int.cast : ℤ → ZMod p) hcancel
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self,
        zero_pow (by omega : b_val - a_val ≠ 0), zero_mul] at hm
      exact mul_ne_zero hz'_mod hL2_ne0 hm
    · have hcheck : ∀ {L R : ℤ}, Zp_int * L = B ^ 3 * R → (R : ZMod p) = 0 := by
        intro L R heqLR
        have hcancel : (p : ℤ) ^ (a_val - b_val) * (z' : ℤ) * L = (b' : ℤ) * R := by
          have hpb_ne : ((p : ℤ) ^ b_val) ≠ 0 :=
            pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
          apply mul_left_cancel₀ hpb_ne
          have hpow : (p : ℤ) ^ b_val * (p : ℤ) ^ (a_val - b_val) = (p : ℤ) ^ a_val := by
            rw [← pow_add]; congr 1; omega
          calc (p : ℤ) ^ b_val * ((p : ℤ) ^ (a_val - b_val) * (z' : ℤ) * L)
              = (p : ℤ) ^ a_val * (z' : ℤ) * L := by rw [← hpow]; ring
            _ = Zp_int * L := by rw [hZp_fac]
            _ = B ^ 3 * R := heqLR
            _ = (p : ℤ) ^ b_val * ((b' : ℤ) * R) := by rw [hB3_fac]; ring
        have hm := congr_arg (Int.cast : ℤ → ZMod p) hcancel
        simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self,
          zero_pow (by omega : a_val - b_val ≠ 0), zero_mul] at hm
        exact (mul_eq_zero.mp hm.symm).resolve_left hb'_mod
      rcases hR_some_ne0 with h3n | h2n | h1n | h0n
      · exact h3n (hcheck heq3)
      · exact h2n (hcheck heq2)
      · exact h1n (hcheck heq1)
      · exact h0n (hcheck heq0)
  have hpa_ne : ((p : ℤ) ^ a_val) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hmod_rel : ∀ {L R : ℤ}, Zp_int * L = B ^ 3 * R →
      (z' : ZMod p) * (L : ZMod p) = (b' : ZMod p) * (R : ZMod p) := by
    intro L R heqLR
    have hc : (z' : ℤ) * L = (b' : ℤ) * R := by
      apply mul_left_cancel₀ hpa_ne
      calc (p : ℤ) ^ a_val * ((z' : ℤ) * L) = Zp_int * L := by rw [hZp_fac]; ring
        _ = B ^ 3 * R := heqLR
        _ = (p : ℤ) ^ a_val * ((b' : ℤ) * R) := by rw [hB3_fac, ← hab_eq]; ring
    have hm := congr_arg (Int.cast : ℤ → ZMod p) hc
    simpa only [Int.cast_mul, Int.cast_natCast] using hm
  have hm3 := hmod_rel heq3
  have hm2 := hmod_rel heq2
  have hm1 := hmod_rel heq1
  have hR3_zero : (R₃ : ZMod p) = 0 := by
    have hL3_0 : (L₃ : ZMod p) = 0 := by dsimp [L₃]; push_cast; rw [hB_mod]; ring
    rw [hL3_0, mul_zero] at hm3
    exact (mul_eq_zero.mp hm3.symm).resolve_left hb'_mod
  have hpair_cancel :
      ∀ {xA yA xB yB : ℚ} (hnsA : WQ.Nonsingular xA yA) (hnsB : WQ.Nonsingular xB yB)
        {XA YA ZA XB YB ZB YC : ℤ},
        A * XA + B * YA + C * ZA = 0 →
        A * XB + B * YB + C * ZB = 0 →
        (ZA : ZMod p) ≠ 0 → (ZB : ZMod p) ≠ 0 → (YC : ZMod p) ≠ 0 →
        (¬ (p ∣ xA.den) ∧ ratModNat p xA = (XA : ZMod p) / (ZA : ZMod p) ∧
          ratModNat p yA = (YA : ZMod p) / (ZA : ZMod p)) →
        (¬ (p ∣ xB.den) ∧ ratModNat p xB = (XB : ZMod p) / (ZB : ZMod p) ∧
          ratModNat p yB = (YB : ZMod p) / (ZB : ZMod p)) →
        (z' : ZMod p) * (L₂ : ZMod p) =
          (b' : ZMod p) * (-(ZA : ZMod p) * (ZB : ZMod p) * (YC : ZMod p)) →
        (z' : ZMod p) * (L₁ : ZMod p) =
          (b' : ZMod p) * (((YA : ZMod p) * (ZB : ZMod p) +
            (ZA : ZMod p) * (YB : ZMod p)) * (YC : ZMod p)) →
        weierstrassGoodReductionFun W p hΔ (.some hnsA) +
          weierstrassGoodReductionFun W p hΔ (.some hnsB) = 0 := by
    intro xA yA xB yB hnsA hnsB XA YA ZA XB YB ZB YC hLA hLB hZA hZB hYC
      ⟨hndA, hxAm, hyAm⟩ ⟨hndB, hxBm, hyBm⟩ hrel2 hrel1
    have hxA_val : ratModNat p xA = -(C : ZMod p) / (A : ZMod p) := by
      have hLm := congr_arg (Int.cast : ℤ → ZMod p) hLA
      simp only [Int.cast_add, Int.cast_mul, Int.cast_zero, hB_mod, zero_mul,
        add_zero] at hLm
      rw [hxAm, div_eq_div_iff hZA hA_mod]
      linear_combination hLm
    have hxB_val : ratModNat p xB = -(C : ZMod p) / (A : ZMod p) := by
      have hLm := congr_arg (Int.cast : ℤ → ZMod p) hLB
      simp only [Int.cast_add, Int.cast_mul, Int.cast_zero, hB_mod, zero_mul,
        add_zero] at hLm
      rw [hxBm, div_eq_div_iff hZB hA_mod]
      linear_combination hLm
    have hxAB_eq : ratModNat p xA = ratModNat p xB := by rw [hxA_val, hxB_val]
    have hL1_mod : (L₁ : ZMod p) =
        (A : ZMod p) ^ 2 * (-(W.a₁ : ZMod p) * (C : ZMod p) +
          (W.a₃ : ZMod p) * (A : ZMod p)) := by
      dsimp [L₁]; push_cast; rw [hB_mod]; ring
    have hyAB_neg : ratModNat p yA = Wp.negY (ratModNat p xB) (ratModNat p yB) := by
      dsimp [Wp, WeierstrassCurve.Affine.negY, WeierstrassCurve.map]
      rw [hxB_val, hyAm, hyBm]
      have hcross :
          ((z' : ZMod p) * (L₁ : ZMod p)) *
            ((b' : ZMod p) * (-(ZA : ZMod p) * (ZB : ZMod p) * (YC : ZMod p))) =
          ((b' : ZMod p) * (((YA : ZMod p) * (ZB : ZMod p) +
            (ZA : ZMod p) * (YB : ZMod p)) * (YC : ZMod p))) *
          ((z' : ZMod p) * (L₂ : ZMod p)) := by
        rw [hrel1, hrel2]
      rw [hL1_mod, hL2_mod] at hcross
      have hfactor : (z' : ZMod p) * (b' : ZMod p) * (YC : ZMod p) *
          (A : ZMod p) ^ 2 *
          ((-(W.a₁ : ZMod p) * (C : ZMod p) + (W.a₃ : ZMod p) * (A : ZMod p)) *
            (-(ZA : ZMod p) * (ZB : ZMod p)) -
            ((YA : ZMod p) * (ZB : ZMod p) + (ZA : ZMod p) * (YB : ZMod p)) *
              (A : ZMod p)) = 0 := by
        linear_combination hcross
      have hpref_ne : (z' : ZMod p) * (b' : ZMod p) * (YC : ZMod p) *
          (A : ZMod p) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hz'_mod hb'_mod) hYC)
          (pow_ne_zero 2 hA_mod)
      have hcore := (mul_eq_zero.mp hfactor).resolve_left hpref_ne
      field_simp [hZA, hZB, hA_mod]
      linear_combination -hcore
    simp only [weierstrassGoodReductionFun, dif_pos hndA, dif_pos hndB]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq hxAB_eq hyAB_neg
  have hZ_prod0 : (T₁.2.2 : ZMod p) * (T₂.2.2 : ZMod p) * (T₃.2.2 : ZMod p) = 0 := by
    simpa [R₃] using hR3_zero
  rcases mul_eq_zero.mp hZ_prod0 with hZ12_0 | hZ3_z
  · rcases mul_eq_zero.mp hZ12_0 with hZ1_z | hZ2_z
    · have hZ23_ne : (T₂.2.2 : ZMod p) * (T₃.2.2 : ZMod p) ≠ 0 := by
        intro hbad
        have hR2_0 : (R₂ : ZMod p) = 0 := by
          dsimp [R₂]; push_cast
          rcases mul_eq_zero.mp hbad with h2 | h3
          · rw [hZ1_z, h2]; ring
          · rw [hZ1_z, h3]; ring
        rw [hR2_0, mul_zero] at hm2
        exact mul_ne_zero hz'_mod hL2_ne0 hm2
      have hZ2_nz : (T₂.2.2 : ZMod p) ≠ 0 := left_ne_zero_of_mul hZ23_ne
      have hZ3_nz : (T₃.2.2 : ZMod p) ≠ 0 := right_ne_zero_of_mul hZ23_ne
      rw [(hZ1_0 hZ1_z).2, zero_add]
      refine hpair_cancel h₂ h₃ hL2 hL3 hZ2_nz hZ3_nz (hZ1_0 hZ1_z).1
        (hZ2_ne hZ2_nz) (hZ3_ne hZ3_nz) ?_ ?_
      · convert hm2 using 2; dsimp [R₂]; push_cast; rw [hZ1_z]; ring
      · convert hm1 using 2; dsimp [R₁]; push_cast; rw [hZ1_z]; ring
    · have hZ13_ne : (T₁.2.2 : ZMod p) * (T₃.2.2 : ZMod p) ≠ 0 := by
        intro hbad
        have hR2_0 : (R₂ : ZMod p) = 0 := by
          dsimp [R₂]; push_cast
          rcases mul_eq_zero.mp hbad with h1 | h3
          · rw [hZ2_z, h1]; ring
          · rw [hZ2_z, h3]; ring
        rw [hR2_0, mul_zero] at hm2
        exact mul_ne_zero hz'_mod hL2_ne0 hm2
      have hZ1_nz : (T₁.2.2 : ZMod p) ≠ 0 := left_ne_zero_of_mul hZ13_ne
      have hZ3_nz : (T₃.2.2 : ZMod p) ≠ 0 := right_ne_zero_of_mul hZ13_ne
      rw [(hZ2_0 hZ2_z).2, add_zero]
      refine hpair_cancel h₁ h₃ hL1 hL3 hZ1_nz hZ3_nz (hZ2_0 hZ2_z).1
        (hZ1_ne hZ1_nz) (hZ3_ne hZ3_nz) ?_ ?_
      · convert hm2 using 2; dsimp [R₂]; push_cast; rw [hZ2_z]; ring
      · convert hm1 using 2; dsimp [R₁]; push_cast; rw [hZ2_z]; ring
  · have hZ12_ne : (T₁.2.2 : ZMod p) * (T₂.2.2 : ZMod p) ≠ 0 := by
      intro hbad
      have hR2_0 : (R₂ : ZMod p) = 0 := by
        dsimp [R₂]; push_cast
        rcases mul_eq_zero.mp hbad with h1 | h2
        · rw [hZ3_z, h1]; ring
        · rw [hZ3_z, h2]; ring
      rw [hR2_0, mul_zero] at hm2
      exact mul_ne_zero hz'_mod hL2_ne0 hm2
    have hZ1_nz : (T₁.2.2 : ZMod p) ≠ 0 := left_ne_zero_of_mul hZ12_ne
    have hZ2_nz : (T₂.2.2 : ZMod p) ≠ 0 := right_ne_zero_of_mul hZ12_ne
    rw [(hZ3_0 hZ3_z).2, add_zero]
    refine hpair_cancel h₁ h₂ hL1 hL2 hZ1_nz hZ2_nz (hZ3_0 hZ3_z).1
      (hZ1_ne hZ1_nz) (hZ2_ne hZ2_nz) ?_ ?_
    · convert hm2 using 2; dsimp [R₂]; push_cast; rw [hZ3_z]; ring
    · convert hm1 using 2; dsimp [R₁]; push_cast; rw [hZ3_z]; ring

/-- Additivity of `weierstrassGoodReductionFun` over `(W.map (Int.castRingHom ℚ)).toAffine.Point`. -/
private lemma weierstrassGoodReductionFun_add (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0)
    (P₁ P₂ : (W.map (Int.castRingHom ℚ)).toAffine.Point) :
    weierstrassGoodReductionFun W p hΔ (P₁ + P₂) =
      weierstrassGoodReductionFun W p hΔ P₁ + weierstrassGoodReductionFun W p hΔ P₂ := by
  let WQ := (W.map (Int.castRingHom ℚ)).toAffine
  suffices hsum0 : weierstrassGoodReductionFun W p hΔ P₁ +
      weierstrassGoodReductionFun W p hΔ P₂ +
      weierstrassGoodReductionFun W p hΔ (-(P₁ + P₂)) = 0 by
    have hsub0 : weierstrassGoodReductionFun W p hΔ P₁ +
        weierstrassGoodReductionFun W p hΔ P₂ -
        weierstrassGoodReductionFun W p hΔ (P₁ + P₂) = 0 := by
      rw [weierstrassGoodReductionFun_neg, ← sub_eq_add_neg] at hsum0
      exact hsum0
    exact (sub_eq_zero.mp hsub0).symm
  cases P₁ with
  | zero =>
      change weierstrassGoodReductionFun W p hΔ 0 + weierstrassGoodReductionFun W p hΔ P₂ +
        weierstrassGoodReductionFun W p hΔ (-(0 + P₂)) = 0
      rw [zero_add, weierstrassGoodReductionFun_zero, zero_add, weierstrassGoodReductionFun_neg,
        add_neg_cancel]
  | @some x₁ y₁ h₁ =>
      cases P₂ with
      | zero =>
          change weierstrassGoodReductionFun W p hΔ (.some h₁) +
            weierstrassGoodReductionFun W p hΔ 0 +
            weierstrassGoodReductionFun W p hΔ (-(.some h₁ + 0)) = 0
          rw [add_zero, weierstrassGoodReductionFun_zero, add_zero,
            weierstrassGoodReductionFun_neg, add_neg_cancel]
      | @some x₂ y₂ h₂ =>
          by_cases hxy : x₁ = x₂ ∧ y₁ = WQ.negY x₂ y₂
          · have hneg_pt : (WeierstrassCurve.Affine.Point.some h₁ : WQ.Point) =
                -(WeierstrassCurve.Affine.Point.some h₂) := by
              rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
              exact hxy
            have hadd0 : (WeierstrassCurve.Affine.Point.some h₁ : WQ.Point) + .some h₂ = 0 :=
              WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2
            rw [hadd0, neg_zero, weierstrassGoodReductionFun_zero, add_zero, hneg_pt,
              weierstrassGoodReductionFun_neg, neg_add_cancel]
          · let ℓ : ℚ := WQ.slope x₁ x₂ y₁ y₂
            let d : ℚ := y₁ - ℓ * x₁
            let x₃ : ℚ := WQ.addX x₁ x₂ ℓ
            let y₃ : ℚ := WQ.negAddY x₁ x₂ y₁ ℓ
            have h₃ : WQ.Nonsingular x₃ y₃ := WeierstrassCurve.Affine.nonsingular_negAdd h₁ h₂ hxy
            have hP₃_eq : -((WeierstrassCurve.Affine.Point.some h₁ : WQ.Point) + .some h₂) =
                WeierstrassCurve.Affine.Point.some h₃ := by
              rw [WeierstrassCurve.Affine.Point.add_some hxy,
                WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
              exact ⟨rfl, WeierstrassCurve.Affine.negY_negY _ _⟩
            rw [hP₃_eq]
            rcases weierstrass_collinear_vieta W h₁ h₂ hxy with
              ⟨hline1, hline2, hline3, hC2, hC1, _, heval⟩
            let B₀_nat : ℕ := ℓ.den * d.den
            have hB₀_ne : B₀_nat ≠ 0 := Nat.mul_ne_zero ℓ.pos.ne' d.pos.ne'
            let A₀ : ℤ := -(ℓ.num * (d.den : ℤ))
            let B₀ : ℤ := (B₀_nat : ℤ)
            let C₀ : ℤ := -(d.num * (ℓ.den : ℤ))
            let kB : ℕ := padicValNat p B₀_nat
            let k : ℕ :=
              if A₀ = 0 then
                if C₀ = 0 then kB else min kB (padicValNat p C₀.natAbs)
              else
                if C₀ = 0 then min (padicValNat p A₀.natAbs) kB
                else min (padicValNat p A₀.natAbs) (min kB (padicValNat p C₀.natAbs))
            have hk_dvd_A : ((p : ℤ) ^ k) ∣ A₀ := by
              by_cases hA0 : A₀ = 0
              · rw [hA0]; exact dvd_zero _
              · have hkle : k ≤ padicValNat p A₀.natAbs := by dsimp [k]; split_ifs <;> omega
                have h1 : p ^ k ∣ A₀.natAbs :=
                  dvd_trans (Nat.pow_dvd_pow p hkle) pow_padicValNat_dvd
                have h2 : ((p ^ k : ℕ) : ℤ) ∣ (A₀.natAbs : ℤ) := Int.ofNat_dvd.mpr h1
                rw [Nat.cast_pow] at h2
                exact dvd_trans h2 (Int.natAbs_dvd.mpr (dvd_refl A₀))
            have hk_dvd_B : ((p : ℤ) ^ k) ∣ B₀ := by
              have hkle : k ≤ kB := by dsimp [k]; split_ifs <;> omega
              have h1 : p ^ k ∣ B₀_nat :=
                dvd_trans (Nat.pow_dvd_pow p hkle) pow_padicValNat_dvd
              have h2 : ((p ^ k : ℕ) : ℤ) ∣ (B₀_nat : ℤ) := Int.ofNat_dvd.mpr h1
              simpa [B₀, Nat.cast_pow] using h2
            have hk_dvd_C : ((p : ℤ) ^ k) ∣ C₀ := by
              by_cases hC0z : C₀ = 0
              · rw [hC0z]; exact dvd_zero _
              · have hkle : k ≤ padicValNat p C₀.natAbs := by dsimp [k]; split_ifs <;> omega
                have h1 : p ^ k ∣ C₀.natAbs :=
                  dvd_trans (Nat.pow_dvd_pow p hkle) pow_padicValNat_dvd
                have h2 : ((p ^ k : ℕ) : ℤ) ∣ (C₀.natAbs : ℤ) := Int.ofNat_dvd.mpr h1
                rw [Nat.cast_pow] at h2
                exact dvd_trans h2 (Int.natAbs_dvd.mpr (dvd_refl C₀))
            let A : ℤ := A₀ / ((p : ℤ) ^ k)
            let B : ℤ := B₀ / ((p : ℤ) ^ k)
            let C : ℤ := C₀ / ((p : ℤ) ^ k)
            have hA_eq : A₀ = ((p : ℤ) ^ k) * A := (Int.mul_ediv_cancel' hk_dvd_A).symm
            have hB_eq : B₀ = ((p : ℤ) ^ k) * B := (Int.mul_ediv_cancel' hk_dvd_B).symm
            have hC_eq : C₀ = ((p : ℤ) ^ k) * C := (Int.mul_ediv_cancel' hk_dvd_C).symm
            have hpk_pos : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (Nat.cast_pos.mpr hp.out.pos) k
            have hB_pos : 0 < B := by
              have hB₀_pos : 0 < B₀ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB₀_ne)
              rw [hB_eq] at hB₀_pos
              exact (mul_pos_iff_of_pos_left hpk_pos).mp hB₀_pos
            have hBq_ne : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hB_pos)
            have hℓ_AB : ℓ = -(A : ℚ) / (B : ℚ) := by
              have hpkq_ne : ((p : ℚ) ^ k) ≠ 0 :=
                pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
              have hdl : (ℓ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ℓ.pos.ne'
              have hdd : (d.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.pos.ne'
              have hAq : (A₀ : ℚ) = ((p : ℚ) ^ k) * (A : ℚ) := by exact_mod_cast hA_eq
              have hBq : (B₀ : ℚ) = ((p : ℚ) ^ k) * (B : ℚ) := by exact_mod_cast hB_eq
              conv_lhs => rw [← ℓ.num_div_den]
              rw [div_eq_div_iff hdl hBq_ne]
              apply mul_left_cancel₀ (mul_ne_zero hpkq_ne hdd)
              calc ((p : ℚ) ^ k * (d.den : ℚ)) * ((ℓ.num : ℚ) * (B : ℚ))
                  = (ℓ.num : ℚ) * (d.den : ℚ) * ((p : ℚ) ^ k * (B : ℚ)) := by ring
                _ = -(A₀ : ℚ) * (B₀ : ℚ) := by
                      rw [← hBq]; dsimp [A₀, B₀, B₀_nat]; push_cast; ring
                _ = -(((p : ℚ) ^ k) * (A : ℚ)) * (((p : ℚ) ^ k) * (B : ℚ)) * 1 := by
                      rw [hAq, hBq]; ring
                _ = ((p : ℚ) ^ k * (d.den : ℚ)) * (-(A : ℚ) * (ℓ.den : ℚ)) := by
                      rw [← hBq]; dsimp [B₀, B₀_nat]; push_cast; ring
            have hd_CB : d = -(C : ℚ) / (B : ℚ) := by
              have hpkq_ne : ((p : ℚ) ^ k) ≠ 0 :=
                pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
              have hdl : (ℓ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ℓ.pos.ne'
              have hdd : (d.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.pos.ne'
              have hCq : (C₀ : ℚ) = ((p : ℚ) ^ k) * (C : ℚ) := by exact_mod_cast hC_eq
              have hBq : (B₀ : ℚ) = ((p : ℚ) ^ k) * (B : ℚ) := by exact_mod_cast hB_eq
              conv_lhs => rw [← d.num_div_den]
              rw [div_eq_div_iff hdd hBq_ne]
              apply mul_left_cancel₀ (mul_ne_zero hpkq_ne hdl)
              calc ((p : ℚ) ^ k * (ℓ.den : ℚ)) * ((d.num : ℚ) * (B : ℚ))
                  = (d.num : ℚ) * (ℓ.den : ℚ) * ((p : ℚ) ^ k * (B : ℚ)) := by ring
                _ = -(C₀ : ℚ) * (B₀ : ℚ) := by
                      rw [← hBq]; dsimp [C₀, B₀, B₀_nat]; push_cast; ring
                _ = ((p : ℚ) ^ k * (ℓ.den : ℚ)) * (-(C : ℚ) * (d.den : ℚ)) := by
                      rw [hCq]; dsimp [B₀, B₀_nat]; push_cast; ring
            have hABC_prim : (A : ZMod p) ≠ 0 ∨ (B : ZMod p) ≠ 0 ∨ (C : ZMod p) ≠ 0 := by
              by_contra hall0
              push_neg at hall0
              rcases hall0 with ⟨hAz, hBz, hCz⟩
              rcases (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp hAz with ⟨qA, hqA⟩
              rcases (ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp hBz with ⟨qB, hqB⟩
              rcases (ZMod.intCast_zmod_eq_zero_iff_dvd C p).mp hCz with ⟨qC, hqC⟩
              have hB_succ : p ^ (k + 1) ∣ B₀_nat := by
                have hint : (((p ^ (k + 1) : ℕ) : ℤ)) ∣ B₀ := by
                  rw [Nat.cast_pow, hB_eq, hqB, pow_succ]; exact ⟨qB, by ring⟩
                exact Int.ofNat_dvd.mp hint
              have hk_lt_B : k + 1 ≤ kB := (padicValNat_dvd_iff_le hB₀_ne).mp hB_succ
              by_cases hA0 : A₀ = 0
              · by_cases hC0z : C₀ = 0
                · have hkeq : k = kB := by dsimp [k]; rw [if_pos hA0, if_pos hC0z]
                  omega
                · have hC_succ : p ^ (k + 1) ∣ C₀.natAbs := by
                    have hint : (((p ^ (k + 1) : ℕ) : ℤ)) ∣ C₀ := by
                      rw [Nat.cast_pow, hC_eq, hqC, pow_succ]; exact ⟨qC, by ring⟩
                    exact Int.ofNat_dvd_left.mp hint
                  have hk_lt_C : k + 1 ≤ padicValNat p C₀.natAbs :=
                    (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hC0z)).mp hC_succ
                  have hkeq : k = min kB (padicValNat p C₀.natAbs) := by
                    dsimp [k]; rw [if_pos hA0, if_neg hC0z]
                  omega
              · have hA_succ : p ^ (k + 1) ∣ A₀.natAbs := by
                  have hint : (((p ^ (k + 1) : ℕ) : ℤ)) ∣ A₀ := by
                    rw [Nat.cast_pow, hA_eq, hqA, pow_succ]; exact ⟨qA, by ring⟩
                  exact Int.ofNat_dvd_left.mp hint
                have hk_lt_A : k + 1 ≤ padicValNat p A₀.natAbs :=
                  (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hA0)).mp hA_succ
                by_cases hC0z : C₀ = 0
                · have hkeq : k = min (padicValNat p A₀.natAbs) kB := by
                    dsimp [k]; rw [if_neg hA0, if_pos hC0z]
                  omega
                · have hC_succ : p ^ (k + 1) ∣ C₀.natAbs := by
                    have hint : (((p ^ (k + 1) : ℕ) : ℤ)) ∣ C₀ := by
                      rw [Nat.cast_pow, hC_eq, hqC, pow_succ]; exact ⟨qC, by ring⟩
                    exact Int.ofNat_dvd_left.mp hint
                  have hk_lt_C : k + 1 ≤ padicValNat p C₀.natAbs :=
                    (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hC0z)).mp hC_succ
                  have hkeq : k = min (padicValNat p A₀.natAbs) (min kB (padicValNat p C₀.natAbs)) := by
                    dsimp [k]; rw [if_neg hA0, if_neg hC0z]
                  omega
            let T₁ := modPrimeProjTriple p (.some h₁)
            let T₂ := modPrimeProjTriple p (.some h₂)
            let T₃ := modPrimeProjTriple p (.some h₃)
            rcases modPrimeProjTriple_props W p hΔ h₁ with ⟨hZ1_pos, hx1_eq, hy1_eq, _, hZ1_0, _⟩
            rcases modPrimeProjTriple_props W p hΔ h₂ with ⟨hZ2_pos, hx2_eq, hy2_eq, _, hZ2_0, _⟩
            rcases modPrimeProjTriple_props W p hΔ h₃ with ⟨hZ3_pos, hx3_eq, hy3_eq, _, hZ3_0, _⟩
            have hcol_int : ∀ {x y : ℚ} {X Y Z : ℤ},
                0 < Z → x = (X : ℚ) / (Z : ℚ) → y = (Y : ℚ) / (Z : ℚ) → y = ℓ * x + d →
                A * X + B * Y + C * Z = 0 := by
              intro x y X Y Z hZp hxe hye hyl
              have hZq : (Z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hZp)
              rw [hxe, hye, hℓ_AB, hd_CB] at hyl
              have hq : ((A * X + B * Y + C * Z : ℤ) : ℚ) = 0 := by
                push_cast
                have hm := congr_arg (fun t : ℚ => t * ((B : ℚ) * (Z : ℚ))) hyl
                dsimp only at hm
                field_simp [hBq_ne, hZq] at hm
                linarith
              exact_mod_cast hq
            have hL1 : A * T₁.1 + B * T₁.2.1 + C * T₁.2.2 = 0 := hcol_int hZ1_pos hx1_eq hy1_eq hline1
            have hL2 : A * T₂.1 + B * T₂.2.1 + C * T₂.2.2 = 0 := hcol_int hZ2_pos hx2_eq hy2_eq hline2
            have hL3 : A * T₃.1 + B * T₃.2.1 + C * T₃.2.2 = 0 := hcol_int hZ3_pos hx3_eq hy3_eq hline3
            by_cases hB_mod : (B : ZMod p) ≠ 0
            · exact weierstrassGoodReductionFun_case_nonvertical W p hΔ h₁ h₂ h₃
                hline1 hline2 hline3 hC2 hC1 hB_pos hℓ_AB hd_CB hL1 hL2 hL3 hB_mod
            · push_neg at hB_mod
              by_cases hA_mod : (A : ZMod p) ≠ 0
              · exact weierstrassGoodReductionFun_case_vertical W p hΔ h₁ h₂ h₃
                  rfl heval hB_pos hℓ_AB hd_CB hL1 hL2 hL3 hB_mod hA_mod
              · push_neg at hA_mod
                have hC_mod : (C : ZMod p) ≠ 0 := by
                  rcases hABC_prim with hA | hB | hC
                  · exact absurd hA_mod hA
                  · exact absurd hB_mod hB
                  · exact hC
                have hZ_zero : ∀ {X Y Z : ℤ}, A * X + B * Y + C * Z = 0 → (Z : ZMod p) = 0 := by
                  intro X Y Z hLeq
                  have hm := congr_arg (Int.cast : ℤ → ZMod p) hLeq
                  simp only [Int.cast_add, Int.cast_mul, Int.cast_zero, hA_mod, hB_mod,
                    zero_mul, add_zero, zero_add] at hm
                  exact (mul_eq_zero.mp hm).resolve_left hC_mod
                rw [(hZ1_0 (hZ_zero hL1)).2, (hZ2_0 (hZ_zero hL2)).2, (hZ3_0 (hZ_zero hL3)).2,
                  add_zero, add_zero]

/-- **General Good-Prime Rational-to-`𝔽_p` Elliptic Reduction Homomorphism `E(ℚ) →+ E(𝔽_p)`**:
For any integral Weierstrass curve `W : WeierstrassCurve ℤ` and any prime `p` of good reduction
(`(W.map (Int.castRingHom (ZMod p))).Δ ≠ 0`), modular reduction defines an exact `AddMonoidHom`
from `(W.map (Int.castRingHom ℚ)).toAffine.Point` to `(W.map (Int.castRingHom (ZMod p))).toAffine.Point`. -/
def weierstrassGoodReductionHom (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0) :
    (W.map (Int.castRingHom ℚ)).toAffine.Point →+
      (W.map (Int.castRingHom (ZMod p))).toAffine.Point where
  toFun := weierstrassGoodReductionFun W p hΔ
  map_zero' := rfl
  map_add' := weierstrassGoodReductionFun_add W p hΔ

/-- Explicit reduction of any integral affine point `((x₀ : ℚ), (y₀ : ℚ))` modulo a good prime `p`. -/
lemma weierstrassGoodReductionHom_some_int (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0) (x₀ y₀ : ℤ)
    (hQ : (W.map (Int.castRingHom ℚ)).toAffine.Nonsingular (x₀ : ℚ) (y₀ : ℚ))
    (hFp : (W.map (Int.castRingHom (ZMod p))).toAffine.Nonsingular (x₀ : ZMod p) (y₀ : ZMod p)) :
    weierstrassGoodReductionHom W p hΔ (.some hQ) = .some hFp := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hnd : ¬ (p ∣ ((x₀ : ℚ)).den) := by
    rw [Rat.den_intCast]
    exact hp.out.not_dvd_one
  change weierstrassGoodReductionFun W p hΔ (.some hQ) = .some hFp
  simp only [weierstrassGoodReductionFun, dif_pos hnd, ratModNat_intCast]

/-!
## 3. Elliptic Formal-Group Additive Law, Torsion Injectivity, & Buium Differential Characters
-/

/-- Local `p`-adic congruence relation `q₁ - q₂ ∈ p^k ℤ_(p)` on `ℚ`. -/
def ratPadicMem (p k : ℕ) (q : ℚ) : Prop :=
  ¬ (p ∣ q.den) ∧ ((p : ℤ) ^ k) ∣ q.num

lemma ratPadicMem_zero {p : ℕ} (hp : Nat.Prime p) (k : ℕ) : ratPadicMem p k 0 :=
  ⟨hp.not_dvd_one, dvd_zero _⟩

lemma ratPadicMem_mono {p k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {q : ℚ} (hq : ratPadicMem p k₂ q) :
    ratPadicMem p k₁ q :=
  ⟨hq.1, dvd_trans (pow_dvd_pow (p : ℤ) hle) hq.2⟩

lemma ratPadicMem_intCast {p : ℕ} (hp : Nat.Prime p) (n : ℤ) : ratPadicMem p 0 (n : ℚ) :=
  ⟨by rw [Rat.den_intCast]; exact hp.not_dvd_one, by simp⟩

lemma ratPadicMem_neg {p k : ℕ} {q : ℚ} (hq : ratPadicMem p k q) : ratPadicMem p k (-q) := by
  refine ⟨by rw [Rat.neg_den]; exact hq.1, ?_⟩
  rw [Rat.neg_num]
  exact dvd_neg.mpr hq.2

lemma ratPadicMem_add {p k : ℕ} (hp : Nat.Prime p) {q₁ q₂ : ℚ}
    (h₁ : ratPadicMem p k q₁) (h₂ : ratPadicMem p k q₂) :
    ratPadicMem p k (q₁ + q₂) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hc1 : Nat.Coprime q₁.den p := (coprime_prime_iff_not_dvd hp).mpr h₁.1
  have hc2 : Nat.Coprime q₂.den p := (coprime_prime_iff_not_dvd hp).mpr h₂.1
  have hc_sum : Nat.Coprime (q₁ + q₂).den p := (ratModNat_add hc1 hc2).1
  refine ⟨(coprime_prime_iff_not_dvd hp).mp hc_sum, ?_⟩
  have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.pos.ne'
  have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.pos.ne'
  have hds : ((q₁ + q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ + q₂).pos.ne'
  have hcross_q :
      ((q₁ + q₂).num : ℚ) * ((q₁.den : ℚ) * (q₂.den : ℚ)) =
      ((q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ) : ℤ) : ℚ) * ((q₁ + q₂).den : ℚ) := by
    have hq : ((q₁ + q₂).num : ℚ) / ((q₁ + q₂).den : ℚ) =
        ((q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ) : ℤ) : ℚ) /
          ((q₁.den : ℚ) * (q₂.den : ℚ)) := by
      rw [(q₁ + q₂).num_div_den]
      have hq1_eq : q₁ = (q₁.num : ℚ) / (q₁.den : ℚ) := q₁.num_div_den.symm
      have hq2_eq : q₂ = (q₂.num : ℚ) / (q₂.den : ℚ) := q₂.num_div_den.symm
      conv_lhs => rw [hq1_eq, hq2_eq]
      rw [div_add_div _ _ hd1 hd2]
      push_cast
      ring
    exact (div_eq_div_iff hds (mul_ne_zero hd1 hd2)).mp hq
  have hcross : (q₁ + q₂).num * ((q₁.den * q₂.den : ℕ) : ℤ) =
      (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)) * ((q₁ + q₂).den : ℤ) := by
    exact_mod_cast hcross_q
  have hdvd_rhs : ((p : ℤ) ^ k) ∣
      (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)) * ((q₁ + q₂).den : ℤ) :=
    dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left h₁.2 _) (dvd_mul_of_dvd_left h₂.2 _)) _
  rw [← hcross] at hdvd_rhs
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hcop_pk : IsCoprime ((p : ℤ) ^ k) ((q₁.den * q₂.den : ℕ) : ℤ) := by
      exact Nat.Coprime.isCoprime ((hc1.mul_left hc2).pow_right k).symm
    exact hcop_pk.dvd_of_dvd_mul_right hdvd_rhs

lemma ratPadicMem_sub {p k : ℕ} (hp : Nat.Prime p) {q₁ q₂ : ℚ}
    (h₁ : ratPadicMem p k q₁) (h₂ : ratPadicMem p k q₂) :
    ratPadicMem p k (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact ratPadicMem_add hp h₁ (ratPadicMem_neg h₂)

lemma ratPadicMem_mul {p k₁ k₂ : ℕ} (hp : Nat.Prime p) {q₁ q₂ : ℚ}
    (h₁ : ratPadicMem p k₁ q₁) (h₂ : ratPadicMem p k₂ q₂) :
    ratPadicMem p (k₁ + k₂) (q₁ * q₂) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hc1 : Nat.Coprime q₁.den p := (coprime_prime_iff_not_dvd hp).mpr h₁.1
  have hc2 : Nat.Coprime q₂.den p := (coprime_prime_iff_not_dvd hp).mpr h₂.1
  have hc_mul : Nat.Coprime (q₁ * q₂).den p := (ratModNat_mul hc1 hc2).1
  refine ⟨(coprime_prime_iff_not_dvd hp).mp hc_mul, ?_⟩
  have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.pos.ne'
  have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.pos.ne'
  have hdm : ((q₁ * q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ * q₂).pos.ne'
  have hcross_q :
      ((q₁ * q₂).num : ℚ) * ((q₁.den : ℚ) * (q₂.den : ℚ)) =
      ((q₁.num * q₂.num : ℤ) : ℚ) * ((q₁ * q₂).den : ℚ) := by
    have hq : ((q₁ * q₂).num : ℚ) / ((q₁ * q₂).den : ℚ) =
        ((q₁.num * q₂.num : ℤ) : ℚ) / ((q₁.den : ℚ) * (q₂.den : ℚ)) := by
      rw [(q₁ * q₂).num_div_den]
      have hq1_eq : q₁ = (q₁.num : ℚ) / (q₁.den : ℚ) := q₁.num_div_den.symm
      have hq2_eq : q₂ = (q₂.num : ℚ) / (q₂.den : ℚ) := q₂.num_div_den.symm
      conv_lhs => rw [hq1_eq, hq2_eq]
      rw [div_mul_div_comm]
      push_cast
      ring
    exact (div_eq_div_iff hdm (mul_ne_zero hd1 hd2)).mp hq
  have hcross : (q₁ * q₂).num * ((q₁.den * q₂.den : ℕ) : ℤ) =
      (q₁.num * q₂.num) * ((q₁ * q₂).den : ℤ) := by
    exact_mod_cast hcross_q
  have hdvd_rhs : ((p : ℤ) ^ (k₁ + k₂)) ∣ (q₁.num * q₂.num) * ((q₁ * q₂).den : ℤ) := by
    rw [pow_add]
    exact dvd_mul_of_dvd_left (mul_dvd_mul h₁.2 h₂.2) _
  rw [← hcross] at hdvd_rhs
  rcases eq_or_ne (k₁ + k₂) 0 with h0 | hk0
  · rw [h0]; simp
  · have hcop_pk : IsCoprime ((p : ℤ) ^ (k₁ + k₂)) ((q₁.den * q₂.den : ℕ) : ℤ) :=
      Nat.Coprime.isCoprime ((hc1.mul_left hc2).pow_right (k₁ + k₂)).symm
    exact hcop_pk.dvd_of_dvd_mul_right hdvd_rhs

lemma ratPadicMem_inv_one_add {p : ℕ} (hp : Nat.Prime p) {q : ℚ} (hq : ratPadicMem p 1 q) :
    1 + q ≠ 0 ∧ ratPadicMem p 0 ((1 + q)⁻¹) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hu_num_nd : ¬ ((p : ℤ) ∣ (1 + q).num) := by
    have h1q : 1 + q = (((q.den : ℤ) + q.num : ℤ) : ℚ) / ((q.den : ℕ) : ℚ) := by
      have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
      conv_lhs => rw [hq_eq]
      rw [one_add_div (Nat.cast_ne_zero.mpr q.pos.ne')]
      push_cast
      rfl
    have hcross_q : ((1 + q).num : ℚ) * (q.den : ℚ) =
        (((q.den : ℤ) + q.num : ℤ) : ℚ) * ((1 + q).den : ℚ) := by
      have hq : ((1 + q).num : ℚ) / ((1 + q).den : ℚ) =
          (((q.den : ℤ) + q.num : ℤ) : ℚ) / ((q.den : ℕ) : ℚ) := by
        rw [(1 + q).num_div_den, h1q]
      exact (div_eq_div_iff (Nat.cast_ne_zero.mpr (1 + q).pos.ne')
        (Nat.cast_ne_zero.mpr q.pos.ne')).mp hq
    have hcross : (1 + q).num * (q.den : ℤ) = ((q.den : ℤ) + q.num) * ((1 + q).den : ℤ) := by
      exact_mod_cast hcross_q
    have h1q_mem : ratPadicMem p 0 (1 + q) :=
      ratPadicMem_add hp (ratPadicMem_intCast hp 1) (ratPadicMem_mono (by omega) hq)
    intro hdvd_num
    have hdvd_lhs : (p : ℤ) ∣ ((q.den : ℤ) + q.num) * ((1 + q).den : ℤ) := by
      rw [← hcross]
      exact dvd_mul_of_dvd_left hdvd_num _
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_mul.mp hdvd_lhs with hd_sum | hd_den
    · have hp_qnum : (p : ℤ) ∣ q.num := by simpa using hq.2
      have hp_qden : (p : ℤ) ∣ (q.den : ℤ) := (dvd_add_left hp_qnum).mp hd_sum
      exact hq.1 (Int.ofNat_dvd.mp hp_qden)
    · exact h1q_mem.1 (Int.ofNat_dvd.mp hd_den)
  have h1q_ne0 : 1 + q ≠ 0 := by
    intro h0
    apply hu_num_nd
    rw [h0, Rat.zero_num]
    exact dvd_zero _
  refine ⟨h1q_ne0, ?_, by simp⟩
  have hnum_ne : (1 + q).num ≠ 0 := Rat.num_ne_zero.mpr h1q_ne0
  have hb0 : (1 + q).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum_ne
  have hbcop : Nat.Coprime (1 + q).num.natAbs p := by
    rw [coprime_prime_iff_not_dvd hp]
    intro hdvd
    exact hu_num_nd (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hdvd))
  have h1q_div : 1 + q = ((1 + q).num : ℚ) / ((1 + q).den : ℚ) := (1 + q).num_div_den.symm
  rcases Int.natAbs_eq (1 + q).num with hpos | hneg
  · have hinv_eq : (1 + q)⁻¹ = (((1 + q).den : ℤ) : ℚ) / (((1 + q).num.natAbs : ℕ) : ℚ) := by
      conv_lhs => rw [h1q_div, inv_div, hpos, Int.cast_natCast]
      rw [Int.cast_natCast]
    rw [hinv_eq]
    exact (coprime_prime_iff_not_dvd hp).mp
      (ratModNat_divInt_nat ((1 + q).den : ℤ) hb0 hbcop).1
  · have hinv_eq : (1 + q)⁻¹ = ((-((1 + q).den : ℤ) : ℤ) : ℚ) / (((1 + q).num.natAbs : ℕ) : ℚ) := by
      conv_lhs => rw [h1q_div, inv_div, hneg, Int.cast_neg, Int.cast_natCast, div_neg, ← neg_div]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [hinv_eq]
    exact (coprime_prime_iff_not_dvd hp).mp
      (ratModNat_divInt_nat (-((1 + q).den : ℤ)) hb0 hbcop).1

lemma ratPadicMem_of_eq_mul_pow_div {p k : ℕ} (hp : Nat.Prime p) {q : ℚ}
    (a : ℤ) {b : ℕ} (hb0 : b ≠ 0) (hb_nd : ¬ (p ∣ b))
    (hq : q = (((p : ℤ) ^ k * a : ℤ) : ℚ) / ((b : ℕ) : ℚ)) :
    ratPadicMem p k q ∧ (¬ ((p : ℤ) ∣ a) → q ≠ 0 ∧ padicValNat p q.num.natAbs = k) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hbcop : Nat.Coprime b p := (coprime_prime_iff_not_dvd hp).mpr hb_nd
  have hden_cop : Nat.Coprime q.den p := by
    rw [hq]
    exact (ratModNat_divInt_nat ((p : ℤ) ^ k * a) hb0 hbcop).1
  have hden_nd : ¬ (p ∣ q.den) := (coprime_prime_iff_not_dvd hp).mp hden_cop
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hcross : q.num * (b : ℤ) = ((p : ℤ) ^ k * a) * (q.den : ℤ) := by
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (((p : ℤ) ^ k * a : ℤ) : ℚ) / ((b : ℕ) : ℚ) := by
      rw [q.num_div_den, hq]
    have hcq := (div_eq_div_iff hqd_ne hbq).mp hq_eq
    exact_mod_cast hcq
  have hdvd_num : ((p : ℤ) ^ k) ∣ q.num := by
    have hdvd_rhs : ((p : ℤ) ^ k) ∣ q.num * (b : ℤ) := ⟨a * (q.den : ℤ), by rw [hcross]; ring⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hcop_pk : IsCoprime ((p : ℤ) ^ k) (b : ℤ) :=
        Nat.Coprime.isCoprime (hbcop.pow_right k).symm
      exact hcop_pk.dvd_of_dvd_mul_right hdvd_rhs
  refine ⟨⟨hden_nd, hdvd_num⟩, ?_⟩
  intro ha_nd
  have ha_ne0 : a ≠ 0 := fun h0 => ha_nd (by rw [h0]; exact dvd_zero _)
  have hpk_ne : ((p : ℤ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hq_ne0 : q ≠ 0 := by
    rw [hq]
    exact div_ne_zero (Int.cast_ne_zero.mpr (mul_ne_zero hpk_ne ha_ne0)) hbq
  have hnum_ne0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq_ne0)
  have hkle : k ≤ padicValNat p q.num.natAbs := by
    rw [← padicValNat_dvd_iff_le hnum_ne0]
    have h1 : (((p ^ k : ℕ) : ℤ)) ∣ q.num := by simpa [Nat.cast_pow] using hdvd_num
    exact Int.ofNat_dvd_left.mp h1
  have hnot_succ : ¬ (k + 1 ≤ padicValNat p q.num.natAbs) := by
    intro hsucc
    have h1 : p ^ (k + 1) ∣ q.num.natAbs :=
      (padicValNat_dvd_iff_le hnum_ne0).mpr hsucc
    have h2 : ((p : ℤ) ^ (k + 1)) ∣ q.num := by
      have h2' : (((p ^ (k + 1) : ℕ) : ℤ)) ∣ (q.num.natAbs : ℤ) := Int.ofNat_dvd.mpr h1
      rw [Nat.cast_pow] at h2'
      exact dvd_trans h2' (Int.natAbs_dvd.mpr (dvd_refl q.num))
    rcases h2 with ⟨c, hc⟩
    have hcancel : (p : ℤ) * (c * (b : ℤ)) = a * (q.den : ℤ) := by
      apply mul_left_cancel₀ hpk_ne
      calc (p : ℤ) ^ k * ((p : ℤ) * (c * (b : ℤ)))
          = ((p : ℤ) ^ (k + 1) * c) * (b : ℤ) := by rw [pow_succ]; ring
        _ = q.num * (b : ℤ) := by rw [← hc]
        _ = (p : ℤ) ^ k * (a * (q.den : ℤ)) := by rw [hcross]; ring
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hd_prod : (p : ℤ) ∣ a * (q.den : ℤ) := ⟨c * (b : ℤ), hcancel.symm⟩
    rcases hp_int.dvd_mul.mp hd_prod with hda | hdden
    · exact ha_nd hda
    · exact hden_nd (Int.ofNat_dvd.mp hdden)
  exact ⟨hq_ne0, by omega⟩

lemma ratPadicMem_div_prime {p k : ℕ} (hp : Nat.Prime p) {q : ℚ}
    (hq : ratPadicMem p (k + 1) q) :
    ratPadicMem p k (q / (p : ℚ)) := by
  rcases hq.2 with ⟨c, hc⟩
  have hdiv : q / (p : ℚ) = (((p : ℤ) ^ k * c : ℤ) : ℚ) / ((q.den : ℕ) : ℚ) := by
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    conv_lhs => rw [hq_eq]
    rw [hc, pow_succ, div_div]
    push_cast
    field_simp [hpq, hqd]
  exact (ratPadicMem_of_eq_mul_pow_div hp c q.pos.ne' hq.1 hdiv).1

/-- Local formal-group parameter `z(P) = -x / y` (`0` at `O`) on `W.Point`. -/
def formalGroupParam {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} : W.Point → F
  | 0 => 0
  | .some (x := x) (y := y) _ => -x / y

@[simp] lemma formalGroupParam_zero {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} :
    formalGroupParam (0 : W.Point) = 0 := rfl

private lemma int_eq_sign_mul_natAbs (n : ℤ) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ n = s * (n.natAbs : ℤ) := by
  rcases Int.natAbs_eq n with hpos | hneg
  · exact ⟨1, Or.inl rfl, by simpa using hpos⟩
  · refine ⟨-1, Or.inr rfl, ?_⟩
    conv_lhs => rw [hneg]
    ring

lemma formalGroupParam_mem_of_ker (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0)
    (P : (W.map (Int.castRingHom ℚ)).toAffine.Point)
    (hker : weierstrassGoodReductionHom W p hΔ P = 0) :
    ratPadicMem p 1 (formalGroupParam P) := by
  cases P with
  | zero =>
      exact ratPadicMem_zero hp.out 1
  | @some x y hP =>
      have hp_dvd_x : p ∣ x.den := by
        by_contra hnd
        change weierstrassGoodReductionFun W p hΔ (.some hP) = 0 at hker
        simp only [weierstrassGoodReductionFun, dif_pos hnd] at hker
        cases hker
      rcases weierstrass_rat_denom_padicVal_balance W hp.out hP.1 with ⟨_, hu_eq, hv_eq, hdvd_iff⟩
      let e := padicValNat p y.den - padicValNat p x.den
      change padicValNat p x.den = 2 * e at hu_eq
      change padicValNat p y.den = 3 * e at hv_eq
      have he_pos : 1 ≤ e := by
        have hu_pos : 1 ≤ padicValNat p x.den := by
          rw [← padicValNat_dvd_iff_le x.pos.ne', pow_one]
          exact hp_dvd_x
        omega
      rcases nat_eq_prime_pow_mul_not_dvd hp.out x.pos.ne' with ⟨dx, hdx_eq, hdx0, hdx_nd⟩
      rcases nat_eq_prime_pow_mul_not_dvd hp.out y.pos.ne' with ⟨dy, hdy_eq, hdy0, hdy_nd⟩
      rw [hu_eq] at hdx_eq
      rw [hv_eq] at hdy_eq
      have hp_dvd_y : p ∣ y.den := hdvd_iff.mp hp_dvd_x
      have hy_num_nd : ¬ ((p : ℤ) ∣ y.num) := prime_not_dvd_rat_num_of_dvd_den hp.out hp_dvd_y
      have hy_num_ne0 : y.num ≠ 0 := fun h0 => hy_num_nd (by rw [h0]; exact dvd_zero _)
      rcases int_eq_sign_mul_natAbs y.num with ⟨sy, hsy_or, hsy_eq⟩
      have hb0 : y.num.natAbs * dx ≠ 0 :=
        Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr hy_num_ne0) hdx0
      have hb_nd : ¬ (p ∣ y.num.natAbs * dx) := by
        intro hdvd
        rcases hp.out.dvd_mul.mp hdvd with h1 | h2
        · exact hy_num_nd (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h1))
        · exact hdx_nd h2
      have hz_eq : formalGroupParam (WeierstrassCurve.Affine.Point.some hP) =
          (((p : ℤ) ^ e * (-sy * x.num * (dy : ℤ)) : ℤ) : ℚ) /
            (((y.num.natAbs * dx : ℕ)) : ℚ) := by
        dsimp [formalGroupParam]
        let yn : ℕ := y.num.natAbs
        change -x / y = (((p : ℤ) ^ e * (-sy * x.num * (dy : ℤ)) : ℤ) : ℚ) / (((yn * dx : ℕ)) : ℚ)
        have hx_div : x = (x.num : ℚ) / ((p ^ (2 * e) * dx : ℕ) : ℚ) := by
          rw [← hdx_eq, x.num_div_den]
        have hy_div : y = ((sy * (yn : ℤ) : ℤ) : ℚ) / ((p ^ (3 * e) * dy : ℕ) : ℚ) := by
          dsimp [yn]; rw [← hsy_eq, ← hdy_eq, y.num_div_den]
        have hynq : (yn : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hy_num_ne0)
        clear_value yn
        conv_lhs => rw [hx_div, hy_div]
        have hpe_ne : (p : ℚ) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        have hpe2_ne : (p : ℚ) ^ (2 * e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        have hpe3 : (p : ℚ) ^ (3 * e) = (p : ℚ) ^ e * (p : ℚ) ^ (2 * e) := by
          rw [← pow_add]; congr 1; omega
        have hdxq : (dx : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdx0
        have hdyq : (dy : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdy0
        have hsyq : (sy : ℚ) ≠ 0 := by rcases hsy_or with rfl | rfl <;> norm_num
        push_cast
        rw [hpe3]
        field_simp [hpe_ne, hpe2_ne, hdxq, hdyq, hynq, hsyq]
        rcases hsy_or with rfl | rfl <;> { push_cast; ring }
      have hmem_e := (ratPadicMem_of_eq_mul_pow_div hp.out (-sy * x.num * (dy : ℤ)) hb0 hb_nd hz_eq).1
      exact ratPadicMem_mono he_pos hmem_e

private lemma formalGroupParam_some_ker_details (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0)
    {x y : ℚ} (hP : (W.map (Int.castRingHom ℚ)).toAffine.Nonsingular x y)
    (hker : weierstrassGoodReductionHom W p hΔ (.some hP) = 0) :
    let e := padicValNat p y.den - padicValNat p x.den
    1 ≤ e ∧
    padicValNat p x.den = 2 * e ∧
    padicValNat p y.den = 3 * e ∧
    x ≠ 0 ∧ y ≠ 0 ∧
    formalGroupParam (WeierstrassCurve.Affine.Point.some hP) ≠ 0 ∧
    padicValNat p (formalGroupParam (WeierstrassCurve.Affine.Point.some hP)).num.natAbs = e ∧
    ratPadicMem p e (formalGroupParam (WeierstrassCurve.Affine.Point.some hP)) ∧
    ratPadicMem p (3 * e) (-1 / y) := by
  have hp_dvd_x : p ∣ x.den := by
    by_contra hnd
    change weierstrassGoodReductionFun W p hΔ (.some hP) = 0 at hker
    simp only [weierstrassGoodReductionFun, dif_pos hnd] at hker
    cases hker
  rcases weierstrass_rat_denom_padicVal_balance W hp.out hP.1 with ⟨_, hu_eq, hv_eq, hdvd_iff⟩
  let e := padicValNat p y.den - padicValNat p x.den
  change padicValNat p x.den = 2 * e at hu_eq
  change padicValNat p y.den = 3 * e at hv_eq
  have he_pos : 1 ≤ e := by
    have hu_pos : 1 ≤ padicValNat p x.den := by
      rw [← padicValNat_dvd_iff_le x.pos.ne', pow_one]
      exact hp_dvd_x
    omega
  rcases nat_eq_prime_pow_mul_not_dvd hp.out x.pos.ne' with ⟨dx, hdx_eq, hdx0, hdx_nd⟩
  rcases nat_eq_prime_pow_mul_not_dvd hp.out y.pos.ne' with ⟨dy, hdy_eq, hdy0, hdy_nd⟩
  rw [hu_eq] at hdx_eq
  rw [hv_eq] at hdy_eq
  have hp_dvd_y : p ∣ y.den := hdvd_iff.mp hp_dvd_x
  have hx_num_nd : ¬ ((p : ℤ) ∣ x.num) := prime_not_dvd_rat_num_of_dvd_den hp.out hp_dvd_x
  have hy_num_nd : ¬ ((p : ℤ) ∣ y.num) := prime_not_dvd_rat_num_of_dvd_den hp.out hp_dvd_y
  have hx_ne0 : x ≠ 0 := fun h0 => hx_num_nd (by rw [h0, Rat.zero_num]; exact dvd_zero _)
  have hy_ne0 : y ≠ 0 := fun h0 => hy_num_nd (by rw [h0, Rat.zero_num]; exact dvd_zero _)
  have hy_num_ne0 : y.num ≠ 0 := Rat.num_ne_zero.mpr hy_ne0
  rcases int_eq_sign_mul_natAbs y.num with ⟨sy, hsy_or, hsy_eq⟩
  have hb0 : y.num.natAbs * dx ≠ 0 :=
    Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr hy_num_ne0) hdx0
  have hb_nd : ¬ (p ∣ y.num.natAbs * dx) := by
    intro hdvd
    rcases hp.out.dvd_mul.mp hdvd with h1 | h2
    · exact hy_num_nd (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h1))
    · exact hdx_nd h2
  have hz_eq : formalGroupParam (WeierstrassCurve.Affine.Point.some hP) =
      (((p : ℤ) ^ e * (-sy * x.num * (dy : ℤ)) : ℤ) : ℚ) /
        (((y.num.natAbs * dx : ℕ)) : ℚ) := by
    dsimp [formalGroupParam]
    let yn : ℕ := y.num.natAbs
    change -x / y = (((p : ℤ) ^ e * (-sy * x.num * (dy : ℤ)) : ℤ) : ℚ) / (((yn * dx : ℕ)) : ℚ)
    have hx_div : x = (x.num : ℚ) / ((p ^ (2 * e) * dx : ℕ) : ℚ) := by
      rw [← hdx_eq, x.num_div_den]
    have hy_div : y = ((sy * (yn : ℤ) : ℤ) : ℚ) / ((p ^ (3 * e) * dy : ℕ) : ℚ) := by
      dsimp [yn]; rw [← hsy_eq, ← hdy_eq, y.num_div_den]
    have hynq : (yn : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hy_num_ne0)
    clear_value yn
    conv_lhs => rw [hx_div, hy_div]
    have hpe_ne : (p : ℚ) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hpe2_ne : (p : ℚ) ^ (2 * e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hpe3 : (p : ℚ) ^ (3 * e) = (p : ℚ) ^ e * (p : ℚ) ^ (2 * e) := by
      rw [← pow_add]; congr 1; omega
    have hdxq : (dx : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdx0
    have hdyq : (dy : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdy0
    have hsyq : (sy : ℚ) ≠ 0 := by rcases hsy_or with rfl | rfl <;> norm_num
    push_cast
    rw [hpe3]
    field_simp [hpe_ne, hpe2_ne, hdxq, hdyq, hynq, hsyq]
    rcases hsy_or with rfl | rfl <;> { push_cast; ring }
  have ha_nd : ¬ ((p : ℤ) ∣ (-sy * x.num * (dy : ℤ))) := by
    intro hdvd
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    rcases hp_int.dvd_mul.mp hdvd with h1 | h2
    · rcases hp_int.dvd_mul.mp h1 with hsy_d | hxn_d
      · rcases hsy_or with rfl | rfl
        · exact hp.out.not_dvd_one (Int.ofNat_dvd.mp (by simpa using hsy_d))
        · exact hp.out.not_dvd_one (Int.ofNat_dvd.mp (by simpa using dvd_neg.mp hsy_d))
      · exact hx_num_nd hxn_d
    · exact hdy_nd (Int.ofNat_dvd.mp h2)
  rcases ratPadicMem_of_eq_mul_pow_div hp.out (-sy * x.num * (dy : ℤ)) hb0 hb_nd hz_eq with
    ⟨hmem_z, hval_fn⟩
  rcases hval_fn ha_nd with ⟨hz_ne0, hz_val⟩
  have hw_eq : (-1 : ℚ) / y =
      (((p : ℤ) ^ (3 * e) * (-sy * (dy : ℤ)) : ℤ) : ℚ) /
        (((y.num.natAbs : ℕ)) : ℚ) := by
    let yn : ℕ := y.num.natAbs
    change (-1 : ℚ) / y = (((p : ℤ) ^ (3 * e) * (-sy * (dy : ℤ)) : ℤ) : ℚ) / ((yn : ℕ) : ℚ)
    have hy_div : y = ((sy * (yn : ℤ) : ℤ) : ℚ) / ((p ^ (3 * e) * dy : ℕ) : ℚ) := by
      dsimp [yn]; rw [← hsy_eq, ← hdy_eq, y.num_div_den]
    have hynq : (yn : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hy_num_ne0)
    clear_value yn
    conv_lhs => rw [hy_div]
    have hpe3_ne : (p : ℚ) ^ (3 * e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hdyq : (dy : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdy0
    have hsyq : (sy : ℚ) ≠ 0 := by rcases hsy_or with rfl | rfl <;> norm_num
    push_cast
    field_simp [hpe3_ne, hdyq, hynq, hsyq]
    rcases hsy_or with rfl | rfl <;> { push_cast; ring }
  have hy_nat_nd : ¬ (p ∣ y.num.natAbs) := fun hd =>
    hy_num_nd (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hd))
  have hmem_w := (ratPadicMem_of_eq_mul_pow_div hp.out (-sy * (dy : ℤ))
    (Int.natAbs_ne_zero.mpr hy_num_ne0) hy_nat_nd hw_eq).1
  exact ⟨he_pos, hu_eq, hv_eq, hx_ne0, hy_ne0, hz_ne0, hz_val, hmem_z, hmem_w⟩

private lemma padicValNat_quad_den {p : ℕ} (hp : Nat.Prime p) (c₁ c₀ : ℤ) {q : ℚ}
    (hdiv : p ∣ q.den) :
    padicValNat p (q ^ 2 + (c₁ : ℚ) * q - (c₀ : ℚ)).den = 2 * padicValNat p q.den := by
  haveI : Fact p.Prime := ⟨hp⟩
  let r := padicValNat p q.den
  have hr_pos : 1 ≤ r := by
    rw [← padicValNat_dvd_iff_le q.pos.ne', pow_one]
    exact hdiv
  rcases nat_eq_prime_pow_mul_not_dvd hp q.pos.ne' with ⟨dq, hdq_eq, hdq0, hdq_nd⟩
  change q.den = p ^ r * dq at hdq_eq
  have hq_num_nd : ¬ ((p : ℤ) ∣ q.num) := prime_not_dvd_rat_num_of_dvd_den hp hdiv
  let S : ℚ := q ^ 2 + (c₁ : ℚ) * q - (c₀ : ℚ)
  let N : ℤ := q.num ^ 2 + c₁ * q.num * (q.den : ℤ) - c₀ * (q.den : ℤ) ^ 2
  have hN_nd : ¬ ((p : ℤ) ∣ N) := by
    intro hdvd
    have hpd : (p : ℤ) ∣ (q.den : ℤ) := Int.ofNat_dvd.mpr hdiv
    have hrest : (p : ℤ) ∣ c₁ * q.num * (q.den : ℤ) - c₀ * (q.den : ℤ) ^ 2 := by
      refine dvd_sub (dvd_mul_of_dvd_right hpd _) ?_
      rw [sq, ← mul_assoc]
      exact dvd_mul_of_dvd_right hpd _
    have hq2 : (p : ℤ) ∣ q.num ^ 2 := by
      have hrew : q.num ^ 2 = N - (c₁ * q.num * (q.den : ℤ) - c₀ * (q.den : ℤ) ^ 2) := by
        dsimp [N]; ring
      rw [hrew]
      exact dvd_sub hdvd hrest
    exact hq_num_nd ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hq2)
  have hS_eq : S = (N : ℚ) / (((p ^ (2 * r) * dq ^ 2 : ℕ)) : ℚ) := by
    dsimp [S, N]
    have hq_div : q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
    have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    conv_lhs => rw [hq_div]
    have hden_sq : ((p ^ (2 * r) * dq ^ 2 : ℕ) : ℚ) = (q.den : ℚ) ^ 2 := by
      rw [hdq_eq]
      push_cast
      rw [mul_pow, ← pow_mul, mul_comm r 2]
    rw [hden_sq]
    push_cast
    field_simp [hqd_ne]
  have hN_ne0 : N ≠ 0 := fun h0 => hN_nd (by rw [h0]; exact dvd_zero _)
  have hS_ne0 : S ≠ 0 := by
    rw [hS_eq]
    exact div_ne_zero (Int.cast_ne_zero.mpr hN_ne0)
      (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero 2 hdq0)))
  have hcop_N_den : Nat.Coprime N.natAbs (p ^ (2 * r) * dq ^ 2) := by
    have hcop_p : Nat.Coprime N.natAbs (p ^ (2 * r)) := by
      refine ((coprime_prime_iff_not_dvd hp).mpr ?_).pow_right (2 * r)
      intro hd
      exact hN_nd (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hd))
    have hcop_dq : Nat.Coprime N.natAbs (dq ^ 2) := by
      -- Even simpler: `Nat.Coprime N.natAbs (q.den ^ 2)` holds directly from `Nat.Coprime q.num.natAbs q.den`!
      have hcop_base : Nat.Coprime N.natAbs q.den := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        obtain ⟨q_p, hqp_prime, hqp_dvd⟩ := Nat.exists_prime_and_dvd hne1
        have hqp_N : (q_p : ℤ) ∣ N :=
          Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (dvd_trans hqp_dvd (Nat.gcd_dvd_left _ _)))
        have hqp_d : (q_p : ℤ) ∣ (q.den : ℤ) :=
          Int.ofNat_dvd.mpr (dvd_trans hqp_dvd (Nat.gcd_dvd_right _ _))
        have hqp_q2 : (q_p : ℤ) ∣ q.num ^ 2 := by
          have hrew : q.num ^ 2 = N - (c₁ * q.num * (q.den : ℤ) - c₀ * (q.den : ℤ) ^ 2) := by
            dsimp [N]; ring
          rw [hrew]
          refine dvd_sub hqp_N (dvd_sub (dvd_mul_of_dvd_right hqp_d _) ?_)
          rw [sq, ← mul_assoc]; exact dvd_mul_of_dvd_right hqp_d _
        have hqp_qn : q_p ∣ q.num.natAbs :=
          Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr
            ((Nat.prime_iff_prime_int.mp hqp_prime).dvd_of_dvd_pow hqp_q2))
        have hqp_1 : q_p ∣ 1 := by
          rw [← q.reduced.gcd_eq_one]
          exact Nat.dvd_gcd hqp_qn (dvd_trans hqp_dvd (Nat.gcd_dvd_right _ _))
        exact hqp_prime.not_dvd_one hqp_1
      have hdvd_dq : dq ∣ q.den := ⟨p ^ r, by rw [hdq_eq, mul_comm]⟩
      exact (hcop_base.coprime_dvd_right hdvd_dq).pow_right 2
    exact hcop_p.mul_right hcop_dq
  -- Since `S = N / (p^(2r) * dq^2)` in lowest terms, `S.den = p^(2r) * dq^2`
  have hS_den_eq : S.den = p ^ (2 * r) * dq ^ 2 := by
    have hb_pos : 0 < p ^ (2 * r) * dq ^ 2 :=
      Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero))
        (Nat.pos_of_ne_zero (pow_ne_zero 2 hdq0))
    have hcross_q : (S.num : ℚ) * (((p ^ (2 * r) * dq ^ 2 : ℕ)) : ℚ) =
        (N : ℚ) * (S.den : ℚ) := by
      have h1 : (S.num : ℚ) / (S.den : ℚ) =
          (N : ℚ) / (((p ^ (2 * r) * dq ^ 2 : ℕ)) : ℚ) := by rw [S.num_div_den, hS_eq]
      exact (div_eq_div_iff (Nat.cast_ne_zero.mpr S.pos.ne')
        (Nat.cast_ne_zero.mpr (ne_of_gt hb_pos))).mp h1
    have hcross : S.num * ((p ^ (2 * r) * dq ^ 2 : ℕ) : ℤ) = N * (S.den : ℤ) := by
      exact_mod_cast hcross_q
    have hcross_nat : S.num.natAbs * (p ^ (2 * r) * dq ^ 2) = N.natAbs * S.den := by
      have hn := congr_arg Int.natAbs hcross
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hn
    have hd1 : S.den ∣ p ^ (2 * r) * dq ^ 2 :=
      S.reduced.symm.dvd_of_dvd_mul_left ⟨N.natAbs, by linarith⟩
    have hd2 : p ^ (2 * r) * dq ^ 2 ∣ S.den :=
      hcop_N_den.symm.dvd_of_dvd_mul_left ⟨S.num.natAbs, by linarith⟩
    exact Nat.dvd_antisymm hd1 hd2
  -- Extract `padicValNat p S.den = 2 * r`
  have hdq2_nd : ¬ (p ∣ dq ^ 2) := fun hd => hdq_nd (hp.dvd_of_dvd_pow hd)
  have hle1 : 2 * r ≤ padicValNat p S.den := by
    rw [← padicValNat_dvd_iff_le S.pos.ne', hS_den_eq]
    exact dvd_mul_right _ _
  have hnot_succ : ¬ (2 * r + 1 ≤ padicValNat p S.den) := by
    intro hsucc
    have hdvd_s : p ^ (2 * r + 1) ∣ S.den :=
      (padicValNat_dvd_iff_le S.pos.ne').mpr hsucc
    rw [hS_den_eq, pow_succ] at hdvd_s
    rcases hdvd_s with ⟨c, hc⟩
    have hcancel : dq ^ 2 = p * c :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero))
        (by linarith)
    exact hdq2_nd ⟨c, hcancel⟩
  dsimp [S, r] at hle1 hnot_succ
  omega

/-- Formal-group negation law `z(-P) + z(P) ∈ p^(2m) ℤ_(p)` (and `p^(3m) ℤ_(p)` when `W.a₁ = 0`). -/
private lemma formalGroupParam_neg_add_mem (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (P : (W.map (Int.castRingHom ℚ)).toAffine.Point)
    (hkerP : weierstrassGoodReductionHom W p hΔ P = 0)
    (hmP : ratPadicMem p m (formalGroupParam P)) :
    ratPadicMem p (2 * m) (formalGroupParam (-P) + formalGroupParam P) ∧
    (W.a₁ = 0 → ratPadicMem p (3 * m) (formalGroupParam (-P) + formalGroupParam P)) := by
  let WQ := (W.map (Int.castRingHom ℚ)).toAffine
  cases P with
  | zero =>
      change ratPadicMem p (2 * m) (formalGroupParam (-(0 : WQ.Point)) + formalGroupParam (0 : WQ.Point)) ∧
        (W.a₁ = 0 → ratPadicMem p (3 * m)
          (formalGroupParam (-(0 : WQ.Point)) + formalGroupParam (0 : WQ.Point)))
      rw [neg_zero, formalGroupParam_zero, add_zero]
      exact ⟨ratPadicMem_zero hp.out _, fun _ => ratPadicMem_zero hp.out _⟩
  | @some x y hP =>
      rcases formalGroupParam_some_ker_details W p hΔ hP hkerP with
        ⟨_, _, _, _, hy_ne0, hz_ne0, hz_val, _, hmem_w⟩
      let z := formalGroupParam (WeierstrassCurve.Affine.Point.some hP)
      let w : ℚ := -1 / y
      have hm_le_e : m ≤ padicValNat p y.den - padicValNat p x.den := by
        rw [← hz_val, ← padicValNat_dvd_iff_le
          (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hz_ne0))]
        have h1 : (((p ^ m : ℕ) : ℤ)) ∣ z.num := by simpa [Nat.cast_pow] using hmP.2
        exact Int.ofNat_dvd_left.mp h1
      have hw_3m : ratPadicMem p (3 * m) w := ratPadicMem_mono (by omega) hmem_w
      have hq_sub : ratPadicMem p 1 (-(W.a₁ : ℚ) * z - (W.a₃ : ℚ) * w) := by
        have t1 : ratPadicMem p 1 (-(W.a₁ : ℚ) * z) := by
          simpa using ratPadicMem_mul hp.out (ratPadicMem_intCast hp.out (-W.a₁))
            (ratPadicMem_mono hm hmP)
        have t2 : ratPadicMem p 1 ((W.a₃ : ℚ) * w) := by
          simpa using ratPadicMem_mul hp.out (ratPadicMem_intCast hp.out W.a₃)
            (ratPadicMem_mono (by omega) hw_3m)
        exact ratPadicMem_sub hp.out t1 t2
      rcases ratPadicMem_inv_one_add hp.out hq_sub with ⟨hden_ne0, hinv_mem⟩
      have hny_ne0 : -y - (W.a₁ : ℚ) * x - (W.a₃ : ℚ) ≠ 0 := by
        intro h0
        apply hden_ne0
        dsimp [z, w, formalGroupParam]
        have : 1 + (-(W.a₁ : ℚ) * (-x / y) - (W.a₃ : ℚ) * (-1 / y)) =
            -((-y - (W.a₁ : ℚ) * x - (W.a₃ : ℚ)) / y) := by
          field_simp [hy_ne0]; ring
        rw [this, h0, zero_div, neg_zero]
      have hid : formalGroupParam (-(WeierstrassCurve.Affine.Point.some hP : WQ.Point)) + z =
          (-((W.a₁ : ℚ) * (z * z) + (W.a₃ : ℚ) * (z * w))) *
            ((1 + (-(W.a₁ : ℚ) * z - (W.a₃ : ℚ) * w))⁻¹) := by
        rw [eq_mul_inv_iff_mul_eq₀ hden_ne0, WeierstrassCurve.Affine.Point.neg_some]
        let ny : ℚ := WQ.negY x y
        have hny_def : ny = -y - (W.a₁ : ℚ) * x - (W.a₃ : ℚ) := by
          dsimp [ny, WQ, WeierstrassCurve.Affine.negY, WeierstrassCurve.map]
        have hny0 : ny ≠ 0 := by rw [hny_def]; exact hny_ne0
        change (-x / ny + z) * (1 + (-(W.a₁ : ℚ) * z - (W.a₃ : ℚ) * w)) =
          -((W.a₁ : ℚ) * (z * z) + (W.a₃ : ℚ) * (z * w))
        clear_value ny
        dsimp [z, w, formalGroupParam]
        field_simp [hy_ne0, hny0]
        rw [hny_def]
        ring
      rw [hid]
      have hz2 : ratPadicMem p (2 * m) (z * z) := by
        simpa [two_mul] using ratPadicMem_mul hp.out hmP hmP
      have hzw : ratPadicMem p (4 * m) (z * w) := by
        have h := ratPadicMem_mul hp.out hmP hw_3m
        convert h using 1; omega
      refine ⟨?_, ?_⟩
      · have hnum : ratPadicMem p (2 * m) (-((W.a₁ : ℚ) * (z * z) + (W.a₃ : ℚ) * (z * w))) := by
          refine ratPadicMem_neg (ratPadicMem_add hp.out ?_ ?_)
          · simpa using ratPadicMem_mul hp.out (ratPadicMem_intCast hp.out W.a₁) hz2
          · simpa using ratPadicMem_mul hp.out (ratPadicMem_intCast hp.out W.a₃)
              (ratPadicMem_mono (by omega) hzw)
        simpa using ratPadicMem_mul hp.out hnum hinv_mem
      · intro ha1_0
        have hnum3 : ratPadicMem p (3 * m) (-((W.a₁ : ℚ) * (z * z) + (W.a₃ : ℚ) * (z * w))) := by
          rw [ha1_0]
          simp only [Int.cast_zero, zero_mul, zero_add]
          refine ratPadicMem_neg ?_
          simpa using ratPadicMem_mul hp.out (ratPadicMem_intCast hp.out W.a₃)
            (ratPadicMem_mono (by omega) hzw)
        simpa using ratPadicMem_mul hp.out hnum3 hinv_mem

/-- Denominator `p`-adic valuation laws for the collinear line `(ℓ, d)` on `ker(red_p) \ {0}`:
`v_p(d.den) = e₁ + e₂ + e₃` and `v_p(ℓ.den) ≤ max e₁ (max e₂ e₃)` across **all** primes `p ≥ 2`. -/
private lemma formalGroup_line_intercept_slope_padicVal
    (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    {x₁ x₂ x₃ ℓ d : ℚ} {e₁ e₂ e₃ : ℕ}
    (he1_pos : 1 ≤ e₁) (he2_pos : 1 ≤ e₂) (he3_pos : 1 ≤ e₃)
    (hx1_ne0 : x₁ ≠ 0) (hx2_ne0 : x₂ ≠ 0) (hx3_ne0 : x₃ ≠ 0)
    (hu1_eq : padicValNat p x₁.den = 2 * e₁)
    (hu2_eq : padicValNat p x₂.den = 2 * e₂)
    (hu3_eq : padicValNat p x₃.den = 2 * e₃)
    (hC2 : x₁ + x₂ + x₃ = ℓ ^ 2 + (W.a₁ : ℚ) * ℓ - (W.a₂ : ℚ))
    (hC0 : d ^ 2 + (W.a₃ : ℚ) * d - (W.a₆ : ℚ) = x₁ * x₂ * x₃) :
    p ∣ d.den ∧ d ≠ 0 ∧
    padicValNat p d.den = e₁ + e₂ + e₃ ∧
    padicValNat p ℓ.den ≤ max e₁ (max e₂ e₃) := by
  rcases nat_eq_prime_pow_mul_not_dvd hp.out x₁.pos.ne' with ⟨dx₁, hdx1_eq, hdx1_0, hdx1_nd⟩
  rcases nat_eq_prime_pow_mul_not_dvd hp.out x₂.pos.ne' with ⟨dx₂, hdx2_eq, hdx2_0, hdx2_nd⟩
  rcases nat_eq_prime_pow_mul_not_dvd hp.out x₃.pos.ne' with ⟨dx₃, hdx3_eq, hdx3_0, hdx3_nd⟩
  rw [hu1_eq] at hdx1_eq
  rw [hu2_eq] at hdx2_eq
  rw [hu3_eq] at hdx3_eq
  have hp_dvd_x1 : p ∣ x₁.den := by rw [hdx1_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hp_dvd_x2 : p ∣ x₂.den := by rw [hdx2_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hp_dvd_x3 : p ∣ x₃.den := by rw [hdx3_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hx1n_nd := prime_not_dvd_rat_num_of_dvd_den hp.out hp_dvd_x1
  have hx2n_nd := prime_not_dvd_rat_num_of_dvd_den hp.out hp_dvd_x2
  have hx3n_nd := prime_not_dvd_rat_num_of_dvd_den hp.out hp_dvd_x3
  have hinv_num_natAbs : ∀ {q : ℚ}, q ≠ 0 → (q⁻¹).num.natAbs = q.den := by
    intro q hq0
    have hcross_q : ((q⁻¹).num : ℚ) * (q.num : ℚ) = (q.den : ℚ) * ((q⁻¹).den : ℚ) := by
      have h1 : ((q⁻¹).num : ℚ) / ((q⁻¹).den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) = 1 := by
        rw [(q⁻¹).num_div_den, q.num_div_den, inv_mul_cancel₀ hq0]
      rw [div_mul_div_comm, div_eq_one_iff_eq
        (mul_ne_zero (Nat.cast_ne_zero.mpr (q⁻¹).pos.ne')
          (Nat.cast_ne_zero.mpr q.pos.ne'))] at h1
      linarith
    have hcross : (q⁻¹).num * q.num = (q.den : ℤ) * ((q⁻¹).den : ℤ) := by exact_mod_cast hcross_q
    have hnat : (q⁻¹).num.natAbs * q.num.natAbs = q.den * (q⁻¹).den := by
      have hn := congr_arg Int.natAbs hcross
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hn
    have hd1 : (q⁻¹).num.natAbs ∣ q.den :=
      (q⁻¹).reduced.dvd_of_dvd_mul_right ⟨q.num.natAbs, by linarith⟩
    have hd2 : q.den ∣ (q⁻¹).num.natAbs :=
      q.reduced.symm.dvd_of_dvd_mul_right ⟨(q⁻¹).den, by linarith⟩
    exact Nat.dvd_antisymm hd1 hd2
  have hprod_val : padicValNat p (x₁ * x₂ * x₃).den = 2 * (e₁ + e₂ + e₃) := by
    have hprod_ne0 : x₁ * x₂ * x₃ ≠ 0 := mul_ne_zero (mul_ne_zero hx1_ne0 hx2_ne0) hx3_ne0
    rw [← hinv_num_natAbs hprod_ne0]
    rcases int_eq_sign_mul_natAbs x₁.num with ⟨s1, hs1_or, hs1_eq⟩
    rcases int_eq_sign_mul_natAbs x₂.num with ⟨s2, hs2_or, hs2_eq⟩
    rcases int_eq_sign_mul_natAbs x₃.num with ⟨s3, hs3_or, hs3_eq⟩
    let bn : ℕ := x₁.num.natAbs * x₂.num.natAbs * x₃.num.natAbs
    have hbn0 : bn ≠ 0 := Nat.mul_ne_zero
      (Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx1_ne0))
        (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx2_ne0)))
      (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx3_ne0))
    have hbn_nd : ¬ (p ∣ bn) := by
      intro hd
      rcases hp.out.dvd_mul.mp hd with h12 | h3
      · rcases hp.out.dvd_mul.mp h12 with h1 | h2
        · exact hx1n_nd (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h1))
        · exact hx2n_nd (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h2))
      · exact hx3n_nd (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h3))
    have hinv_eq : (x₁ * x₂ * x₃)⁻¹ =
        (((p : ℤ) ^ (2 * (e₁ + e₂ + e₃)) *
          (s1 * s2 * s3 * (dx₁ : ℤ) * (dx₂ : ℤ) * (dx₃ : ℤ)) : ℤ) : ℚ) /
          ((bn : ℕ) : ℚ) := by
      let an1 : ℕ := x₁.num.natAbs
      let an2 : ℕ := x₂.num.natAbs
      let an3 : ℕ := x₃.num.natAbs
      have hx1_d : x₁ = ((s1 * (an1 : ℤ) : ℤ) : ℚ) / ((p ^ (2 * e₁) * dx₁ : ℕ) : ℚ) := by
        dsimp [an1]; rw [← hs1_eq, ← hdx1_eq, x₁.num_div_den]
      have hx2_d : x₂ = ((s2 * (an2 : ℤ) : ℤ) : ℚ) / ((p ^ (2 * e₂) * dx₂ : ℕ) : ℚ) := by
        dsimp [an2]; rw [← hs2_eq, ← hdx2_eq, x₂.num_div_den]
      have hx3_d : x₃ = ((s3 * (an3 : ℤ) : ℤ) : ℚ) / ((p ^ (2 * e₃) * dx₃ : ℕ) : ℚ) := by
        dsimp [an3]; rw [← hs3_eq, ← hdx3_eq, x₃.num_div_den]
      have hbn_def : ((bn : ℕ) : ℚ) = (an1 : ℚ) * (an2 : ℚ) * (an3 : ℚ) := by
        dsimp [bn, an1, an2, an3]; push_cast; rfl
      have hbnq : (an1 : ℚ) * (an2 : ℚ) * (an3 : ℚ) ≠ 0 := by
        rw [← hbn_def]; exact Nat.cast_ne_zero.mpr hbn0
      have han1q : (an1 : ℚ) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hbnq)
      have han2q : (an2 : ℚ) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hbnq)
      have han3q : (an3 : ℚ) ≠ 0 := right_ne_zero_of_mul hbnq
      apply inv_eq_of_mul_eq_one_right
      rw [hbn_def, hx1_d, hx2_d, hx3_d]
      clear_value an1 an2 an3
      have hpow_split : (p : ℚ) ^ (2 * (e₁ + e₂ + e₃)) =
          (p : ℚ) ^ (2 * e₁) * (p : ℚ) ^ (2 * e₂) * (p : ℚ) ^ (2 * e₃) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hp1n : (p : ℚ) ^ (2 * e₁) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      have hp2n : (p : ℚ) ^ (2 * e₂) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      have hp3n : (p : ℚ) ^ (2 * e₃) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      have hdx1q : (dx₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdx1_0
      have hdx2q : (dx₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdx2_0
      have hdx3q : (dx₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdx3_0
      push_cast
      rw [hpow_split]
      field_simp [hp1n, hp2n, hp3n, hdx1q, hdx2q, hdx3q, han1q, han2q, han3q]
      rcases hs1_or with rfl | rfl <;> rcases hs2_or with rfl | rfl <;>
        rcases hs3_or with rfl | rfl <;> { push_cast; ring }
    have ha_nd : ¬ ((p : ℤ) ∣ (s1 * s2 * s3 * (dx₁ : ℤ) * (dx₂ : ℤ) * (dx₃ : ℤ))) := by
      intro hd
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
      rcases hp_int.dvd_mul.mp hd with h1 | hdx3_d
      · rcases hp_int.dvd_mul.mp h1 with h2 | hdx2_d
        · rcases hp_int.dvd_mul.mp h2 with hs_d | hdx1_d
          · have hs_pm : s1 * s2 * s3 = 1 ∨ s1 * s2 * s3 = -1 := by
              rcases hs1_or with rfl | rfl <;> rcases hs2_or with rfl | rfl <;>
                rcases hs3_or with rfl | rfl <;> simp
            rcases hs_pm with hs1' | hsm1'
            · rw [hs1'] at hs_d; exact hp.out.not_dvd_one (Int.ofNat_dvd.mp hs_d)
            · rw [hsm1'] at hs_d; exact hp.out.not_dvd_one (Int.ofNat_dvd.mp (dvd_neg.mp hs_d))
          · exact hdx1_nd (Int.ofNat_dvd.mp hdx1_d)
        · exact hdx2_nd (Int.ofNat_dvd.mp hdx2_d)
      · exact hdx3_nd (Int.ofNat_dvd.mp hdx3_d)
    exact ((ratPadicMem_of_eq_mul_pow_div hp.out _ hbn0 hbn_nd hinv_eq).2 ha_nd).2
  have hp_dvd_d_den : p ∣ d.den := by
    by_contra hnd_d
    have hd_mem : ratPadicMem p 0 d := ⟨hnd_d, by simp⟩
    have hC0_mem : ratPadicMem p 0 (d ^ 2 + (W.a₃ : ℚ) * d - (W.a₆ : ℚ)) := by
      have hd2 : ratPadicMem p 0 (d ^ 2) := by
        rw [sq]; simpa using ratPadicMem_mul hp.out hd_mem hd_mem
      have ha3d : ratPadicMem p 0 ((W.a₃ : ℚ) * d) := by
        simpa using ratPadicMem_mul hp.out (ratPadicMem_intCast hp.out W.a₃) hd_mem
      exact ratPadicMem_sub hp.out (ratPadicMem_add hp.out hd2 ha3d)
        (ratPadicMem_intCast hp.out W.a₆)
    rw [hC0] at hC0_mem
    have hval0 : padicValNat p (x₁ * x₂ * x₃).den = 0 :=
      padicValNat.eq_zero_of_not_dvd hC0_mem.1
    omega
  have hd_ne0 : d ≠ 0 := fun h0 => by
    rw [h0, Rat.zero_den] at hp_dvd_d_den
    exact hp.out.not_dvd_one hp_dvd_d_den
  have hd_val : padicValNat p d.den = e₁ + e₂ + e₃ := by
    have hq := padicValNat_quad_den hp.out W.a₃ W.a₆ hp_dvd_d_den
    rw [hC0, hprod_val] at hq
    omega
  let E := max e₁ (max e₂ e₃)
  have hℓ_val_le : padicValNat p ℓ.den ≤ E := by
    by_cases hp_dvd_l : p ∣ ℓ.den
    · have hlq := padicValNat_quad_den hp.out W.a₁ W.a₂ hp_dvd_l
      rw [← hC2] at hlq
      let B_sum : ℕ := p ^ (2 * E) * (dx₁ * dx₂ * dx₃)
      have hB_sum_ne : B_sum ≠ 0 :=
        Nat.mul_ne_zero (pow_ne_zero _ hp.out.ne_zero)
          (Nat.mul_ne_zero (Nat.mul_ne_zero hdx1_0 hdx2_0) hdx3_0)
      let N_sum : ℤ :=
        x₁.num * ((p : ℤ) ^ (2 * E - 2 * e₁)) * (dx₂ : ℤ) * (dx₃ : ℤ) +
        x₂.num * ((p : ℤ) ^ (2 * E - 2 * e₂)) * (dx₁ : ℤ) * (dx₃ : ℤ) +
        x₃.num * ((p : ℤ) ^ (2 * E - 2 * e₃)) * (dx₁ : ℤ) * (dx₂ : ℤ)
      have hsum_frac : x₁ + x₂ + x₃ = (N_sum : ℚ) / ((B_sum : ℕ) : ℚ) := by
        have hp1s : (p : ℚ) ^ (2 * E) = (p : ℚ) ^ (2 * e₁) * (p : ℚ) ^ (2 * E - 2 * e₁) := by
          rw [← pow_add]; congr 1; dsimp [E]; omega
        have hp2s : (p : ℚ) ^ (2 * E) = (p : ℚ) ^ (2 * e₂) * (p : ℚ) ^ (2 * E - 2 * e₂) := by
          rw [← pow_add]; congr 1; dsimp [E]; omega
        have hp3s : (p : ℚ) ^ (2 * E) = (p : ℚ) ^ (2 * e₃) * (p : ℚ) ^ (2 * E - 2 * e₃) := by
          rw [← pow_add]; congr 1; dsimp [E]; omega
        have hp1n : (p : ℚ) ^ (2 * e₁) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        have hp2n : (p : ℚ) ^ (2 * e₂) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        have hp3n : (p : ℚ) ^ (2 * e₃) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        have hBq : ((B_sum : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB_sum_ne
        have hdx1q : (dx₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdx1_0
        have hdx2q : (dx₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdx2_0
        have hdx3q : (dx₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdx3_0
        have hx1_B : x₁ =
            ((x₁.num * (p : ℤ) ^ (2 * E - 2 * e₁) * (dx₂ : ℤ) * (dx₃ : ℤ) : ℤ) : ℚ) /
              ((B_sum : ℕ) : ℚ) := by
          conv_lhs => rw [← x₁.num_div_den, hdx1_eq]
          rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) hdx1_0)) hBq]
          dsimp [B_sum]; push_cast; rw [hp1s]; ring
        have hx2_B : x₂ =
            ((x₂.num * (p : ℤ) ^ (2 * E - 2 * e₂) * (dx₁ : ℤ) * (dx₃ : ℤ) : ℤ) : ℚ) /
              ((B_sum : ℕ) : ℚ) := by
          conv_lhs => rw [← x₂.num_div_den, hdx2_eq]
          rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) hdx2_0)) hBq]
          dsimp [B_sum]; push_cast; rw [hp2s]; ring
        have hx3_B : x₃ =
            ((x₃.num * (p : ℤ) ^ (2 * E - 2 * e₃) * (dx₁ : ℤ) * (dx₂ : ℤ) : ℤ) : ℚ) /
              ((B_sum : ℕ) : ℚ) := by
          conv_lhs => rw [← x₃.num_div_den, hdx3_eq]
          rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) hdx3_0)) hBq]
          dsimp [B_sum]; push_cast; rw [hp3s]; ring
        rw [hx1_B, hx2_B, hx3_B, ← add_div, ← add_div]
        dsimp [N_sum]; push_cast; ring
      have hdvd_Bsum : (x₁ + x₂ + x₃).den ∣ B_sum := by
        have hcq : ((x₁ + x₂ + x₃).num : ℚ) * (B_sum : ℚ) =
            (N_sum : ℚ) * ((x₁ + x₂ + x₃).den : ℚ) := by
          have h1 : ((x₁ + x₂ + x₃).num : ℚ) / ((x₁ + x₂ + x₃).den : ℚ) =
              (N_sum : ℚ) / (B_sum : ℚ) := by
            rw [(x₁ + x₂ + x₃).num_div_den, hsum_frac]
          exact (div_eq_div_iff (Nat.cast_ne_zero.mpr (x₁ + x₂ + x₃).pos.ne')
            (Nat.cast_ne_zero.mpr hB_sum_ne)).mp h1
        have hc : (x₁ + x₂ + x₃).num * (B_sum : ℤ) = N_sum * ((x₁ + x₂ + x₃).den : ℤ) := by
          exact_mod_cast hcq
        have hnat : (x₁ + x₂ + x₃).num.natAbs * B_sum = N_sum.natAbs * (x₁ + x₂ + x₃).den := by
          have hn := congr_arg Int.natAbs hc
          simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hn
        exact (x₁ + x₂ + x₃).reduced.symm.dvd_of_dvd_mul_left ⟨N_sum.natAbs, by linarith⟩
      have hnot_2E1 : ¬ (2 * E + 1 ≤ padicValNat p (x₁ + x₂ + x₃).den) := by
        intro hsucc
        have hd1 : p ^ (2 * E + 1) ∣ (x₁ + x₂ + x₃).den :=
          (padicValNat_dvd_iff_le (x₁ + x₂ + x₃).pos.ne').mpr hsucc
        have hd2 : p ^ (2 * E + 1) ∣ B_sum := dvd_trans hd1 hdvd_Bsum
        dsimp [B_sum] at hd2
        rw [pow_succ] at hd2
        rcases hd2 with ⟨c, hc⟩
        have hcancel : dx₁ * dx₂ * dx₃ = p * c :=
          Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero _ hp.out.ne_zero))
            (by linarith)
        have hpd_dx : p ∣ dx₁ * dx₂ * dx₃ := ⟨c, hcancel⟩
        rcases hp.out.dvd_mul.mp hpd_dx with h12 | h3
        · rcases hp.out.dvd_mul.mp h12 with h1 | h2
          · exact hdx1_nd h1
          · exact hdx2_nd h2
        · exact hdx3_nd h3
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hp_dvd_l]
      omega
  exact ⟨hp_dvd_d_den, hd_ne0, hd_val, hℓ_val_le⟩

/-- **Elliptic Formal-Group Additive Linearization on `ker(red_p)` (`p^(2m)` & `p^(3m)` Laws)**:
For any integral Weierstrass curve `W : WeierstrassCurve ℤ`, any prime `p ≥ 2` of good reduction,
any `m ≥ 1`, and any `P₁, P₂ ∈ ker(weierstrassGoodReductionHom W p hΔ)` with
`z(P₁), z(P₂) ∈ p^m ℤ_(p)`:
1. `z(P₁ + P₂) - (z(P₁) + z(P₂)) ∈ p^(2 m) ℤ_(p)` (holding for **every** prime `p ≥ 2` and arbitrary `W`);
2. Whenever `W.a₁ = 0`, the quadratic formal-group term vanishes identically, boosting congruence to
   `z(P₁ + P₂) - (z(P₁) + z(P₂)) ∈ p^(3 m) ℤ_(p)` across **every** prime `p ≥ 2`. -/
theorem formalGroupParam_add_congr (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {P₁ P₂ : (W.map (Int.castRingHom ℚ)).toAffine.Point}
    (hker₁ : weierstrassGoodReductionHom W p hΔ P₁ = 0)
    (hker₂ : weierstrassGoodReductionHom W p hΔ P₂ = 0)
    (hm₁ : ratPadicMem p m (formalGroupParam P₁))
    (hm₂ : ratPadicMem p m (formalGroupParam P₂)) :
    ratPadicMem p (2 * m)
      (formalGroupParam (P₁ + P₂) - (formalGroupParam P₁ + formalGroupParam P₂)) ∧
    (W.a₁ = 0 → ratPadicMem p (3 * m)
      (formalGroupParam (P₁ + P₂) - (formalGroupParam P₁ + formalGroupParam P₂))) := by
  let WQ := (W.map (Int.castRingHom ℚ)).toAffine
  cases P₁ with
  | zero =>
      change ratPadicMem p (2 * m)
          (formalGroupParam ((0 : WQ.Point) + P₂) -
            (formalGroupParam (0 : WQ.Point) + formalGroupParam P₂)) ∧
        (W.a₁ = 0 → ratPadicMem p (3 * m)
          (formalGroupParam ((0 : WQ.Point) + P₂) -
            (formalGroupParam (0 : WQ.Point) + formalGroupParam P₂)))
      rw [zero_add, formalGroupParam_zero, zero_add, sub_self]
      exact ⟨ratPadicMem_zero hp.out _, fun _ => ratPadicMem_zero hp.out _⟩
  | @some x₁ y₁ h₁ =>
      cases P₂ with
      | zero =>
          change ratPadicMem p (2 * m)
              (formalGroupParam ((WeierstrassCurve.Affine.Point.some h₁ : WQ.Point) + 0) -
                (formalGroupParam (.some h₁) + formalGroupParam (0 : WQ.Point))) ∧
            (W.a₁ = 0 → ratPadicMem p (3 * m)
              (formalGroupParam ((WeierstrassCurve.Affine.Point.some h₁ : WQ.Point) + 0) -
                (formalGroupParam (.some h₁) + formalGroupParam (0 : WQ.Point))))
          rw [add_zero, formalGroupParam_zero, add_zero, sub_self]
          exact ⟨ratPadicMem_zero hp.out _, fun _ => ratPadicMem_zero hp.out _⟩
      | @some x₂ y₂ h₂ =>
          by_cases hxy : x₁ = x₂ ∧ y₁ = WQ.negY x₂ y₂
          · have hneg_pt : (WeierstrassCurve.Affine.Point.some h₁ : WQ.Point) =
                -(WeierstrassCurve.Affine.Point.some h₂) := by
              rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
              exact hxy
            have hadd0 : (WeierstrassCurve.Affine.Point.some h₁ : WQ.Point) + .some h₂ = 0 :=
              WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2
            rw [hadd0, hneg_pt, formalGroupParam_zero, zero_sub]
            rcases formalGroupParam_neg_add_mem W p hΔ hm (.some h₂) hker₂ hm₂ with ⟨hn2, hn3⟩
            exact ⟨ratPadicMem_neg hn2, fun ha1 => ratPadicMem_neg (hn3 ha1)⟩
          · let ℓ : ℚ := WQ.slope x₁ x₂ y₁ y₂
            let d : ℚ := y₁ - ℓ * x₁
            let x₃ : ℚ := WQ.addX x₁ x₂ ℓ
            let y₃ : ℚ := WQ.negAddY x₁ x₂ y₁ ℓ
            have h₃ : WQ.Nonsingular x₃ y₃ := WeierstrassCurve.Affine.nonsingular_negAdd h₁ h₂ hxy
            have hsum_eq_neg3 : (WeierstrassCurve.Affine.Point.some h₁ : WQ.Point) + .some h₂ =
                -(WeierstrassCurve.Affine.Point.some h₃) := by
              rw [WeierstrassCurve.Affine.Point.add_some hxy,
                WeierstrassCurve.Affine.Point.neg_some]
            have hker₃ : weierstrassGoodReductionHom W p hΔ (.some h₃) = 0 := by
              have h12 : weierstrassGoodReductionHom W p hΔ
                  ((WeierstrassCurve.Affine.Point.some h₁ : WQ.Point) + .some h₂) = 0 := by
                rw [map_add, hker₁, hker₂, add_zero]
              rw [hsum_eq_neg3, map_neg, neg_eq_zero] at h12
              exact h12
            rcases formalGroupParam_some_ker_details W p hΔ h₁ hker₁ with
              ⟨he1_pos, hu1_eq, _, hx1_ne0, hy1_ne0, hz1_ne0, hz1_val, _, _⟩
            rcases formalGroupParam_some_ker_details W p hΔ h₂ hker₂ with
              ⟨he2_pos, hu2_eq, _, hx2_ne0, hy2_ne0, hz2_ne0, hz2_val, _, _⟩
            rcases formalGroupParam_some_ker_details W p hΔ h₃ hker₃ with
              ⟨he3_pos, hu3_eq, _, hx3_ne0, hy3_ne0, hz3_ne0, hz3_val, hmem_z3, _⟩
            let e₁ := padicValNat p y₁.den - padicValNat p x₁.den
            let e₂ := padicValNat p y₂.den - padicValNat p x₂.den
            let e₃ := padicValNat p y₃.den - padicValNat p x₃.den
            change padicValNat p x₁.den = 2 * e₁ at hu1_eq
            change padicValNat p x₂.den = 2 * e₂ at hu2_eq
            change padicValNat p x₃.den = 2 * e₃ at hu3_eq
            have hm_le_e1 : m ≤ e₁ := by
              dsimp [e₁]
              rw [← hz1_val, ← padicValNat_dvd_iff_le
                (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hz1_ne0))]
              have h1 : (((p ^ m : ℕ) : ℤ)) ∣ (formalGroupParam (.some h₁)).num := by
                simpa [Nat.cast_pow] using hm₁.2
              exact Int.ofNat_dvd_left.mp h1
            have hm_le_e2 : m ≤ e₂ := by
              dsimp [e₂]
              rw [← hz2_val, ← padicValNat_dvd_iff_le
                (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hz2_ne0))]
              have h1 : (((p ^ m : ℕ) : ℤ)) ∣ (formalGroupParam (.some h₂)).num := by
                simpa [Nat.cast_pow] using hm₂.2
              exact Int.ofNat_dvd_left.mp h1
            rcases weierstrass_collinear_vieta W h₁ h₂ hxy with
              ⟨hline1, hline2, hline3, hC2, hC1, hC0, _⟩
            rcases formalGroup_line_intercept_slope_padicVal W p he1_pos he2_pos he3_pos
              hx1_ne0 hx2_ne0 hx3_ne0 hu1_eq hu2_eq hu3_eq hC2 hC0 with
              ⟨hp_dvd_d_den, hd_ne0, hd_val, hℓ_val_le⟩
            let E := max e₁ (max e₂ e₃)
            change padicValNat p ℓ.den ≤ E at hℓ_val_le
            let lam : ℚ := -ℓ / d
            let nu : ℚ := -1 / d
            rcases nat_eq_prime_pow_mul_not_dvd hp.out d.pos.ne' with ⟨dd, hdd_eq, hdd0, hdd_nd⟩
            rcases nat_eq_prime_pow_mul_not_dvd hp.out ℓ.pos.ne' with ⟨dl, hdl_eq, hdl0, hdl_nd⟩
            let r_d := e₁ + e₂ + e₃
            let s_l := padicValNat p ℓ.den
            have hrs_le : s_l ≤ r_d := by
              have : s_l ≤ E := hℓ_val_le
              dsimp [r_d, E] at *
              omega
            rw [hd_val] at hdd_eq
            have hd_num_nd : ¬ ((p : ℤ) ∣ d.num) := prime_not_dvd_rat_num_of_dvd_den hp.out hp_dvd_d_den
            have hd_num_ne0 : d.num ≠ 0 := Rat.num_ne_zero.mpr hd_ne0
            rcases int_eq_sign_mul_natAbs d.num with ⟨sd, hsd_or, hsd_eq⟩
            have hnu_mem : ratPadicMem p r_d nu := by
              have hnu_eq : nu =
                  (((p : ℤ) ^ r_d * (-sd * (dd : ℤ)) : ℤ) : ℚ) / (((d.num.natAbs : ℕ)) : ℚ) := by
                dsimp [nu]
                let dn : ℕ := d.num.natAbs
                change (-1 : ℚ) / d = (((p : ℤ) ^ r_d * (-sd * (dd : ℤ)) : ℤ) : ℚ) / ((dn : ℕ) : ℚ)
                have hd_div : d = ((sd * (dn : ℤ) : ℤ) : ℚ) / ((p ^ r_d * dd : ℕ) : ℚ) := by
                  dsimp [dn]; rw [← hsd_eq, ← hdd_eq, d.num_div_den]
                have hdnq : (dn : ℚ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hd_num_ne0)
                clear_value dn
                conv_lhs => rw [hd_div]
                have hpr_ne : (p : ℚ) ^ r_d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
                have hddq : (dd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdd0
                have hsdq : (sd : ℚ) ≠ 0 := by rcases hsd_or with rfl | rfl <;> norm_num
                push_cast
                field_simp [hpr_ne, hddq, hdnq, hsdq]
                rcases hsd_or with rfl | rfl <;> { push_cast; ring }
              have hdn_nd : ¬ (p ∣ d.num.natAbs) := fun hd =>
                hd_num_nd (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hd))
              exact (ratPadicMem_of_eq_mul_pow_div hp.out (-sd * (dd : ℤ))
                (Int.natAbs_ne_zero.mpr hd_num_ne0) hdn_nd hnu_eq).1
            have hlam_mem : ratPadicMem p (r_d - s_l) lam := by
              have hlam_eq : lam =
                  (((p : ℤ) ^ (r_d - s_l) * (-sd * ℓ.num * (dd : ℤ)) : ℤ) : ℚ) /
                    (((d.num.natAbs * dl : ℕ)) : ℚ) := by
                dsimp [lam]
                let dn : ℕ := d.num.natAbs
                change -ℓ / d =
                  (((p : ℤ) ^ (r_d - s_l) * (-sd * ℓ.num * (dd : ℤ)) : ℤ) : ℚ) /
                    (((dn * dl : ℕ)) : ℚ)
                have hl_div : ℓ = (ℓ.num : ℚ) / ((p ^ s_l * dl : ℕ) : ℚ) := by
                  rw [← hdl_eq, ℓ.num_div_den]
                have hd_div : d = ((sd * (dn : ℤ) : ℤ) : ℚ) / ((p ^ r_d * dd : ℕ) : ℚ) := by
                  dsimp [dn]; rw [← hsd_eq, ← hdd_eq, d.num_div_den]
                have hdnq : (dn : ℚ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hd_num_ne0)
                clear_value dn
                conv_lhs => rw [hl_div, hd_div]
                have hps_ne : (p : ℚ) ^ s_l ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
                have hprs_ne : (p : ℚ) ^ (r_d - s_l) ≠ 0 :=
                  pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
                have hpr_split : (p : ℚ) ^ r_d = (p : ℚ) ^ s_l * (p : ℚ) ^ (r_d - s_l) := by
                  rw [← pow_add]; congr 1; omega
                have hddq : (dd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdd0
                have hdlq : (dl : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdl0
                have hsdq : (sd : ℚ) ≠ 0 := by rcases hsd_or with rfl | rfl <;> norm_num
                push_cast
                rw [hpr_split]
                field_simp [hps_ne, hprs_ne, hddq, hdlq, hdnq, hsdq]
                rcases hsd_or with rfl | rfl <;> { push_cast; ring }
              have hb0_l : d.num.natAbs * dl ≠ 0 :=
                Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr hd_num_ne0) hdl0
              have hb_nd_l : ¬ (p ∣ d.num.natAbs * dl) := by
                intro hd
                rcases hp.out.dvd_mul.mp hd with h1 | h2
                · exact hd_num_nd (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h1))
                · exact hdl_nd h2
              exact (ratPadicMem_of_eq_mul_pow_div hp.out (-sd * ℓ.num * (dd : ℤ))
                hb0_l hb_nd_l hlam_eq).1
            let z₁ := formalGroupParam (WeierstrassCurve.Affine.Point.some h₁)
            let z₂ := formalGroupParam (WeierstrassCurve.Affine.Point.some h₂)
            let z₃ := formalGroupParam (WeierstrassCurve.Affine.Point.some h₃)
            have hrs_ge_m1 : m + 1 ≤ r_d - s_l := by
              have : s_l ≤ E := hℓ_val_le
              dsimp [r_d, E] at *
              omega
            have hlam_1 : ratPadicMem p 1 lam := ratPadicMem_mono (by omega) hlam_mem
            have hq_den_lam : ratPadicMem p 1
                ((W.a₂ : ℚ) * lam + (W.a₄ : ℚ) * (lam * lam) + (W.a₆ : ℚ) * (lam * (lam * lam))) := by
              have hl2 : ratPadicMem p 1 (lam * lam) :=
                ratPadicMem_mono (by omega) (ratPadicMem_mul hp.out hlam_1 hlam_1)
              have hl3 : ratPadicMem p 1 (lam * (lam * lam)) :=
                ratPadicMem_mono (by omega) (ratPadicMem_mul hp.out hlam_1 hl2)
              have t1 : ratPadicMem p 1 ((W.a₂ : ℚ) * lam) := by
                simpa using ratPadicMem_mul hp.out (ratPadicMem_intCast hp.out W.a₂) hlam_1
              have t2 : ratPadicMem p 1 ((W.a₄ : ℚ) * (lam * lam)) := by
                simpa using ratPadicMem_mul hp.out (ratPadicMem_intCast hp.out W.a₄) hl2
              have t3 : ratPadicMem p 1 ((W.a₆ : ℚ) * (lam * (lam * lam))) := by
                simpa using ratPadicMem_mul hp.out (ratPadicMem_intCast hp.out W.a₆) hl3
              exact ratPadicMem_add hp.out (ratPadicMem_add hp.out t1 t2) t3
            rcases ratPadicMem_inv_one_add hp.out hq_den_lam with ⟨hden_lam_ne0, hden_lam_inv⟩
            have hz_vieta :
                z₁ + z₂ + z₃ =
                (-((W.a₁ : ℚ) * lam + (W.a₃ : ℚ) * (lam * lam) + (W.a₂ : ℚ) * nu +
                    2 * (W.a₄ : ℚ) * (lam * nu) + 3 * (W.a₆ : ℚ) * ((lam * lam) * nu))) *
                  ((1 + ((W.a₂ : ℚ) * lam + (W.a₄ : ℚ) * (lam * lam) +
                    (W.a₆ : ℚ) * (lam * (lam * lam))))⁻¹) := by
              rw [eq_mul_inv_iff_mul_eq₀ hden_lam_ne0]
              dsimp [z₁, z₂, z₃, formalGroupParam, lam, nu]
              change y₁ = ℓ * x₁ + d at hline1
              change y₂ = ℓ * x₂ + d at hline2
              change y₃ = ℓ * x₃ + d at hline3
              change x₁ + x₂ + x₃ = ℓ ^ 2 + (W.a₁ : ℚ) * ℓ - (W.a₂ : ℚ) at hC2
              change 2 * ℓ * d + (W.a₁ : ℚ) * d + (W.a₃ : ℚ) * ℓ - (W.a₄ : ℚ) =
                -(x₁ * x₂ + x₂ * x₃ + x₃ * x₁) at hC1
              change d ^ 2 + (W.a₃ : ℚ) * d - (W.a₆ : ℚ) = x₁ * x₂ * x₃ at hC0
              change d ≠ 0 at hd_ne0
              clear_value ℓ d x₃ y₃
              have hS1 : x₁ + x₂ + x₃ = ℓ ^ 2 + (W.a₁ : ℚ) * ℓ - (W.a₂ : ℚ) := hC2
              have hS2 : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ =
                  -(2 * ℓ * d + (W.a₁ : ℚ) * d + (W.a₃ : ℚ) * ℓ - (W.a₄ : ℚ)) := by
                linarith [hC1]
              have hS3 : x₁ * x₂ * x₃ = d ^ 2 + (W.a₃ : ℚ) * d - (W.a₆ : ℚ) := hC0.symm
              have hy123_eq : y₁ * y₂ * y₃ =
                  d ^ 3 * (1 + ((W.a₂ : ℚ) * (-ℓ / d) + (W.a₄ : ℚ) * ((-ℓ / d) * (-ℓ / d)) +
                    (W.a₆ : ℚ) * ((-ℓ / d) * ((-ℓ / d) * (-ℓ / d))))) := by
                calc y₁ * y₂ * y₃
                    = (ℓ * x₁ + d) * (ℓ * x₂ + d) * (ℓ * x₃ + d) := by
                        rw [hline1, hline2, hline3]
                  _ = ℓ ^ 3 * (x₁ * x₂ * x₃) + ℓ ^ 2 * d * (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) +
                        ℓ * d ^ 2 * (x₁ + x₂ + x₃) + d ^ 3 := by ring
                  _ = ℓ ^ 3 * (d ^ 2 + (W.a₃ : ℚ) * d - (W.a₆ : ℚ)) +
                        ℓ ^ 2 * d * (-(2 * ℓ * d + (W.a₁ : ℚ) * d + (W.a₃ : ℚ) * ℓ - (W.a₄ : ℚ))) +
                        ℓ * d ^ 2 * (ℓ ^ 2 + (W.a₁ : ℚ) * ℓ - (W.a₂ : ℚ)) + d ^ 3 := by
                        rw [hS3, hS2, hS1]
                  _ = d ^ 3 * (1 + ((W.a₂ : ℚ) * (-ℓ / d) + (W.a₄ : ℚ) * ((-ℓ / d) * (-ℓ / d)) +
                        (W.a₆ : ℚ) * ((-ℓ / d) * ((-ℓ / d) * (-ℓ / d))))) := by
                        field_simp [hd_ne0]; ring
              have hnum_eq : -(x₁ * y₂ * y₃ + y₁ * x₂ * y₃ + y₁ * y₂ * x₃) =
                  d ^ 3 * (-((W.a₁ : ℚ) * (-ℓ / d) + (W.a₃ : ℚ) * ((-ℓ / d) * (-ℓ / d)) +
                    (W.a₂ : ℚ) * (-1 / d) + 2 * (W.a₄ : ℚ) * ((-ℓ / d) * (-1 / d)) +
                    3 * (W.a₆ : ℚ) * (((-ℓ / d) * (-ℓ / d)) * (-1 / d)))) := by
                calc -(x₁ * y₂ * y₃ + y₁ * x₂ * y₃ + y₁ * y₂ * x₃)
                    = -(x₁ * (ℓ * x₂ + d) * (ℓ * x₃ + d) + (ℓ * x₁ + d) * x₂ * (ℓ * x₃ + d) +
                        (ℓ * x₁ + d) * (ℓ * x₂ + d) * x₃) := by
                        rw [hline1, hline2, hline3]
                  _ = -(3 * ℓ ^ 2 * (x₁ * x₂ * x₃) + 2 * ℓ * d * (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) +
                        d ^ 2 * (x₁ + x₂ + x₃)) := by ring
                  _ = -(3 * ℓ ^ 2 * (d ^ 2 + (W.a₃ : ℚ) * d - (W.a₆ : ℚ)) +
                        2 * ℓ * d * (-(2 * ℓ * d + (W.a₁ : ℚ) * d + (W.a₃ : ℚ) * ℓ - (W.a₄ : ℚ))) +
                        d ^ 2 * (ℓ ^ 2 + (W.a₁ : ℚ) * ℓ - (W.a₂ : ℚ))) := by
                        rw [hS3, hS2, hS1]
                  _ = d ^ 3 * (-((W.a₁ : ℚ) * (-ℓ / d) + (W.a₃ : ℚ) * ((-ℓ / d) * (-ℓ / d)) +
                        (W.a₂ : ℚ) * (-1 / d) + 2 * (W.a₄ : ℚ) * ((-ℓ / d) * (-1 / d)) +
                        3 * (W.a₆ : ℚ) * (((-ℓ / d) * (-ℓ / d)) * (-1 / d)))) := by
                        field_simp [hd_ne0]; ring
              have hsum_frac_z : (-x₁ / y₁ + -x₂ / y₂ + -x₃ / y₃) * (y₁ * y₂ * y₃) =
                  -(x₁ * y₂ * y₃ + y₁ * x₂ * y₃ + y₁ * y₂ * x₃) := by
                field_simp [hy1_ne0, hy2_ne0, hy3_ne0]
                ring
              have hd3_ne : d ^ 3 ≠ 0 := pow_ne_zero 3 hd_ne0
              apply mul_left_cancel₀ hd3_ne
              calc d ^ 3 * ((-x₁ / y₁ + -x₂ / y₂ + -x₃ / y₃) *
                    (1 + ((W.a₂ : ℚ) * (-ℓ / d) + (W.a₄ : ℚ) * ((-ℓ / d) * (-ℓ / d)) +
                      (W.a₆ : ℚ) * ((-ℓ / d) * ((-ℓ / d) * (-ℓ / d))))))
                  = (-x₁ / y₁ + -x₂ / y₂ + -x₃ / y₃) * (y₁ * y₂ * y₃) := by
                      rw [hy123_eq]; ring
                _ = -(x₁ * y₂ * y₃ + y₁ * x₂ * y₃ + y₁ * y₂ * x₃) := hsum_frac_z
                _ = _ := hnum_eq
            have h2_mem : ratPadicMem p 0 (2 : ℚ) := by simpa using ratPadicMem_intCast hp.out 2
            have h3_mem : ratPadicMem p 0 (3 : ℚ) := by simpa using ratPadicMem_intCast hp.out 3
            have hm_le_e3 : m ≤ e₃ := by
              have hl_m : ratPadicMem p m lam := ratPadicMem_mono (by omega) hlam_mem
              have hn_m : ratPadicMem p m nu := ratPadicMem_mono (by dsimp [r_d]; omega) hnu_mem
              have hl2_m : ratPadicMem p m (lam * lam) :=
                ratPadicMem_mono (by omega) (ratPadicMem_mul hp.out hl_m hl_m)
              have hln_m : ratPadicMem p m (lam * nu) :=
                ratPadicMem_mono (by omega) (ratPadicMem_mul hp.out hl_m hn_m)
              have hl2n_m : ratPadicMem p m ((lam * lam) * nu) :=
                ratPadicMem_mono (by omega) (ratPadicMem_mul hp.out hl2_m hn_m)
              have hsum_m : ratPadicMem p m (z₁ + z₂ + z₃) := by
                rw [hz_vieta]
                have hnum_m : ratPadicMem p m
                    (-((W.a₁ : ℚ) * lam + (W.a₃ : ℚ) * (lam * lam) + (W.a₂ : ℚ) * nu +
                      2 * (W.a₄ : ℚ) * (lam * nu) + 3 * (W.a₆ : ℚ) * ((lam * lam) * nu))) := by
                  refine ratPadicMem_neg (ratPadicMem_add hp.out
                    (ratPadicMem_add hp.out
                      (ratPadicMem_add hp.out
                        (ratPadicMem_add hp.out ?_ ?_) ?_) ?_) ?_)
                  · simpa using ratPadicMem_mul hp.out (ratPadicMem_intCast hp.out W.a₁) hl_m
                  · simpa using ratPadicMem_mul hp.out (ratPadicMem_intCast hp.out W.a₃) hl2_m
                  · simpa using ratPadicMem_mul hp.out (ratPadicMem_intCast hp.out W.a₂) hn_m
                  · have hc : ratPadicMem p 0 (2 * (W.a₄ : ℚ)) := by
                      simpa using ratPadicMem_mul hp.out h2_mem (ratPadicMem_intCast hp.out W.a₄)
                    simpa using ratPadicMem_mul hp.out hc hln_m
                  · have hc : ratPadicMem p 0 (3 * (W.a₆ : ℚ)) := by
                      simpa using ratPadicMem_mul hp.out h3_mem (ratPadicMem_intCast hp.out W.a₆)
                    simpa using ratPadicMem_mul hp.out hc hl2n_m
                simpa using ratPadicMem_mul hp.out hnum_m hden_lam_inv
              have hz3_m : ratPadicMem p m z₃ := by
                have hrew : z₃ = (z₁ + z₂ + z₃) - (z₁ + z₂) := by ring
                rw [hrew]
                exact ratPadicMem_sub hp.out hsum_m (ratPadicMem_add hp.out hm₁ hm₂)
              dsimp [e₃]
              rw [← hz3_val, ← padicValNat_dvd_iff_le
                (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hz3_ne0))]
              have h1 : (((p ^ m : ℕ) : ℤ)) ∣ z₃.num := by simpa [Nat.cast_pow] using hz3_m.2
              exact Int.ofNat_dvd_left.mp h1
            have hl_2m : ratPadicMem p (2 * m) lam := by
              refine ratPadicMem_mono ?_ hlam_mem
              have : s_l ≤ E := hℓ_val_le
              dsimp [r_d, E] at *
              omega
            have hn_3m : ratPadicMem p (3 * m) nu := by
              refine ratPadicMem_mono ?_ hnu_mem
              dsimp [r_d]; omega
            have hl2_4m : ratPadicMem p (4 * m) (lam * lam) := by
              have h := ratPadicMem_mul hp.out hl_2m hl_2m
              convert h using 1; omega
            have hln_5m : ratPadicMem p (5 * m) (lam * nu) := by
              have h := ratPadicMem_mul hp.out hl_2m hn_3m
              convert h using 1; omega
            have hl2n_7m : ratPadicMem p (7 * m) ((lam * lam) * nu) := by
              have h := ratPadicMem_mul hp.out hl2_4m hn_3m
              convert h using 1; omega
            have hz3_m : ratPadicMem p m z₃ := ratPadicMem_mono hm_le_e3 hmem_z3
            rcases formalGroupParam_neg_add_mem W p hΔ hm (.some h₃) hker₃ hz3_m with
              ⟨hneg3_2m, hneg3_3m⟩
            rw [hsum_eq_neg3]
            have hdiff_split :
                formalGroupParam (-(WeierstrassCurve.Affine.Point.some h₃ : WQ.Point)) - (z₁ + z₂) =
                (formalGroupParam (-(WeierstrassCurve.Affine.Point.some h₃ : WQ.Point)) + z₃) -
                  (z₁ + z₂ + z₃) := by ring
            change ratPadicMem p (2 * m)
              (formalGroupParam (-(WeierstrassCurve.Affine.Point.some h₃ : WQ.Point)) - (z₁ + z₂)) ∧
              (W.a₁ = 0 → ratPadicMem p (3 * m)
                (formalGroupParam (-(WeierstrassCurve.Affine.Point.some h₃ : WQ.Point)) - (z₁ + z₂)))
            rw [hdiff_split]
            refine ⟨?_, ?_⟩
            · refine ratPadicMem_sub hp.out hneg3_2m ?_
              rw [hz_vieta]
              have hnum_2m : ratPadicMem p (2 * m)
                  (-((W.a₁ : ℚ) * lam + (W.a₃ : ℚ) * (lam * lam) + (W.a₂ : ℚ) * nu +
                    2 * (W.a₄ : ℚ) * (lam * nu) + 3 * (W.a₆ : ℚ) * ((lam * lam) * nu))) := by
                refine ratPadicMem_neg (ratPadicMem_add hp.out
                  (ratPadicMem_add hp.out
                    (ratPadicMem_add hp.out
                      (ratPadicMem_add hp.out ?_ ?_) ?_) ?_) ?_)
                · simpa using ratPadicMem_mul hp.out (ratPadicMem_intCast hp.out W.a₁) hl_2m
                · simpa using ratPadicMem_mul hp.out (ratPadicMem_intCast hp.out W.a₃)
                    (ratPadicMem_mono (by omega) hl2_4m)
                · simpa using ratPadicMem_mul hp.out (ratPadicMem_intCast hp.out W.a₂)
                    (ratPadicMem_mono (by omega) hn_3m)
                · have hc : ratPadicMem p 0 (2 * (W.a₄ : ℚ)) := by
                    simpa using ratPadicMem_mul hp.out h2_mem (ratPadicMem_intCast hp.out W.a₄)
                  simpa using ratPadicMem_mul hp.out hc (ratPadicMem_mono (by omega) hln_5m)
                · have hc : ratPadicMem p 0 (3 * (W.a₆ : ℚ)) := by
                    simpa using ratPadicMem_mul hp.out h3_mem (ratPadicMem_intCast hp.out W.a₆)
                  simpa using ratPadicMem_mul hp.out hc (ratPadicMem_mono (by omega) hl2n_7m)
              simpa using ratPadicMem_mul hp.out hnum_2m hden_lam_inv
            · intro ha1_0
              refine ratPadicMem_sub hp.out (hneg3_3m ha1_0) ?_
              rw [hz_vieta]
              have hnum_3m : ratPadicMem p (3 * m)
                  (-((W.a₁ : ℚ) * lam + (W.a₃ : ℚ) * (lam * lam) + (W.a₂ : ℚ) * nu +
                    2 * (W.a₄ : ℚ) * (lam * nu) + 3 * (W.a₆ : ℚ) * ((lam * lam) * nu))) := by
                rw [ha1_0]
                simp only [Int.cast_zero, zero_mul, zero_add]
                refine ratPadicMem_neg (ratPadicMem_add hp.out
                  (ratPadicMem_add hp.out (ratPadicMem_add hp.out ?_ ?_) ?_) ?_)
                · simpa using ratPadicMem_mul hp.out (ratPadicMem_intCast hp.out W.a₃)
                    (ratPadicMem_mono (by omega) hl2_4m)
                · simpa using ratPadicMem_mul hp.out (ratPadicMem_intCast hp.out W.a₂) hn_3m
                · have hc : ratPadicMem p 0 (2 * (W.a₄ : ℚ)) := by
                    simpa using ratPadicMem_mul hp.out h2_mem (ratPadicMem_intCast hp.out W.a₄)
                  simpa using ratPadicMem_mul hp.out hc (ratPadicMem_mono (by omega) hln_5m)
                · have hc : ratPadicMem p 0 (3 * (W.a₆ : ℚ)) := by
                    simpa using ratPadicMem_mul hp.out h3_mem (ratPadicMem_intCast hp.out W.a₆)
                  simpa using ratPadicMem_mul hp.out hc (ratPadicMem_mono (by omega) hl2n_7m)
              simpa using ratPadicMem_mul hp.out hnum_3m hden_lam_inv

/-- Iterated `k • P` formal-group congruence `z(k • P) ≡ k * z(P) (mod p^(3 e))` when `W.a₁ = 0`. -/
lemma formalGroupParam_nsmul_congr_of_a1_zero (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0) (ha₁ : W.a₁ = 0)
    {e : ℕ} (he : 1 ≤ e) {P : (W.map (Int.castRingHom ℚ)).toAffine.Point}
    (hker : weierstrassGoodReductionHom W p hΔ P = 0)
    (hmP : ratPadicMem p e (formalGroupParam P)) (k : ℕ) :
    weierstrassGoodReductionHom W p hΔ (k • P) = 0 ∧
    ratPadicMem p e (formalGroupParam (k • P)) ∧
    ratPadicMem p (3 * e) (formalGroupParam (k • P) - (k : ℚ) * formalGroupParam P) := by
  induction k with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · rw [zero_nsmul, map_zero]
      · rw [zero_nsmul, formalGroupParam_zero]
        exact ratPadicMem_zero hp.out e
      · rw [zero_nsmul, formalGroupParam_zero, Nat.cast_zero, zero_mul, sub_self]
        exact ratPadicMem_zero hp.out (3 * e)
  | succ k ih =>
      rcases ih with ⟨hker_k, hmem_k, hcongr_k⟩
      have hker_s : weierstrassGoodReductionHom W p hΔ ((k + 1) • P) = 0 := by
        rw [succ_nsmul, map_add, hker_k, hker, add_zero]
      have hstep := (formalGroupParam_add_congr W p hΔ he hker_k hker hmem_k hmP).2 ha₁
      rw [ ← succ_nsmul ] at hstep
      have hcongr_s : ratPadicMem p (3 * e)
          (formalGroupParam ((k + 1) • P) - ((k + 1 : ℕ) : ℚ) * formalGroupParam P) := by
        have hrew : formalGroupParam ((k + 1) • P) - ((k + 1 : ℕ) : ℚ) * formalGroupParam P =
            (formalGroupParam ((k + 1) • P) - (formalGroupParam (k • P) + formalGroupParam P)) +
            (formalGroupParam (k • P) - (k : ℚ) * formalGroupParam P) := by
          push_cast; ring
        rw [hrew]
        exact ratPadicMem_add hp.out hstep hcongr_k
      have hmem_s : ratPadicMem p e (formalGroupParam ((k + 1) • P)) := by
        have hkp1_mem : ratPadicMem p e (((k + 1 : ℕ) : ℚ) * formalGroupParam P) := by
          have hc : ratPadicMem p 0 (((k + 1 : ℕ) : ℚ)) := by
            simpa using ratPadicMem_intCast hp.out (k + 1)
          simpa using ratPadicMem_mul hp.out hc hmP
        have hrew : formalGroupParam ((k + 1) • P) =
            (formalGroupParam ((k + 1) • P) - ((k + 1 : ℕ) : ℚ) * formalGroupParam P) +
            ((k + 1 : ℕ) : ℚ) * formalGroupParam P := by ring
        rw [hrew]
        exact ratPadicMem_add hp.out (ratPadicMem_mono (by omega) hcongr_s) hkp1_mem
      exact ⟨hker_s, hmem_s, hcongr_s⟩

private lemma exact_padicVal_of_congr_higher {p e : ℕ} (hp : Nat.Prime p)
    {q r : ℚ} (hq_mem : ratPadicMem p e q) (hq_ne0 : q ≠ 0)
    (hq_val : padicValNat p q.num.natAbs = e)
    (hdiff : ratPadicMem p (e + 1) (r - q)) :
    r ≠ 0 ∧ ratPadicMem p e r ∧ padicValNat p r.num.natAbs = e := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hr_mem : ratPadicMem p e r := by
    have hrew : r = (r - q) + q := by ring
    rw [hrew]
    exact ratPadicMem_add hp (ratPadicMem_mono (by omega) hdiff) hq_mem
  let d_diff := r - q
  -- Write `r.num * q.den * d_diff.den = d_diff.num * q.den * r.den + q.num * d_diff.den * r.den`
  have hcross : r.num * ((q.den * d_diff.den : ℕ) : ℤ) =
      d_diff.num * ((q.den * r.den : ℕ) : ℤ) + q.num * ((d_diff.den * r.den : ℕ) : ℤ) := by
    have hdr : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hdq : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hdd : (d_diff.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d_diff.pos.ne'
    have hr_div : (r.num : ℚ) / (r.den : ℚ) =
        (d_diff.num : ℚ) / (d_diff.den : ℚ) + (q.num : ℚ) / (q.den : ℚ) := by
      rw [r.num_div_den, d_diff.num_div_den, q.num_div_den]
      dsimp [d_diff]; ring
    have hcq : (r.num : ℚ) * ((q.den : ℚ) * (d_diff.den : ℚ)) =
        ((d_diff.num : ℚ) * ((q.den : ℚ) * (r.den : ℚ)) +
          (q.num : ℚ) * ((d_diff.den : ℚ) * (r.den : ℚ))) := by
      have hm := congr_arg (fun t : ℚ => t * ((r.den : ℚ) * (q.den : ℚ) * (d_diff.den : ℚ))) hr_div
      dsimp only at hm
      field_simp [hdr, hdq, hdd] at hm
      linarith
    push_cast
    exact_mod_cast hcq
  have hnot_e1_q : ¬ (((p : ℤ) ^ (e + 1)) ∣ q.num) := by
    intro hd
    have h1 : p ^ (e + 1) ∣ q.num.natAbs :=
      Int.ofNat_dvd_left.mp (by simpa [Nat.cast_pow] using hd)
    have hle : e + 1 ≤ padicValNat p q.num.natAbs :=
      (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq_ne0))).mp h1
    omega
  have hnot_e1_r : ¬ (((p : ℤ) ^ (e + 1)) ∣ r.num) := by
    intro hdr1
    have hd_lhs : ((p : ℤ) ^ (e + 1)) ∣ r.num * ((q.den * d_diff.den : ℕ) : ℤ) :=
      dvd_mul_of_dvd_left hdr1 _
    have hd_d : ((p : ℤ) ^ (e + 1)) ∣ d_diff.num * ((q.den * r.den : ℕ) : ℤ) :=
      dvd_mul_of_dvd_left hdiff.2 _
    have hd_qprod : ((p : ℤ) ^ (e + 1)) ∣ q.num * ((d_diff.den * r.den : ℕ) : ℤ) := by
      have hrew : q.num * ((d_diff.den * r.den : ℕ) : ℤ) =
          r.num * ((q.den * d_diff.den : ℕ) : ℤ) - d_diff.num * ((q.den * r.den : ℕ) : ℤ) := by
        linarith
      rw [hrew]
      exact dvd_sub hd_lhs hd_d
    have hcop_den : Nat.Coprime (d_diff.den * r.den) p :=
      ((coprime_prime_iff_not_dvd hp).mpr hdiff.1).mul_left
        ((coprime_prime_iff_not_dvd hp).mpr hr_mem.1)
    have hcop_int : IsCoprime ((p : ℤ) ^ (e + 1)) ((d_diff.den * r.den : ℕ) : ℤ) :=
      Nat.Coprime.isCoprime (hcop_den.pow_right (e + 1)).symm
    exact hnot_e1_q (hcop_int.dvd_of_dvd_mul_right hd_qprod)
  have hr_ne0 : r ≠ 0 := fun h0 => hnot_e1_r (by rw [h0, Rat.zero_num]; exact dvd_zero _)
  have hrn_ne0 : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hr_ne0)
  have hle1 : e ≤ padicValNat p r.num.natAbs := by
    rw [← padicValNat_dvd_iff_le hrn_ne0]
    exact Int.ofNat_dvd_left.mp (by simpa [Nat.cast_pow] using hr_mem.2)
  have hnot_le2 : ¬ (e + 1 ≤ padicValNat p r.num.natAbs) := by
    intro hle2
    have h1 : p ^ (e + 1) ∣ r.num.natAbs := (padicValNat_dvd_iff_le hrn_ne0).mpr hle2
    have h2 : (((p ^ (e + 1) : ℕ) : ℤ)) ∣ (r.num.natAbs : ℤ) := Int.ofNat_dvd.mpr h1
    rw [Nat.cast_pow] at h2
    exact hnot_e1_r (dvd_trans h2 (Int.natAbs_dvd.mpr (dvd_refl r.num)))
  exact ⟨hr_ne0, hr_mem, by omega⟩

/-- **Formal-Group Torsion-Freeness of `ker(red_p)` Across All Good Primes `p ≥ 2` (`W.a₁ = 0`)**:
For every integral Weierstrass curve `W : WeierstrassCurve ℤ` with `W.a₁ = 0` and every prime `p ≥ 2`
of good reduction (`(W.map (Int.castRingHom (ZMod p))).Δ ≠ 0`), the kernel of reduction
`ker(weierstrassGoodReductionHom W p hΔ)` is **completely torsion-free** (`n • T = 0, n ≠ 0 ⟹ T = 0`). -/
theorem formalGroupKernel_torsionFree_of_a1_zero (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0) (ha₁ : W.a₁ = 0)
    {T : (W.map (Int.castRingHom ℚ)).toAffine.Point}
    (hker : weierstrassGoodReductionHom W p hΔ T = 0)
    (htors : ∃ n : ℕ, n ≠ 0 ∧ n • T = 0) :
    T = 0 := by
  by_contra hT_ne0
  let WQ := (W.map (Int.castRingHom ℚ)).toAffine
  -- Step A: If `P ∈ ker(red_p) \ {0}`, then `p • P ∈ ker(red_p) \ {0}`
  have hmul_p_ne0 : ∀ {P : WQ.Point},
      weierstrassGoodReductionHom W p hΔ P = 0 → P ≠ 0 →
      weierstrassGoodReductionHom W p hΔ (p • P) = 0 ∧ p • P ≠ 0 := by
    intro P hkerP hP_ne
    cases P with
    | zero => exact absurd rfl hP_ne
    | @some x y hP =>
        rcases formalGroupParam_some_ker_details W p hΔ hP hkerP with
          ⟨he_pos, _, _, _, _, hz_ne0, hz_val, hmP, _⟩
        let e := padicValNat p y.den - padicValNat p x.den
        rcases formalGroupParam_nsmul_congr_of_a1_zero W p hΔ ha₁ he_pos hkerP hmP p with
          ⟨hker_pP, _, hcongr_p⟩
        -- `(p : ℚ) * z(P)` has exact valuation `e + 1`, and `3 * e ≥ e + 2`!
        let pz : ℚ := (p : ℚ) * formalGroupParam (WeierstrassCurve.Affine.Point.some hP)
        have hpz_mem : ratPadicMem p (e + 1) pz := by
          have hp_mem : ratPadicMem p 1 (p : ℚ) :=
            ⟨by rw [Rat.den_natCast]; exact hp.out.not_dvd_one,
              by rw [Rat.num_natCast, pow_one]⟩
          have h := ratPadicMem_mul hp.out hp_mem hmP
          convert h using 1; omega
        have hpz_val : pz ≠ 0 ∧ padicValNat p pz.num.natAbs = e + 1 := by
          rcases hmP.2 with ⟨c, hc⟩
          have hc_nd : ¬ ((p : ℤ) ∣ c) := by
            rintro ⟨d_c, rfl⟩
            have hd_succ : p ^ (e + 1) ∣ (formalGroupParam (.some hP)).num.natAbs := by
              have hint : (((p ^ (e + 1) : ℕ) : ℤ)) ∣ (formalGroupParam (.some hP)).num := by
                rw [Nat.cast_pow, hc, pow_succ]
                exact ⟨d_c, by ring⟩
              exact Int.ofNat_dvd_left.mp hint
            have hle : e + 1 ≤ padicValNat p (formalGroupParam (.some hP)).num.natAbs :=
              (padicValNat_dvd_iff_le
                (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hz_ne0))).mp hd_succ
            rw [hz_val] at hle
            dsimp [e] at hle
            omega
          have hpz_eq : pz =
              (((p : ℤ) ^ (e + 1) * c : ℤ) : ℚ) /
                ((((formalGroupParam (.some hP)).den : ℕ)) : ℚ) := by
            dsimp [pz]
            have hz_div : formalGroupParam (.some hP) =
                ((formalGroupParam (.some hP)).num : ℚ) /
                  ((formalGroupParam (.some hP)).den : ℚ) :=
              (formalGroupParam (.some hP)).num_div_den.symm
            conv_lhs => rw [hz_div]
            rw [hc, pow_succ]
            push_cast
            ring
          exact (ratPadicMem_of_eq_mul_pow_div hp.out c
            (formalGroupParam (.some hP)).pos.ne' hmP.1 hpz_eq).2 hc_nd
        have h3e_ge : e + 2 ≤ 3 * e := by omega
        rcases exact_padicVal_of_congr_higher hp.out hpz_mem hpz_val.1 hpz_val.2
          (ratPadicMem_mono h3e_ge hcongr_p) with ⟨hz_pP_ne0, _, _⟩
        refine ⟨hker_pP, ?_⟩
        intro hpP0
        rw [hpP0] at hz_pP_ne0
        exact hz_pP_ne0 rfl
  -- Step B: Iterate `r` times so `p^r • T ∈ ker(red_p) \ {0}`
  have hpow_p_ne0 : ∀ (r : ℕ),
      weierstrassGoodReductionHom W p hΔ ((p ^ r) • T) = 0 ∧ (p ^ r) • T ≠ 0 := by
    intro r
    induction r with
    | zero =>
        rw [pow_zero, one_nsmul]
        exact ⟨hker, hT_ne0⟩
    | succ r ih =>
        rw [pow_succ', mul_nsmul']
        exact hmul_p_ne0 ih.1 ih.2
  -- Step C: If `P ∈ ker(red_p) \ {0}` and `¬ (p ∣ m₀)`, then `m₀ • P ≠ 0`
  have hcop_ne0 : ∀ {P : WQ.Point} {m₀ : ℕ},
      weierstrassGoodReductionHom W p hΔ P = 0 → P ≠ 0 → m₀ ≠ 0 → ¬ (p ∣ m₀) → m₀ • P ≠ 0 := by
    intro P m₀ hkerP hP_ne hm0_ne hm0_nd
    cases P with
    | zero => exact absurd rfl hP_ne
    | @some x y hP =>
        rcases formalGroupParam_some_ker_details W p hΔ hP hkerP with
          ⟨he_pos, _, _, _, _, hz_ne0, hz_val, hmP, _⟩
        let e := padicValNat p y.den - padicValNat p x.den
        rcases formalGroupParam_nsmul_congr_of_a1_zero W p hΔ ha₁ he_pos hkerP hmP m₀ with
          ⟨_, _, hcongr_m0⟩
        let mz : ℚ := (m₀ : ℚ) * formalGroupParam (WeierstrassCurve.Affine.Point.some hP)
        rcases hmP.2 with ⟨c, hc⟩
        have hc_nd : ¬ ((p : ℤ) ∣ c) := by
          rintro ⟨d_c, rfl⟩
          have hd_succ : p ^ (e + 1) ∣ (formalGroupParam (.some hP)).num.natAbs := by
            have hint : (((p ^ (e + 1) : ℕ) : ℤ)) ∣ (formalGroupParam (.some hP)).num := by
              rw [Nat.cast_pow, hc, pow_succ]
              exact ⟨d_c, by ring⟩
            exact Int.ofNat_dvd_left.mp hint
          have hle : e + 1 ≤ padicValNat p (formalGroupParam (.some hP)).num.natAbs :=
            (padicValNat_dvd_iff_le
              (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hz_ne0))).mp hd_succ
          rw [hz_val] at hle
          dsimp [e] at hle
          omega
        have hmc_nd : ¬ ((p : ℤ) ∣ ((m₀ : ℤ) * c)) := by
          intro hd
          rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_mul.mp hd with hm_d | hc_d
          · exact hm0_nd (Int.ofNat_dvd.mp hm_d)
          · exact hc_nd hc_d
        have hmz_eq : mz =
            (((p : ℤ) ^ e * ((m₀ : ℤ) * c) : ℤ) : ℚ) /
              ((((formalGroupParam (.some hP)).den : ℕ)) : ℚ) := by
          dsimp [mz]
          have hz_div : formalGroupParam (.some hP) =
              ((formalGroupParam (.some hP)).num : ℚ) /
                ((formalGroupParam (.some hP)).den : ℚ) :=
            (formalGroupParam (.some hP)).num_div_den.symm
          conv_lhs => rw [hz_div]
          rw [hc]
          push_cast
          ring
        rcases ratPadicMem_of_eq_mul_pow_div hp.out ((m₀ : ℤ) * c)
          (formalGroupParam (.some hP)).pos.ne' hmP.1 hmz_eq with ⟨hmz_mem, hmz_fn⟩
        rcases hmz_fn hmc_nd with ⟨hmz_ne0, hmz_val⟩
        rcases exact_padicVal_of_congr_higher hp.out hmz_mem hmz_ne0 hmz_val
          (ratPadicMem_mono (by omega) hcongr_m0) with ⟨hz_m0P_ne0, _, _⟩
        intro hm0P0
        rw [hm0P0] at hz_m0P_ne0
        exact hz_m0P_ne0 rfl
  -- Combine Steps B and C on `n = p^(padicValNat p n) * m₀`
  rcases htors with ⟨n, hn_ne0, hnT0⟩
  rcases nat_eq_prime_pow_mul_not_dvd hp.out hn_ne0 with ⟨m₀, hn_eq, hm0_ne, hm0_nd⟩
  let r := padicValNat p n
  change n = p ^ r * m₀ at hn_eq
  rw [hn_eq, mul_comm, mul_nsmul'] at hnT0
  rcases hpow_p_ne0 r with ⟨hker_pr, hne_pr⟩
  exact hcop_ne0 hker_pr hne_pr hm0_ne hm0_nd hnT0

/-- Explicit bijection between nonsingular points `W.toAffine.Point` over `ZMod p` (`W.Δ ≠ 0`) and
`Option { q : ZMod p × ZMod p // W.toAffine.Equation q.1 q.2 }`. -/
def weierstrassZModPointEquivOption {p : ℕ} (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0) :
    W.toAffine.Point ≃ Option { q : ZMod p × ZMod p // W.toAffine.Equation q.1 q.2 } where
  toFun
    | 0 => none
    | .some (x := x) (y := y) h => some ⟨(x, y), h.1⟩
  invFun
    | none => 0
    | some ⟨(x, y), heq⟩ => .some ((W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp heq)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨⟨_, _⟩, _⟩) <;> rfl

lemma natCard_weierstrassZModPoint {p : ℕ} [NeZero p]
    (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0) :
    Nat.card W.toAffine.Point =
      Nat.card { q : ZMod p × ZMod p // W.toAffine.Equation q.1 q.2 } + 1 := by
  letI : DecidablePred (fun q : ZMod p × ZMod p => W.toAffine.Equation q.1 q.2) :=
    Classical.decPred _
  letI : Fintype { q : ZMod p × ZMod p // W.toAffine.Equation q.1 q.2 } := Subtype.fintype _
  rw [Nat.card_congr (weierstrassZModPointEquivOption W hΔ), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_option]

private lemma ratModNat_eq_zero_of_ratPadicMem {p k : ℕ}
    {q : ℚ} (hq : ratPadicMem p k q) :
    ratModNat (p ^ k) q = 0 := by
  unfold ratModNat
  have hnum0 : (q.num : ZMod (p ^ k)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
    exact hq.2
  rw [hnum0, zero_mul]

/-- **Buium's Mod-`p` Elliptic Formal-Logarithm Differential Character `E(ℚ) →+ ZMod p`**:
Sends `P ∈ E(ℚ)` into `ker(red_p)` via `N_p = #E(𝔽_p)` and extracts the leading normalized
formal-group logarithm digit `(z(N_p • P) / p) mod p ∈ ZMod p` across **all** good primes `p ≥ 2`. -/
def ellipticBuiumModChar (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0) :
    (W.map (Int.castRingHom ℚ)).toAffine.Point →+ ZMod p where
  toFun P :=
    let Np := Nat.card ((W.map (Int.castRingHom (ZMod p))).toAffine.Point)
    ratModNat p (formalGroupParam (Np • P) / (p : ℚ))
  map_zero' := by
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    simp only [nsmul_zero, formalGroupParam, zero_div]
    simpa using ratModNat_intCast p 0
  map_add' := by
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    intro P₁ P₂
    let Wp := (W.map (Int.castRingHom (ZMod p))).toAffine
    let Np := Nat.card Wp.Point
    have hker1 : weierstrassGoodReductionHom W p hΔ (Np • P₁) = 0 := by
      rw [map_nsmul, card_nsmul_eq_zero']
    have hker2 : weierstrassGoodReductionHom W p hΔ (Np • P₂) = 0 := by
      rw [map_nsmul, card_nsmul_eq_zero']
    have hm1 : ratPadicMem p 1 (formalGroupParam (Np • P₁)) :=
      formalGroupParam_mem_of_ker W p hΔ _ hker1
    have hm2 : ratPadicMem p 1 (formalGroupParam (Np • P₂)) :=
      formalGroupParam_mem_of_ker W p hΔ _ hker2
    have hcongr2 := (formalGroupParam_add_congr W p hΔ (le_refl 1) hker1 hker2 hm1 hm2).1
    rw [← nsmul_add] at hcongr2
    have hdiv_mem : ratPadicMem p 1
        (formalGroupParam (Np • (P₁ + P₂)) / (p : ℚ) -
          (formalGroupParam (Np • P₁) / (p : ℚ) + formalGroupParam (Np • P₂) / (p : ℚ))) := by
      have hrew : formalGroupParam (Np • (P₁ + P₂)) / (p : ℚ) -
          (formalGroupParam (Np • P₁) / (p : ℚ) + formalGroupParam (Np • P₂) / (p : ℚ)) =
          (formalGroupParam (Np • (P₁ + P₂)) -
            (formalGroupParam (Np • P₁) + formalGroupParam (Np • P₂))) / (p : ℚ) := by ring
      rw [hrew]
      exact ratPadicMem_div_prime hp.out (by simpa using hcongr2)
    have hq1 : ratPadicMem p 0 (formalGroupParam (Np • P₁) / (p : ℚ)) :=
      ratPadicMem_div_prime hp.out hm1
    have hq2 : ratPadicMem p 0 (formalGroupParam (Np • P₂) / (p : ℚ)) :=
      ratPadicMem_div_prime hp.out hm2
    have hq12 : ratPadicMem p 0 (formalGroupParam (Np • (P₁ + P₂)) / (p : ℚ)) := by
      have hker12 : weierstrassGoodReductionHom W p hΔ (Np • (P₁ + P₂)) = 0 := by
        rw [map_nsmul, card_nsmul_eq_zero']
      exact ratPadicMem_div_prime hp.out (formalGroupParam_mem_of_ker W p hΔ _ hker12)
    have hc1 : Nat.Coprime (formalGroupParam (Np • P₁) / (p : ℚ)).den p :=
      (coprime_prime_iff_not_dvd hp.out).mpr hq1.1
    have hc2 : Nat.Coprime (formalGroupParam (Np • P₂) / (p : ℚ)).den p :=
      (coprime_prime_iff_not_dvd hp.out).mpr hq2.1
    have hc12 : Nat.Coprime (formalGroupParam (Np • (P₁ + P₂)) / (p : ℚ)).den p :=
      (coprime_prime_iff_not_dvd hp.out).mpr hq12.1
    rcases ratModNat_add hc1 hc2 with ⟨hcs, hvs⟩
    have hsub_val := (ratModNat_sub hc12 hcs).2
    have hz : ratModNat p
        (formalGroupParam (Np • (P₁ + P₂)) / (p : ℚ) -
          (formalGroupParam (Np • P₁) / (p : ℚ) + formalGroupParam (Np • P₂) / (p : ℚ))) = 0 := by
      have hz1 := ratModNat_eq_zero_of_ratPadicMem hdiv_mem
      rwa [pow_one] at hz1
    rw [hz, hvs] at hsub_val
    exact sub_eq_zero.mp hsub_val.symm

/-- **Buium's Second-Order Mod-`p^2` Elliptic Formal-Logarithm Differential Character `E(ℚ) →+ ZMod (p^2)`**:
When `W.a₁ = 0`, the vanishing quadratic formal-group term lifts `(z(N_p • P) / p) mod p^2` to an
exact `AddMonoidHom` into `ZMod (p ^ 2)` across **all** good primes `p ≥ 2`. -/
def ellipticBuiumModSqChar (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0) (ha₁ : W.a₁ = 0) :
    (W.map (Int.castRingHom ℚ)).toAffine.Point →+ ZMod (p ^ 2) where
  toFun P :=
    let Np := Nat.card ((W.map (Int.castRingHom (ZMod p))).toAffine.Point)
    ratModNat (p ^ 2) (formalGroupParam (Np • P) / (p : ℚ))
  map_zero' := by
    haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
    simp only [nsmul_zero, formalGroupParam, zero_div]
    simpa using ratModNat_intCast (p ^ 2) 0
  map_add' := by
    haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
    intro P₁ P₂
    let Wp := (W.map (Int.castRingHom (ZMod p))).toAffine
    let Np := Nat.card Wp.Point
    have hker1 : weierstrassGoodReductionHom W p hΔ (Np • P₁) = 0 := by
      rw [map_nsmul, card_nsmul_eq_zero']
    have hker2 : weierstrassGoodReductionHom W p hΔ (Np • P₂) = 0 := by
      rw [map_nsmul, card_nsmul_eq_zero']
    have hm1 : ratPadicMem p 1 (formalGroupParam (Np • P₁)) :=
      formalGroupParam_mem_of_ker W p hΔ _ hker1
    have hm2 : ratPadicMem p 1 (formalGroupParam (Np • P₂)) :=
      formalGroupParam_mem_of_ker W p hΔ _ hker2
    have hcongr3 := (formalGroupParam_add_congr W p hΔ (le_refl 1) hker1 hker2 hm1 hm2).2 ha₁
    rw [← nsmul_add] at hcongr3
    have hdiv_mem : ratPadicMem p 2
        (formalGroupParam (Np • (P₁ + P₂)) / (p : ℚ) -
          (formalGroupParam (Np • P₁) / (p : ℚ) + formalGroupParam (Np • P₂) / (p : ℚ))) := by
      have hrew : formalGroupParam (Np • (P₁ + P₂)) / (p : ℚ) -
          (formalGroupParam (Np • P₁) / (p : ℚ) + formalGroupParam (Np • P₂) / (p : ℚ)) =
          (formalGroupParam (Np • (P₁ + P₂)) -
            (formalGroupParam (Np • P₁) + formalGroupParam (Np • P₂))) / (p : ℚ) := by ring
      rw [hrew]
      exact ratPadicMem_div_prime hp.out (by simpa using hcongr3)
    have hq1 : ratPadicMem p 0 (formalGroupParam (Np • P₁) / (p : ℚ)) :=
      ratPadicMem_div_prime hp.out hm1
    have hq2 : ratPadicMem p 0 (formalGroupParam (Np • P₂) / (p : ℚ)) :=
      ratPadicMem_div_prime hp.out hm2
    have hq12 : ratPadicMem p 0 (formalGroupParam (Np • (P₁ + P₂)) / (p : ℚ)) := by
      have hker12 : weierstrassGoodReductionHom W p hΔ (Np • (P₁ + P₂)) = 0 := by
        rw [map_nsmul, card_nsmul_eq_zero']
      exact ratPadicMem_div_prime hp.out (formalGroupParam_mem_of_ker W p hΔ _ hker12)
    have hc1 : Nat.Coprime (formalGroupParam (Np • P₁) / (p : ℚ)).den (p ^ 2) :=
      (coprime_prime_pow_iff_not_dvd hp.out (by decide)).mpr hq1.1
    have hc2 : Nat.Coprime (formalGroupParam (Np • P₂) / (p : ℚ)).den (p ^ 2) :=
      (coprime_prime_pow_iff_not_dvd hp.out (by decide)).mpr hq2.1
    have hc12 : Nat.Coprime (formalGroupParam (Np • (P₁ + P₂)) / (p : ℚ)).den (p ^ 2) :=
      (coprime_prime_pow_iff_not_dvd hp.out (by decide)).mpr hq12.1
    rcases ratModNat_add hc1 hc2 with ⟨hcs, hvs⟩
    have hsub_val := (ratModNat_sub hc12 hcs).2
    have hz : ratModNat (p ^ 2)
        (formalGroupParam (Np • (P₁ + P₂)) / (p : ℚ) -
          (formalGroupParam (Np • P₁) / (p : ℚ) + formalGroupParam (Np • P₂) / (p : ℚ))) = 0 :=
      ratModNat_eq_zero_of_ratPadicMem hdiv_mem
    rw [hz, hvs] at hsub_val
    exact sub_eq_zero.mp hsub_val.symm

/-- **Buium Elliptic Character Torsion Annihilation & Origin-Invariant Balanced `r`-Leg Linearity**:
When `W.a₁ = 0`, both `ellipticBuiumModChar` and `ellipticBuiumModSqChar` annihilate every rational
torsion point `T ∈ E(ℚ)_tors` identically and commute linearly with origin-shifted balanced
`r`-leg signed shtuka divisors `∑ μ_i • (P_i - O')`. -/
theorem ellipticBuiumChar_torsion_zero_and_multiLeg_linearity
    (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0) (ha₁ : W.a₁ = 0) :
    (∀ T : (W.map (Int.castRingHom ℚ)).toAffine.Point,
      (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) →
        ellipticBuiumModChar W p hΔ T = 0 ∧
        ellipticBuiumModSqChar W p hΔ ha₁ T = 0) ∧
    (∀ {r : ℕ} {μ : Fin r → ℤ}, (∑ i : Fin r, μ i) = 0 →
      ∀ (P : Fin r → (W.map (Int.castRingHom ℚ)).toAffine.Point)
        (O' : (W.map (Int.castRingHom ℚ)).toAffine.Point),
        ellipticBuiumModSqChar W p hΔ ha₁
          (signedLegDivisor μ (fun i => recentre O' (P i))) =
          ∑ i : Fin r, μ i • ellipticBuiumModSqChar W p hΔ ha₁ (P i)) := by
  refine ⟨?_, ?_⟩
  · intro T ⟨n, hn0, hnT⟩
    let Np := Nat.card ((W.map (Int.castRingHom (ZMod p))).toAffine.Point)
    have hker : weierstrassGoodReductionHom W p hΔ (Np • T) = 0 := by
      rw [map_nsmul, card_nsmul_eq_zero']
    have htors_Np : ∃ m : ℕ, m ≠ 0 ∧ m • (Np • T) = 0 := by
      refine ⟨n, hn0, ?_⟩
      rw [← mul_nsmul', mul_comm, mul_nsmul', hnT, nsmul_zero]
    have hNp0 : Np • T = 0 :=
      formalGroupKernel_torsionFree_of_a1_zero W p hΔ ha₁ hker htors_Np
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
    refine ⟨?_, ?_⟩
    · change ratModNat p (formalGroupParam (Np • T) / (p : ℚ)) = 0
      rw [hNp0]; dsimp [formalGroupParam]; rw [zero_div]
      simpa using ratModNat_intCast p 0
    · change ratModNat (p ^ 2) (formalGroupParam (Np • T) / (p : ℚ)) = 0
      rw [hNp0]; dsimp [formalGroupParam]; rw [zero_div]
      simpa using ratModNat_intCast (p ^ 2) 0
  · intro r μ hsum P O'
    exact (buium_logCharacter_cocycle_cancellation_and_multiLeg_linearity.{0, 0, 0}.2.2.2
      (ellipticBuiumModSqChar W p hΔ ha₁) hsum P O')

/-!
## 4. End-to-End Unconditional Rational Rank `≥ 2` on Non-CM `389a1` & CM `E_lem^(17)`
-/

private def castAffinePointEquiv {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve F}
    (h : W₁ = W₂) : W₁.toAffine.Point ≃+ W₂.toAffine.Point :=
  h ▸ AddEquiv.refl _

private lemma nsmul_torsion_bound_of_curve_eq {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) (t : ℕ)
    (ht1 : ∀ T : W₁.toAffine.Point, (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) → t • T = 0) :
    ∀ T : W₂.toAffine.Point, (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) → t • T = 0 := by
  cases h
  exact ht1

private lemma linearIndependent_pair_of_curve_eq {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂)
    {Q₁ Q₂ : W₁.toAffine.Point} (hli : LinearIndependent ℤ ![Q₁, Q₂]) :
    LinearIndependent ℤ ![castAffinePointEquiv h Q₁, castAffinePointEquiv h Q₂] := by
  cases h
  exact hli

/-- **Unconditional Torsion-Freeness & Rational Mordell–Weil Rank `≥ 2` on Non-CM `curve389a1`**:
1. Every rational torsion point of `(curve389a1 ℚ).toAffine.Point` is `0` (`E_389(ℚ)_tors = {0}`),
   proved unconditionally via `weierstrassGoodReductionHom` at `p = 5` (`#E(𝔽_5) = 9`) and `p = 7`
   (`#E(𝔽_7) = 13`), formal-group torsion injectivity (`a₁ = 0`), and `3 * 9 - 2 * 13 = 1`.
2. The rational points `P₁ = (0, 0)` and `P₂ = (-1, 1)` in `(curve389a1 ℚ).toAffine.Point` satisfy
   **`LinearIndependent ℤ ![P₁, P₂]` unconditionally** (`rk E_389(ℚ) ≥ 2`), discharging all
   hypotheses of `curve389a1_mod11_bicyclic_nonDouble_and_rank_two` via `weierstrassGoodReductionHom`
   at `p = 11`. -/
theorem curve389a1_unconditional_torsionFree_and_rational_rank_two :
    (∀ T : (curve389a1 ℚ).toAffine.Point, (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) → T = 0) ∧
    (∃ P₁ P₂ : (curve389a1 ℚ).toAffine.Point, LinearIndependent ℤ ![P₁, P₂]) := by
  have hmap_Q : (curve389a1 ℤ).map (Int.castRingHom ℚ) = curve389a1 ℚ := by
    ext <;> simp [curve389a1]
  have hmap_p : ∀ (p : ℕ), (curve389a1 ℤ).map (Int.castRingHom (ZMod p)) = curve389a1 (ZMod p) := by
    intro p; ext <;> simp [curve389a1]
  rcases benchmark_389a1_eisenstein_bezout_and_buium_twoJet with
    ⟨⟨_, _, hΔ_ne⟩, ⟨_, _, hcard5, hcard7, _, _, _⟩, _, _⟩
  -- Part 1: Unconditional torsion-freeness on `((curve389a1 ℤ).map (Int.castRingHom ℚ)).toAffine.Point`
  have htors_1 : ∀ T' : ((curve389a1 ℤ).map (Int.castRingHom ℚ)).toAffine.Point,
      (∃ n : ℕ, n ≠ 0 ∧ n • T' = 0) → (1 : ℕ) • T' = 0 := by
    intro T' ⟨n, hn0, hnT'⟩
    rw [one_nsmul]
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hΔ5 : ((curve389a1 ℤ).map (Int.castRingHom (ZMod 5))).Δ ≠ 0 := by
      rw [hmap_p 5]; exact hΔ_ne (by decide) (by decide)
    have hΔ7 : ((curve389a1 ℤ).map (Int.castRingHom (ZMod 7))).Δ ≠ 0 := by
      rw [hmap_p 7]; exact hΔ_ne (by decide) (by decide)
    have hncard5 : Nat.card (((curve389a1 ℤ).map (Int.castRingHom (ZMod 5))).toAffine.Point) = 9 := by
      have heq5 : { q : ZMod 5 × ZMod 5 //
          ((curve389a1 ℤ).map (Int.castRingHom (ZMod 5))).toAffine.Equation q.1 q.2 } ≃
          curve389a1AffinePoints 5 := by
        refine Equiv.subtypeEquivRight fun q => ?_
        rw [hmap_p 5, WeierstrassCurve.Affine.equation_iff]
        dsimp [curve389a1]
        constructor <;> intro h <;> linear_combination h
      rw [natCard_weierstrassZModPoint _ hΔ5, Nat.card_congr heq5, Nat.card_eq_fintype_card, hcard5]
    have hncard7 : Nat.card (((curve389a1 ℤ).map (Int.castRingHom (ZMod 7))).toAffine.Point) = 13 := by
      have heq7 : { q : ZMod 7 × ZMod 7 //
          ((curve389a1 ℤ).map (Int.castRingHom (ZMod 7))).toAffine.Equation q.1 q.2 } ≃
          curve389a1AffinePoints 7 := by
        refine Equiv.subtypeEquivRight fun q => ?_
        rw [hmap_p 7, WeierstrassCurve.Affine.equation_iff]
        dsimp [curve389a1]
        constructor <;> intro h <;> linear_combination h
      rw [natCard_weierstrassZModPoint _ hΔ7, Nat.card_congr heq7, Nat.card_eq_fintype_card, hcard7]
    have h9_T' : (9 : ℕ) • T' = 0 := by
      have hker5 : weierstrassGoodReductionHom (curve389a1 ℤ) 5 hΔ5 ((9 : ℕ) • T') = 0 := by
        rw [map_nsmul, ← hncard5, card_nsmul_eq_zero']
      have ht9 : ∃ m : ℕ, m ≠ 0 ∧ m • ((9 : ℕ) • T') = 0 :=
        ⟨n, hn0, by rw [← mul_nsmul', mul_comm, mul_nsmul', hnT', nsmul_zero]⟩
      exact formalGroupKernel_torsionFree_of_a1_zero (curve389a1 ℤ) 5 hΔ5 rfl hker5 ht9
    have h13_T' : (13 : ℕ) • T' = 0 := by
      have hker7 : weierstrassGoodReductionHom (curve389a1 ℤ) 7 hΔ7 ((13 : ℕ) • T') = 0 := by
        rw [map_nsmul, ← hncard7, card_nsmul_eq_zero']
      have ht13 : ∃ m : ℕ, m ≠ 0 ∧ m • ((13 : ℕ) • T') = 0 :=
        ⟨n, hn0, by rw [← mul_nsmul', mul_comm, mul_nsmul', hnT', nsmul_zero]⟩
      exact formalGroupKernel_torsionFree_of_a1_zero (curve389a1 ℤ) 7 hΔ7 rfl hker7 ht13
    have h27 : (27 : ℕ) • T' = 0 := by
      rw [show (27 : ℕ) = 3 * 9 by decide, mul_nsmul', h9_T', nsmul_zero]
    have h26 : (26 : ℕ) • T' = 0 := by
      rw [show (26 : ℕ) = 2 * 13 by decide, mul_nsmul', h13_T', nsmul_zero]
    calc T' = (26 + 1 : ℕ) • T' - (26 : ℕ) • T' := by rw [add_nsmul, one_nsmul, add_sub_cancel_left]
      _ = (27 : ℕ) • T' - (26 : ℕ) • T' := rfl
      _ = 0 := by rw [h27, h26, sub_zero]
  have htors_free : ∀ T : (curve389a1 ℚ).toAffine.Point, (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) → T = 0 := by
    intro T hT
    have h1 := nsmul_torsion_bound_of_curve_eq hmap_Q 1 htors_1 T hT
    rwa [one_nsmul] at h1
  -- Part 2: Unconditional rational rank `≥ 2` on `P₁ = (0, 0)` and `P₂ = (-1, 1)`
  refine ⟨htors_free, ?_⟩
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hΔ11 : ((curve389a1 ℤ).map (Int.castRingHom (ZMod 11))).Δ ≠ 0 := by
    rw [hmap_p 11]; exact hΔ_ne (by decide) (by decide)
  have hnsQ1 : ((curve389a1 ℤ).map (Int.castRingHom ℚ)).toAffine.Nonsingular ((0 : ℤ) : ℚ) ((0 : ℤ) : ℚ) := by
    rw [hmap_Q, WeierstrassCurve.Affine.nonsingular_iff]
    simp [curve389a1, WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.evalEval_polynomial]
  have hnsQ2 : ((curve389a1 ℤ).map (Int.castRingHom ℚ)).toAffine.Nonsingular ((-1 : ℤ) : ℚ) ((1 : ℤ) : ℚ) := by
    rw [hmap_Q, WeierstrassCurve.Affine.nonsingular_iff]
    simp [curve389a1, WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.evalEval_polynomial]
    norm_num
  have hnsFp1 : ((curve389a1 ℤ).map (Int.castRingHom (ZMod 11))).toAffine.Nonsingular ((0 : ℤ) : ZMod 11) ((0 : ℤ) : ZMod 11) := by
    rw [hmap_p 11, WeierstrassCurve.Affine.nonsingular_iff]
    simp [curve389a1, WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.evalEval_polynomial]
  have hnsFp2 : ((curve389a1 ℤ).map (Int.castRingHom (ZMod 11))).toAffine.Nonsingular ((-1 : ℤ) : ZMod 11) ((1 : ℤ) : ZMod 11) := by
    rw [hmap_p 11, WeierstrassCurve.Affine.nonsingular_iff]
    simp [curve389a1, WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.evalEval_polynomial]
    decide
  let Q₁ : ((curve389a1 ℤ).map (Int.castRingHom ℚ)).toAffine.Point := .some hnsQ1
  let Q₂ : ((curve389a1 ℤ).map (Int.castRingHom ℚ)).toAffine.Point := .some hnsQ2
  have hred1 := weierstrassGoodReductionHom_some_int (curve389a1 ℤ) 11 hΔ11 0 0 hnsQ1 hnsFp1
  have hred2 := weierstrassGoodReductionHom_some_int (curve389a1 ℤ) 11 hΔ11 (-1) 1 hnsQ2 hnsFp2
  have hli_mapped : LinearIndependent ℤ ![Q₁, Q₂] := by
    let red11 := weierstrassGoodReductionHom (curve389a1 ℤ) 11 hΔ11
    have hdbl_x_not : ∀ (x y : ZMod 11),
        y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x → y ≠ -y - 1 →
        let ℓ := (3 * x ^ 2 + 2 * x - 2) / (y - (-y - 1))
        let x₃ := ℓ ^ 2 - 1 - x - x
        x₃ ≠ 0 ∧ x₃ ≠ -1 ∧ x₃ ≠ 1 := by decide
    let W11 := ((curve389a1 ℤ).map (Int.castRingHom (ZMod 11))).toAffine
    have hno_dbl : ∀ {x₀ y₀ : ZMod 11} (h₀ : W11.Nonsingular x₀ y₀),
        (x₀ = 0 ∨ x₀ = -1 ∨ x₀ = 1) →
        ∀ Q : W11.Point, Q + Q ≠ WeierstrassCurve.Affine.Point.some h₀ := by
      intro x₀ y₀ h₀ hx₀ Q hQQ
      cases Q with
      | zero =>
          change (0 : W11.Point) + 0 = _ at hQQ
          rw [zero_add] at hQQ; cases hQQ
      | @some x y hQ =>
          by_cases hy : y = W11.negY x y
          · rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy] at hQQ; cases hQQ
          · rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy,
              WeierstrassCurve.Affine.Point.some.injEq] at hQQ
            have heq_c : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x := by
              have hE : W11.Equation x y := hQ.1
              simp [W11, curve389a1, WeierstrassCurve.map, WeierstrassCurve.Affine.Equation,
                WeierstrassCurve.Affine.evalEval_polynomial] at hE
              linear_combination hE
            have hy' : y ≠ -y - 1 := by
              intro hb; apply hy
              simp [W11, curve389a1, WeierstrassCurve.map, WeierstrassCurve.Affine.negY]
              exact hb
            have hx_eq : W11.addX x x (W11.slope x x y y) =
                ((3 * x ^ 2 + 2 * x - 2) / (y - (-y - 1))) ^ 2 - 1 - x - x := by
              rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
              simp [W11, curve389a1, WeierstrassCurve.map, WeierstrassCurve.Affine.addX,
                WeierstrassCurve.Affine.negY]
              ring
            have hnot := hdbl_x_not x y heq_c hy'
            dsimp only at hnot
            rw [← hx_eq, hQQ.1] at hnot
            rcases hx₀ with rfl | rfl | rfl
            · exact hnot.1 rfl
            · exact hnot.2.1 rfl
            · exact hnot.2.2 rfl
    have hnsFp12 : W11.Nonsingular 1 0 := by
      rw [WeierstrassCurve.Affine.nonsingular_iff]
      simp [W11, curve389a1, WeierstrassCurve.map, WeierstrassCurve.Affine.Equation,
        WeierstrassCurve.Affine.evalEval_polynomial]
      decide
    have hadd12 : (WeierstrassCurve.Affine.Point.some hnsFp1 : W11.Point) + .some hnsFp2 =
        .some hnsFp12 := by
      have hx_ne : ((0 : ℤ) : ZMod 11) ≠ ((-1 : ℤ) : ZMod 11) := by decide
      rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne,
        WeierstrassCurve.Affine.Point.some.injEq]
      simp [W11, curve389a1, WeierstrassCurve.map, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY]
    apply nonDouble_mod_group_certifies_rank_two (by decide : Odd 1) htors_1 Q₁ Q₂ red11
    · change ∀ Q : W11.Point, Q + Q ≠ red11 Q₁
      rw [hred1]
      exact hno_dbl hnsFp1 (Or.inl (by decide))
    · change ∀ Q : W11.Point, Q + Q ≠ red11 Q₂
      rw [hred2]
      exact hno_dbl hnsFp2 (Or.inr (Or.inl (by decide)))
    · change ∀ Q : W11.Point, Q + Q ≠ red11 Q₁ + red11 Q₂
      rw [hred1, hred2, hadd12]
      exact hno_dbl hnsFp12 (Or.inr (Or.inr rfl))
  exact ⟨castAffinePointEquiv hmap_Q Q₁, castAffinePointEquiv hmap_Q Q₂,
    linearIndependent_pair_of_curve_eq hmap_Q hli_mapped⟩

/-- **Mod-`ℓ` Double-Image `2G` Rank-2 Certifier**:
Let `A` be any commutative group whose torsion subgroup has exponent `t` coprime to a prime `ℓ`,
and let `red : A →+ G` be any homomorphism into a commutative group `G` such that `ℓ • (Q + Q) = 0`
for every `Q : G`. If `R₂ = red P₂ + red P₂ ≠ 0` and `(k.val : ℕ) • R₂ ≠ -(red P₁ + red P₁)` for
every `k : Fin ℓ`, then `![P₁, P₂]` is **`ℤ`-linearly independent in `A`** (`rank ≥ 2`). -/
theorem doubleImage_prime_certifies_rank_two
    {A G : Type*} [AddCommGroup A] [AddCommGroup G]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {t : ℕ} (hcop : Nat.Coprime t ℓ)
    (htors : ∀ x : A, (∃ n : ℕ, n ≠ 0 ∧ n • x = 0) → t • x = 0)
    (P₁ P₂ : A) (red : A →+ G)
    (hℓ_dbl : ∀ Q : G, ℓ • (Q + Q) = 0)
    (hR2_ne0 : red P₂ + red P₂ ≠ 0)
    (hk_ne : ∀ k : Fin ℓ, (k.val : ℕ) • (red P₂ + red P₂) ≠ -(red P₁ + red P₁)) :
    LinearIndependent ℤ ![P₁, P₂] := by
  haveI : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  haveI : Fact (1 < ℓ) := ⟨hℓ.out.one_lt⟩
  let twoSub : AddSubgroup G :=
    { carrier := { v : G | ∃ Q : G, Q + Q = v }
      add_mem' := by rintro _ _ ⟨Q₁, rfl⟩ ⟨Q₂, rfl⟩; exact ⟨Q₁ + Q₂, by abel⟩
      zero_mem' := ⟨0, add_zero 0⟩
      neg_mem' := by rintro _ ⟨Q, rfl⟩; exact ⟨-Q, by abel⟩ }
  have hcoe_nsmul : ∀ (m : ℕ) (v : twoSub), ((m • v : twoSub) : G) = m • (v : G) := by
    intro m v
    induction m with
    | zero => rfl
    | succ m ih => rw [succ_nsmul, succ_nsmul, AddSubgroup.coe_add, ih]
  have hℓ_zero : ∀ v : twoSub, ℓ • v = 0 := by
    rintro ⟨v, ⟨Q, rfl⟩⟩
    ext
    rw [hcoe_nsmul]
    exact hℓ_dbl Q
  letI : Module (ZMod ℓ) twoSub :=
    { smul := fun c v => c.val • v
      one_smul := fun v => by
        change (1 : ZMod ℓ).val • v = v
        rw [ZMod.val_one ℓ, one_nsmul]
      mul_smul := fun a b v => by
        change ((a * b).val : ℕ) • v = a.val • (b.val • v)
        rw [← mul_nsmul', ZMod.val_mul]
        have hdiv : a.val * b.val = ℓ * ((a.val * b.val) / ℓ) + (a.val * b.val) % ℓ :=
          (Nat.div_add_mod (a.val * b.val) ℓ).symm
        conv_rhs => rw [hdiv]
        rw [add_nsmul, mul_nsmul', hℓ_zero, zero_add]
      smul_zero := fun c => nsmul_zero c.val
      smul_add := fun c x y => nsmul_add x y c.val
      add_smul := fun a b v => by
        change ((a + b).val : ℕ) • v = a.val • v + b.val • v
        rw [← add_nsmul, ZMod.val_add]
        have hdiv : a.val + b.val = ℓ * ((a.val + b.val) / ℓ) + (a.val + b.val) % ℓ :=
          (Nat.div_add_mod (a.val + b.val) ℓ).symm
        conv_rhs => rw [hdiv]
        rw [add_nsmul, mul_nsmul', hℓ_zero, zero_add]
      zero_smul := fun v => by
        change (0 : ZMod ℓ).val • v = 0
        rw [ZMod.val_zero, zero_nsmul] }
  let π : A →+ twoSub :=
    { toFun := fun P => ⟨red P + red P, ⟨red P, rfl⟩⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp only [map_add, AddSubgroup.coe_add]; abel }
  apply bicyclic_mod_prime_certifies_Z_linearIndependence (ℓ := ℓ) hcop htors ![P₁, P₂] π
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hc
  by_cases hc0 : c 0 = 0
  · rw [hc0, zero_smul, zero_add] at hc
    by_cases hc1 : c 1 = 0
    · intro i; fin_cases i <;> assumption
    · exfalso
      let u1 : ZMod ℓ := (c 1)⁻¹
      have hunit : (u1 * c 1) • π P₂ = 0 := by
        rw [SemigroupAction.mul_smul, hc, smul_zero]
      have hu1c1 : u1 * c 1 = 1 := inv_mul_cancel₀ hc1
      rw [hu1c1, one_smul] at hunit
      exact hR2_ne0 (congr_arg Subtype.val hunit)
  · exfalso
    let u0 : ZMod ℓ := (c 0)⁻¹
    let kℓ : ZMod ℓ := u0 * c 1
    have hrel : π P₁ + kℓ • π P₂ = 0 := by
      have hu0c0 : u0 * c 0 = 1 := inv_mul_cancel₀ hc0
      calc π P₁ + kℓ • π P₂
          = (u0 * c 0) • π P₁ + (u0 * c 1) • π P₂ := by rw [hu0c0, one_smul]
        _ = u0 • (c 0 • π P₁ + c 1 • π P₂) := by
            rw [smul_add, SemigroupAction.mul_smul, SemigroupAction.mul_smul]
        _ = 0 := by rw [hc, smul_zero]
    have hv : ((π P₁ + (kℓ.val • π P₂ : twoSub) : twoSub) : G) = 0 :=
      congr_arg Subtype.val hrel
    rw [AddSubgroup.coe_add, hcoe_nsmul] at hv
    exact hk_ne ⟨kℓ.val, ZMod.val_lt kℓ⟩ (eq_neg_of_add_eq_zero_right hv)

private instance factNatPrime41 : Fact (Nat.Prime 41) := ⟨by decide⟩

private lemma lemniscaticTwist17_mod41_double_step
    {x y l x' y' : ZMod 41}
    (hns : ((lemniscaticTwistCurve (17 : ℤ)).map (Int.castRingHom (ZMod 41))).toAffine.Nonsingular x y)
    (hy0 : y ≠ 0)
    (hl : l = (3 * x ^ 2 - 17) / (2 * y))
    (hx' : x' = l ^ 2 - 2 * x)
    (hy' : y' = -l * (x' - x) - y) :
    ∃ hns' : ((lemniscaticTwistCurve (17 : ℤ)).map (Int.castRingHom (ZMod 41))).toAffine.Nonsingular x' y',
      (WeierstrassCurve.Affine.Point.some hns :
        ((lemniscaticTwistCurve (17 : ℤ)).map (Int.castRingHom (ZMod 41))).toAffine.Point) + .some hns =
        .some hns' := by
  let W41 := ((lemniscaticTwistCurve (17 : ℤ)).map (Int.castRingHom (ZMod 41))).toAffine
  have hy_neg : y ≠ W41.negY x y := by
    intro hb
    have h2y : 2 * y = 0 := by
      dsimp [W41, lemniscaticTwistCurve, WeierstrassCurve.map, WeierstrassCurve.Affine.negY] at hb
      linear_combination hb
    exact hy0 ((mul_eq_zero.mp h2y).resolve_left (by decide : (2 : ZMod 41) ≠ 0))
  have hslope_eq : W41.slope x x y y = l := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_neg, hl]
    dsimp [W41, lemniscaticTwistCurve, WeierstrassCurve.map, WeierstrassCurve.Affine.negY]
    ring
  have hx_eq : W41.addX x x (W41.slope x x y y) = x' := by
    rw [hslope_eq, hx']
    dsimp [W41, lemniscaticTwistCurve, WeierstrassCurve.map, WeierstrassCurve.Affine.addX]
    ring
  have hy_eq : W41.addY x x y (W41.slope x x y y) = y' := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hx_eq, hslope_eq, hy']
    dsimp [W41, WeierstrassCurve.Affine.negY, lemniscaticTwistCurve, WeierstrassCurve.map]
    ring
  have hns_add : W41.Nonsingular (W41.addX x x (W41.slope x x y y))
      (W41.addY x x y (W41.slope x x y y)) :=
    WeierstrassCurve.Affine.nonsingular_add hns hns (fun h => hy_neg h.2)
  have hns' : W41.Nonsingular x' y' := by rwa [← hx_eq, ← hy_eq]
  refine ⟨hns', ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_neg,
    WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx_eq, hy_eq⟩

private lemma lemniscaticTwist17_mod41_five_nsmul_double_zero
    (Q : ((lemniscaticTwistCurve (17 : ℤ)).map (Int.castRingHom (ZMod 41))).toAffine.Point) :
    (5 : ℕ) • (Q + Q) = 0 := by
  let W41 := ((lemniscaticTwistCurve (17 : ℤ)).map (Int.castRingHom (ZMod 41))).toAffine
  have h41_raw : ∀ (x y : ZMod 41),
      y ^ 2 = x ^ 3 - 17 * x → y ≠ 0 →
      let l1 := (3 * x ^ 2 - 17) / (2 * y)
      let x2 := l1 ^ 2 - 2 * x
      let y2 := -l1 * (x2 - x) - y
      let l2 := (3 * x2 ^ 2 - 17) / (2 * y2)
      let x4 := l2 ^ 2 - 2 * x2
      let y4 := -l2 * (x4 - x2) - y2
      let l4 := (3 * x4 ^ 2 - 17) / (2 * y4)
      let x8 := l4 ^ 2 - 2 * x4
      let y8 := -l4 * (x8 - x4) - y4
      y2 ≠ 0 ∧ y4 ≠ 0 ∧ x8 = x2 ∧ y8 = -y2 := by decide
  cases Q with
  | zero =>
      change (5 : ℕ) • ((0 : W41.Point) + 0) = 0
      rw [add_zero, nsmul_zero]
  | @some x y hQ =>
      by_cases hy0 : y = 0
      · have hy_eq : y = W41.negY x y := by
          simp [W41, lemniscaticTwistCurve, WeierstrassCurve.map, WeierstrassCurve.Affine.negY, hy0]
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy_eq, nsmul_zero]
      · have heq_c : y ^ 2 = x ^ 3 - 17 * x := by
          have hE : W41.Equation x y := hQ.1
          simp [W41, lemniscaticTwistCurve, WeierstrassCurve.map, WeierstrassCurve.Affine.Equation,
            WeierstrassCurve.Affine.evalEval_polynomial] at hE
          linear_combination hE
        let l1 : ZMod 41 := (3 * x ^ 2 - 17) / (2 * y)
        let x2 : ZMod 41 := l1 ^ 2 - 2 * x
        let y2 : ZMod 41 := -l1 * (x2 - x) - y
        let l2 : ZMod 41 := (3 * x2 ^ 2 - 17) / (2 * y2)
        let x4 : ZMod 41 := l2 ^ 2 - 2 * x2
        let y4 : ZMod 41 := -l2 * (x4 - x2) - y2
        let l4 : ZMod 41 := (3 * x4 ^ 2 - 17) / (2 * y4)
        let x8 : ZMod 41 := l4 ^ 2 - 2 * x4
        let y8 : ZMod 41 := -l4 * (x8 - x4) - y4
        have hl1 : l1 = (3 * x ^ 2 - 17) / (2 * y) := rfl
        have hx2 : x2 = l1 ^ 2 - 2 * x := rfl
        have hy2 : y2 = -l1 * (x2 - x) - y := rfl
        have hl2 : l2 = (3 * x2 ^ 2 - 17) / (2 * y2) := rfl
        have hx4 : x4 = l2 ^ 2 - 2 * x2 := rfl
        have hy4 : y4 = -l2 * (x4 - x2) - y2 := rfl
        have hl4 : l4 = (3 * x4 ^ 2 - 17) / (2 * y4) := rfl
        have hx8 : x8 = l4 ^ 2 - 2 * x4 := rfl
        have hy8 : y8 = -l4 * (x8 - x4) - y4 := rfl
        have hord : y2 ≠ 0 ∧ y4 ≠ 0 ∧ x8 = x2 ∧ y8 = -y2 := h41_raw x y heq_c hy0
        clear_value l1 x2 y2 l2 x4 y4 l4 x8 y8
        rcases hord with ⟨hy2_ne, hy4_ne, hx8_eq, hy8_eq⟩
        rcases lemniscaticTwist17_mod41_double_step hQ hy0 hl1 hx2 hy2 with ⟨hns2, h2_eq⟩
        rcases lemniscaticTwist17_mod41_double_step hns2 hy2_ne hl2 hx4 hy4 with ⟨hns4, h4_eq⟩
        rcases lemniscaticTwist17_mod41_double_step hns4 hy4_ne hl4 hx8 hy8 with ⟨hns8, h8_eq⟩
        rw [h2_eq]
        let R2 : W41.Point := .some hns2
        let R4 : W41.Point := .some hns4
        let R8 : W41.Point := .some hns8
        have hR8_neg : R8 = -R2 := by
          dsimp only [R8, R2]
          rw [WeierstrassCurve.Affine.Point.neg_some,
            WeierstrassCurve.Affine.Point.some.injEq]
          refine ⟨hx8_eq, ?_⟩
          rw [hy8_eq]
          simp [W41, lemniscaticTwistCurve, WeierstrassCurve.map, WeierstrassCurve.Affine.negY]
        calc (5 : ℕ) • R2 = ((2 • (2 • R2)) + R2) := by
              rw [two_nsmul, two_nsmul]; abel
          _ = (2 • R4) + R2 := by rw [two_nsmul R2, h4_eq]
          _ = R8 + R2 := by rw [two_nsmul R4, h8_eq]
          _ = -R2 + R2 := by rw [hR8_neg]
          _ = 0 := neg_add_cancel R2

/-- **Unconditional Exact `2`-Torsion & Rational Mordell–Weil Rank `≥ 2` on CM `E_lem^(17) : v^2 = u^3 - 17 u`**:
1. Every rational torsion point `T` of `(lemniscaticTwistCurve (17 : ℚ)).toAffine.Point` satisfies
   `2 • T = 0` (`E_lem^(17)(ℚ)_tors = {O, (0, 0)} ≅ ℤ / 2ℤ`), proved unconditionally via
   `weierstrassGoodReductionHom` at `p = 3` (`#E(𝔽_3) = 4`) and `p = 5` (`#E(𝔽_5) = 10`),
   formal-group torsion injectivity (`a₁ = 0`), and `3 * 4 - 1 * 10 = 2`.
2. Exhibits the non-identity rational `2`-torsion point `T₀ = (0, 0)` (`T₀ ≠ 0 ∧ 2 • T₀ = 0`).
3. The rational points `Q₁ = (-1, 4)` and `Q₂ = (-4, -2)` in `(lemniscaticTwistCurve (17 : ℚ)).toAffine.Point`
   satisfy **`LinearIndependent ℤ ![Q₁, Q₂]` unconditionally** (`rk E_lem^(17)(ℚ) ≥ 2`), proved by
   composing `weierstrassGoodReductionHom` at the split Gaussian prime `p = 41` with `[2]` into the
   exponent-`5` subgroup `2 • E(𝔽_41)` (`∀ P : E(𝔽_41), 10 • P = 0`) and applying
   `bicyclic_mod_prime_certifies_Z_linearIndependence` (`t = 2, ℓ = 5, gcd(2, 5) = 1`). -/
theorem lemniscaticTwist17_unconditional_twoTorsion_and_rational_rank_two :
    (∀ T : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point,
      (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) → (2 : ℕ) • T = 0) ∧
    (∃ T₀ : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point, T₀ ≠ 0 ∧ (2 : ℕ) • T₀ = 0) ∧
    (∃ Q₁ Q₂ : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point, LinearIndependent ℤ ![Q₁, Q₂]) := by
  have hmap_Q : (lemniscaticTwistCurve (17 : ℤ)).map (Int.castRingHom ℚ) =
      lemniscaticTwistCurve (17 : ℚ) := by
    ext <;> simp [lemniscaticTwistCurve]
  have hmap_p : ∀ (p : ℕ),
      (lemniscaticTwistCurve (17 : ℤ)).map (Int.castRingHom (ZMod p)) =
      lemniscaticTwistCurve (17 : ZMod p) := by
    intro p; ext <;> simp [lemniscaticTwistCurve]
  rcases benchmark_lemniscaticTwist17_groupLaw_and_buium_twoJet with
    ⟨⟨_, hΔ_ne⟩, _, ⟨hcard3, hcard5, _⟩, _⟩
  -- Part 1: Every rational torsion point is killed by `2`
  let WQ17 := ((lemniscaticTwistCurve (17 : ℤ)).map (Int.castRingHom ℚ)).toAffine
  have htors_2' : ∀ T' : WQ17.Point,
      (∃ n : ℕ, n ≠ 0 ∧ n • T' = 0) → (2 : ℕ) • T' = 0 := by
    intro T' ⟨n, hn0, hnT'⟩
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hΔ3 : ((lemniscaticTwistCurve (17 : ℤ)).map (Int.castRingHom (ZMod 3))).Δ ≠ 0 := by
      rw [hmap_p 3]; exact hΔ_ne (by decide) (by decide) (by decide)
    have hΔ5 : ((lemniscaticTwistCurve (17 : ℤ)).map (Int.castRingHom (ZMod 5))).Δ ≠ 0 := by
      rw [hmap_p 5]; exact hΔ_ne (by decide) (by decide) (by decide)
    have hncard3 :
        Nat.card (((lemniscaticTwistCurve (17 : ℤ)).map (Int.castRingHom (ZMod 3))).toAffine.Point) = 4 := by
      have heq3 : { q : ZMod 3 × ZMod 3 //
          ((lemniscaticTwistCurve (17 : ℤ)).map (Int.castRingHom (ZMod 3))).toAffine.Equation q.1 q.2 } ≃
          lemniscaticTwistAffinePoints 17 3 := by
        refine Equiv.subtypeEquivRight fun q => ?_
        rw [hmap_p 3, WeierstrassCurve.Affine.equation_iff]
        dsimp [lemniscaticTwistCurve]
        constructor <;> intro h <;> linear_combination h
      rw [natCard_weierstrassZModPoint _ hΔ3, Nat.card_congr heq3, Nat.card_eq_fintype_card, hcard3]
    have hncard5 :
        Nat.card (((lemniscaticTwistCurve (17 : ℤ)).map (Int.castRingHom (ZMod 5))).toAffine.Point) = 10 := by
      have heq5 : { q : ZMod 5 × ZMod 5 //
          ((lemniscaticTwistCurve (17 : ℤ)).map (Int.castRingHom (ZMod 5))).toAffine.Equation q.1 q.2 } ≃
          lemniscaticTwistAffinePoints 17 5 := by
        refine Equiv.subtypeEquivRight fun q => ?_
        rw [hmap_p 5, WeierstrassCurve.Affine.equation_iff]
        dsimp [lemniscaticTwistCurve]
        constructor <;> intro h <;> linear_combination h
      rw [natCard_weierstrassZModPoint _ hΔ5, Nat.card_congr heq5, Nat.card_eq_fintype_card, hcard5]
    have h4_T' : (4 : ℕ) • T' = 0 := by
      have hker3 : weierstrassGoodReductionHom (lemniscaticTwistCurve (17 : ℤ)) 3 hΔ3 ((4 : ℕ) • T') = 0 := by
        rw [map_nsmul, ← hncard3, card_nsmul_eq_zero']
      have ht4 : ∃ m : ℕ, m ≠ 0 ∧ m • ((4 : ℕ) • T') = 0 :=
        ⟨n, hn0, by rw [← mul_nsmul', mul_comm, mul_nsmul', hnT', nsmul_zero]⟩
      exact formalGroupKernel_torsionFree_of_a1_zero _ 3 hΔ3 rfl hker3 ht4
    have h10_T' : (10 : ℕ) • T' = 0 := by
      have hker5 : weierstrassGoodReductionHom (lemniscaticTwistCurve (17 : ℤ)) 5 hΔ5 ((10 : ℕ) • T') = 0 := by
        rw [map_nsmul, ← hncard5, card_nsmul_eq_zero']
      have ht10 : ∃ m : ℕ, m ≠ 0 ∧ m • ((10 : ℕ) • T') = 0 :=
        ⟨n, hn0, by rw [← mul_nsmul', mul_comm, mul_nsmul', hnT', nsmul_zero]⟩
      exact formalGroupKernel_torsionFree_of_a1_zero _ 5 hΔ5 rfl hker5 ht10
    have h12 : (12 : ℕ) • T' = 0 := by
      rw [show (12 : ℕ) = 3 * 4 by decide, mul_nsmul', h4_T', nsmul_zero]
    calc (2 : ℕ) • T' = (10 + 2 : ℕ) • T' - (10 : ℕ) • T' := by
          rw [add_nsmul, add_sub_cancel_left]
      _ = (12 : ℕ) • T' - (10 : ℕ) • T' := rfl
      _ = 0 := by rw [h12, h10_T', sub_zero]
  have htors_two : ∀ T : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point,
      (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) → (2 : ℕ) • T = 0 :=
    nsmul_torsion_bound_of_curve_eq hmap_Q 2 htors_2'
  -- Part 2: Nonzero rational `2`-torsion witness `T₀ = (0, 0)`
  have hnsT0 : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Nonsingular 0 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    simp [lemniscaticTwistCurve, WeierstrassCurve.Affine.Equation,
      WeierstrassCurve.Affine.evalEval_polynomial]
  let T₀ : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point := .some hnsT0
  have hT0_ne0 : T₀ ≠ 0 := by dsimp [T₀]; intro h; cases h
  have hT0_2 : (2 : ℕ) • T₀ = 0 := by
    rw [two_nsmul]
    have hy0 : (0 : ℚ) = (lemniscaticTwistCurve (17 : ℚ)).toAffine.negY 0 0 := by
      simp [lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy0
  -- Part 3: Unconditional rational rank `≥ 2` via `2 • E(𝔽_41)` (`ℓ = 5`, `t = 2`)
  refine ⟨htors_two, ⟨T₀, hT0_ne0, hT0_2⟩, ?_⟩
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hΔ41 : ((lemniscaticTwistCurve (17 : ℤ)).map (Int.castRingHom (ZMod 41))).Δ ≠ 0 := by
    rw [hmap_p 41]; exact hΔ_ne (by decide) (by decide) (by decide)
  let W41 := ((lemniscaticTwistCurve (17 : ℤ)).map (Int.castRingHom (ZMod 41))).toAffine
  have hnsQ1 : WQ17.Nonsingular ((-1 : ℤ) : ℚ) ((4 : ℤ) : ℚ) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    simp [WQ17, lemniscaticTwistCurve, WeierstrassCurve.map, WeierstrassCurve.Affine.Equation,
      WeierstrassCurve.Affine.evalEval_polynomial]
    norm_num
  have hnsQ2 : WQ17.Nonsingular ((-4 : ℤ) : ℚ) ((-2 : ℤ) : ℚ) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    simp [WQ17, lemniscaticTwistCurve, WeierstrassCurve.map, WeierstrassCurve.Affine.Equation,
      WeierstrassCurve.Affine.evalEval_polynomial]
    norm_num
  have hnsFp1 : W41.Nonsingular ((-1 : ℤ) : ZMod 41) ((4 : ℤ) : ZMod 41) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    simp [W41, lemniscaticTwistCurve, WeierstrassCurve.map, WeierstrassCurve.Affine.Equation,
      WeierstrassCurve.Affine.evalEval_polynomial]
    decide
  have hnsFp2 : W41.Nonsingular ((-4 : ℤ) : ZMod 41) ((-2 : ℤ) : ZMod 41) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    simp [W41, lemniscaticTwistCurve, WeierstrassCurve.map, WeierstrassCurve.Affine.Equation,
      WeierstrassCurve.Affine.evalEval_polynomial]
    decide
  let Q₁ : WQ17.Point := .some hnsQ1
  let Q₂ : WQ17.Point := .some hnsQ2
  obtain ⟨red41, hred1, hred2⟩ :
      ∃ red41 : WQ17.Point →+ W41.Point,
        red41 Q₁ = .some hnsFp1 ∧ red41 Q₂ = .some hnsFp2 :=
    ⟨weierstrassGoodReductionHom (lemniscaticTwistCurve (17 : ℤ)) 41 hΔ41,
      weierstrassGoodReductionHom_some_int (lemniscaticTwistCurve (17 : ℤ)) 41 hΔ41 (-1) 4 hnsQ1 hnsFp1,
      weierstrassGoodReductionHom_some_int (lemniscaticTwistCurve (17 : ℤ)) 41 hΔ41 (-4) (-2) hnsQ2 hnsFp2⟩
  -- Compute `R₁ = 2 • (-1, 4) = (23, 38)` and `R₂ = 2 • (-4, -2) = (4, 23)` in `W41.Point`
  have hnsR1 : W41.Nonsingular 23 38 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    simp [W41, lemniscaticTwistCurve, WeierstrassCurve.map, WeierstrassCurve.Affine.Equation,
      WeierstrassCurve.Affine.evalEval_polynomial]
    decide
  have hnsR2 : W41.Nonsingular 4 23 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    simp [W41, lemniscaticTwistCurve, WeierstrassCurve.map, WeierstrassCurve.Affine.Equation,
      WeierstrassCurve.Affine.evalEval_polynomial]
    decide
  have hd2_Fp : (.some hnsFp2 : W41.Point) + .some hnsFp2 = .some hnsR2 := by
    rcases lemniscaticTwist17_mod41_double_step (x' := 4) (y' := 23) hnsFp2 (by decide) rfl
      (by decide) (by decide) with ⟨_, hd2⟩
    rw [hd2]
  have hR1_eq : red41 Q₁ + red41 Q₁ = .some hnsR1 := by
    rw [hred1]
    rcases lemniscaticTwist17_mod41_double_step (x' := 23) (y' := 38) hnsFp1 (by decide) rfl
      (by decide) (by decide) with ⟨_, hd1⟩
    rw [hd1]
  have hR2_eq : red41 Q₂ + red41 Q₂ = .some hnsR2 := by
    rw [hred2, hd2_Fp]
  -- Compute `2 • R₂ = (37, 2)`, `3 • R₂ = (37, -2)`, `4 • R₂ = (4, -23)` (none equals `-R₁ = (23, -38)`)
  have hns2R2 : W41.Nonsingular 37 2 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    simp [W41, lemniscaticTwistCurve, WeierstrassCurve.map, WeierstrassCurve.Affine.Equation,
      WeierstrassCurve.Affine.evalEval_polynomial]
    decide
  have h2R2_eq : (.some hnsR2 : W41.Point) + .some hnsR2 = .some hns2R2 := by
    rcases lemniscaticTwist17_mod41_double_step (x' := 37) (y' := 2) hnsR2 (by decide) rfl
      (by decide) (by decide) with ⟨_, hd⟩
    rw [hd]
  have h5_R2 : (5 : ℕ) • (.some hnsR2 : W41.Point) = 0 := by
    rw [← hd2_Fp]
    exact lemniscaticTwist17_mod41_five_nsmul_double_zero (.some hnsFp2)
  have h3R2_eq : (3 : ℕ) • (.some hnsR2 : W41.Point) = -(.some hns2R2) := by
    have hsplit : (3 : ℕ) • (.some hnsR2 : W41.Point) + (.some hns2R2 : W41.Point) = 0 := by
      rw [← h2R2_eq, ← two_nsmul, ← add_nsmul]
      exact h5_R2
    exact eq_neg_of_add_eq_zero_left hsplit
  have h4R2_eq : (4 : ℕ) • (.some hnsR2 : W41.Point) = -(.some hnsR2) := by
    have hsplit : (4 : ℕ) • (.some hnsR2 : W41.Point) + (.some hnsR2 : W41.Point) = 0 := by
      rw [← succ_nsmul]
      exact h5_R2
    exact eq_neg_of_add_eq_zero_left hsplit
  -- Notice `k • R₂` for `k = 0, 1, 2, 3, 4` is `0`, `(4, 23)`, `(37, 2)`, `(37, -2)`, `(4, -23)` — NONE equals `-R₁ = (23, -38)`!
  have hkR2_ne_negR1 : ∀ k : Fin 5, (k.val : ℕ) • (.some hnsR2 : W41.Point) ≠ -(.some hnsR1) := by
    intro k
    fin_cases k
    · change (0 : W41.Point) ≠ -(.some hnsR1)
      rw [WeierstrassCurve.Affine.Point.neg_some]
      intro h; cases h
    · change (1 : ℕ) • (.some hnsR2 : W41.Point) ≠ -(.some hnsR1)
      rw [one_nsmul, WeierstrassCurve.Affine.Point.neg_some, ne_eq,
        WeierstrassCurve.Affine.Point.some.injEq]
      decide
    · change (2 : ℕ) • (.some hnsR2 : W41.Point) ≠ -(.some hnsR1)
      rw [two_nsmul, h2R2_eq, WeierstrassCurve.Affine.Point.neg_some, ne_eq,
        WeierstrassCurve.Affine.Point.some.injEq]
      decide
    · change (3 : ℕ) • (.some hnsR2 : W41.Point) ≠ -(.some hnsR1)
      rw [h3R2_eq, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.neg_some, ne_eq,
        WeierstrassCurve.Affine.Point.some.injEq]
      decide
    · change (4 : ℕ) • (.some hnsR2 : W41.Point) ≠ -(.some hnsR1)
      rw [h4R2_eq, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.neg_some, ne_eq,
        WeierstrassCurve.Affine.Point.some.injEq]
      decide
  have hli_Q : LinearIndependent ℤ ![Q₁, Q₂] := by
    apply doubleImage_prime_certifies_rank_two (ℓ := 5) (by decide : Nat.Coprime 2 5)
      htors_2' Q₁ Q₂ red41 lemniscaticTwist17_mod41_five_nsmul_double_zero
    · rw [hR2_eq]; intro h; cases h
    · intro k
      rw [hR1_eq, hR2_eq]
      exact hkR2_ne_negR1 k
  exact ⟨castAffinePointEquiv hmap_Q Q₁, castAffinePointEquiv hmap_Q Q₂,
    linearIndependent_pair_of_curve_eq hmap_Q hli_Q⟩

/-!
## 5. Balanced `4`-Leg Height / `p`-Adic Regulator Factorization & Simultaneous Jet Nonvanishing
-/

/-- Integer transition determinant `(∑ μ_A i * a i)(∑ μ_B i * b i) - (∑ μ_A i * b i)(∑ μ_B i * a i)`
relating two balanced `r`-leg shtuka divisors `(Z_A, Z_B)` on legs `L_i = a_i P₁ + b_i P₂ + O'`
to the underlying rank-`2` Mordell–Weil basis `(P₁, P₂)`. -/
def multiLegTransitionDet {r : ℕ} (μ_A μ_B a b : Fin r → ℤ) : ℤ :=
  (∑ i : Fin r, μ_A i * a i) * (∑ i : Fin r, μ_B i * b i) -
    (∑ i : Fin r, μ_A i * b i) * (∑ i : Fin r, μ_B i * a i)

/-- `r × r` Gram matrix `(B (z_i) (z_j))_{i, j}` of an `r`-tuple `z : Fin r → V` with respect to
an arbitrary `K`-bilinear pairing `B : V →ₗ[K] V →ₗ[K] K` (covering both the real Néron–Tate
height regulator matrix over `K = ℝ` and Coleman / Perrin–Riou `p`-adic height regulator matrices
over `K = ℚ_p` or `ℚ`). -/
def pairingGramMatrix {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {r : ℕ}
    (B : V →ₗ[K] V →ₗ[K] K) (z : Fin r → V) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => B (z i) (z j)

/-- **Universal Balanced Multi-Leg Height / `p`-Adic Bilinear Regulator Factorization**:
Over **any** commutative ring `K` (covering both the real Néron–Tate height pairing over `K = ℝ`
and Coleman / Perrin–Riou `p`-adic height pairings over `K = ℚ_p` or `ℚ`), for any `K`-module `V`,
any bilinear pairing `B : V →ₗ[K] V →ₗ[K] K`, any points `P₁, P₂, T₀, O' : V` with `T₀` in the
radical of `B` (`B T₀ x = 0 ∧ B x T₀ = 0`, e.g. any torsion point!), any leg coefficients
`a, b, c_tors : Fin r → ℤ`, and any balanced sign tuples `μ_A, μ_B : Fin r → ℤ` (`∑ μ_A = ∑ μ_B = 0`):
Let `L i = recentre O' (a i • P₁ + b i • P₂ + c_tors i • T₀)`, `Z_A = signedLegDivisor μ_A L`,
and `Z_B = signedLegDivisor μ_B L`. Then:
1. Both `Z_A` and `Z_B` are **strictly independent of the origin shift `O'`**.
2. The `2 × 2` bilinear height Gram determinant factors identically as:
   `(pairingGramMatrix B ![Z_A, Z_B]).det = (multiLegTransitionDet μ_A μ_B a b : K)^2 * (pairingGramMatrix B ![P₁, P₂]).det`. -/
theorem balancedFourLeg_bilinearGram_eq_transitionDet_sq
    {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) (P₁ P₂ T₀ : V)
    (hT_left : ∀ x : V, B T₀ x = 0) (hT_right : ∀ x : V, B x T₀ = 0)
    {r : ℕ} (μ_A μ_B a b c_tors : Fin r → ℤ)
    (hsumA : (∑ i : Fin r, μ_A i) = 0) (hsumB : (∑ i : Fin r, μ_B i) = 0) :
    let baseLegs : Fin r → V := fun i => a i • P₁ + b i • P₂ + c_tors i • T₀
    (∀ O' : V,
      signedLegDivisor μ_A (fun i => recentre O' (baseLegs i)) = signedLegDivisor μ_A baseLegs ∧
      signedLegDivisor μ_B (fun i => recentre O' (baseLegs i)) = signedLegDivisor μ_B baseLegs) ∧
    (∀ O' : V,
      let Z_A := signedLegDivisor μ_A (fun i => recentre O' (baseLegs i))
      let Z_B := signedLegDivisor μ_B (fun i => recentre O' (baseLegs i))
      (pairingGramMatrix B ![Z_A, Z_B]).det =
        ((multiLegTransitionDet μ_A μ_B a b : ℤ) : K) ^ 2 *
          (pairingGramMatrix B ![P₁, P₂]).det) := by
  intro baseLegs
  have hinvA : ∀ O' : V,
      signedLegDivisor μ_A (fun i => recentre O' (baseLegs i)) = signedLegDivisor μ_A baseLegs :=
    fun O' => signedLegDivisor_recentre_invariant_and_twoLeg_recovery.1 hsumA baseLegs O'
  have hinvB : ∀ O' : V,
      signedLegDivisor μ_B (fun i => recentre O' (baseLegs i)) = signedLegDivisor μ_B baseLegs :=
    fun O' => signedLegDivisor_recentre_invariant_and_twoLeg_recovery.1 hsumB baseLegs O'
  refine ⟨fun O' => ⟨hinvA O', hinvB O'⟩, ?_⟩
  intro O'
  dsimp only
  rw [hinvA O', hinvB O']
  have hexpand : ∀ μ : Fin r → ℤ,
      signedLegDivisor μ baseLegs =
        (∑ i : Fin r, μ i * a i) • P₁ + (∑ i : Fin r, μ i * b i) • P₂ +
          (∑ i : Fin r, μ i * c_tors i) • T₀ := by
    intro μ
    unfold signedLegDivisor
    dsimp [baseLegs]
    simp only [smul_add, Finset.sum_add_distrib, smul_smul, Finset.sum_smul]
  let mA1 : ℤ := ∑ i : Fin r, μ_A i * a i
  let mA2 : ℤ := ∑ i : Fin r, μ_A i * b i
  let mAt : ℤ := ∑ i : Fin r, μ_A i * c_tors i
  let mB1 : ℤ := ∑ i : Fin r, μ_B i * a i
  let mB2 : ℤ := ∑ i : Fin r, μ_B i * b i
  let mBt : ℤ := ∑ i : Fin r, μ_B i * c_tors i
  have hZA : signedLegDivisor μ_A baseLegs = mA1 • P₁ + mA2 • P₂ + mAt • T₀ := hexpand μ_A
  have hZB : signedLegDivisor μ_B baseLegs = mB1 • P₁ + mB2 • P₂ + mBt • T₀ := hexpand μ_B
  have hB_eval : ∀ (u₁ u₂ ut v₁ v₂ vt : ℤ),
      B (u₁ • P₁ + u₂ • P₂ + ut • T₀) (v₁ • P₁ + v₂ • P₂ + vt • T₀) =
      (u₁ : K) * (v₁ : K) * B P₁ P₁ + (u₁ : K) * (v₂ : K) * B P₁ P₂ +
      (u₂ : K) * (v₁ : K) * B P₂ P₁ + (u₂ : K) * (v₂ : K) * B P₂ P₂ := by
    have hBz_left : ∀ (m : ℤ) (x y : V), B (m • x) y = (m : K) * B x y := by
      intro m x y
      have h := map_zsmul (B.flip y) m x
      simpa only [LinearMap.flip_apply, zsmul_eq_mul] using h
    have hBz_right : ∀ (m : ℤ) (x y : V), B x (m • y) = (m : K) * B x y := by
      intro m x y
      simp only [map_zsmul, zsmul_eq_mul]
    intro u₁ u₂ ut v₁ v₂ vt
    simp only [map_add, LinearMap.add_apply, hBz_left, hBz_right,
      hT_left, hT_right, mul_zero, add_zero]
    ring
  have hdet_M : multiLegTransitionDet μ_A μ_B a b = mA1 * mB2 - mA2 * mB1 := rfl
  rw [Matrix.det_fin_two, Matrix.det_fin_two, hdet_M]
  dsimp only [pairingGramMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  rw [hZA, hZB, hB_eval, hB_eval, hB_eval, hB_eval]
  clear_value mA1 mA2 mB1 mB2
  push_cast
  ring

/-- **Walsh–Hadamard Balanced `4`-Leg Simultaneous Regulator & Buium `2`-Jet Nonvanishing Certificate (`389a1` & `E_lem^(17)`)**:
With the Walsh–Hadamard balanced `4`-leg sign pair `μ_A = ![1, -1, 1, -1]` and `μ_B = ![1, -1, -1, 1]`:
1. Both `μ_A` and `μ_B` satisfy `IsBalancedSignTuple`.
2. **On `389a1`** (`L = (P₁ + P₂, P₁ - P₂, 2 P₁, -2 P₁ - 2 P₂)`, integral abscissas `u = ![1, 4, 3, 6]`):
   - Mordell–Weil transition determinant `multiLegTransitionDet μ_A μ_B ![1, 1, 2, -2] ![1, -1, 0, -2] = 16`
     (`(det M)^2 = 256 ≠ 0`, certifying `det Gram_B(Z_A, Z_B) = 256 * Reg_B(389a1)`);
   - `2 × 2` Buium `2`-jet determinants at `p = 2, 3, 5` equal `-864`, `4235840`, `739299157001862912` (all `≠ 0`).
3. **On `E_lem^(17)`** (`L = (Q₁, Q₂, Q₁ + Q₂, Q₁ + T₀)`, integral abscissas `u = ![-1, -4, 9, 17]`):
   - Mordell–Weil transition determinant `multiLegTransitionDet μ_A μ_B ![1, 0, 1, 1] ![0, 1, 1, 0] = -2`
     (`(det M)^2 = 4 ≠ 0`, certifying `det Gram_B(Z_A, Z_B) = 4 * Reg_B(E_lem^(17))`);
   - `2 × 2` Buium `2`-jet determinants at `p = 2, 3` equal `-144900` and `-57764362240` (both `≠ 0`). -/
theorem walshFourLeg_simultaneous_regulator_and_buiumJet_nonvanishing :
    let μ_A : Fin 4 → ℤ := ![1, -1, 1, -1]
    let μ_B : Fin 4 → ℤ := ![1, -1, -1, 1]
    (IsBalancedSignTuple μ_A ∧ IsBalancedSignTuple μ_B) ∧
    (multiLegTransitionDet μ_A μ_B ![1, 1, 2, -2] ![1, -1, 0, -2] = 16 ∧
      balancedBuiumTwoJetDet 2 μ_A μ_B ![1, 4, 3, 6] = -864 ∧
      balancedBuiumTwoJetDet 3 μ_A μ_B ![1, 4, 3, 6] = 4235840 ∧
      balancedBuiumTwoJetDet 5 μ_A μ_B ![1, 4, 3, 6] = 739299157001862912) ∧
    (multiLegTransitionDet μ_A μ_B ![1, 0, 1, 1] ![0, 1, 1, 0] = -2 ∧
      balancedBuiumTwoJetDet 2 μ_A μ_B ![-1, -4, 9, 17] = -144900 ∧
      balancedBuiumTwoJetDet 3 μ_A μ_B ![-1, -4, 9, 17] = -57764362240) := by
  refine ⟨⟨⟨?_, by decide⟩, ⟨?_, by decide⟩⟩, ⟨by decide, by decide, by decide, ?_⟩,
    ⟨by decide, by decide, by decide⟩⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · unfold balancedBuiumTwoJetDet intBuiumDeriv
    simp only [Fin.sum_univ_four]
    dsimp

end
end F1.ThetaLinkModel
