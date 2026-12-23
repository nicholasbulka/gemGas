import ShtukaMultiplicity.KroneckerKoenigsRamanujanRankThree82_candidate
import ShtukaMultiplicity.UnconditionalRankTwoBSDPartOneCM17_candidate
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Unconditional Full Rank-`3` Mordell–Weil Group Isomorphisms (`satIndex = 1`), `3 × 3` Canonical Néron–Tate Regulator Enclosure, Strict Non-Torsion Height Gap (`ĥ > 1`), & Real Period Integral on `E₈₂ : y² = x³ - 82 x`

> **STATUS: ACTIVE FRONTIER (Zero Tensor Vocabulary, Zero Placeholders, Zero Custom Axioms)**

Advances our first Rank-`3` elliptic curve over `ℚ`, `E₈₂ : y² = x³ - 82 x` (`82 = (3²)² + 1 = 2 · 41`),
from weak Mordell–Weil `(E₈₂(ℚ) ⧸ 2 E₈₂(ℚ)) ≃+ (ZMod 2)⁴` and `LinearIndependent ℤ ![Q₁, Q₂, Q₃]`
to **full unconditional finite generation, index-`1` saturation, canonical height bilinearity,
strict non-torsion height discreteness, and certified `3 × 3` BSD regulator & real period enclosures**:

1. **Global Minimality, Universal CM `2`-Point Parallelogram Identity, Sharp `g ∣ 4` Duplication
   Sandwich, & Zero-Box Infinite Descent on `E₈₂`**:
   - Proves global minimality of `y² = x³ - 82 x` over `ℤ` (`Δ = 35287552 = 2⁹ · 41³`,
     `padicValNat p 35287552 < 12` across all primes `p`).
   - Introduces the homogeneous quadratic height `quadHeight82` (`0` at `O`, `x.num.natAbs² + 82 · x.den²`
     on affine points, `≥ 82` for all `P ≠ 0`) and proves:
     * `41`-adic torsion contraction `41 * quadHeight82 (T₀ + P) ≤ 2 * quadHeight82 P < quadHeight82 P`
       whenever `P ≠ T₀` and `(kummerAlpha82 P).2 = 1`;
     * The **universal CM `2`-point parallelogram upper bound**
       `quadHeight82 (P + R) * quadHeight82 (P - R) ≤ 2 * (quadHeight82 P ^ 2 * quadHeight82 R ^ 2)`
       for all distinct-abscissa nonzero affine points `P, R ∈ E₈₂(ℚ)`;
     * The **sharp `2`-adic duplication sandwich** `quadHeight82 (Q + Q) ≤ 2 * quadHeight82 Q ^ 4`,
       `quadHeight82 Q ^ 4 ≤ 8821888 ^ 2 * quadHeight82 (Q + Q)`, and **`quadHeight82 Q ^ 4 ≤ 16 * quadHeight82 (Q + Q)`**
       (`g ∣ 4` via `82 ≡ 2 mod 4`!) whenever `(kummerAlpha82 Q).2 = 0`.
   - Because all `8` `41`-unramified coset representatives `G₀, …, G₇ ∈ ⟨Q₁, Q₂, Q₃⟩` satisfy
     `quadHeight82 G_i ≤ 9686` (`2 * 9686² < 13699²`) while every `P ≠ 0` satisfies `quadHeight82 P ≥ 82`
     with **`16 * 13699 = 219,184 < 551,368 = 82³`**, every nonzero rational point outside `⟨T₀, Q₁, Q₂, Q₃⟩`
     contracts strictly in one cycle — discharging `E₈₂(ℚ) = ⟨T₀, Q₁, Q₂, Q₃⟩` with **zero base-box search**!

2. **Unconditional Full Rank-`3` Mordell–Weil Isomorphisms on `E₈₂(ℚ)` & `Ê₈₂(ℚ)` & All `12` Quartic Coverings**:
   - `lemniscaticTwist82_unconditional_mordellWeil_equiv : ZMod 2 × (Fin 3 → ℤ) ≃+ E₈₂(ℚ)`
     on `T₀ = (0, 0)`, `Q₁ = (-1, 9)`, `Q₂ = (-8, 12)`, `Q₃ = (-9, 3)` (`satIndex = 1`).
   - `dualLemniscaticTwist82_unconditional_mordellWeil_equiv : ZMod 2 × (Fin 3 → ℤ) ≃+ Ê₈₂(ℚ)`
     on `T̂₀ = (0, 0)`, `R̂₁ = (8, 56)`, `R̂₂ = φ₈₂(Q₁) = (81, 747)`, `R̂₃ = φ₈₂(Q₂) = (9/4, 219/8)` (`dualSatIndex = 1`).
   - Global integer solvability across all `8 + 4 = 12` quartic `2`-covering homogeneous spaces
     `d₁ w² = d₁² u⁴ - 82 z⁴` (`d₁ ∈ {±1, ±2, ±41, ±82}`) and `d₂ W² = d₂² U⁴ + 328 Z⁴` (`d₂ ∈ {1, 2, 41, 82}`).

3. **Tate's Canonical Height `neronTateHeight82`, Textbook Limit Match, Parallelogram Law, & `ℤ`-Bilinear Pairing**:
   - Proves unconditional Cauchy convergence of `neronTateSeq82`, exact textbook naive logarithmic height
     limit equivalence (`textbookNaiveLogHeight82`), the all-cases multiplicative parallelogram sandwich
     (`C_par = 17643776 ^ 2`), **Tate's Parallelogram Law**
     `ĥ(P + R) + ĥ(P - R) = 2 ĥ(P) + 2 ĥ(R)`, `ℤ`-bilinearity & torsion invariance of `neronTatePairing82`,
     and the exact `3 × 3` Gram quadratic form identity on `ZMod 2 × (Fin 3 → ℤ)`.

4. **`[4] P` Certified `3 × 3` Regulator Enclosure (`19 / 2 < Reg_NT < 107 / 10`), Strict Non-Torsion
   Height Gap (`P ∉ {0, T₀} ⟹ 1 < ĥ(P)`), & Two-Component Real Néron Period Integral Bridge**:
   - Certifies `[4] P` binary-power log enclosures for `Q₁, Q₂, Q₃, Q₂ - Q₁, Q₁ - Q₃, Q₂ + Q₃`, proving
     strict Gershgorin diagonal dominance (`> 1` in every row!), **`1 < neronTateHeight82 P` for every
     non-torsion `P ∈ E₈₂(ℚ) \ {0, T₀}`** (and `neronTateHeight82 P = 0 ↔ P = 0 ∨ P = T₀`), and
     **`19 / 2 < neronTateRegulator82 ∧ neronTateRegulator82 < 107 / 10`** (`9.5 < Reg_NT < 10.7`,
     straddling `10.207744`).
   - Evaluates the two-component improper real elliptic integral
     `realPeriodIntegralE82 = lemniscaticTwist82RealPeriod` (`= lemniscaticTwistRealPeriod 82 / 2`)
     over `(-√82, 0)` and `(√82, ∞)`, enclosing `337 / 200 < Ω_ℝ(82) < 179 / 100` and
     **`16 < Ω_ℝ(82) · Reg_NT(E₈₂) < 96 / 5`** (`16 < 17.789135 < 19.2`).
-/

namespace F1.ThetaLinkModel

noncomputable section

open Complex MeasureTheory Filter Topology Set WeierstrassCurve

@[simp] private lemma affinePt_zero_r3sat {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} :
    (WeierstrassCurve.Affine.Point.zero : W.Point) = 0 := rfl

private instance factPrime2_r3sat : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance factPrime41_r3sat : Fact (Nat.Prime 41) := ⟨by decide⟩

/-- Nonzero rational `2`-torsion generator `T₀ = (0, 0)` of `E₈₂(ℚ)_tors`. -/
def lem82T0 : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point :=
  cmTwoTorsionPt (by norm_num : (82 : ℚ) ≠ 0)

/-- Nonzero rational `2`-torsion generator `T̂₀ = (0, 0)` of `Ê₈₂(ℚ)_tors` (`Y² = X³ + 328 X`). -/
def dualLem82T0 : (lemniscaticTwistCurve dualParam82).toAffine.Point :=
  cmTwoTorsionPt (by norm_num : dualParam82 ≠ 0)

/-!
## 1. Global Minimality, Universal CM `2`-Point Parallelogram Bound, Sharp `g ∣ 4` Duplication Sandwich, & Zero-Box Infinite Descent on `E₈₂`
-/

/-- **Global Minimality of `E₈₂ : y² = x³ - 82 x` over `ℤ`**:
`Δ(E₈₂) = 35287552 = 2⁹ · 41³` and `padicValNat p 35287552 < 12` for every prime `p`. -/
theorem lemniscaticTwist82_discriminant_and_globally_minimal :
    (lemniscaticTwistCurve (82 : ℚ)).Δ = (35287552 : ℚ) ∧
    35287552 = 2 ^ 9 * 41 ^ 3 ∧
    ∀ p : ℕ, p.Prime → padicValNat p 35287552 < 12 := by
  have hΔ : (lemniscaticTwistCurve (82 : ℚ)).Δ = (35287552 : ℚ) := by
    rw [benchmark_lemniscaticTwist17_groupLaw_and_buium_twoJet.1.1 (82 : ℚ)]
    norm_num
  refine ⟨hΔ, by decide, fun p hp => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    rw [show (35287552 : ℕ) = 2 ^ 9 * 68921 by decide,
      padicValNat.mul (by decide) (by decide), padicValNat.prime_pow 9,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 ∣ 68921))]
    omega
  · by_cases hp41 : p = 41
    · subst hp41
      rw [show (35287552 : ℕ) = 512 * 41 ^ 3 by decide,
        padicValNat.mul (by decide) (by decide), padicValNat.prime_pow 3,
        padicValNat.eq_zero_of_not_dvd (by decide : ¬ (41 ∣ 512))]
      omega
    · have hnd : ¬ (p ∣ 35287552) := by
        intro hdvd
        rw [show (35287552 : ℕ) = 2 ^ 9 * 41 ^ 3 by decide] at hdvd
        rcases hp.dvd_mul.mp hdvd with hd2 | hd41
        · exact hp2 ((Nat.dvd_prime (by decide)).mp (hp.dvd_of_dvd_pow hd2) |>.resolve_left hp.ne_one)
        · exact hp41 ((Nat.dvd_prime (by decide)).mp (hp.dvd_of_dvd_pow hd41) |>.resolve_left hp.ne_one)
      rw [padicValNat.eq_zero_of_not_dvd hnd]
      omega

/-- Homogeneous quadratic naive height `S_E(P)` on `E₈₂(ℚ)`:
`0` at `O`, and `x.num.natAbs ^ 2 + 82 * x.den ^ 2` on affine points (`= 82` at `T₀ = (0, 0)`). -/
def quadHeight82 : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point → ℕ
  | 0 => 0
  | .some (x := x) (y := _) _ => x.num.natAbs ^ 2 + 82 * x.den ^ 2

lemma quadHeight82_neg (P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) :
    quadHeight82 (-P) = quadHeight82 P := by
  cases P with
  | zero => rw [affinePt_zero_r3sat, neg_zero]
  | @some x y _ => rw [WeierstrassCurve.Affine.Point.neg_some]; rfl

lemma quadHeight82_ge_82_of_ne_zero {P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point}
    (hP : P ≠ 0) : 82 ≤ quadHeight82 P := by
  cases P with
  | zero => exact absurd rfl hP
  | @some x y _ =>
      dsimp [quadHeight82]
      have hd : 1 ≤ x.den := x.pos
      nlinarith

lemma quadHeight82_T0 : quadHeight82 lem82T0 = 82 := rfl

private lemma kummerAlpha82_T0 : kummerAlpha82 lem82T0 = ((1, 1), 1) :=
  kummer82_basis_values.1

private lemma lem82T0_add_self : lem82T0 + lem82T0 = 0 :=
  cmTwoTorsionPt_add_self (by norm_num)

private lemma rat_quadHeight_mul_gcd_sq_r3 {q : ℚ} {N : ℤ} {D : ℕ} (hD : 0 < D)
    (hq : q = (N : ℚ) / (D : ℚ)) (c : ℕ) :
    let g := Nat.gcd N.natAbs D
    0 < g ∧
    g * q.num.natAbs = N.natAbs ∧
    g * q.den = D ∧
    g ^ 2 * (q.num.natAbs ^ 2 + c * q.den ^ 2) = N.natAbs ^ 2 + c * D ^ 2 := by
  let g := Nat.gcd N.natAbs D
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right N.natAbs hD
  have hcross_q : (q.num : ℚ) * (D : ℚ) = (N : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (N : ℚ) / (D : ℚ) := q.num_div_den.trans hq
    exact (div_eq_div_iff (Nat.cast_ne_zero.mpr q.pos.ne')
      (Nat.cast_ne_zero.mpr hD.ne')).mp h1
  have hcross : q.num * (D : ℤ) = N * (q.den : ℤ) := by exact_mod_cast hcross_q
  have hnat_cross : q.num.natAbs * D = N.natAbs * q.den := by
    have h := congr_arg Int.natAbs hcross
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  let N' := N.natAbs / g
  let D' := D / g
  have hN'_mul : N' * g = N.natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hD'_mul : D' * g = D := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hcop_ND' : Nat.Coprime N' D' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcross' : q.num.natAbs * D' = N' * q.den := by
    apply Nat.eq_of_mul_eq_mul_right hg_pos
    calc (q.num.natAbs * D') * g
        = q.num.natAbs * (D' * g) := by ring
      _ = q.num.natAbs * D := by rw [hD'_mul]
      _ = N.natAbs * q.den := hnat_cross
      _ = (N' * g) * q.den := by rw [hN'_mul]
      _ = (N' * q.den) * g := by ring
  have hN'_dvd : N' ∣ q.num.natAbs := hcop_ND'.dvd_of_dvd_mul_right ⟨q.den, hcross'⟩
  have hqn_dvd : q.num.natAbs ∣ N' := q.reduced.dvd_of_dvd_mul_right ⟨D', hcross'.symm⟩
  have hqn_eq : q.num.natAbs = N' := Nat.dvd_antisymm hqn_dvd hN'_dvd
  have hD'_dvd : D' ∣ q.den :=
    hcop_ND'.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩
  have hqd_dvd : q.den ∣ D' :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨N', by linarith⟩
  have hqd_eq : q.den = D' := Nat.dvd_antisymm hqd_dvd hD'_dvd
  have hgn : g * q.num.natAbs = N.natAbs := by rw [hqn_eq, mul_comm, hN'_mul]
  have hgd : g * q.den = D := by rw [hqd_eq, mul_comm, hD'_mul]
  refine ⟨hg_pos, hgn, hgd, ?_⟩
  calc g ^ 2 * (q.num.natAbs ^ 2 + c * q.den ^ 2)
      = (g * q.num.natAbs) ^ 2 + c * (g * q.den) ^ 2 := by ring
    _ = N.natAbs ^ 2 + c * D ^ 2 := by rw [hgn, hgd]

private lemma rat_quadHeight82_le_of_div {q : ℚ} (u : ℤ) (d : ℕ) (hd : 0 < d)
    (hq : q = (u : ℚ) / (d : ℚ)) :
    q.num.natAbs ^ 2 + 82 * q.den ^ 2 ≤ u.natAbs ^ 2 + 82 * d ^ 2 := by
  rcases rat_quadHeight_mul_gcd_sq_r3 hd hq 82 with ⟨hg_pos, _, _, hqh⟩
  calc q.num.natAbs ^ 2 + 82 * q.den ^ 2
      ≤ (Nat.gcd u.natAbs d) ^ 2 * (q.num.natAbs ^ 2 + 82 * q.den ^ 2) :=
        Nat.le_mul_of_pos_left _ (pow_pos hg_pos 2)
    _ = u.natAbs ^ 2 + 82 * d ^ 2 := hqh

private lemma rat_quadHeight82_of_bezout {q : ℚ} (u : ℤ) (d : ℕ) (hd : 0 < d)
    (hq : q = (u : ℚ) / (d : ℚ)) (s t : ℤ) (hbez : s * u + t * (d : ℤ) = 1) :
    q.num.natAbs ^ 2 + 82 * q.den ^ 2 = u.natAbs ^ 2 + 82 * d ^ 2 := by
  rcases rat_quadHeight_mul_gcd_sq_r3 hd hq 82 with ⟨_, _, _, hqh⟩
  have hg1 : Nat.gcd u.natAbs d = 1 := by
    apply Nat.dvd_one.mp
    apply Int.ofNat_dvd.mp
    change ((Nat.gcd u.natAbs d : ℕ) : ℤ) ∣ (1 : ℤ)
    rw [← hbez]
    have hgu : ((Nat.gcd u.natAbs d : ℕ) : ℤ) ∣ u :=
      Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left u.natAbs d)
    have hgd : ((Nat.gcd u.natAbs d : ℕ) : ℤ) ∣ (d : ℤ) :=
      Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right u.natAbs d)
    exact dvd_add (dvd_mul_of_dvd_right hgu s) (dvd_mul_of_dvd_right hgd t)
  rw [hg1, one_pow, one_mul] at hqh
  exact hqh

private lemma dvd_mul_gcd_of_dvd_mul_r3 {a b D : ℕ} (h : D ∣ a * b) :
    D ∣ Nat.gcd a D * Nat.gcd b D := by
  rw [← Nat.gcd_mul_right, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
  refine Nat.dvd_gcd (Nat.dvd_gcd h (dvd_mul_left D a))
    (Nat.dvd_gcd (dvd_mul_right D b) (dvd_mul_right D D))

private lemma gcd_mul_gcd_dvd_mul_triple_gcd {Np Nm : ℤ} {D Q : ℕ}
    (hprod : Np.natAbs * Nm.natAbs = D * Q) :
    Nat.gcd Np.natAbs D * Nat.gcd Nm.natAbs D ∣
      D * Nat.gcd Q (Nat.gcd (Np + Nm).natAbs D) := by
  let g := Nat.gcd Np.natAbs D * Nat.gcd Nm.natAbs D
  have hd1 : g ∣ D * Q := by
    rw [← hprod]
    exact mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hd2 : g ∣ D * (Np + Nm).natAbs := by
    have ha : g ∣ Np.natAbs * D := mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hb : g ∣ Nm.natAbs * D := by
      rw [mul_comm Nm.natAbs D]
      exact mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hg_ab : g ∣ D * Nat.gcd Np.natAbs Nm.natAbs := by
      have h := Nat.dvd_gcd ha hb
      rwa [Nat.gcd_mul_right, mul_comm] at h
    have hsum_z : (Nat.gcd Np.natAbs Nm.natAbs : ℤ) ∣ Np + Nm :=
      dvd_add (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
        (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _))
    exact dvd_trans hg_ab (Nat.mul_dvd_mul_left D (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hsum_z)))
  have hd3 : g ∣ D * D :=
    mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have htot := Nat.dvd_gcd hd1 (Nat.dvd_gcd hd2 hd3)
  rwa [Nat.gcd_mul_left, Nat.gcd_mul_left] at htot

/-- Canonical integer representation `(x, y) = (x.num / w₀², v / w₀³)` (`v² = x.num (x.num² - 82 w₀⁴)`)
for any rational point `(x, y)` (`x ≠ 0`) on `E₈₂ : y² = x³ - 82 x`. -/
private lemma lem82_canonical_int_coords {x y : ℚ}
    (hP : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ (w₀ : ℕ) (v : ℤ),
      0 < w₀ ∧
      x.den = w₀ ^ 2 ∧
      Nat.Coprime x.num.natAbs w₀ ∧
      x = (x.num : ℚ) / ((w₀ : ℚ) ^ 2) ∧
      y = (v : ℚ) / ((w₀ : ℚ) ^ 3) ∧
      v ^ 2 = x.num * (x.num ^ 2 - 82 * (w₀ : ℤ) ^ 4) := by
  have heq := (lemniscaticTwist_nonsingular_iff (by norm_num : (82 : ℚ) ≠ 0) x y).mp hP
  have heq_int : y ^ 2 = x ^ 3 - ((82 : ℤ) : ℚ) * x := by push_cast; exact heq
  simpa using lemniscaticTwist_canonical_int_coords (d := 82) heq_int hx

/-- Exact `41`-adic divisibility criterion for `(kummerAlpha82 P).2`:
- `(kummerAlpha82 P).2 = 1 ⟹ 41 ∣ x.num`;
- `(kummerAlpha82 P).2 = 0 ⟹ ¬ (41 ∣ x.num)`. -/
private lemma kummerAlpha82_snd_divisibility {x y : ℚ}
    (hP : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ((kummerAlpha82 (.some hP)).2 = 1 → (41 : ℤ) ∣ x.num) ∧
    ((kummerAlpha82 (.some hP)).2 = 0 → ¬ ((41 : ℤ) ∣ x.num)) := by
  rcases lem82_canonical_int_coords hP hx with
    ⟨w₀, v, hw₀_pos, hden_eq, hcop, _, _, hv_sq⟩
  have hden_ev : Even (padicValNat 41 x.den) := by
    rw [hden_eq, padicValNat.pow 2 hw₀_pos.ne']
    exact ⟨padicValNat 41 w₀, by ring⟩
  have hsnd : (kummerAlpha82 (.some hP)).2 = ratPrimeParity 41 x := by
    rw [kummerAlpha82_some, if_neg hx]
  have hnu_ne0 : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
  refine ⟨?_, ?_⟩
  · intro h1
    rw [hsnd] at h1
    by_contra hnd_z
    have hnd_nat : ¬ (41 ∣ x.num.natAbs) := fun hd => hnd_z (Int.ofNat_dvd_left.mpr hd)
    have hval0 : padicValNat 41 x.num.natAbs = 0 := padicValNat.eq_zero_of_not_dvd hnd_nat
    unfold ratPrimeParity padicValRat at h1
    have hval_int : padicValInt 41 x.num = (padicValNat 41 x.num.natAbs : ℤ) := rfl
    rw [hval_int, hval0, Nat.cast_zero, zero_sub] at h1
    rcases hden_ev with ⟨m, hm⟩
    rw [hm] at h1
    have h20 : ((-((m + m : ℕ) : ℤ) : ℤ) : ZMod 2) = 0 := by
      push_cast; rw [zmod2_add_self, neg_zero]
    rw [h20] at h1; cases h1
  · intro h0 hdvd_z
    rw [hsnd] at h0
    have hdvd_nat : 41 ∣ x.num.natAbs := Int.ofNat_dvd_left.mp hdvd_z
    unfold ratPrimeParity padicValRat at h0
    have hval_int : padicValInt 41 x.num = (padicValNat 41 x.num.natAbs : ℤ) := rfl
    rw [hval_int] at h0
    have hdvd2 : (2 : ℤ) ∣ ((padicValNat 41 x.num.natAbs : ℤ) - (padicValNat 41 x.den : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    rcases hdvd2 with ⟨k, hk⟩
    rcases hden_ev with ⟨m, hm⟩
    have hv_pos : 1 ≤ padicValNat 41 x.num.natAbs :=
      one_le_padicValNat_of_dvd hnu_ne0 hdvd_nat
    have ha_eq : (padicValNat 41 x.num.natAbs : ℤ) = 2 * (k + (m : ℤ)) := by
      rw [hm, Nat.cast_add] at hk; linarith
    have hnn : (0 : ℤ) ≤ (padicValNat 41 x.num.natAbs : ℤ) := Nat.cast_nonneg _
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (by linarith : 0 ≤ k + (m : ℤ))
    have hr_eq : padicValNat 41 x.num.natAbs = 2 * r := by
      have hr2 : (padicValNat 41 x.num.natAbs : ℤ) = ((2 * r : ℕ) : ℤ) := by
        rw [Nat.cast_mul]; change _ = 2 * (r : ℤ); linarith
      exact Nat.cast_injective hr2
    have hr_pos : 1 ≤ r := by omega
    have h41_sq_dvd : (41 ^ 2 : ℤ) ∣ x.num :=
      Int.ofNat_dvd_left.mpr
        (dvd_trans (pow_dvd_pow 41 (by omega : 2 ≤ padicValNat 41 x.num.natAbs)) pow_padicValNat_dvd)
    rcases h41_sq_dvd with ⟨u₁, hu₁⟩
    have hnw41 : ¬ (41 ∣ w₀) := by
      intro h41w
      have h41_one : 41 ∣ 1 := by
        rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hdvd_nat h41w
      omega
    let q_rem : ℤ := 41 ^ 3 * u₁ ^ 2 - 2 * (w₀ : ℤ) ^ 4
    have hq_not_dvd : ¬ (41 ∣ q_rem.natAbs) := by
      intro hdq
      have hdq_z : (41 : ℤ) ∣ q_rem := Int.ofNat_dvd_left.mpr hdq
      have h2w4_z : (41 : ℤ) ∣ 2 * (w₀ : ℤ) ^ 4 := by
        have hsub : 2 * (w₀ : ℤ) ^ 4 = 41 * (41 ^ 2 * u₁ ^ 2) - q_rem := by dsimp [q_rem]; ring
        rw [hsub]; exact dvd_sub (dvd_mul_right 41 _) hdq_z
      have h2w4_nat : 41 ∣ 2 * w₀ ^ 4 := by
        have hn := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr h2w4_z)
        simpa [Int.natAbs_mul, Int.natAbs_pow] using hn
      have hw4_nat : 41 ∣ w₀ ^ 4 :=
        (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 41 2) h2w4_nat)
      exact hnw41 ((Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 41)) hw4_nat)
    have hq_ne0 : q_rem.natAbs ≠ 0 := fun h0' => hq_not_dvd (by rw [h0']; exact dvd_zero 41)
    have hdiff_fac : (x.num ^ 2 - 82 * (w₀ : ℤ) ^ 4).natAbs = 41 * q_rem.natAbs := by
      have hz : x.num ^ 2 - 82 * (w₀ : ℤ) ^ 4 = 41 * q_rem := by
        dsimp [q_rem]; rw [hu₁]; ring
      have h := congr_arg Int.natAbs hz
      simpa [Int.natAbs_mul] using h
    have hv_ne0 : v ≠ 0 := by
      intro hv0
      rw [hv0] at hv_sq
      rcases mul_eq_zero.mp hv_sq.symm with h1 | h2
      · exact hnu_ne0 (Int.natAbs_eq_zero.mpr h1)
      · have h2n : (x.num ^ 2 - 82 * (w₀ : ℤ) ^ 4).natAbs = 0 := Int.natAbs_eq_zero.mpr h2
        rw [hdiff_fac] at h2n; omega
    have hv_nat_eq : v.natAbs ^ 2 = x.num.natAbs * (41 * q_rem.natAbs) := by
      rw [← hdiff_fac]
      have h := congr_arg Int.natAbs hv_sq
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h
    have hval_lhs : padicValNat 41 (v.natAbs ^ 2) = 2 * padicValNat 41 v.natAbs :=
      padicValNat.pow 2 (Int.natAbs_ne_zero.mpr hv_ne0)
    have hval_rhs : padicValNat 41 (x.num.natAbs * (41 * q_rem.natAbs)) = 2 * r + 1 := by
      rw [padicValNat.mul hnu_ne0 (by omega), hr_eq,
        padicValNat.mul (by decide) hq_ne0, padicValNat.self (by decide : 1 < 41),
        padicValNat.eq_zero_of_not_dvd hq_not_dvd, add_zero]
    rw [hv_nat_eq] at hval_lhs
    omega

/-- **Step 1.1 (`41`-Adic Torsion Contraction `41 · S_E(T₀ + P) ≤ 2 · S_E(P) < S_E(P)`)**:
Whenever `P ∈ E₈₂(ℚ)` has `P ≠ T₀` and `(kummerAlpha82 P).2 = 1`, shifting by `T₀ = (0, 0)` kills
the `41`-bit (`(kummerAlpha82 (T₀ + P)).2 = 0`) and shrinks `quadHeight82` by at least `41 / 2`. -/
lemma quadHeight82_torsion_shift_div (P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point)
    (hPT : P ≠ lem82T0) (hsnd : (kummerAlpha82 P).2 = 1) :
    (kummerAlpha82 (lem82T0 + P)).2 = 0 ∧
    41 * quadHeight82 (lem82T0 + P) ≤ 2 * quadHeight82 P ∧
    quadHeight82 (lem82T0 + P) < quadHeight82 P := by
  have hd82 : (82 : ℚ) ≠ 0 := by norm_num
  have hsnd0 : (kummerAlpha82 (lem82T0 + P)).2 = 0 := by
    rw [map_add]
    change (kummerAlpha82 lem82T0).2 + (kummerAlpha82 P).2 = 0
    rw [kummerAlpha82_T0, hsnd]; decide
  cases P with
  | zero =>
      rw [affinePt_zero_r3sat, map_zero] at hsnd; cases hsnd
  | @some x y hP =>
      have hx : x ≠ 0 := by
        intro hx0
        have hy0 : y = 0 := by
          have heq := (lemniscaticTwist_nonsingular_iff hd82 x y).mp hP
          rw [hx0] at heq; nlinarith
        apply hPT
        dsimp [lem82T0, cmTwoTorsionPt]
        rw [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx0, hy0⟩
      rcases (kummerAlpha82_snd_divisibility hP hx).1 hsnd with ⟨u', hu'⟩
      have hu'_ne0 : u' ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hu'; exact Rat.num_ne_zero.mpr hx hu'
      rcases cmTwoTorsionPt_add_some hd82 hP hx with ⟨hP', hadd⟩
      change lem82T0 + .some hP = .some hP' at hadd
      let N_num : ℤ := if 0 < u' then -2 * (x.den : ℤ) else 2 * (x.den : ℤ)
      have hq_eq : (-82 : ℚ) / x = (N_num : ℚ) / (u'.natAbs : ℚ) := by
        dsimp [N_num]
        conv_lhs => rw [← x.num_div_den, hu']
        have hxden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
        have hu'_qne : (u' : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu'_ne0
        by_cases hpos : 0 < u'
        · rw [if_pos hpos]
          have hz : (u'.natAbs : ℤ) = u' := Int.natAbs_of_nonneg hpos.le
          have hnat : (u'.natAbs : ℚ) = (u' : ℚ) := by rw [← Int.cast_natCast, hz]
          rw [hnat]; push_cast; field_simp [hxden_ne, hu'_qne]; ring
        · rw [if_neg hpos]
          have hneg : u' < 0 := lt_of_le_of_ne (not_lt.mp hpos) hu'_ne0
          have hz : (u'.natAbs : ℤ) = -u' := Int.ofNat_natAbs_of_nonpos hneg.le
          have hnat : (u'.natAbs : ℚ) = -(u' : ℚ) := by
            rw [← Int.cast_natCast, hz, Int.cast_neg]
          rw [hnat]; push_cast; field_simp [hxden_ne, hu'_qne]; ring
      have hN_abs : N_num.natAbs = 2 * x.den := by
        dsimp [N_num]; split_ifs <;> simp [Int.natAbs_mul]
      rcases rat_quadHeight_mul_gcd_sq_r3 (Int.natAbs_pos.mpr hu'_ne0) hq_eq 82 with
        ⟨hg_pos, _, _, hqh⟩
      have hnum_abs : x.num.natAbs = 41 * u'.natAbs := by
        have h := congr_arg Int.natAbs hu'
        simpa [Int.natAbs_mul] using h
      have hle41 : 41 * quadHeight82 (lem82T0 + .some hP) ≤ 2 * quadHeight82 (.some hP) := by
        rw [hadd]
        dsimp [quadHeight82]
        calc 41 * (((-82 / x).num.natAbs ^ 2 + 82 * (-82 / x).den ^ 2))
            ≤ 41 * (Nat.gcd N_num.natAbs u'.natAbs ^ 2 *
                (((-82 / x).num.natAbs ^ 2 + 82 * (-82 / x).den ^ 2))) :=
              Nat.mul_le_mul_left 41 (Nat.le_mul_of_pos_left _ (pow_pos hg_pos 2))
          _ = 41 * (N_num.natAbs ^ 2 + 82 * u'.natAbs ^ 2) := by rw [hqh]
          _ = 2 * (x.num.natAbs ^ 2 + 82 * x.den ^ 2) := by rw [hN_abs, hnum_abs]; ring
      have hpos : 0 < quadHeight82 (.some hP) := by
        have := quadHeight82_ge_82_of_ne_zero (P := .some hP) (by intro h; cases h)
        omega
      exact ⟨hsnd0, hle41, by omega⟩

/-- General torsion shift upper/lower bound `S_E(T₀ + P) ≤ 82 S_E(P)` and `S_E(P) ≤ 82 S_E(T₀ + P)`
for any affine `P = (x, y)` with `x ≠ 0` (used for the all-cases parallelogram sandwich). -/
private lemma quadHeight82_torsion_shift_general {x y : ℚ}
    (hP : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    quadHeight82 (lem82T0 + .some hP) ≤ 82 * quadHeight82 (.some hP) ∧
    quadHeight82 (.some hP) ≤ 82 * quadHeight82 (lem82T0 + .some hP) := by
  have hd82 : (82 : ℚ) ≠ 0 := by norm_num
  rcases cmTwoTorsionPt_add_some hd82 hP hx with ⟨hP', hadd⟩
  change lem82T0 + .some hP = .some hP' at hadd
  have hu_ne0 : x.num ≠ 0 := Rat.num_ne_zero.mpr hx
  let N_num : ℤ := if 0 < x.num then -82 * (x.den : ℤ) else 82 * (x.den : ℤ)
  have hq_eq : (-82 : ℚ) / x = (N_num : ℚ) / (x.num.natAbs : ℚ) := by
    dsimp [N_num]
    conv_lhs => rw [← x.num_div_den]
    have hxden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
    have hu_qne : (x.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu_ne0
    by_cases hpos : 0 < x.num
    · rw [if_pos hpos]
      have hz : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg hpos.le
      have hnat : (x.num.natAbs : ℚ) = (x.num : ℚ) := by rw [← Int.cast_natCast, hz]
      rw [hnat]; push_cast; field_simp [hxden_ne, hu_qne]
    · rw [if_neg hpos]
      have hneg : x.num < 0 := lt_of_le_of_ne (not_lt.mp hpos) hu_ne0
      have hz : (x.num.natAbs : ℤ) = -x.num := Int.ofNat_natAbs_of_nonpos hneg.le
      have hnat : (x.num.natAbs : ℚ) = -(x.num : ℚ) := by
        rw [← Int.cast_natCast, hz, Int.cast_neg]
      rw [hnat]; push_cast; field_simp [hxden_ne, hu_qne]
  have hN_abs : N_num.natAbs = 82 * x.den := by
    dsimp [N_num]; split_ifs <;> simp [Int.natAbs_mul]
  rcases rat_quadHeight_mul_gcd_sq_r3 (Int.natAbs_pos.mpr hu_ne0) hq_eq 82 with
    ⟨hg_pos, _, _, hqh⟩
  let g := Nat.gcd N_num.natAbs x.num.natAbs
  have hg_le82 : g ≤ 82 := by
    have hd1 : g ∣ 82 * x.den := hN_abs ▸ Nat.gcd_dvd_left N_num.natAbs x.num.natAbs
    have hd2 : g ∣ x.num.natAbs := Nat.gcd_dvd_right N_num.natAbs x.num.natAbs
    have hcop_gd : g.Coprime x.den := x.reduced.coprime_dvd_left hd2
    exact Nat.le_of_dvd (by decide) (hcop_gd.dvd_of_dvd_mul_right hd1)
  rw [hadd]
  dsimp [quadHeight82]
  have hrhs_id : N_num.natAbs ^ 2 + 82 * x.num.natAbs ^ 2 =
      82 * (x.num.natAbs ^ 2 + 82 * x.den ^ 2) := by
    rw [hN_abs]; ring
  refine ⟨?_, ?_⟩
  · calc (-82 / x).num.natAbs ^ 2 + 82 * (-82 / x).den ^ 2
        ≤ g ^ 2 * ((-82 / x).num.natAbs ^ 2 + 82 * (-82 / x).den ^ 2) :=
          Nat.le_mul_of_pos_left _ (pow_pos hg_pos 2)
      _ = 82 * (x.num.natAbs ^ 2 + 82 * x.den ^ 2) := hqh.trans hrhs_id
  · have hmul82 : 82 * (x.num.natAbs ^ 2 + 82 * x.den ^ 2) ≤
        82 ^ 2 * ((-82 / x).num.natAbs ^ 2 + 82 * (-82 / x).den ^ 2) := by
      rw [← hrhs_id, ← hqh]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg_le82 2)
    omega

private lemma lem82_bezout_tt (t s t0 s0 : ℤ) :
    ((-1824040028544 : ℤ) * (s ^ 2 * s0 ^ 2) + (-14829593728 : ℤ) * (t * s * t0 * s0) +
        (452121760 : ℤ) * (t ^ 2 * t0 ^ 2)) * ((t * s0 - t0 * s) ^ 2) +
      ((-11122195296 : ℤ) * (s ^ 2 * t0 * s0) + (-11122195296 : ℤ) * (t * s * s0 ^ 2) +
        (-226060880 : ℤ) * (t * s * t0 ^ 2) + (-226060880 : ℤ) * (t ^ 2 * t0 * s0)) *
        (2 * ((t * s0 + t0 * s) * (t * t0 - 82 * s * s0))) +
      ((-1085092224 : ℤ) * (t * s * t0 * s0) + (17643776 : ℤ) * (t ^ 2 * t0 ^ 2)) *
        ((t * t0 + 82 * s * s0) ^ 2) = 17643776 * (t ^ 4 * t0 ^ 4) := by ring

private lemma lem82_bezout_ts (t s t0 s0 : ℤ) :
    ((452121760 : ℤ) * (s ^ 2 * s0 ^ 2) + (24260192 : ℤ) * (t * s * t0 * s0) +
        (17643776 : ℤ) * (t ^ 2 * s0 ^ 2) + (67240 : ℤ) * (t ^ 2 * t0 ^ 2)) *
        ((t * s0 - t0 * s) ^ 2) +
      ((-1654104 : ℤ) * (s ^ 2 * t0 * s0) + (2756840 : ℤ) * (t * s * s0 ^ 2) +
        (20172 : ℤ) * (t * s * t0 ^ 2) + (-33620 : ℤ) * (t ^ 2 * t0 * s0)) *
        (2 * ((t * s0 + t0 * s) * (t * t0 - 82 * s * s0))) +
      ((-107584 : ℤ) * (s ^ 2 * t0 ^ 2) + (161376 : ℤ) * (t * s * t0 * s0)) *
        ((t * t0 + 82 * s * s0) ^ 2) = 17643776 * (t ^ 4 * s0 ^ 4) := by ring

private lemma lem82_bezout_st (t s t0 s0 : ℤ) :
    ((-271273056 : ℤ) * (s ^ 2 * s0 ^ 2) + (17643776 : ℤ) * (s ^ 2 * t0 ^ 2) +
        (6616416 : ℤ) * (t * s * t0 * s0) + (-40344 : ℤ) * (t ^ 2 * t0 ^ 2)) *
        ((t * s0 - t0 * s) ^ 2) +
      ((2756840 : ℤ) * (s ^ 2 * t0 * s0) + (-1654104 : ℤ) * (t * s * s0 ^ 2) +
        (-33620 : ℤ) * (t * s * t0 ^ 2) + (20172 : ℤ) * (t ^ 2 * t0 * s0)) *
        (2 * ((t * s0 + t0 * s) * (t * t0 - 82 * s * s0))) +
      ((107584 : ℤ) * (s ^ 2 * t0 ^ 2) + (-53792 : ℤ) * (t * s * t0 * s0)) *
        ((t * t0 + 82 * s * s0) ^ 2) = 17643776 * (s ^ 4 * t0 ^ 4) := by ring

private lemma lem82_bezout_ss (t s t0 s0 : ℤ) :
    ((67240 : ℤ) * (s ^ 2 * s0 ^ 2) + (-328 : ℤ) * (t * s * t0 * s0) +
        (-6 : ℤ) * (t ^ 2 * t0 ^ 2)) * ((t * s0 - t0 * s) ^ 2) +
      ((410 : ℤ) * (s ^ 2 * t0 * s0) + (410 : ℤ) * (t * s * s0 ^ 2) +
        (3 : ℤ) * (t * s * t0 ^ 2) + (3 : ℤ) * (t ^ 2 * t0 * s0)) *
        (2 * ((t * s0 + t0 * s) * (t * t0 - 82 * s * s0))) +
      ((2624 : ℤ) * (s ^ 2 * s0 ^ 2) + (-24 : ℤ) * (t * s * t0 * s0)) *
        ((t * t0 + 82 * s * s0) ^ 2) = 17643776 * (s ^ 4 * s0 ^ 4) := by ring

private lemma lem82_parallelogram_triple_gcd_dvd {t s t0 s0 : ℤ}
    (hcop4 : Nat.Coprime (t.natAbs ^ 4) (s.natAbs ^ 4))
    (hcop04 : Nat.Coprime (t0.natAbs ^ 4) (s0.natAbs ^ 4)) :
    Nat.gcd (((t * t0 + 82 * s * s0) ^ 2).natAbs)
      (Nat.gcd ((2 * ((t * s0 + t0 * s) * (t * t0 - 82 * s * s0))).natAbs)
        (((t * s0 - t0 * s) ^ 2).natAbs)) ∣ 17643776 := by
  let F0 : ℤ := (t * s0 - t0 * s) ^ 2
  let F1 : ℤ := 2 * ((t * s0 + t0 * s) * (t * t0 - 82 * s * s0))
  let F2 : ℤ := (t * t0 + 82 * s * s0) ^ 2
  let g3 := Nat.gcd F2.natAbs (Nat.gcd F1.natAbs F0.natAbs)
  change g3 ∣ 17643776
  have hg3_F0 : (g3 : ℤ) ∣ F0 :=
    Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hg3_F1 : (g3 : ℤ) ∣ F1 :=
    Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hg3_F2 : (g3 : ℤ) ∣ F2 :=
    Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hg3_comb : ∀ {c0 c1 c2 R0 : ℤ}, c0 * F0 + c1 * F1 + c2 * F2 = R0 →
      g3 ∣ R0.natAbs := fun hId => by
    have hz : (g3 : ℤ) ∣ _ := hId ▸
      dvd_add (dvd_add (dvd_mul_of_dvd_right hg3_F0 _) (dvd_mul_of_dvd_right hg3_F1 _))
        (dvd_mul_of_dvd_right hg3_F2 _)
    exact Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hz)
  have hd_tt : g3 ∣ 17643776 * (t.natAbs ^ 4 * t0.natAbs ^ 4) := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow] using hg3_comb (lem82_bezout_tt t s t0 s0)
  have hd_ts : g3 ∣ 17643776 * (t.natAbs ^ 4 * s0.natAbs ^ 4) := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow] using hg3_comb (lem82_bezout_ts t s t0 s0)
  have hd_st : g3 ∣ 17643776 * (s.natAbs ^ 4 * t0.natAbs ^ 4) := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow] using hg3_comb (lem82_bezout_st t s t0 s0)
  have hd_ss : g3 ∣ 17643776 * (s.natAbs ^ 4 * s0.natAbs ^ 4) := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow] using hg3_comb (lem82_bezout_ss t s t0 s0)
  have ht4 : g3 ∣ 17643776 * t.natAbs ^ 4 := by
    have h1 : Nat.gcd (17643776 * (t.natAbs ^ 4 * t0.natAbs ^ 4))
        (17643776 * (t.natAbs ^ 4 * s0.natAbs ^ 4)) = 17643776 * t.natAbs ^ 4 := by
      rw [← mul_assoc, ← mul_assoc, Nat.gcd_mul_left, hcop04.gcd_eq_one, mul_one]
    rw [← h1]; exact Nat.dvd_gcd hd_tt hd_ts
  have hs4 : g3 ∣ 17643776 * s.natAbs ^ 4 := by
    have h1 : Nat.gcd (17643776 * (s.natAbs ^ 4 * t0.natAbs ^ 4))
        (17643776 * (s.natAbs ^ 4 * s0.natAbs ^ 4)) = 17643776 * s.natAbs ^ 4 := by
      rw [← mul_assoc, ← mul_assoc, Nat.gcd_mul_left, hcop04.gcd_eq_one, mul_one]
    rw [← h1]; exact Nat.dvd_gcd hd_st hd_ss
  have h2 : Nat.gcd (17643776 * t.natAbs ^ 4) (17643776 * s.natAbs ^ 4) = 17643776 := by
    rw [Nat.gcd_mul_left, hcop4.gcd_eq_one, mul_one]
  rw [← h2]; exact Nat.dvd_gcd ht4 hs4

private lemma lem82_cm_parallelogram_poly_identities {t t0 v v₀ : ℤ} {w w₀ : ℕ}
    (hv_sq : v ^ 2 = t * (t ^ 2 - 82 * (w : ℤ) ^ 4))
    (hv₀_sq : v₀ ^ 2 = t0 * (t0 ^ 2 - 82 * (w₀ : ℤ) ^ 4)) :
    let s : ℤ := (w : ℤ) ^ 2
    let s0 : ℤ := (w₀ : ℤ) ^ 2
    let Dz : ℤ := (t * s0 - t0 * s) ^ 2
    let A : ℤ := (t * s0 + t0 * s) * (t * t0 - 82 * s * s0)
    let B : ℤ := 2 * v * v₀ * (w : ℤ) * (w₀ : ℤ)
    (A - B) * (A + B) = Dz * (t * t0 + 82 * s * s0) ^ 2 ∧
    ((A - B) ^ 2 + 82 * Dz ^ 2) * ((A + B) ^ 2 + 82 * Dz ^ 2) =
      Dz ^ 2 * ((t ^ 2 + 82 * s ^ 2) ^ 2 * (t0 ^ 2 + 82 * s0 ^ 2) ^ 2 +
        1312 * s * s0 * v ^ 2 * v₀ ^ 2) := by
  intro s s0 Dz A B
  have hB_sq : B ^ 2 = 4 * s * s0 * v ^ 2 * v₀ ^ 2 := by dsimp [B, s, s0]; ring
  refine ⟨?_, ?_⟩
  · calc (A - B) * (A + B) = A ^ 2 - B ^ 2 := by ring
      _ = A ^ 2 - 4 * s * s0 * (t * (t ^ 2 - 82 * s ^ 2)) * (t0 * (t0 ^ 2 - 82 * s0 ^ 2)) := by
          rw [hB_sq, hv_sq, hv₀_sq]; dsimp [s, s0]; ring
      _ = Dz * (t * t0 + 82 * s * s0) ^ 2 := by dsimp [A, Dz]; ring
  · calc ((A - B) ^ 2 + 82 * Dz ^ 2) * ((A + B) ^ 2 + 82 * Dz ^ 2)
        = (A ^ 2 + B ^ 2 + 82 * Dz ^ 2) ^ 2 - 4 * A ^ 2 * B ^ 2 := by ring
      _ = (A ^ 2 + 4 * s * s0 * (t * (t ^ 2 - 82 * s ^ 2)) * (t0 * (t0 ^ 2 - 82 * s0 ^ 2)) +
            82 * Dz ^ 2) ^ 2 -
          4 * A ^ 2 * (4 * s * s0 * (t * (t ^ 2 - 82 * s ^ 2)) * (t0 * (t0 ^ 2 - 82 * s0 ^ 2))) := by
          rw [hB_sq, hv_sq, hv₀_sq]; dsimp [s, s0]; ring
      _ = Dz ^ 2 * ((t ^ 2 + 82 * s ^ 2) ^ 2 * (t0 ^ 2 + 82 * s0 ^ 2) ^ 2 +
            1312 * s * s0 * (t * (t ^ 2 - 82 * s ^ 2)) * (t0 * (t0 ^ 2 - 82 * s0 ^ 2))) := by
          dsimp [A, Dz]; ring
      _ = Dz ^ 2 * ((t ^ 2 + 82 * s ^ 2) ^ 2 * (t0 ^ 2 + 82 * s0 ^ 2) ^ 2 +
            1312 * s * s0 * v ^ 2 * v₀ ^ 2) := by
          rw [hv_sq, hv₀_sq]; dsimp [s, s0]; ring

private lemma lem82_cm_parallelogram_real_bound {t t0 v v₀ : ℤ} {w w₀ : ℕ}
    (hv_sq : v ^ 2 = t * (t ^ 2 - 82 * (w : ℤ) ^ 4))
    (hv₀_sq : v₀ ^ 2 = t0 * (t0 ^ 2 - 82 * (w₀ : ℤ) ^ 4)) :
    let s : ℤ := (w : ℤ) ^ 2
    let s0 : ℤ := (w₀ : ℤ) ^ 2
    1312 * s * s0 * v ^ 2 * v₀ ^ 2 ≤ (t ^ 2 + 82 * s ^ 2) ^ 2 * (t0 ^ 2 + 82 * s0 ^ 2) ^ 2 := by
  intro s s0
  have hr : ((1312 * s * s0 * v ^ 2 * v₀ ^ 2 : ℤ) : ℝ) ≤
      (((t ^ 2 + 82 * s ^ 2) ^ 2 * (t0 ^ 2 + 82 * s0 ^ 2) ^ 2 : ℤ) : ℝ) := by
    let δ : ℝ := Real.sqrt 82
    have hδ2 : δ ^ 2 = 82 := Real.sq_sqrt (by norm_num)
    have h1 : 4 * δ * (s : ℝ) * (v : ℝ) ^ 2 ≤ ((t : ℝ) ^ 2 + 82 * (s : ℝ) ^ 2) ^ 2 := by
      have hv_r : (v : ℝ) ^ 2 = (t : ℝ) * ((t : ℝ) ^ 2 - 82 * (s : ℝ) ^ 2) := by
        have h1' : (v : ℤ) ^ 2 = t * (t ^ 2 - 82 * s ^ 2) := by rw [hv_sq]; dsimp [s]; ring
        exact_mod_cast h1'
      have hsq : ((t : ℝ) ^ 2 + 82 * (s : ℝ) ^ 2) ^ 2 - 4 * δ * (s : ℝ) * (v : ℝ) ^ 2 =
          ((t : ℝ) ^ 2 - 2 * δ * (t : ℝ) * (s : ℝ) - 82 * (s : ℝ) ^ 2) ^ 2 := by
        rw [hv_r]
        calc ((t : ℝ) ^ 2 + 82 * (s : ℝ) ^ 2) ^ 2 -
              4 * δ * (s : ℝ) * ((t : ℝ) * ((t : ℝ) ^ 2 - 82 * (s : ℝ) ^ 2))
            = ((t : ℝ) ^ 2 + δ ^ 2 * (s : ℝ) ^ 2) ^ 2 -
                4 * δ * (s : ℝ) * ((t : ℝ) * ((t : ℝ) ^ 2 - δ ^ 2 * (s : ℝ) ^ 2)) := by rw [hδ2]
          _ = ((t : ℝ) ^ 2 - 2 * δ * (t : ℝ) * (s : ℝ) - δ ^ 2 * (s : ℝ) ^ 2) ^ 2 := by ring
          _ = ((t : ℝ) ^ 2 - 2 * δ * (t : ℝ) * (s : ℝ) - 82 * (s : ℝ) ^ 2) ^ 2 := by rw [hδ2]
      linarith [sq_nonneg ((t : ℝ) ^ 2 - 2 * δ * (t : ℝ) * (s : ℝ) - 82 * (s : ℝ) ^ 2)]
    have h2 : 4 * δ * (s0 : ℝ) * (v₀ : ℝ) ^ 2 ≤ ((t0 : ℝ) ^ 2 + 82 * (s0 : ℝ) ^ 2) ^ 2 := by
      have hv0_r : (v₀ : ℝ) ^ 2 = (t0 : ℝ) * ((t0 : ℝ) ^ 2 - 82 * (s0 : ℝ) ^ 2) := by
        have h2' : (v₀ : ℤ) ^ 2 = t0 * (t0 ^ 2 - 82 * s0 ^ 2) := by rw [hv₀_sq]; dsimp [s0]; ring
        exact_mod_cast h2'
      have hsq : ((t0 : ℝ) ^ 2 + 82 * (s0 : ℝ) ^ 2) ^ 2 - 4 * δ * (s0 : ℝ) * (v₀ : ℝ) ^ 2 =
          ((t0 : ℝ) ^ 2 - 2 * δ * (t0 : ℝ) * (s0 : ℝ) - 82 * (s0 : ℝ) ^ 2) ^ 2 := by
        rw [hv0_r]
        calc ((t0 : ℝ) ^ 2 + 82 * (s0 : ℝ) ^ 2) ^ 2 -
              4 * δ * (s0 : ℝ) * ((t0 : ℝ) * ((t0 : ℝ) ^ 2 - 82 * (s0 : ℝ) ^ 2))
            = ((t0 : ℝ) ^ 2 + δ ^ 2 * (s0 : ℝ) ^ 2) ^ 2 -
                4 * δ * (s0 : ℝ) * ((t0 : ℝ) * ((t0 : ℝ) ^ 2 - δ ^ 2 * (s0 : ℝ) ^ 2)) := by rw [hδ2]
          _ = ((t0 : ℝ) ^ 2 - 2 * δ * (t0 : ℝ) * (s0 : ℝ) - δ ^ 2 * (s0 : ℝ) ^ 2) ^ 2 := by ring
          _ = ((t0 : ℝ) ^ 2 - 2 * δ * (t0 : ℝ) * (s0 : ℝ) - 82 * (s0 : ℝ) ^ 2) ^ 2 := by rw [hδ2]
      linarith [sq_nonneg ((t0 : ℝ) ^ 2 - 2 * δ * (t0 : ℝ) * (s0 : ℝ) - 82 * (s0 : ℝ) ^ 2)]
    have hnn2 : 0 ≤ 4 * δ * (s0 : ℝ) * (v₀ : ℝ) ^ 2 := by
      have hs0_nn : (0 : ℝ) ≤ (s0 : ℝ) := by dsimp [s0]; positivity
      have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg 82
      positivity
    have hmul := mul_le_mul h1 h2 hnn2 (sq_nonneg _)
    have hlhs_mul : (4 * δ * (s : ℝ) * (v : ℝ) ^ 2) * (4 * δ * (s0 : ℝ) * (v₀ : ℝ) ^ 2) =
        ((1312 * s * s0 * v ^ 2 * v₀ ^ 2 : ℤ) : ℝ) := by
      push_cast
      calc (4 * δ * (s : ℝ) * (v : ℝ) ^ 2) * (4 * δ * (s0 : ℝ) * (v₀ : ℝ) ^ 2)
          = 16 * δ ^ 2 * (s : ℝ) * (s0 : ℝ) * (v : ℝ) ^ 2 * (v₀ : ℝ) ^ 2 := by ring
        _ = 16 * 82 * (s : ℝ) * (s0 : ℝ) * (v : ℝ) ^ 2 * (v₀ : ℝ) ^ 2 := by rw [hδ2]
        _ = 1312 * (s : ℝ) * (s0 : ℝ) * (v : ℝ) ^ 2 * (v₀ : ℝ) ^ 2 := by ring
    rw [hlhs_mul] at hmul
    push_cast at hmul ⊢
    exact hmul
  exact_mod_cast hr

/-- **Step 1.2 (Universal CM `2`-Point Parallelogram Upper & Lower Bounds on `E₈₂`)**:
For any two affine points `P = (x, y)` and `R = (x₀, y₀)` on `E₈₂ : y² = x³ - 82 x` with
`x ≠ 0`, `x₀ ≠ 0`, and `x ≠ x₀`:
1. **Sharp CM Upper Bound**:
   `quadHeight82 (P + R) * quadHeight82 (P - R) ≤ 2 * (quadHeight82 P ^ 2 * quadHeight82 R ^ 2)`.
2. **Resultant Lower Bound**:
   `quadHeight82 P ^ 2 * quadHeight82 R ^ 2 ≤ 17643776 ^ 2 * (quadHeight82 (P + R) * quadHeight82 (P - R))`. -/
lemma quadHeight82_distinct_parallelogram_sandwich {x y x₀ y₀ : ℚ}
    (hP : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular x y)
    (hR : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular x₀ y₀)
    (hx : x ≠ 0) (hx₀ : x₀ ≠ 0) (hne : x ≠ x₀) :
    let W := (lemniscaticTwistCurve (82 : ℚ)).toAffine
    let P : W.Point := .some hP
    let R : W.Point := .some hR
    quadHeight82 (P + R) * quadHeight82 (P - R) ≤
      2 * (quadHeight82 P ^ 2 * quadHeight82 R ^ 2) ∧
    quadHeight82 P ^ 2 * quadHeight82 R ^ 2 ≤
      17643776 ^ 2 * (quadHeight82 (P + R) * quadHeight82 (P - R)) := by
  intro W P R
  rcases lem82_canonical_int_coords hP hx with
    ⟨w, v, hw_pos, hden, _, hx_eq, hy_eq, hv_sq⟩
  rcases lem82_canonical_int_coords hR hx₀ with
    ⟨w₀, v₀, hw₀_pos, hden₀, _, hx₀_eq, hy₀_eq, hv₀_sq⟩
  let t : ℤ := x.num
  let s : ℤ := (w : ℤ) ^ 2
  let t0 : ℤ := x₀.num
  let s0 : ℤ := (w₀ : ℤ) ^ 2
  have hw_q : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hw_pos.ne'
  have hw₀_q : (w₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hw₀_pos.ne'
  have hts_ne : t * s0 - t0 * s ≠ 0 := by
    intro h0
    apply hne
    rw [hx_eq, hx₀_eq, div_eq_div_iff (pow_ne_zero 2 hw_q) (pow_ne_zero 2 hw₀_q)]
    have hq : (t : ℚ) * (w₀ : ℚ) ^ 2 = (t0 : ℚ) * (w : ℚ) ^ 2 := by
      have hz : t * (w₀ : ℤ) ^ 2 = t0 * (w : ℤ) ^ 2 := sub_eq_zero.mp h0
      exact_mod_cast hz
    exact hq
  let Dz : ℤ := (t * s0 - t0 * s) ^ 2
  let D : ℕ := Dz.natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr (pow_ne_zero 2 hts_ne)
  have hDz_eq : (D : ℤ) = Dz := Int.natAbs_of_nonneg (sq_nonneg _)
  let A : ℤ := (t * s0 + t0 * s) * (t * t0 - 82 * s * s0)
  let B : ℤ := 2 * v * v₀ * (w : ℤ) * (w₀ : ℤ)
  let Np : ℤ := A - B
  let Nm : ℤ := A + B
  rcases lem82_cm_parallelogram_poly_identities hv_sq hv₀_sq with ⟨hprod_N, hcm_id⟩
  let xp := W.addX x x₀ (W.slope x x₀ y y₀)
  let xm := W.addX x x₀ (W.slope x x₀ y (W.negY x₀ y₀))
  let Δq : ℚ := (t : ℚ) * (w₀ : ℚ) ^ 2 - (t0 : ℚ) * (w : ℚ) ^ 2
  have hDq : (D : ℚ) = Δq ^ 2 := by
    rw [← Int.cast_natCast, hDz_eq]; dsimp [Dz, Δq, s, s0]; push_cast; rfl
  have hΔ_ne : Δq ≠ 0 := by
    intro h0
    have hDq0 : (D : ℚ) = 0 := by rw [hDq, h0]; ring
    exact hD_pos.ne' (Nat.cast_eq_zero.mp hDq0)
  have hsub_x : x - x₀ = Δq / ((w : ℚ) ^ 2 * (w₀ : ℚ) ^ 2) := by
    rw [hx_eq, hx₀_eq]; dsimp [Δq, t, t0]; field_simp [hw_q, hw₀_q]
  have hv_q : (v : ℚ) ^ 2 = (t : ℚ) * ((t : ℚ) ^ 2 - 82 * (w : ℚ) ^ 4) := by exact_mod_cast hv_sq
  have hv₀_q : (v₀ : ℚ) ^ 2 = (t0 : ℚ) * ((t0 : ℚ) ^ 2 - 82 * (w₀ : ℚ) ^ 4) := by
    exact_mod_cast hv₀_sq
  have hxp_eq : xp = (Np : ℚ) / (D : ℚ) := by
    dsimp [xp, W]
    rw [WeierstrassCurve.Affine.slope_of_X_ne hne]
    dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.addX]
    have hsl_sq : ((y - y₀) / (x - x₀)) ^ 2 =
        ((v : ℚ) ^ 2 * (w₀ : ℚ) ^ 6 - 2 * (v : ℚ) * (v₀ : ℚ) * (w : ℚ) ^ 3 * (w₀ : ℚ) ^ 3 +
          (v₀ : ℚ) ^ 2 * (w : ℚ) ^ 6) / ((w : ℚ) ^ 2 * (w₀ : ℚ) ^ 2 * Δq ^ 2) := by
      rw [hy_eq, hy₀_eq, hsub_x]; field_simp [hw_q, hw₀_q, hΔ_ne]; ring
    simp only [zero_mul, add_zero, sub_zero]
    rw [hsl_sq, hv_q, hv₀_q, hx_eq, hx₀_eq, hDq]
    field_simp [hw_q, hw₀_q, hΔ_ne]
    dsimp [Δq, Np, A, B, t, s, t0, s0]; push_cast; ring
  have hxm_eq : xm = (Nm : ℚ) / (D : ℚ) := by
    dsimp [xm, W]
    rw [WeierstrassCurve.Affine.slope_of_X_ne hne]
    dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY]
    simp only [zero_mul, add_zero, sub_zero]
    have hsl_sq : ((y - -y₀) / (x - x₀)) ^ 2 =
        ((v : ℚ) ^ 2 * (w₀ : ℚ) ^ 6 + 2 * (v : ℚ) * (v₀ : ℚ) * (w : ℚ) ^ 3 * (w₀ : ℚ) ^ 3 +
          (v₀ : ℚ) ^ 2 * (w : ℚ) ^ 6) / ((w : ℚ) ^ 2 * (w₀ : ℚ) ^ 2 * Δq ^ 2) := by
      rw [hy_eq, hy₀_eq, hsub_x]; field_simp [hw_q, hw₀_q, hΔ_ne]; ring
    rw [hsl_sq, hv_q, hv₀_q, hx_eq, hx₀_eq, hDq]
    field_simp [hw_q, hw₀_q, hΔ_ne]
    dsimp [Δq, Nm, A, B, t, s, t0, s0]; push_cast; ring
  have hSp_eq : quadHeight82 (P + R) = xp.num.natAbs ^ 2 + 82 * xp.den ^ 2 := by
    dsimp [P, R]
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hne]; rfl
  have hSm_eq : quadHeight82 (P - R) = xm.num.natAbs ^ 2 + 82 * xm.den ^ 2 := by
    dsimp [P, R]
    rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.add_of_X_ne hne]; rfl
  have hSP_eq : (quadHeight82 P : ℤ) = t ^ 2 + 82 * s ^ 2 := by
    dsimp [quadHeight82, P, t, s]
    rw [hden]; push_cast; rw [sq_abs]
  have hSR_eq : (quadHeight82 R : ℤ) = t0 ^ 2 + 82 * s0 ^ 2 := by
    dsimp [quadHeight82, R, t0, s0]
    rw [hden₀]; push_cast; rw [sq_abs]
  rcases rat_quadHeight_mul_gcd_sq_r3 hD_pos hxp_eq 82 with ⟨hgp_pos, _, _, hgp_eq⟩
  rcases rat_quadHeight_mul_gcd_sq_r3 hD_pos hxm_eq 82 with ⟨hgm_pos, _, _, hgm_eq⟩
  let gp := Nat.gcd Np.natAbs D
  let gm := Nat.gcd Nm.natAbs D
  have hprod_nat : Np.natAbs * Nm.natAbs = D * (t * t0 + 82 * s * s0).natAbs ^ 2 := by
    have h := congr_arg Int.natAbs hprod_N
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow (t * t0 + 82 * s * s0) 2] at h
    exact h
  have hD_le_gpgm : D ≤ gp * gm :=
    Nat.le_of_dvd (Nat.mul_pos hgp_pos hgm_pos)
      (dvd_mul_gcd_of_dvd_mul_r3 ⟨_, hprod_nat⟩)
  have hgpgm_id :
      (gp * gm) ^ 2 * (quadHeight82 (P + R) * quadHeight82 (P - R)) =
        (Np.natAbs ^ 2 + 82 * D ^ 2) * (Nm.natAbs ^ 2 + 82 * D ^ 2) := by
    rw [hSp_eq, hSm_eq]
    calc (gp * gm) ^ 2 * ((xp.num.natAbs ^ 2 + 82 * xp.den ^ 2) *
            (xm.num.natAbs ^ 2 + 82 * xm.den ^ 2))
        = (gp ^ 2 * (xp.num.natAbs ^ 2 + 82 * xp.den ^ 2)) *
            (gm ^ 2 * (xm.num.natAbs ^ 2 + 82 * xm.den ^ 2)) := by ring
      _ = (Np.natAbs ^ 2 + 82 * D ^ 2) * (Nm.natAbs ^ 2 + 82 * D ^ 2) := by
          rw [hgp_eq, hgm_eq]
  -- 1. Upper bound via `lem82_cm_parallelogram_real_bound`!
  have hupper_nat :
      (Np.natAbs ^ 2 + 82 * D ^ 2) * (Nm.natAbs ^ 2 + 82 * D ^ 2) ≤
        2 * (D ^ 2 * (quadHeight82 P ^ 2 * quadHeight82 R ^ 2)) := by
    have hz : (((Np.natAbs ^ 2 + 82 * D ^ 2) * (Nm.natAbs ^ 2 + 2 * 41 * D ^ 2) : ℕ) : ℤ) ≤
        ((2 * (D ^ 2 * (quadHeight82 P ^ 2 * quadHeight82 R ^ 2)) : ℕ) : ℤ) := by
      have hterm := lem82_cm_parallelogram_real_bound hv_sq hv₀_sq
      change 1312 * s * s0 * v ^ 2 * v₀ ^ 2 ≤ (t ^ 2 + 82 * s ^ 2) ^ 2 * (t0 ^ 2 + 82 * s0 ^ 2) ^ 2 at hterm
      rw [← hSP_eq, ← hSR_eq] at hterm
      have hDz2 : 0 ≤ Dz ^ 2 := sq_nonneg Dz
      have hmul_z : Dz ^ 2 * (1312 * s * s0 * v ^ 2 * v₀ ^ 2) ≤
          Dz ^ 2 * ((quadHeight82 P : ℤ) ^ 2 * (quadHeight82 R : ℤ) ^ 2) :=
        mul_le_mul_of_nonneg_left hterm hDz2
      rw [show 2 * 41 = 82 by rfl]
      push_cast
      rw [sq_abs Np, sq_abs Nm, hDz_eq]
      change ((A - B) ^ 2 + 82 * Dz ^ 2) * ((A + B) ^ 2 + 82 * Dz ^ 2) ≤
        2 * (Dz ^ 2 * ((quadHeight82 P : ℤ) ^ 2 * (quadHeight82 R : ℤ) ^ 2))
      rw [hcm_id, ← hSP_eq, ← hSR_eq]
      linarith only [hmul_z]
    exact_mod_cast hz
  have hupper : quadHeight82 (P + R) * quadHeight82 (P - R) ≤
      2 * (quadHeight82 P ^ 2 * quadHeight82 R ^ 2) := by
    have hmul_D : D ^ 2 * (quadHeight82 (P + R) * quadHeight82 (P - R)) ≤
        D ^ 2 * (2 * (quadHeight82 P ^ 2 * quadHeight82 R ^ 2)) := by
      calc D ^ 2 * (quadHeight82 (P + R) * quadHeight82 (P - R))
          ≤ (gp * gm) ^ 2 * (quadHeight82 (P + R) * quadHeight82 (P - R)) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD_le_gpgm 2)
        _ = (Np.natAbs ^ 2 + 82 * D ^ 2) * (Nm.natAbs ^ 2 + 82 * D ^ 2) := hgpgm_id
        _ ≤ 2 * (D ^ 2 * (quadHeight82 P ^ 2 * quadHeight82 R ^ 2)) := hupper_nat
        _ = D ^ 2 * (2 * (quadHeight82 P ^ 2 * quadHeight82 R ^ 2)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul_D (pow_pos hD_pos 2)
  -- 2. Lower bound via `gp * gm ∣ D * g₃` and `lem82_parallelogram_triple_gcd_dvd` (`g₃ ∣ 17643776`)!
  let F1 : ℤ := 2 * A
  let F2 : ℤ := (t * t0 + 82 * s * s0) ^ 2
  have hNp_add_Nm : Np + Nm = F1 := by dsimp [Np, Nm, F1]; ring
  let g3 := Nat.gcd F2.natAbs (Nat.gcd F1.natAbs D)
  have hgpgm_dvd : gp * gm ∣ D * g3 := by
    dsimp [gp, gm, g3]
    rw [← hNp_add_Nm]
    have hF2_abs : F2.natAbs = (t * t0 + 82 * s * s0).natAbs ^ 2 := by
      dsimp [F2]; exact Int.natAbs_pow _ 2
    rw [hF2_abs]
    exact gcd_mul_gcd_dvd_mul_triple_gcd hprod_nat
  have hs_abs : s.natAbs = x.den := by
    dsimp [s]; rw [hden, Int.natAbs_pow, Int.natAbs_natCast]
  have hs0_abs : s0.natAbs = x₀.den := by
    dsimp [s0]; rw [hden₀, Int.natAbs_pow, Int.natAbs_natCast]
  have hcop4 : Nat.Coprime (t.natAbs ^ 4) (s.natAbs ^ 4) := by
    rw [hs_abs]; exact (x.reduced.pow_left 4).pow_right 4
  have hcop04 : Nat.Coprime (t0.natAbs ^ 4) (s0.natAbs ^ 4) := by
    rw [hs0_abs]; exact (x₀.reduced.pow_left 4).pow_right 4
  have hg3_dvd : g3 ∣ 17643776 :=
    lem82_parallelogram_triple_gcd_dvd hcop4 hcop04
  have hgpgm_le : gp * gm ≤ 17643776 * D := by
    have hdvd : gp * gm ∣ 17643776 * D := by
      rw [mul_comm 17643776 D]
      exact dvd_trans hgpgm_dvd (Nat.mul_dvd_mul_left D hg3_dvd)
    exact Nat.le_of_dvd (Nat.mul_pos (by decide) hD_pos) hdvd
  have hlower_nat :
      D ^ 2 * (quadHeight82 P ^ 2 * quadHeight82 R ^ 2) ≤
        (Np.natAbs ^ 2 + 82 * D ^ 2) * (Nm.natAbs ^ 2 + 82 * D ^ 2) := by
    have hz : ((D ^ 2 * (quadHeight82 P ^ 2 * quadHeight82 R ^ 2) : ℕ) : ℤ) ≤
        (((Np.natAbs ^ 2 + 82 * D ^ 2) * (Nm.natAbs ^ 2 + 82 * D ^ 2) : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs Np, sq_abs Nm, hDz_eq]
      change Dz ^ 2 * ((quadHeight82 P : ℤ) ^ 2 * (quadHeight82 R : ℤ) ^ 2) ≤
        ((A - B) ^ 2 + 82 * Dz ^ 2) * ((A + B) ^ 2 + 82 * Dz ^ 2)
      rw [hcm_id, ← hSP_eq, ← hSR_eq]
      have hnn : 0 ≤ Dz ^ 2 * (1312 * s * s0 * v ^ 2 * v₀ ^ 2) := by
        dsimp [s, s0]; positivity
      linarith only [hnn]
    exact_mod_cast hz
  have hlower : quadHeight82 P ^ 2 * quadHeight82 R ^ 2 ≤
      17643776 ^ 2 * (quadHeight82 (P + R) * quadHeight82 (P - R)) := by
    have hmul_D : D ^ 2 * (quadHeight82 P ^ 2 * quadHeight82 R ^ 2) ≤
        D ^ 2 * (17643776 ^ 2 * (quadHeight82 (P + R) * quadHeight82 (P - R))) := by
      calc D ^ 2 * (quadHeight82 P ^ 2 * quadHeight82 R ^ 2)
          ≤ (Np.natAbs ^ 2 + 82 * D ^ 2) * (Nm.natAbs ^ 2 + 82 * D ^ 2) := hlower_nat
        _ = (gp * gm) ^ 2 * (quadHeight82 (P + R) * quadHeight82 (P - R)) := hgpgm_id.symm
        _ ≤ (17643776 * D) ^ 2 * (quadHeight82 (P + R) * quadHeight82 (P - R)) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hgpgm_le 2)
        _ = D ^ 2 * (17643776 ^ 2 * (quadHeight82 (P + R) * quadHeight82 (P - R))) := by ring
    exact Nat.le_of_mul_le_mul_left hmul_D (pow_pos hD_pos 2)
  exact ⟨hupper, hlower⟩

/-- **Step 1.3 (Sharp Duplication Sandwich on `quadHeight82`, Including `g ∣ 4 ⟹ S_E(Q)⁴ ≤ 16 S_E(2 Q)`)**:
For every `Q ∈ E₈₂(ℚ)` with `Q + Q ≠ 0`:
1. `82 ≤ quadHeight82 Q` and `82 ≤ quadHeight82 (Q + Q)`.
2. `quadHeight82 (Q + Q) ≤ 2 * quadHeight82 Q ^ 4`.
3. `quadHeight82 Q ^ 4 ≤ 8821888 ^ 2 * quadHeight82 (Q + Q)` (`8821888 = 16 · 82³`).
4. **Sharp `41`-Unramified Lower Bound**: When `(kummerAlpha82 Q).2 = 0` (`41 ∤ x.num`),
   `quadHeight82 Q ^ 4 ≤ 16 * quadHeight82 (Q + Q)` (via `82 ≡ 2 (mod 4)` forcing `g ∣ 4`). -/
theorem quadHeight82_duplication_sandwich
    (Q : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) (h2Q : Q + Q ≠ 0) :
    82 ≤ quadHeight82 Q ∧
    82 ≤ quadHeight82 (Q + Q) ∧
    quadHeight82 (Q + Q) ≤ 2 * quadHeight82 Q ^ 4 ∧
    quadHeight82 Q ^ 4 ≤ 8821888 ^ 2 * quadHeight82 (Q + Q) ∧
    ((kummerAlpha82 Q).2 = 0 → quadHeight82 Q ^ 4 ≤ 16 * quadHeight82 (Q + Q)) := by
  have hd82 : (82 : ℚ) ≠ 0 := by norm_num
  let W := (lemniscaticTwistCurve (82 : ℚ)).toAffine
  have hQ_ne0 : Q ≠ 0 := fun h0 => h2Q (by rw [h0, zero_add])
  refine ⟨quadHeight82_ge_82_of_ne_zero hQ_ne0, quadHeight82_ge_82_of_ne_zero h2Q, ?_⟩
  cases Q with
  | zero => exact absurd rfl hQ_ne0
  | @some x y hQ =>
      have hy_ne_neg : y ≠ W.negY x y :=
        fun hb => h2Q (WeierstrassCurve.Affine.Point.add_self_of_Y_eq hb)
      have hy0 : y ≠ 0 := by
        intro h0; apply hy_ne_neg
        dsimp [W, lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]; linarith
      have heq := (lemniscaticTwist_nonsingular_iff hd82 x y).mp hQ
      have hx0 : x ≠ 0 := by
        intro h0; rw [h0] at heq; apply hy0; nlinarith
      let u : ℤ := x.num
      let w : ℕ := x.den
      have hw0 : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
      let Num : ℤ := (u ^ 2 + 82 * (w : ℤ) ^ 2) ^ 2
      let Den : ℤ := 4 * u * (w : ℤ) * (u ^ 2 - 82 * (w : ℤ) ^ 2)
      have hDen_ne0 : Den ≠ 0 := by
        dsimp [Den]
        have hu_ne0 : u ≠ 0 := Rat.num_ne_zero.mpr hx0
        have hwz_ne0 : (w : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
        have hdiff_ne0 : u ^ 2 - 82 * (w : ℤ) ^ 2 ≠ 0 := by
          intro h0
          have hxq : x ^ 2 = 82 := by
            have hx_div : x = (u : ℚ) / (w : ℚ) := x.num_div_den.symm
            have hu2 : (u : ℚ) ^ 2 = 82 * (w : ℚ) ^ 2 := by
              exact_mod_cast (sub_eq_zero.mp h0)
            rw [hx_div, div_pow, hu2, mul_div_cancel_right₀ _ (pow_ne_zero 2 hw0)]
          rw [show x ^ 3 - 82 * x = x * (x ^ 2 - 82) by ring, hxq, sub_self, mul_zero] at heq
          exact hy0 (eq_zero_of_pow_eq_zero heq)
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hu_ne0) hwz_ne0) hdiff_ne0
      let x₂ := W.addX x x (W.slope x x y y)
      have hx2_raw : x₂ = (Num : ℚ) / (Den : ℚ) := by
        have haddX_xy : x₂ = (x ^ 2 + 82) ^ 2 / (4 * x * (x ^ 2 - 82)) := by
          dsimp [x₂]
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg]
          dsimp [W, lemniscaticTwistCurve, WeierstrassCurve.Affine.addX,
            WeierstrassCurve.Affine.negY]
          simp only [zero_mul, mul_zero, add_zero, sub_zero, sub_neg_eq_add]
          have h2yd : y + y = 2 * y := by ring
          rw [h2yd]
          have hx2_sub : x ^ 2 - 82 ≠ 0 := by
            intro h0
            have hy2_0 : y ^ 2 = 0 := by linear_combination heq + x * h0
            exact hy0 (eq_zero_of_pow_eq_zero hy2_0)
          field_simp [hy0, hx0, hx2_sub]
          rw [heq]; ring
        have hx_div : x = (u : ℚ) / (w : ℚ) := x.num_div_den.symm
        rw [haddX_xy, hx_div]
        dsimp [Num, Den]; push_cast; field_simp [hw0]
      let D_dup : ℕ := Den.natAbs
      have hDdup_pos : 0 < D_dup := Int.natAbs_pos.mpr hDen_ne0
      let N_dup : ℤ := if 0 < Den then Num else -Num
      have hNdup_abs : N_dup.natAbs = Num.natAbs := by dsimp [N_dup]; split_ifs <;> simp
      have hx2_eq : x₂ = (N_dup : ℚ) / (D_dup : ℚ) := by
        rw [hx2_raw]; dsimp [N_dup, D_dup]
        by_cases hpos : 0 < Den
        · rw [if_pos hpos]
          have hz : (Den.natAbs : ℤ) = Den := Int.natAbs_of_nonneg hpos.le
          have hna : (Den.natAbs : ℚ) = (Den : ℚ) := by rw [← Int.cast_natCast, hz]
          rw [hna]
        · rw [if_neg hpos]
          have hneg : Den < 0 := lt_of_le_of_ne (not_lt.mp hpos) hDen_ne0
          have hz : (Den.natAbs : ℤ) = -Den := Int.ofNat_natAbs_of_nonpos hneg.le
          have hna : (Den.natAbs : ℚ) = -(Den : ℚ) := by
            rw [← Int.cast_natCast, hz, Int.cast_neg]
          rw [hna]; push_cast; field_simp [Int.cast_ne_zero.mpr hDen_ne0]
      have hS2_eq : quadHeight82 (WeierstrassCurve.Affine.Point.some hQ + .some hQ) =
          x₂.num.natAbs ^ 2 + 82 * x₂.den ^ 2 := by
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne_neg]; rfl
      have hSQ_eq : quadHeight82 (.some hQ) = u.natAbs ^ 2 + 82 * w ^ 2 := rfl
      have hNum_abs : Num.natAbs = quadHeight82 (.some hQ) ^ 2 := by
        rw [hSQ_eq]
        have hz : ((Num.natAbs : ℕ) : ℤ) = (((u.natAbs ^ 2 + 82 * w ^ 2) ^ 2 : ℕ) : ℤ) := by
          rw [Int.natAbs_of_nonneg (sq_nonneg _)]
          dsimp [Num]; push_cast; rw [sq_abs]
        exact_mod_cast hz
      rcases rat_quadHeight_mul_gcd_sq_r3 hDdup_pos hx2_eq 82 with ⟨hg_pos, _, _, hqh⟩
      let g := Nat.gcd Num.natAbs D_dup
      have hg_eq : Nat.gcd N_dup.natAbs D_dup = g := by dsimp [g]; rw [hNdup_abs]
      rw [hg_eq] at hg_pos
      rw [hg_eq, hNdup_abs, ← hS2_eq] at hqh
      have hupper_num : Num.natAbs ^ 2 + 82 * D_dup ^ 2 ≤ 2 * quadHeight82 (.some hQ) ^ 4 := by
        have hz : ((Num.natAbs ^ 2 + 82 * D_dup ^ 2 : ℕ) : ℤ) ≤
            ((2 * quadHeight82 (.some hQ) ^ 4 : ℕ) : ℤ) := by
          rw [hSQ_eq]
          dsimp [D_dup]; push_cast
          rw [sq_abs, sq_abs, sq_abs]
          dsimp [Num, Den]
          have hid :
              2 * (u ^ 2 + 82 * (w : ℤ) ^ 2) ^ 4 -
                (((u ^ 2 + 82 * (w : ℤ) ^ 2) ^ 2) ^ 2 +
                  82 * (4 * u * (w : ℤ) * (u ^ 2 - 82 * (w : ℤ) ^ 2)) ^ 2) =
              (u ^ 4 - 492 * u ^ 2 * (w : ℤ) ^ 2 + 6724 * (w : ℤ) ^ 4) ^ 2 := by ring
          linarith [sq_nonneg (u ^ 4 - 492 * u ^ 2 * (w : ℤ) ^ 2 + 6724 * (w : ℤ) ^ 4)]
        exact_mod_cast hz
      have hupper : quadHeight82 (WeierstrassCurve.Affine.Point.some hQ + .some hQ) ≤
          2 * quadHeight82 (.some hQ) ^ 4 := by
        calc quadHeight82 (WeierstrassCurve.Affine.Point.some hQ + .some hQ)
            ≤ g ^ 2 * quadHeight82 (WeierstrassCurve.Affine.Point.some hQ + .some hQ) :=
              Nat.le_mul_of_pos_left _ (pow_pos hg_pos 2)
          _ = Num.natAbs ^ 2 + 82 * D_dup ^ 2 := hqh
          _ ≤ 2 * quadHeight82 (.some hQ) ^ 4 := hupper_num
      have hg_Num_z : (g : ℤ) ∣ Num := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
      have hg_Den_z : (g : ℤ) ∣ Den := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
      have hg_16u7 : g ∣ 16 * u.natAbs ^ 7 := by
        have hz : (g : ℤ) ∣ 16 * u ^ 7 := by
          have hid : (16 * u ^ 3 - 984 * u * (w : ℤ) ^ 2) * Num +
              (-410 * u ^ 2 * (w : ℤ) - 20172 * (w : ℤ) ^ 3) * Den = 16 * u ^ 7 := by
            dsimp [Num, Den]; ring
          rw [← hid]
          exact dvd_add (dvd_mul_of_dvd_right hg_Num_z _) (dvd_mul_of_dvd_right hg_Den_z _)
        have hn := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hz)
        simpa [Int.natAbs_mul, Int.natAbs_pow] using hn
      have hg_8821888w7 : g ∣ 8821888 * w ^ 7 := by
        have hz : (g : ℤ) ∣ 8821888 * (w : ℤ) ^ 7 := by
          have hid : (-12 * u ^ 2 * (w : ℤ) + 1312 * (w : ℤ) ^ 3) * Num +
              (3 * u ^ 3 + 410 * u * (w : ℤ) ^ 2) * Den = 8821888 * (w : ℤ) ^ 7 := by
            dsimp [Num, Den]; ring
          rw [← hid]
          exact dvd_add (dvd_mul_of_dvd_right hg_Num_z _) (dvd_mul_of_dvd_right hg_Den_z _)
        have hn := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hz)
        simpa [Int.natAbs_mul, Int.natAbs_pow] using hn
      have hcop_uw7 : Nat.Coprime (u.natAbs ^ 7) (w ^ 7) :=
        (x.reduced.pow_left 7).pow_right 7
      have hg_le_gen : g ≤ 8821888 := by
        have hg1 : g ∣ 8821888 * u.natAbs ^ 7 :=
          dvd_trans hg_16u7 ⟨551368, by ring⟩
        have hgcd : Nat.gcd (8821888 * u.natAbs ^ 7) (8821888 * w ^ 7) = 8821888 := by
          rw [Nat.gcd_mul_left, hcop_uw7.gcd_eq_one, mul_one]
        exact Nat.le_of_dvd (by decide) (hgcd ▸ Nat.dvd_gcd hg1 hg_8821888w7)
      have hQ4_le_g2 :
          quadHeight82 (.some hQ) ^ 4 ≤
            g ^ 2 * quadHeight82 (WeierstrassCurve.Affine.Point.some hQ + .some hQ) := by
        rw [hqh]
        calc quadHeight82 (.some hQ) ^ 4
            = (quadHeight82 (.some hQ) ^ 2) ^ 2 := by ring
          _ = Num.natAbs ^ 2 := by rw [hNum_abs]
          _ ≤ Num.natAbs ^ 2 + 82 * D_dup ^ 2 := Nat.le_add_right _ _
      have hlower_gen :
          quadHeight82 (.some hQ) ^ 4 ≤
            8821888 ^ 2 * quadHeight82 (WeierstrassCurve.Affine.Point.some hQ + .some hQ) :=
        le_trans hQ4_le_g2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg_le_gen 2))
      refine ⟨hupper, hlower_gen, fun hsnd0 => ?_⟩
      -- When `(kummerAlpha82 Q).2 = 0`, `41 ∤ u` and `82 ≡ 2 (mod 4)` forces `g ∣ 4` (`g ≤ 4`)!
      have hnd41 : ¬ ((41 : ℤ) ∣ u) :=
        (kummerAlpha82_snd_divisibility hQ hx0).2 hsnd0
      have hnd41_nat : ¬ (41 ∣ u.natAbs) := fun hd => hnd41 (Int.ofNat_dvd_left.mpr hd)
      have hg_Num_nat : g ∣ (u.natAbs ^ 2 + 82 * w ^ 2) ^ 2 := by
        rw [← hSQ_eq, ← hNum_abs]; exact Nat.gcd_dvd_left _ _
      have hg_le4 : g ≤ 4 := by
        have hg_dvd4 : g ∣ 4 := by
          by_cases h2u : 2 ∣ u.natAbs
          · -- `u.natAbs = 2 k`, so `w` is odd (`¬ 2 ∣ w`) and `u² + 82 w² = 2 (2 k² + 41 w²)` (`2 · odd`)!
            rcases h2u with ⟨k, hk_u⟩
            have h2_nd_w : ¬ (2 ∣ w) := by
              intro h2w
              have h2_1 : 2 ∣ 1 := by
                rw [← x.reduced.gcd_eq_one]
                exact Nat.dvd_gcd ⟨k, hk_u⟩ h2w
              omega
            have hw_odd : w % 2 = 1 := by omega
            have hodd_core : (2 * k ^ 2 + 41 * w ^ 2) % 2 = 1 := by
              have hw2 : (w ^ 2) % 2 = 1 := by
                rw [sq, Nat.mul_mod, hw_odd]
              omega
            have hcop_core_128 : Nat.Coprime (2 * k ^ 2 + 41 * w ^ 2) 128 := by
              rw [show (128 : ℕ) = 2 ^ 7 by decide]
              refine Nat.Coprime.pow_right 7 ?_
              rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)]
              omega
            have hNum_fac : (u.natAbs ^ 2 + 82 * w ^ 2) ^ 2 =
                4 * (2 * k ^ 2 + 41 * w ^ 2) ^ 2 := by
              rw [hk_u]; ring
            rw [hNum_fac] at hg_Num_nat
            -- From `hg_8821888w7 : g ∣ 128 * (41^3 * w^7)` and `hg_Num_nat : g ∣ 4 * (odd)^2`:
            -- Any prime dividing `g` cannot be `41` (since `41 ∣ 2 k^2 + 41 w^2 ⟹ 41 ∣ 2 k^2 ⟹ 41 ∣ u`),
            -- and cannot divide `w` (since `p ∣ w` and `p ∣ u^2 + 82 w^2 ⟹ p ∣ u`, contradicting `x.reduced`)!
            have hcop_core_41w : Nat.Coprime ((2 * k ^ 2 + 41 * w ^ 2) ^ 2) (41 ^ 3 * w ^ 7) := by
              apply Nat.Coprime.pow_left 2
              apply Nat.Coprime.mul_right
              · apply Nat.Coprime.pow_right 3
                refine ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 41)).mpr ?_).symm
                intro h41_c
                have h41_2k2 : 41 ∣ 2 * k ^ 2 := by
                  apply Int.ofNat_dvd.mp
                  have hsub : ((2 * k ^ 2 : ℕ) : ℤ) =
                      ((2 * k ^ 2 + 41 * w ^ 2 : ℕ) : ℤ) - ((41 * w ^ 2 : ℕ) : ℤ) := by
                    push_cast; ring
                  rw [hsub]
                  exact dvd_sub (Int.ofNat_dvd.mpr h41_c)
                    (Int.ofNat_dvd.mpr (dvd_mul_right 41 _))
                have h41_k2 : 41 ∣ k ^ 2 :=
                  (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 41 2) h41_2k2)
                have h41_k : 41 ∣ k := (by decide : Nat.Prime 41).dvd_of_dvd_pow h41_k2
                apply hnd41_nat
                rcases h41_k with ⟨m, rfl⟩
                exact ⟨2 * m, by rw [hk_u]; ring⟩
              · apply Nat.Coprime.pow_right 7
                refine Nat.coprime_of_dvd fun p hp hp_c hp_w => ?_
                have hp_2k2 : p ∣ 2 * k ^ 2 := by
                  apply Int.ofNat_dvd.mp
                  have hsub : ((2 * k ^ 2 : ℕ) : ℤ) =
                      ((2 * k ^ 2 + 41 * w ^ 2 : ℕ) : ℤ) - ((41 * w ^ 2 : ℕ) : ℤ) := by
                    push_cast; ring
                  rw [hsub]
                  exact dvd_sub (Int.ofNat_dvd.mpr hp_c)
                    (Int.ofNat_dvd.mpr
                      (dvd_mul_of_dvd_right (dvd_trans hp_w (dvd_pow_self w (by decide))) 41))
                rcases hp.dvd_mul.mp hp_2k2 with hp2 | hpk2
                · have hp_eq2 : p = 2 :=
                    (Nat.dvd_prime (by decide)).mp hp2 |>.resolve_left hp.ne_one
                  subst hp_eq2; exact h2_nd_w hp_w
                · have hp_u : p ∣ u.natAbs := by
                    rw [hk_u]; exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hpk2) 2
                  exact hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd hp_u hp_w)
            have hcop_tot : Nat.Coprime ((2 * k ^ 2 + 41 * w ^ 2) ^ 2) (32 * (41 ^ 3 * w ^ 7)) :=
              Nat.Coprime.mul_right
                ((hcop_core_128.pow_left 2).coprime_dvd_right (by decide : 32 ∣ 128))
                hcop_core_41w
            have hg_rhs : g ∣ 4 * (32 * (41 ^ 3 * w ^ 7)) := by
              simpa [← mul_assoc] using hg_8821888w7
            have hgcd4 : Nat.gcd (4 * (2 * k ^ 2 + 41 * w ^ 2) ^ 2) (4 * (32 * (41 ^ 3 * w ^ 7))) = 4 := by
              rw [Nat.gcd_mul_left, hcop_tot.gcd_eq_one, mul_one]
            rw [← hgcd4]; exact Nat.dvd_gcd hg_Num_nat hg_rhs
          · -- `u.natAbs` is odd (`¬ 2 ∣ u.natAbs`), so `u² + 82 w²` is odd AND coprime to `16`!
            have hu_odd : u.natAbs % 2 = 1 := by omega
            have hnum_odd : (u.natAbs ^ 2 + 82 * w ^ 2) % 2 = 1 := by
              have hu2 : (u.natAbs ^ 2) % 2 = 1 := by rw [sq, Nat.mul_mod, hu_odd]
              omega
            have hcop_num_16 : Nat.Coprime ((u.natAbs ^ 2 + 82 * w ^ 2) ^ 2) 16 := by
              apply Nat.Coprime.pow_left 2
              rw [show (16 : ℕ) = 2 ^ 4 by decide]
              apply Nat.Coprime.pow_right 4
              rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)]
              omega
            have hcop_num_u : Nat.Coprime ((u.natAbs ^ 2 + 82 * w ^ 2) ^ 2) (u.natAbs ^ 7) := by
              apply Nat.Coprime.pow_left 2
              apply Nat.Coprime.pow_right 7
              refine Nat.coprime_of_dvd fun p hp hp_n hp_u => ?_
              have hp_82w2 : p ∣ 82 * w ^ 2 := by
                apply Int.ofNat_dvd.mp
                have hsub : ((82 * w ^ 2 : ℕ) : ℤ) =
                    ((u.natAbs ^ 2 + 82 * w ^ 2 : ℕ) : ℤ) - ((u.natAbs ^ 2 : ℕ) : ℤ) := by
                  push_cast; ring
                rw [hsub]
                exact dvd_sub (Int.ofNat_dvd.mpr hp_n)
                  (Int.ofNat_dvd.mpr (dvd_trans hp_u (dvd_pow_self _ (by decide))))
              rcases hp.dvd_mul.mp hp_82w2 with hp82 | hpw2
              · rw [show (82 : ℕ) = 2 * 41 by decide] at hp82
                rcases hp.dvd_mul.mp hp82 with hp2 | hp41
                · have hp_eq2 : p = 2 :=
                    (Nat.dvd_prime (by decide)).mp hp2 |>.resolve_left hp.ne_one
                  subst hp_eq2; exact h2u hp_u
                · have hp_eq41 : p = 41 :=
                    (Nat.dvd_prime (by decide)).mp hp41 |>.resolve_left hp.ne_one
                  subst hp_eq41; exact hnd41_nat hp_u
              · have hp_w : p ∣ w := hp.dvd_of_dvd_pow hpw2
                exact hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd hp_u hp_w)
            have hcop_16u7 : Nat.Coprime ((u.natAbs ^ 2 + 82 * w ^ 2) ^ 2) (16 * u.natAbs ^ 7) :=
              Nat.Coprime.mul_right hcop_num_16 hcop_num_u
            have hg1 : g ∣ 1 := hcop_16u7.gcd_eq_one ▸ Nat.dvd_gcd hg_Num_nat hg_16u7
            exact dvd_trans hg1 (by decide : 1 ∣ 4)
        exact Nat.le_of_dvd (by decide) hg_dvd4
      calc quadHeight82 (.some hQ) ^ 4
          ≤ g ^ 2 * quadHeight82 (WeierstrassCurve.Affine.Point.some hQ + .some hQ) := hQ4_le_g2
        _ ≤ 4 ^ 2 * quadHeight82 (WeierstrassCurve.Affine.Point.some hQ + .some hQ) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg_le4 2)
        _ = 16 * quadHeight82 (WeierstrassCurve.Affine.Point.some hQ + .some hQ) := by ring

/-- Subgroup `⟨T₀, Q₁, Q₂, Q₃⟩ ≤ E₈₂(ℚ)` generated by `T₀ = (0, 0)`, `Q₁ = (-1, 9)`,
`Q₂ = (-8, 12)`, and `Q₃ = (-9, 3)`. -/
def lem82GenSubgroup : AddSubgroup (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point :=
  AddSubgroup.closure ({lem82T0, lem82Q1, lem82Q2, lem82Q3} :
    Set (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point)

private lemma lem82T0_mem_gen : lem82T0 ∈ lem82GenSubgroup :=
  AddSubgroup.subset_closure (by simp)

private lemma lem82Q1_mem_gen : lem82Q1 ∈ lem82GenSubgroup :=
  AddSubgroup.subset_closure (by simp)

private lemma lem82Q2_mem_gen : lem82Q2 ∈ lem82GenSubgroup :=
  AddSubgroup.subset_closure (by simp)

private lemma lem82Q3_mem_gen : lem82Q3 ∈ lem82GenSubgroup :=
  AddSubgroup.subset_closure (by simp)

/-- Helper for distinct-abscissa affine addition on `E₈₂`. -/
private lemma lem82_add_distinct_eq {x₁ y₁ x₂ y₂ x₃ y₃ : ℚ}
    (h₁ : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular x₁ y₁)
    (h₂ : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular x₂ y₂)
    (h₃ : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular x₃ y₃)
    (hne : x₁ ≠ x₂)
    (hx₃ : ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ = x₃)
    (hy₃ : -(((y₁ - y₂) / (x₁ - x₂)) * (x₃ - x₁) + y₁) = y₃) :
    (WeierstrassCurve.Affine.Point.some h₁ :
        (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) + .some h₂ = .some h₃ := by
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hne, WeierstrassCurve.Affine.Point.some.injEq]
  have hsl : (lemniscaticTwistCurve (82 : ℚ)).toAffine.slope x₁ x₂ y₁ y₂ =
      (y₁ - y₂) / (x₁ - x₂) := WeierstrassCurve.Affine.slope_of_X_ne hne
  refine ⟨?_, ?_⟩
  · rw [hsl]; dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.addX]; linear_combination hx₃
  · rw [hsl]
    dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX]
    rw [show ((y₁ - y₂) / (x₁ - x₂)) ^ 2 + 0 * ((y₁ - y₂) / (x₁ - x₂)) - 0 - x₁ - x₂ = x₃ by
      linear_combination hx₃]
    linear_combination hy₃

/-- The remaining four explicit `41`-unramified coset representatives in `⟨Q₁, Q₂, Q₃⟩`:
- `G₄ = Q₂ - Q₁ = (18, 66)` (`S_E = 406`),
- `G₅ = Q₁ - Q₃ = (49/4, -231/8)` (`S_E = 3713`),
- `G₆ = Q₂ + Q₃ = (98, -966)` (`S_E = 9686`),
- `G₇ = (Q₂ - Q₁) + Q₃ = (-32/9, -424/27)` (`S_E = 7666`). -/
def lem82G4 : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point :=
  .some ((lemniscaticTwist_nonsingular_iff (by norm_num) 18 66).mpr (by norm_num))

def lem82G5 : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point :=
  .some ((lemniscaticTwist_nonsingular_iff (by norm_num) (49 / 4) (-231 / 8)).mpr (by norm_num))

def lem82G6 : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point :=
  .some ((lemniscaticTwist_nonsingular_iff (by norm_num) 98 (-966)).mpr (by norm_num))

def lem82G7 : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point :=
  .some ((lemniscaticTwist_nonsingular_iff (by norm_num) (-32 / 9) (-424 / 27)).mpr (by norm_num))

private lemma lem82_coset_generators_eq_and_mem :
    lem82Q2 - lem82Q1 = lem82G4 ∧
    lem82Q1 - lem82Q3 = lem82G5 ∧
    lem82Q2 + lem82Q3 = lem82G6 ∧
    lem82G4 + lem82Q3 = lem82G7 ∧
    lem82G4 ∈ lem82GenSubgroup ∧
    lem82G5 ∈ lem82GenSubgroup ∧
    lem82G6 ∈ lem82GenSubgroup ∧
    lem82G7 ∈ lem82GenSubgroup := by
  have hd82 : (82 : ℚ) ≠ 0 := by norm_num
  have hG4 : lem82Q2 - lem82Q1 = lem82G4 := by
    have hneg1 : -lem82Q1 =
        .some ((lemniscaticTwist_nonsingular_iff hd82 (-1) (-9)).mpr (by norm_num)) := by
      change -(WeierstrassCurve.Affine.Point.some _ :
          (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) = _
      rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
      dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]; norm_num
    rw [sub_eq_add_neg, hneg1]
    exact lem82_add_distinct_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have hG5 : lem82Q1 - lem82Q3 = lem82G5 := by
    have hneg3 : -lem82Q3 =
        .some ((lemniscaticTwist_nonsingular_iff hd82 (-9) (-3)).mpr (by norm_num)) := by
      change -(WeierstrassCurve.Affine.Point.some _ :
          (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) = _
      rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
      dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]; norm_num
    rw [sub_eq_add_neg, hneg3]
    exact lem82_add_distinct_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have hG6 : lem82Q2 + lem82Q3 = lem82G6 :=
    lem82_add_distinct_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have hG7 : lem82G4 + lem82Q3 = lem82G7 :=
    lem82_add_distinct_eq _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have hm4 : lem82G4 ∈ lem82GenSubgroup := by
    rw [← hG4]; exact lem82GenSubgroup.sub_mem lem82Q2_mem_gen lem82Q1_mem_gen
  have hm5 : lem82G5 ∈ lem82GenSubgroup := by
    rw [← hG5]; exact lem82GenSubgroup.sub_mem lem82Q1_mem_gen lem82Q3_mem_gen
  have hm6 : lem82G6 ∈ lem82GenSubgroup := by
    rw [← hG6]; exact lem82GenSubgroup.add_mem lem82Q2_mem_gen lem82Q3_mem_gen
  have hm7 : lem82G7 ∈ lem82GenSubgroup := by
    rw [← hG7]; exact lem82GenSubgroup.add_mem hm4 lem82Q3_mem_gen
  exact ⟨hG4, hG5, hG6, hG7, hm4, hm5, hm6, hm7⟩

private lemma lem82_same_abscissa_mem_gen {x y₀ y : ℚ}
    (hP₀ : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular x y₀)
    (hP : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular x y)
    (hmem : (WeierstrassCurve.Affine.Point.some hP₀ :
        (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) ∈ lem82GenSubgroup) :
    (WeierstrassCurve.Affine.Point.some hP :
        (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) ∈ lem82GenSubgroup := by
  have hd82 : (82 : ℚ) ≠ 0 := by norm_num
  have heq₀ := (lemniscaticTwist_nonsingular_iff hd82 x y₀).mp hP₀
  have heq := (lemniscaticTwist_nonsingular_iff hd82 x y).mp hP
  have hfac : (y - y₀) * (y + y₀) = 0 := by linear_combination heq - heq₀
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hy : y = y₀ := sub_eq_zero.mp h1
    subst hy; exact hmem
  · have hneg_eq : (WeierstrassCurve.Affine.Point.some hP :
        (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) =
        -(WeierstrassCurve.Affine.Point.some hP₀) := by
      rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
      refine ⟨rfl, ?_⟩
      dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]; linarith
    rw [hneg_eq]; exact lem82GenSubgroup.neg_mem hmem

/-- **Step 1.4 (`8`-Coset `41`-Unramified Shift Lemma `S_E(P₁) ≤ 13699 · S_E(P)`)**:
Whenever `(kummerAlpha82 P).2 = 0` (`P ≠ 0`), either `P ∈ lem82GenSubgroup` directly, or there exists
`P₁ ∈ twoDoublesSubgroup82` such that `P - P₁ ∈ lem82GenSubgroup` and
`quadHeight82 P₁ ≤ 13699 * quadHeight82 P`. -/
private lemma lem82_unramified41_coset_shift
    (P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point)
    (hP_ne0 : P ≠ 0) (hsnd0 : (kummerAlpha82 P).2 = 0) :
    P ∈ lem82GenSubgroup ∨
    ∃ P₁ : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point,
      P₁ ∈ twoDoublesSubgroup82 ∧
      P - P₁ ∈ lem82GenSubgroup ∧
      quadHeight82 P₁ ≤ 13699 * quadHeight82 P := by
  have hd82 : (82 : ℚ) ≠ 0 := by norm_num
  rcases lem82_coset_generators_eq_and_mem with
    ⟨hG4_eq, hG5_eq, hG6_eq, hG7_eq, hm4, hm5, hm6, hm7⟩
  rcases kummer82_basis_values with
    ⟨hT0_α, hQ1_α, hQ2_α, hQ3_α, _, _, _, hR1_α, _⟩
  -- Evaluate `weakMordellWeilHom82` on `Q₁` and `Q₃`!
  have hΨ_Q1 : weakMordellWeilHom82 lem82Q1 = (((1, 0), 0), 0) := by
    dsimp [weakMordellWeilHom82]
    have hk : kummerAlpha82 (lem82Q1 - alpha82CosetRep (kummerAlpha82 lem82Q1)) = 0 := by
      have hrep : alpha82CosetRep (kummerAlpha82 lem82Q1) = lem82Q1 := by
        rw [hQ1_α]; dsimp [alpha82CosetRep]; simp
      rw [hrep, sub_self, map_zero]
    let Q := Classical.choose ((kummer82_exactness_and_full_selmer_surjectivity.2.2.1 _).mp hk)
    have hQ : dualPhi82Hom Q = lem82Q1 - alpha82CosetRep (kummerAlpha82 lem82Q1) :=
      Classical.choose_spec ((kummer82_exactness_and_full_selmer_surjectivity.2.2.1 _).mp hk)
    have hrep : alpha82CosetRep (kummerAlpha82 lem82Q1) = lem82Q1 := by
      rw [hQ1_α]; dsimp [alpha82CosetRep]; simp
    rw [hrep, sub_self, ← map_zero dualPhi82Hom] at hQ
    have hsub : dualPhi82Hom (Q - 0) = 0 := by rw [map_sub, hQ, map_zero, sub_self]
    have hd0 : (kummerDualAlpha82 Q).1 + (kummerDualAlpha82 Q).2 = 0 := by
      rcases ((cmTwoIsogeny_dual_comp_ker_and_image 82 hd82).2.2.2.1 (Q - 0)).mp hsub with h0 | hT
      · rw [sub_eq_zero.mp h0, map_zero]; rfl
      · rw [sub_zero] at hT; rw [hT, kummer82_basis_values.2.2.2.2.2.2.1]; decide
    exact Prod.ext hQ1_α hd0
  have hΨ_G5 : weakMordellWeilHom82 lem82G5 = (((0, 0), 0), 1) := by
    have hG5_phi : lem82G5 = dualPhi82Hom dualLem82R1 := by
      dsimp [dualPhi82Hom, dualLem82R1, lem82G5]
      rw [cmDualTwoIsogenyHom_apply_some hd82, dif_neg (by norm_num),
        WeierstrassCurve.Affine.Point.some.injEq]
      norm_num
    rw [hG5_phi]
    dsimp [weakMordellWeilHom82]
    have hα0 : kummerAlpha82 (dualPhi82Hom dualLem82R1) = 0 :=
      (kummer82_exactness_and_full_selmer_surjectivity.2.2.1 _).mpr ⟨dualLem82R1, rfl⟩
    have hk : kummerAlpha82 (dualPhi82Hom dualLem82R1 -
        alpha82CosetRep (kummerAlpha82 (dualPhi82Hom dualLem82R1))) = 0 := by
      rw [hα0]; dsimp [alpha82CosetRep]; simp [hα0]
    let Q := Classical.choose ((kummer82_exactness_and_full_selmer_surjectivity.2.2.1 _).mp hk)
    have hQ : dualPhi82Hom Q = dualPhi82Hom dualLem82R1 -
        alpha82CosetRep (kummerAlpha82 (dualPhi82Hom dualLem82R1)) :=
      Classical.choose_spec ((kummer82_exactness_and_full_selmer_surjectivity.2.2.1 _).mp hk)
    have hrep0 : alpha82CosetRep (kummerAlpha82 (dualPhi82Hom dualLem82R1)) = 0 := by
      rw [hα0]; dsimp [alpha82CosetRep]; simp
    rw [hrep0, sub_zero] at hQ
    have hsub : dualPhi82Hom (Q - dualLem82R1) = 0 := by rw [map_sub, hQ, sub_self]
    have hd1 : (kummerDualAlpha82 Q).1 + (kummerDualAlpha82 Q).2 = 1 := by
      rcases ((cmTwoIsogeny_dual_comp_ker_and_image 82 hd82).2.2.2.1 (Q - dualLem82R1)).mp hsub with
        h0 | hT
      · rw [sub_eq_zero.mp h0, hR1_α]; rfl
      · have hm := congr_arg kummerDualAlpha82 hT
        rw [map_sub, hR1_α, kummer82_basis_values.2.2.2.2.2.2.1] at hm
        have h1 : (kummerDualAlpha82 Q).1 - 1 = 1 := congr_arg Prod.fst hm
        have h2 : (kummerDualAlpha82 Q).2 - 0 = 1 := congr_arg Prod.snd hm
        rcases zmod2_eq_zero_or_one (kummerDualAlpha82 Q).1 with ha | ha <;>
          rcases zmod2_eq_zero_or_one (kummerDualAlpha82 Q).2 with hb | hb <;>
          { rw [ha] at h1 ⊢; rw [hb] at h2 ⊢; revert h1 h2; decide }
    exact Prod.ext hα0 hd1
  have hΨ_Q3 : weakMordellWeilHom82 lem82Q3 = (((1, 0), 0), 1) := by
    have hsub := map_sub weakMordellWeilHom82 lem82Q1 lem82Q3
    rw [hG5_eq, hΨ_G5, hΨ_Q1] at hsub
    have hEq : weakMordellWeilHom82 lem82Q3 = (((1, 0), 0), 0) - (((0, 0), 0), 1) := by
      calc weakMordellWeilHom82 lem82Q3
          = (((1, 0), 0), 0) - ((((1, 0), 0), 0) - weakMordellWeilHom82 lem82Q3) := by abel
        _ = (((1, 0), 0), 0) - (((0, 0), 0), 1) := by rw [← hsub]
    rw [hEq]; decide
  have hΨ_Q2_fst : (weakMordellWeilHom82 lem82Q2).1 = ((1, 1), 0) := hQ2_α
  -- Express `weakMordellWeilHom82 P` (which has `.1.2 = 0`) as `Ψ₈₂(G)` for one of `{0, Q₁, Q₂, Q₃, G₄, G₅, G₆, G₇}`!
  have hex_G : ∃ G : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point,
      (G = 0 ∨
        ∃ (xg yg : ℚ) (hG : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular xg yg),
          xg ≠ 0 ∧ G = .some hG ∧ G ∈ lem82GenSubgroup ∧ quadHeight82 G ≤ 9686) ∧
      weakMordellWeilHom82 G = weakMordellWeilHom82 P := by
    have hΨ_G4 : weakMordellWeilHom82 lem82G4 =
        weakMordellWeilHom82 lem82Q2 - weakMordellWeilHom82 lem82Q1 := by
      rw [← hG4_eq, map_sub]
    have hΨ_G6 : weakMordellWeilHom82 lem82G6 =
        weakMordellWeilHom82 lem82Q2 + weakMordellWeilHom82 lem82Q3 := by
      rw [← hG6_eq, map_add]
    have hΨ_G7 : weakMordellWeilHom82 lem82G7 =
        (weakMordellWeilHom82 lem82Q2 - weakMordellWeilHom82 lem82Q1) +
          weakMordellWeilHom82 lem82Q3 := by
      rw [← hG7_eq, map_add, hΨ_G4]
    let mkPack : ∀ (xg yg : ℚ)
        (hG : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular xg yg)
        (Q : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point),
        xg ≠ 0 → Q = .some hG → Q ∈ lem82GenSubgroup → quadHeight82 Q ≤ 9686 →
        ∃ (x' y' : ℚ) (h' : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular x' y'),
          x' ≠ 0 ∧ Q = .some h' ∧ Q ∈ lem82GenSubgroup ∧ quadHeight82 Q ≤ 9686 :=
      fun xg yg hG _ hx hQ hm hle => ⟨xg, yg, hG, hx, hQ, hm, hle⟩
    have hpack1 := mkPack (-1) 9 _ lem82Q1 (by norm_num) rfl lem82Q1_mem_gen
      (by dsimp [lem82Q1, quadHeight82]; decide)
    have hpack2 := mkPack (-8) 12 _ lem82Q2 (by norm_num) rfl lem82Q2_mem_gen
      (by dsimp [lem82Q2, quadHeight82]; decide)
    have hpack3 := mkPack (-9) 3 _ lem82Q3 (by norm_num) rfl lem82Q3_mem_gen
      (by dsimp [lem82Q3, quadHeight82]; decide)
    have hpack4 := mkPack 18 66 _ lem82G4 (by norm_num) rfl hm4
      (by dsimp [lem82G4, quadHeight82]; decide)
    have hpack5 := mkPack (49 / 4) (-231 / 8) _ lem82G5 (by norm_num) rfl hm5
      (by dsimp [lem82G5, quadHeight82]
          exact le_trans (rat_quadHeight82_le_of_div 49 4 (by decide) (by norm_num)) (by decide))
    have hpack6 := mkPack 98 (-966) _ lem82G6 (by norm_num) rfl hm6
      (by dsimp [lem82G6, quadHeight82]; decide)
    have hpack7 := mkPack (-32 / 9) (-424 / 27) _ lem82G7 (by norm_num) rfl hm7
      (by dsimp [lem82G7, quadHeight82]
          exact le_trans (rat_quadHeight82_le_of_div (-32) 9 (by decide) (by norm_num)) (by decide))
    rcases hΨ2_full : weakMordellWeilHom82 lem82Q2 with ⟨⟨⟨q21, q22⟩, q23⟩, b24⟩
    have hq2_1 : q21 = 1 := congr_arg (fun w => w.1.1) (hΨ2_full ▸ hΨ_Q2_fst)
    have hq2_2 : q22 = 1 := congr_arg (fun w => w.1.2) (hΨ2_full ▸ hΨ_Q2_fst)
    have hq2_3 : q23 = 0 := congr_arg Prod.snd (hΨ2_full ▸ hΨ_Q2_fst)
    subst hq2_1 hq2_2 hq2_3
    rcases hv_full : weakMordellWeilHom82 P with ⟨⟨⟨v1, v2⟩, v3⟩, v4⟩
    have hv3' : v3 = 0 := by
      have hv3 : (weakMordellWeilHom82 P).1.2 = 0 := hsnd0
      rw [hv_full] at hv3; exact hv3
    subst hv3'
    rcases zmod2_eq_zero_or_one b24 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one v2 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one v4 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one v1 with rfl | rfl
    -- `b24 = 0, v2 = 0` (`(0,0,0), (1,0,0), (0,0,1), (1,0,1)`):
    · exact ⟨0, Or.inl rfl, map_zero _⟩
    · exact ⟨lem82Q1, Or.inr hpack1, hΨ_Q1⟩
    · exact ⟨lem82G5, Or.inr hpack5, hΨ_G5⟩
    · exact ⟨lem82Q3, Or.inr hpack3, hΨ_Q3⟩
    -- `b24 = 0, v2 = 1` (`(0,1,0), (1,1,0), (0,1,1), (1,1,1)`):
    · exact ⟨lem82G4, Or.inr hpack4, by rw [hΨ_G4, hΨ2_full, hΨ_Q1]; decide⟩
    · exact ⟨lem82Q2, Or.inr hpack2, hΨ2_full⟩
    · exact ⟨lem82G6, Or.inr hpack6, by rw [hΨ_G6, hΨ2_full, hΨ_Q3]; decide⟩
    · exact ⟨lem82G7, Or.inr hpack7, by rw [hΨ_G7, hΨ2_full, hΨ_Q1, hΨ_Q3]; decide⟩
    -- `b24 = 1, v2 = 0` (`(0,0,0), (1,0,0), (0,0,1), (1,0,1)`):
    · exact ⟨0, Or.inl rfl, map_zero _⟩
    · exact ⟨lem82Q1, Or.inr hpack1, hΨ_Q1⟩
    · exact ⟨lem82G5, Or.inr hpack5, hΨ_G5⟩
    · exact ⟨lem82Q3, Or.inr hpack3, hΨ_Q3⟩
    -- `b24 = 1, v2 = 1` (`(0,1,0), (1,1,0), (0,1,1), (1,1,1)`):
    · exact ⟨lem82G6, Or.inr hpack6, by rw [hΨ_G6, hΨ2_full, hΨ_Q3]; decide⟩
    · exact ⟨lem82G7, Or.inr hpack7, by rw [hΨ_G7, hΨ2_full, hΨ_Q1, hΨ_Q3]; decide⟩
    · exact ⟨lem82G4, Or.inr hpack4, by rw [hΨ_G4, hΨ2_full, hΨ_Q1]; decide⟩
    · exact ⟨lem82Q2, Or.inr hpack2, hΨ2_full⟩
  rcases hex_G with ⟨G, hG_cases, hΨ_G⟩
  rcases hG_cases with rfl | ⟨xg, yg, hG_ns, hxg_ne0, rfl, hG_mem, hSG_le⟩
  · -- `Ψ₈₂(P) = 0`, so `P ∈ twoDoublesSubgroup82` directly!
    right
    rw [map_zero] at hΨ_G
    refine ⟨P, (weakMordellWeil82_equiv_and_rational_rank_three.1 P).mp hΨ_G.symm, ?_, ?_⟩
    · rw [sub_self]; exact lem82GenSubgroup.zero_mem
    · omega
  · cases P with
    | zero => exact absurd rfl hP_ne0
    | @some x y hP =>
        have hx_ne0 : x ≠ 0 := by
          intro hx0
          have hy0 : y = 0 := by
            have heq := (lemniscaticTwist_nonsingular_iff hd82 x y).mp hP
            rw [hx0] at heq; nlinarith
          have hPT : (WeierstrassCurve.Affine.Point.some hP :
              (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) = lem82T0 := by
            dsimp [lem82T0, cmTwoTorsionPt]; rw [WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨hx0, hy0⟩
          rw [hPT, kummerAlpha82_T0] at hsnd0; cases hsnd0
        by_cases hxx : x = xg
        · left
          subst hxx
          exact lem82_same_abscissa_mem_gen hG_ns hP hG_mem
        · right
          rcases quadHeight82_distinct_parallelogram_sandwich hP hG_ns hx_ne0 hxg_ne0 hxx with
            ⟨hprod_le, _⟩
          have hprod_bound :
              quadHeight82 (WeierstrassCurve.Affine.Point.some hP + .some hG_ns) *
                quadHeight82 (WeierstrassCurve.Affine.Point.some hP - .some hG_ns) ≤
              (13699 * quadHeight82 (.some hP)) ^ 2 := by
            calc quadHeight82 (WeierstrassCurve.Affine.Point.some hP + .some hG_ns) *
                  quadHeight82 (WeierstrassCurve.Affine.Point.some hP - .some hG_ns)
                ≤ 2 * (quadHeight82 (.some hP) ^ 2 * quadHeight82 (.some hG_ns) ^ 2) := hprod_le
              _ ≤ 2 * (quadHeight82 (.some hP) ^ 2 * 9686 ^ 2) :=
                  Nat.mul_le_mul_left 2
                    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSG_le 2))
              _ = 187637192 * quadHeight82 (.some hP) ^ 2 := by ring
              _ ≤ 187662601 * quadHeight82 (.some hP) ^ 2 :=
                  Nat.mul_le_mul_right _ (by decide)
              _ = (13699 * quadHeight82 (.some hP)) ^ 2 := by ring
          have hΨ_plus : weakMordellWeilHom82
              (WeierstrassCurve.Affine.Point.some hP + .some hG_ns) = 0 := by
            rw [map_add, hΨ_G]
            rcases hw : weakMordellWeilHom82 (.some hP) with ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
            ext <;> exact zmod2_add_self _
          have hΨ_minus : weakMordellWeilHom82
              (WeierstrassCurve.Affine.Point.some hP - .some hG_ns) = 0 := by
            rw [map_sub, hΨ_G, sub_self]
          by_cases hle_p :
              quadHeight82 (WeierstrassCurve.Affine.Point.some hP + .some hG_ns) ≤
                13699 * quadHeight82 (.some hP)
          · refine ⟨WeierstrassCurve.Affine.Point.some hP + .some hG_ns,
              (weakMordellWeil82_equiv_and_rational_rank_three.1 _).mp hΨ_plus, ?_, hle_p⟩
            rw [show WeierstrassCurve.Affine.Point.some hP -
              (WeierstrassCurve.Affine.Point.some hP + .some hG_ns) = -(.some hG_ns) by abel]
            exact lem82GenSubgroup.neg_mem hG_mem
          · have hle_m :
                quadHeight82 (WeierstrassCurve.Affine.Point.some hP - .some hG_ns) ≤
                  13699 * quadHeight82 (.some hP) := by
              by_contra hnot
              have h1 : 13699 * quadHeight82 (.some hP) <
                  quadHeight82 (WeierstrassCurve.Affine.Point.some hP + .some hG_ns) :=
                not_le.mp hle_p
              have h2 : 13699 * quadHeight82 (.some hP) <
                  quadHeight82 (WeierstrassCurve.Affine.Point.some hP - .some hG_ns) :=
                not_le.mp hnot
              have hlt : (13699 * quadHeight82 (.some hP)) ^ 2 <
                  quadHeight82 (WeierstrassCurve.Affine.Point.some hP + .some hG_ns) *
                    quadHeight82 (WeierstrassCurve.Affine.Point.some hP - .some hG_ns) := by
                rw [sq]; exact Nat.mul_lt_mul'' h1 h2
              omega
            refine ⟨WeierstrassCurve.Affine.Point.some hP - .some hG_ns,
              (weakMordellWeil82_equiv_and_rational_rank_three.1 _).mp hΨ_minus, ?_, hle_m⟩
            rw [show WeierstrassCurve.Affine.Point.some hP -
              (WeierstrassCurve.Affine.Point.some hP - .some hG_ns) = .some hG_ns by abel]
            exact hG_mem

/-- **Unconditional Zero-Box Infinite Descent (`∀ P ∈ E₈₂(ℚ), P ∈ ⟨T₀, Q₁, Q₂, Q₃⟩`)**:
Because `16 * 13699 = 219,184 < 551,368 = 82³`, every nonzero rational point `P ∈ E₈₂(ℚ)`
contracts strictly below `quadHeight82 P` in a single descent step, proving with **zero**
base-box search that `E₈₂(ℚ) = lem82GenSubgroup`. -/
theorem lemniscaticTwist82_all_points_mem_genSubgroup
    (P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) :
    P ∈ lem82GenSubgroup := by
  have hd82 : (82 : ℚ) ≠ 0 := by norm_num
  suffices hind : ∀ (n : ℕ) (Q : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point),
      quadHeight82 Q = n → Q ∈ lem82GenSubgroup by
    exact hind (quadHeight82 P) P rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro Q hQn
      by_cases hQ0 : Q = 0
      · subst hQ0; exact lem82GenSubgroup.zero_mem
      · have hQ82 : 82 ≤ quadHeight82 Q := quadHeight82_ge_82_of_ne_zero hQ0
        rcases zmod2_eq_zero_or_one (kummerAlpha82 Q).2 with hsnd0 | hsnd1
        · -- `41`-unramified branch: coset shift + `[2]`-halving (`16 * 13699 = 219184 < 82³`)!
          rcases lem82_unramified41_coset_shift Q hQ0 hsnd0 with
            hmem | ⟨P₁, ⟨R₀, hR₀⟩, hdiff_mem, hP₁_le⟩
          · exact hmem
          · by_cases hP₁_0 : P₁ = 0
            · rw [hP₁_0, sub_zero] at hdiff_mem; exact hdiff_mem
            · -- Choose `R ∈ {R₀, R₀ + T₀}` with `R + R = P₁` and `(kummerAlpha82 R).2 = 0`!
              let R := if (kummerAlpha82 R₀).2 = 0 then R₀ else R₀ + lem82T0
              have h2R : R + R = P₁ := by
                dsimp [R]
                split_ifs
                · exact hR₀
                · calc (R₀ + lem82T0) + (R₀ + lem82T0)
                      = (R₀ + R₀) + (lem82T0 + lem82T0) := by abel
                    _ = P₁ + 0 := by rw [hR₀, lem82T0_add_self]
                    _ = P₁ := add_zero P₁
              have hR_snd0 : (kummerAlpha82 R).2 = 0 := by
                dsimp [R]
                rcases zmod2_eq_zero_or_one (kummerAlpha82 R₀).2 with h0 | h1
                · rw [if_pos h0]; exact h0
                · have h10 : (1 : ZMod 2) ≠ 0 := by decide
                  rw [h1, if_neg h10, map_add]
                  change (kummerAlpha82 R₀).2 + (kummerAlpha82 lem82T0).2 = 0
                  rw [h1, kummerAlpha82_T0]; decide
              have h2R_ne0 : R + R ≠ 0 := by rw [h2R]; exact hP₁_0
              have hR4_le : quadHeight82 R ^ 4 ≤ 16 * quadHeight82 P₁ := by
                rw [← h2R]
                exact (quadHeight82_duplication_sandwich R h2R_ne0).2.2.2.2 hR_snd0
              have hR4_lt : quadHeight82 R ^ 4 < quadHeight82 Q ^ 4 := by
                have h219 : 219184 < quadHeight82 Q ^ 3 :=
                  lt_of_lt_of_le (by decide : 219184 < 82 ^ 3) (Nat.pow_le_pow_left hQ82 3)
                calc quadHeight82 R ^ 4
                    ≤ 16 * quadHeight82 P₁ := hR4_le
                  _ ≤ 16 * (13699 * quadHeight82 Q) := Nat.mul_le_mul_left 16 hP₁_le
                  _ = 219184 * quadHeight82 Q := by ring
                  _ < quadHeight82 Q ^ 3 * quadHeight82 Q :=
                      Nat.mul_lt_mul_of_pos_right h219 (by omega)
                  _ = quadHeight82 Q ^ 4 := by ring
              have hR_lt : quadHeight82 R < n := by
                rw [← hQn]
                by_contra hge
                have hpow := Nat.pow_le_pow_left (not_lt.mp hge) 4
                omega
              have hR_mem : R ∈ lem82GenSubgroup := ih (quadHeight82 R) hR_lt R rfl
              have hP₁_mem : P₁ ∈ lem82GenSubgroup := by
                rw [← h2R]; exact lem82GenSubgroup.add_mem hR_mem hR_mem
              rw [show Q = (Q - P₁) + P₁ by abel]
              exact lem82GenSubgroup.add_mem hdiff_mem hP₁_mem
        · -- `41`-ramified branch: either `Q = T₀` directly, or `T₀ + Q` contracts strictly!
          by_cases hQT : Q = lem82T0
          · rw [hQT]; exact lem82T0_mem_gen
          · rcases quadHeight82_torsion_shift_div Q hQT hsnd1 with ⟨_, _, hlt⟩
            rw [hQn] at hlt
            have hmem' : lem82T0 + Q ∈ lem82GenSubgroup := ih _ hlt (lem82T0 + Q) rfl
            have hQ_eq : Q = (lem82T0 + Q) - lem82T0 := by abel
            rw [hQ_eq]
            exact lem82GenSubgroup.sub_mem hmem' lem82T0_mem_gen

/-!
## 2. Unconditional Full Rank-`3` Mordell–Weil Group Isomorphisms on `E₈₂(ℚ)` & `Ê₈₂(ℚ)` (`satIndex = 1`) & All `12` Quartic `2`-Coverings
-/

/-- Explicit Rank-`3` Mordell–Weil parameterization homomorphism
`ZMod 2 × (Fin 3 → ℤ) →+ E₈₂(ℚ)` sending `(a, c) ↦ a.val • T₀ + c 0 • Q₁ + c 1 • Q₂ + c 2 • Q₃`. -/
def lem82MordellWeilHom :
    ZMod 2 × (Fin 3 → ℤ) →+ (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point where
  toFun p := p.1.val • lem82T0 + p.2 0 • lem82Q1 + p.2 1 • lem82Q2 + p.2 2 • lem82Q3
  map_zero' := by simp
  map_add' p q := by
    have h2T : lem82T0 + lem82T0 = 0 := cmTwoTorsionPt_add_self (by norm_num)
    have hT_add : (p.1 + q.1).val • lem82T0 = p.1.val • lem82T0 + q.1.val • lem82T0 := by
      rcases zmod2_eq_zero_or_one p.1 with hp | hp <;>
        rcases zmod2_eq_zero_or_one q.1 with hq | hq <;>
        rw [hp, hq]
      · simp
      · simp
      · simp
      · change (0 : ℕ) • lem82T0 = (1 : ℕ) • lem82T0 + (1 : ℕ) • lem82T0
        simp [h2T]
    dsimp
    rw [hT_add, add_zsmul, add_zsmul, add_zsmul]
    abel

/-- **Unconditional Full Rank-`3` Mordell–Weil Group Isomorphism on `E₈₂ : y² = x³ - 82 x`**:
`ZMod 2 × (Fin 3 → ℤ) ≃+ E₈₂(ℚ)` (`satIndex = 1`, zero external or finite-generation hypotheses). -/
def lemniscaticTwist82_unconditional_mordellWeil_equiv :
    ZMod 2 × (Fin 3 → ℤ) ≃+ (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point :=
  AddEquiv.ofBijective lem82MordellWeilHom ⟨by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h0
    dsimp [lem82MordellWeilHom] at h0
    have h2 : (2 : ℕ) • (a.val • lem82T0 + b 0 • lem82Q1 + b 1 • lem82Q2 + b 2 • lem82Q3) = 0 := by
      rw [h0, nsmul_zero]
    have h2T0 : (2 : ℕ) • lem82T0 = 0 := by
      rw [two_nsmul]; exact cmTwoTorsionPt_add_self (by norm_num)
    have h2aT0 : (2 : ℕ) • (a.val • lem82T0) = 0 := by
      rw [← mul_nsmul', mul_comm, mul_nsmul', h2T0, nsmul_zero]
    have hlin0 : (2 * b 0) • lem82Q1 + (2 * b 1) • lem82Q2 + (2 * b 2) • lem82Q3 = 0 := by
      calc (2 * b 0) • lem82Q1 + (2 * b 1) • lem82Q2 + (2 * b 2) • lem82Q3
          = (2 : ℕ) • (a.val • lem82T0) +
              (2 : ℕ) • (b 0 • lem82Q1 + b 1 • lem82Q2 + b 2 • lem82Q3) := by
            rw [h2aT0, zero_add, two_nsmul, mul_zsmul, mul_zsmul, mul_zsmul,
              two_zsmul, two_zsmul, two_zsmul]
            abel
        _ = (2 : ℕ) • (a.val • lem82T0 + b 0 • lem82Q1 + b 1 • lem82Q2 + b 2 • lem82Q3) := by
            rw [← nsmul_add]; congr 1; abel
        _ = 0 := h2
    have hli := Fintype.linearIndependent_iff.mp
      weakMordellWeil82_equiv_and_rational_rank_three.2.2.2.1
      ![2 * b 0, 2 * b 1, 2 * b 2]
      (by simpa [Fin.sum_univ_three, add_assoc] using hlin0)
    have hb0 : b 0 = 0 := by have := hli 0; dsimp at this; omega
    have hb1 : b 1 = 0 := by have := hli 1; dsimp at this; omega
    have hb2 : b 2 = 0 := by have := hli 2; dsimp at this; omega
    rw [hb0, hb1, hb2, zero_zsmul, zero_zsmul, zero_zsmul, add_zero, add_zero, add_zero] at h0
    have ha0 : a = 0 := by
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · rfl
      · change (1 : ℕ) • lem82T0 = 0 at h0
        rw [one_nsmul] at h0
        dsimp [lem82T0, cmTwoTorsionPt] at h0
        cases h0
    ext
    · exact ha0
    · rename_i i; fin_cases i
      · exact hb0
      · exact hb1
      · exact hb2,
    by
    intro P
    have hle : lem82GenSubgroup ≤ lem82MordellWeilHom.range := by
      rw [lem82GenSubgroup, AddSubgroup.closure_le]
      intro X hX
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl | rfl | rfl
      · refine ⟨(1, 0), ?_⟩
        dsimp [lem82MordellWeilHom]
        have h1v : (1 : ZMod 2).val = 1 := rfl
        rw [h1v, one_nsmul]; simp
      · refine ⟨(0, ![1, 0, 0]), ?_⟩
        dsimp [lem82MordellWeilHom]; simp
      · refine ⟨(0, ![0, 1, 0]), ?_⟩
        dsimp [lem82MordellWeilHom]; simp
      · refine ⟨(0, ![0, 0, 1]), ?_⟩
        dsimp [lem82MordellWeilHom]; simp
    exact hle (lemniscaticTwist82_all_points_mem_genSubgroup P)⟩

/-- Second and third saturated free generators `R̂₂ = φ₈₂(Q₁) = (81, 747)` and
`R̂₃ = φ₈₂(Q₂) = (9/4, 219/8)` of the dual curve `Ê₈₂ : Y² = X³ + 328 X`
(alongside `dualLem82R1 = (8, 56)`). -/
def dualLem82Gen2 : (lemniscaticTwistCurve dualParam82).toAffine.Point :=
  .some ((lemniscaticTwist_nonsingular_iff (by norm_num) 81 747).mpr (by norm_num))

def dualLem82Gen3 : (lemniscaticTwistCurve dualParam82).toAffine.Point :=
  .some ((lemniscaticTwist_nonsingular_iff (by norm_num) (9 / 4) (219 / 8)).mpr (by norm_num))

private lemma dualLem82_isogeny_images :
    dualPhi82Hom dualLem82R1 = lem82Q1 - lem82Q3 ∧
    phi82Hom lem82Q1 = dualLem82Gen2 ∧
    phi82Hom lem82Q2 = dualLem82Gen3 ∧
    dualPhi82Hom dualLem82Gen2 = lem82Q1 + lem82Q1 ∧
    dualPhi82Hom dualLem82Gen3 = lem82Q2 + lem82Q2 := by
  have hd82 : (82 : ℚ) ≠ 0 := by norm_num
  have h1 : dualPhi82Hom dualLem82R1 = lem82Q1 - lem82Q3 := by
    rw [lem82_coset_generators_eq_and_mem.2.1]
    dsimp [dualPhi82Hom, dualLem82R1, lem82G5]
    rw [cmDualTwoIsogenyHom_apply_some hd82, dif_neg (by norm_num),
      WeierstrassCurve.Affine.Point.some.injEq]
    norm_num
  have h2 : phi82Hom lem82Q1 = dualLem82Gen2 := by
    change cmTwoIsogenyFun 82 hd82 lem82Q1 = dualLem82Gen2
    dsimp [lem82Q1, dualLem82Gen2, cmTwoIsogenyFun]
    rw [WeierstrassCurve.Affine.Point.some.injEq]; norm_num
  have h3 : phi82Hom lem82Q2 = dualLem82Gen3 := by
    change cmTwoIsogenyFun 82 hd82 lem82Q2 = dualLem82Gen3
    dsimp [lem82Q2, dualLem82Gen3, cmTwoIsogenyFun]
    rw [WeierstrassCurve.Affine.Point.some.injEq]; norm_num
  have h4 : dualPhi82Hom dualLem82Gen2 = lem82Q1 + lem82Q1 := by
    rw [← h2]; exact kummer82_exactness_and_full_selmer_surjectivity.1 lem82Q1
  have h5 : dualPhi82Hom dualLem82Gen3 = lem82Q2 + lem82Q2 := by
    rw [← h3]; exact kummer82_exactness_and_full_selmer_surjectivity.1 lem82Q2
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Explicit dual Rank-`3` Mordell–Weil parameterization homomorphism
`ZMod 2 × (Fin 3 → ℤ) →+ Ê₈₂(ℚ)` sending `(a, c) ↦ a.val • T̂₀ + c 0 • R̂₁ + c 1 • R̂₂ + c 2 • R̂₃`. -/
def dualLem82MordellWeilHom :
    ZMod 2 × (Fin 3 → ℤ) →+ (lemniscaticTwistCurve dualParam82).toAffine.Point where
  toFun p := p.1.val • dualLem82T0 + p.2 0 • dualLem82R1 +
    p.2 1 • dualLem82Gen2 + p.2 2 • dualLem82Gen3
  map_zero' := by simp
  map_add' p q := by
    have h2T : dualLem82T0 + dualLem82T0 = 0 := cmTwoTorsionPt_add_self (by norm_num)
    have hT_add : (p.1 + q.1).val • dualLem82T0 = p.1.val • dualLem82T0 + q.1.val • dualLem82T0 := by
      rcases zmod2_eq_zero_or_one p.1 with hp | hp <;>
        rcases zmod2_eq_zero_or_one q.1 with hq | hq <;>
        rw [hp, hq]
      · simp
      · simp
      · simp
      · change (0 : ℕ) • dualLem82T0 = (1 : ℕ) • dualLem82T0 + (1 : ℕ) • dualLem82T0
        simp [h2T]
    dsimp
    rw [hT_add, add_zsmul, add_zsmul, add_zsmul]
    abel

/-- **Unconditional Full Rank-`3` Mordell–Weil Group Isomorphism on the Dual Curve `Ê₈₂ : Y² = X³ + 328 X`**:
`ZMod 2 × (Fin 3 → ℤ) ≃+ Ê₈₂(ℚ)` (`dualSatIndex = 1`). -/
def dualLemniscaticTwist82_unconditional_mordellWeil_equiv :
    ZMod 2 × (Fin 3 → ℤ) ≃+ (lemniscaticTwistCurve dualParam82).toAffine.Point :=
  AddEquiv.ofBijective dualLem82MordellWeilHom ⟨by
    rcases dualLem82_isogeny_images with ⟨hR1_img, _, _, hG2_img, hG3_img⟩
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, c⟩ h0
    have hphi0 : dualPhi82Hom (dualLem82MordellWeilHom (a, c)) = 0 := by rw [h0, map_zero]
    dsimp [dualLem82MordellWeilHom] at hphi0 h0
    have hT_ker : dualPhi82Hom dualLem82T0 = 0 :=
      ((cmTwoIsogeny_dual_comp_ker_and_image 82 (by norm_num)).2.2.2.1 dualLem82T0).mpr (Or.inr rfl)
    rw [map_add, map_add, map_add, map_nsmul, hT_ker, nsmul_zero, zero_add,
      map_zsmul, map_zsmul, map_zsmul, hR1_img, hG2_img, hG3_img] at hphi0
    have hlin : (c 0 + 2 * c 1) • lem82Q1 + (2 * c 2) • lem82Q2 + (-c 0) • lem82Q3 = 0 := by
      calc (c 0 + 2 * c 1) • lem82Q1 + (2 * c 2) • lem82Q2 + (-c 0) • lem82Q3
          = c 0 • (lem82Q1 - lem82Q3) + c 1 • (lem82Q1 + lem82Q1) + c 2 • (lem82Q2 + lem82Q2) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul, two_zsmul, two_zsmul, zsmul_sub, zsmul_add,
              zsmul_add, neg_zsmul]
            abel
        _ = 0 := hphi0
    have hli := Fintype.linearIndependent_iff.mp
      weakMordellWeil82_equiv_and_rational_rank_three.2.2.2.1
      ![c 0 + 2 * c 1, 2 * c 2, -c 0]
      (by simpa [Fin.sum_univ_three, add_assoc] using hlin)
    have hc0 : c 0 = 0 := by have := hli 2; dsimp at this; omega
    have hc1 : c 1 = 0 := by have := hli 0; dsimp at this; omega
    have hc2 : c 2 = 0 := by have := hli 1; dsimp at this; omega
    rw [hc0, hc1, hc2, zero_zsmul, zero_zsmul, zero_zsmul, add_zero, add_zero, add_zero] at h0
    have ha0 : a = 0 := by
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · rfl
      · change (1 : ℕ) • dualLem82T0 = 0 at h0
        rw [one_nsmul] at h0; dsimp [dualLem82T0, cmTwoTorsionPt] at h0; cases h0
    ext
    · exact ha0
    · rename_i i; fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2,
    by
    rcases dualLem82_isogeny_images with ⟨hR1_img, _, _, hG2_img, hG3_img⟩
    rcases kummer82_basis_values with ⟨hT0_α, hQ1_α, hQ2_α, hQ3_α, _, _, _, _, _⟩
    intro Q
    obtain ⟨⟨a, b⟩, hab⟩ := lemniscaticTwist82_unconditional_mordellWeil_equiv.surjective
      (dualPhi82Hom Q)
    change a.val • lem82T0 + b 0 • lem82Q1 + b 1 • lem82Q2 + b 2 • lem82Q3 = dualPhi82Hom Q at hab
    have hα0 : kummerAlpha82 (dualPhi82Hom Q) = 0 :=
      (kummer82_exactness_and_full_selmer_surjectivity.2.2.1 _).mpr ⟨Q, rfl⟩
    rw [← hab, map_add, map_add, map_add, map_nsmul, map_zsmul, map_zsmul, map_zsmul] at hα0
    have ha0 : a = 0 := by
      have hb3 := congr_arg Prod.snd hα0
      have hz3 : ∀ (n : ℤ) (v : (ZMod 2 × ZMod 2) × ZMod 2), (n • v).2 = (n : ZMod 2) * v.2 :=
        fun n v => by
          change AddMonoidHom.snd _ (ZMod 2) (n • v) = _
          rw [map_zsmul, zsmul_eq_mul]; rfl
      change (((a.val • kummerAlpha82 lem82T0).2 + (b 0 • kummerAlpha82 lem82Q1).2) +
        (b 1 • kummerAlpha82 lem82Q2).2) + (b 2 • kummerAlpha82 lem82Q3).2 = 0 at hb3
      rw [hz3, hz3, hz3, kummerAlpha82_T0, hQ1_α, hQ2_α, hQ3_α] at hb3
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · rfl
      · simp at hb3
    have hb1_ev : (b 1 : ZMod 2) = 0 := by
      have h2 := congr_arg (fun w => w.1.2) hα0
      rw [ha0] at h2
      have hz2 : ∀ (n : ℤ) (v : (ZMod 2 × ZMod 2) × ZMod 2), (n • v).1.2 = (n : ZMod 2) * v.1.2 :=
        fun n v => by
          change AddMonoidHom.snd (ZMod 2) (ZMod 2) (AddMonoidHom.fst _ (ZMod 2) (n • v)) = _
          rw [map_zsmul, map_zsmul, zsmul_eq_mul]; rfl
      change (((0 • kummerAlpha82 lem82T0).1.2 + (b 0 • kummerAlpha82 lem82Q1).1.2) +
        (b 1 • kummerAlpha82 lem82Q2).1.2) + (b 2 • kummerAlpha82 lem82Q3).1.2 = 0 at h2
      rw [zero_nsmul, hz2, hz2, hz2, hQ1_α, hQ2_α, hQ3_α] at h2
      dsimp at h2; simpa using h2
    have hb02_ev : ((b 0 + b 2 : ℤ) : ZMod 2) = 0 := by
      have h1 := congr_arg (fun w => w.1.1) hα0
      rw [ha0] at h1
      have hz1 : ∀ (n : ℤ) (v : (ZMod 2 × ZMod 2) × ZMod 2), (n • v).1.1 = (n : ZMod 2) * v.1.1 :=
        fun n v => by
          change AddMonoidHom.fst (ZMod 2) (ZMod 2) (AddMonoidHom.fst _ (ZMod 2) (n • v)) = _
          rw [map_zsmul, map_zsmul, zsmul_eq_mul]; rfl
      change (((0 • kummerAlpha82 lem82T0).1.1 + (b 0 • kummerAlpha82 lem82Q1).1.1) +
        (b 1 • kummerAlpha82 lem82Q2).1.1) + (b 2 • kummerAlpha82 lem82Q3).1.1 = 0 at h1
      rw [zero_nsmul, hz1, hz1, hz1, hb1_ev, zero_mul, hQ1_α, hQ3_α] at h1
      dsimp at h1; push_cast; simpa using h1
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (b 1) 2).mp hb1_ev with ⟨k₃, hk₃⟩
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (b 0 + b 2) 2).mp hb02_ev with ⟨k₂, hk₂⟩
    have hb1_eq : b 1 = 2 * k₃ := by push_cast at hk₃; linarith
    have hb0_eq : b 0 = -b 2 + 2 * k₂ := by push_cast at hk₂; linarith
    let Q_cand := (-b 2) • dualLem82R1 + k₂ • dualLem82Gen2 + k₃ • dualLem82Gen3
    have hphi_match : dualPhi82Hom Q_cand = dualPhi82Hom Q := by
      dsimp [Q_cand]
      rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, hR1_img, hG2_img, hG3_img,
        ← hab, ha0]
      simp only [ZMod.val_zero, zero_nsmul, zero_add, hb1_eq, hb0_eq,
        zsmul_sub, zsmul_add, add_zsmul, neg_zsmul, mul_zsmul, two_zsmul]
      abel
    have hdiff_ker : dualPhi82Hom (Q - Q_cand) = 0 := by rw [map_sub, hphi_match, sub_self]
    rcases ((cmTwoIsogeny_dual_comp_ker_and_image 82 (by norm_num)).2.2.2.1
      (Q - Q_cand)).mp hdiff_ker with h0' | hT'
    · refine ⟨(0, ![-b 2, k₂, k₃]), ?_⟩
      dsimp [dualLem82MordellWeilHom]
      simp only [ZMod.val_zero, zero_nsmul, zero_add]
      exact (sub_eq_zero.mp h0').symm
    · refine ⟨(1, ![-b 2, k₂, k₃]), ?_⟩
      dsimp [dualLem82MordellWeilHom]
      have h1v : (1 : ZMod 2).val = 1 := rfl
      rw [h1v, one_nsmul]
      change Q - Q_cand = dualLem82T0 at hT'
      dsimp [Q_cand] at hT'
      calc dualLem82T0 + (-b 2) • dualLem82R1 + k₂ • dualLem82Gen2 + k₃ • dualLem82Gen3
          = (Q - Q_cand) + Q_cand := by rw [hT']; dsimp [Q_cand]; abel
        _ = Q := sub_add_cancel _ _⟩

/-- Quartic `φ̂₈₂`-covering homogeneous space `d₁ w² = d₁² u⁴ - 82 z⁴` (`z ≠ 0`). -/
def QuarticPhiHatCovering82 (d₁ w u z : ℤ) : Prop :=
  z ≠ 0 ∧ d₁ * w ^ 2 = d₁ ^ 2 * u ^ 4 - 82 * z ^ 4

/-- Quartic `φ₈₂`-covering homogeneous space `d₂ W² = d₂² U⁴ + 328 Z⁴` (`Z ≠ 0`). -/
def QuarticPhiCovering82 (d₂ W U Z : ℤ) : Prop :=
  Z ≠ 0 ∧ d₂ * W ^ 2 = d₂ ^ 2 * U ^ 4 + 328 * Z ^ 4

/-- **Global Integer Solvability Across All `8 + 4 = 12` Selmer Quartic `2`-Coverings on `E₈₂` & `Ê₈₂`**:
1. Every `φ̂₈₂`-Selmer divisor `d₁ ∈ {1, -1, 2, -2, 41, -41, 82, -82}` admits an explicit integer
   solution `(w, u, z)` (`z ≠ 0`) on `d₁ w² = d₁² u⁴ - 82 z⁴` mapping onto `E₈₂(ℚ)`.
2. Every `φ₈₂`-Selmer divisor `d₂ ∈ {1, 2, 41, 82}` admits an explicit affine (`Z = 1`) integer
   solution `(W, U, 1)` on `d₂ W² = d₂² U⁴ + 328 Z⁴` mapping onto `Ê₈₂(ℚ)`. -/
theorem quarticTwoCovering82_all_globally_solvable :
    ((∀ d₁ ∈ ({1, -1, 2, -2, 41, -41, 82, -82} : Finset ℤ),
        ∃ w u z : ℤ, QuarticPhiHatCovering82 d₁ w u z) ∧
      (∀ {d₁ w u z : ℤ}, QuarticPhiHatCovering82 d₁ w u z →
        (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular
          ((d₁ : ℚ) * ((u : ℚ) / (z : ℚ)) ^ 2)
          ((d₁ : ℚ) * (u : ℚ) * (w : ℚ) / (z : ℚ) ^ 3))) ∧
    ((∀ d₂ ∈ ({1, 2, 41, 82} : Finset ℤ),
        ∃ W U : ℤ, QuarticPhiCovering82 d₂ W U 1) ∧
      (∀ {d₂ W U Z : ℤ}, QuarticPhiCovering82 d₂ W U Z →
        (lemniscaticTwistCurve dualParam82).toAffine.Nonsingular
          ((d₂ : ℚ) * ((U : ℚ) / (Z : ℚ)) ^ 2)
          ((d₂ : ℚ) * (U : ℚ) * (W : ℚ) / (Z : ℚ) ^ 3))) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro d₁ hd₁
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁
    rcases hd₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨33, 7, 2, by decide, by norm_num⟩
    · exact ⟨9, 1, 1, by decide, by norm_num⟩
    · exact ⟨11, 3, 1, by decide, by norm_num⟩
    · exact ⟨3, 2, 1, by decide, by norm_num⟩
    · exact ⟨3, 1, 2, by decide, by norm_num⟩
    · exact ⟨11, 1, 3, by decide, by norm_num⟩
    · exact ⟨9, 1, 1, by decide, by norm_num⟩
    · exact ⟨1, 0, 1, by decide, by norm_num⟩
  · rintro d₁ w u z ⟨hz, hcov⟩
    rw [lemniscaticTwist_nonsingular_iff (by norm_num : (82 : ℚ) ≠ 0)]
    have hzq : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
    have hcov_q : (d₁ : ℚ) * (w : ℚ) ^ 2 = (d₁ : ℚ) ^ 2 * (u : ℚ) ^ 4 - 82 * (z : ℚ) ^ 4 := by
      exact_mod_cast hcov
    field_simp [hzq]
    linear_combination (d₁ : ℚ) * (u : ℚ) ^ 2 * hcov_q
  · intro d₂ hd₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd₂
    rcases hd₂ with rfl | rfl | rfl | rfl
    · exact ⟨83, 9, one_ne_zero, by norm_num⟩
    · exact ⟨14, 2, one_ne_zero, by norm_num⟩
    · exact ⟨7, 1, one_ne_zero, by norm_num⟩
    · exact ⟨2, 0, one_ne_zero, by norm_num⟩
  · rintro d₂ W U Z ⟨hZ, hcov⟩
    rw [lemniscaticTwist_nonsingular_iff (by norm_num : dualParam82 ≠ 0)]
    dsimp [dualParam82]
    have hZq : (Z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hZ
    have hcov_q : (d₂ : ℚ) * (W : ℚ) ^ 2 = (d₂ : ℚ) ^ 2 * (U : ℚ) ^ 4 + 328 * (Z : ℚ) ^ 4 := by
      exact_mod_cast hcov
    field_simp [hZq]
    linear_combination (d₂ : ℚ) * (U : ℚ) ^ 2 * hcov_q

/-!
## 3. Tate's Canonical Néron–Tate Height `neronTateHeight82`, Textbook Limit Match, Parallelogram Law, & `ℤ`-Bilinear Pairing
-/

/-- Textbook naive logarithmic height `h(x(P))` on `E₈₂(ℚ)`:
`0` at `O`, and `ln max(|num(x)|, den(x))` on affine points. -/
def textbookNaiveLogHeight82 : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point → ℝ
  | 0 => 0
  | .some (x := x) (y := _) _ => Real.log ((max x.num.natAbs x.den : ℕ) : ℝ)

/-- `n`-th Tate canonical height approximant `a_n(P) = ln(max(1, S_E(2^n • P))) / (2 · 4^n)` on `E₈₂(ℚ)`. -/
def neronTateSeq82 (P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) (n : ℕ) : ℝ :=
  Real.log ((max 1 (quadHeight82 ((2 ^ n) • P)) : ℕ) : ℝ) / (2 * (4 : ℝ) ^ n)

private lemma neronTateSeq82_step_dist (P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) (n : ℕ) :
    dist (neronTateSeq82 P n) (neronTateSeq82 P (n + 1)) ≤
      (Real.log ((8821888 ^ 2 : ℕ) : ℝ) / 8) * ((1 / 4 : ℝ) ^ n) := by
  let Q := (2 ^ n) • P
  have hQ_next : (2 ^ (n + 1)) • P = Q + Q := by
    rw [pow_succ', mul_nsmul', two_nsmul]
  have hden_pos : (0 : ℝ) < 8 * (4 : ℝ) ^ n := by positivity
  have hrew_n : neronTateSeq82 P n =
      (4 * Real.log ((max 1 (quadHeight82 Q) : ℕ) : ℝ)) / (8 * (4 : ℝ) ^ n) := by
    dsimp [neronTateSeq82, Q]
    have h4 : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [h4]; ring
  have hrew_succ : neronTateSeq82 P (n + 1) =
      Real.log ((max 1 (quadHeight82 (Q + Q)) : ℕ) : ℝ) / (8 * (4 : ℝ) ^ n) := by
    dsimp [neronTateSeq82]
    rw [hQ_next, pow_succ]
    have h4 : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [h4]; ring
  have hrhs_eq :
      (Real.log ((8821888 ^ 2 : ℕ) : ℝ) / 8) * ((1 / 4 : ℝ) ^ n) =
        Real.log ((8821888 ^ 2 : ℕ) : ℝ) / (8 * (4 : ℝ) ^ n) := by
    rw [one_div_pow]
    have h4 : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [h4]
  rw [Real.dist_eq, hrew_n, hrew_succ, hrhs_eq, ← sub_div, abs_div, abs_of_pos hden_pos]
  apply div_le_div_of_nonneg_right _ hden_pos.le
  by_cases h2Q : Q + Q = 0
  · have hQ_tors : Q = 0 ∨ Q = lem82T0 :=
      (lemniscaticTwist82_torsion_eq_twoTorsion Q).mp ⟨2, by decide, by rw [two_nsmul]; exact h2Q⟩
    have hQ_le82 : max 1 (quadHeight82 Q) ≤ 82 := by
      rcases hQ_tors with hQ0 | hQT
      · rw [hQ0]; simp [quadHeight82]
      · rw [hQT, quadHeight82_T0]; decide
    have h2Q_S : quadHeight82 (Q + Q) = 0 := by rw [h2Q]; rfl
    rw [h2Q_S, Nat.max_zero, Nat.cast_one, Real.log_one, sub_zero]
    have hnn : 0 ≤ 4 * Real.log ((max 1 (quadHeight82 Q) : ℕ) : ℝ) :=
      mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast le_max_left 1 _))
    rw [abs_of_nonneg hnn]
    have hpow_log :
        4 * Real.log ((max 1 (quadHeight82 Q) : ℕ) : ℝ) =
          Real.log (((max 1 (quadHeight82 Q) ^ 4 : ℕ)) : ℝ) := by
      push_cast; rw [Real.log_pow]; norm_num
    rw [hpow_log]
    apply Real.log_le_log
    · exact_mod_cast pow_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)) 4
    · exact_mod_cast le_trans (Nat.pow_le_pow_left hQ_le82 4) (by decide : 82 ^ 4 ≤ 8821888 ^ 2)
  · rcases quadHeight82_duplication_sandwich Q h2Q with
      ⟨hQ82, h2Q82, hupper, hlower, _⟩
    have hmax1 : max 1 (quadHeight82 Q) = quadHeight82 Q := max_eq_right (by omega)
    have hmax2 : max 1 (quadHeight82 (Q + Q)) = quadHeight82 (Q + Q) := max_eq_right (by omega)
    rw [hmax1, hmax2]
    have hQ_pos : (0 : ℝ) < (quadHeight82 Q : ℝ) := by exact_mod_cast (by omega : 0 < quadHeight82 Q)
    have h2Q_pos : (0 : ℝ) < (quadHeight82 (Q + Q) : ℝ) := by
      exact_mod_cast (by omega : 0 < quadHeight82 (Q + Q))
    have hC_pos : (0 : ℝ) < ((8821888 ^ 2 : ℕ) : ℝ) := by positivity
    have h4log : 4 * Real.log (quadHeight82 Q : ℝ) = Real.log ((quadHeight82 Q : ℝ) ^ 4) := by
      rw [Real.log_pow]; norm_num
    rw [h4log, abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have hle_r : (quadHeight82 Q : ℝ) ^ 4 ≤
          ((8821888 ^ 2 : ℕ) : ℝ) * (quadHeight82 (Q + Q) : ℝ) := by exact_mod_cast hlower
      have hlog_le := Real.log_le_log (pow_pos hQ_pos 4) hle_r
      rw [Real.log_mul hC_pos.ne' h2Q_pos.ne'] at hlog_le
      linarith
    · have hle_r : (quadHeight82 (Q + Q) : ℝ) ≤
          ((8821888 ^ 2 : ℕ) : ℝ) * (quadHeight82 Q : ℝ) ^ 4 := by
        exact_mod_cast le_trans hupper (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8821888 ^ 2))
      have hlog_le := Real.log_le_log h2Q_pos hle_r
      rw [Real.log_mul hC_pos.ne' (pow_pos hQ_pos 4).ne'] at hlog_le
      linarith

/-- **Tate's Canonical Néron–Tate Height `neronTateHeight82 : E₈₂(ℚ) → ℝ`**. -/
def neronTateHeight82 (P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) : ℝ :=
  limUnder atTop (neronTateSeq82 P)

theorem neronTateSeq82_tendsto (P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) :
    Tendsto (neronTateSeq82 P) atTop (𝓝 (neronTateHeight82 P)) :=
  (cauchySeq_of_le_geometric (1 / 4 : ℝ) (Real.log ((8821888 ^ 2 : ℕ) : ℝ) / 8)
    (by norm_num) (neronTateSeq82_step_dist P)).tendsto_limUnder

/-- **Basic Properties & Textbook Naive-Height Limit Match for `neronTateHeight82`**:
1. `0 ≤ ĥ(P)`, `ĥ(0) = 0`, `ĥ(T₀) = 0`, `ĥ(-P) = ĥ(P)`, `ĥ(P + P) = 4 ĥ(P)`, and `ĥ(P + T₀) = ĥ(P)`.
2. `Tendsto (fun n => textbookNaiveLogHeight82 ((2 ^ n) • P) / 4 ^ n) atTop (𝓝 (neronTateHeight82 P))`. -/
theorem neronTateHeight82_basic_and_textbook_limit :
    ((∀ P, 0 ≤ neronTateHeight82 P) ∧
      neronTateHeight82 0 = 0 ∧
      neronTateHeight82 lem82T0 = 0 ∧
      (∀ P, neronTateHeight82 (-P) = neronTateHeight82 P) ∧
      (∀ P, neronTateHeight82 (P + P) = 4 * neronTateHeight82 P) ∧
      (∀ P, neronTateHeight82 (P + lem82T0) = neronTateHeight82 P)) ∧
    (∀ P, Tendsto (fun n : ℕ => textbookNaiveLogHeight82 ((2 ^ n) • P) / (4 : ℝ) ^ n)
      atTop (𝓝 (neronTateHeight82 P))) := by
  have h2T : (2 : ℕ) • lem82T0 = 0 := by
    rw [two_nsmul]; exact cmTwoTorsionPt_add_self (by norm_num)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro P
    refine ge_of_tendsto (neronTateSeq82_tendsto P) (Eventually.of_forall fun n => ?_)
    dsimp [neronTateSeq82]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast le_max_left 1 _)) (by positivity)
  · have hconst : neronTateSeq82 0 = fun _ => (0 : ℝ) := by
      ext n; simp [neronTateSeq82, quadHeight82]
    exact tendsto_nhds_unique (neronTateSeq82_tendsto 0) (by rw [hconst]; exact tendsto_const_nhds)
  · have hev : ∀ᶠ n in atTop, neronTateSeq82 lem82T0 n = 0 := by
      rw [eventually_atTop]
      refine ⟨1, fun n hn => ?_⟩
      rw [show n = (n - 1) + 1 by omega]
      dsimp [neronTateSeq82]
      rw [pow_succ, mul_nsmul', h2T, nsmul_zero]
      simp [quadHeight82]
    exact tendsto_nhds_unique (neronTateSeq82_tendsto lem82T0)
      (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  · intro P
    have hnsmul_neg : ∀ (m : ℕ) (X : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point),
        m • (-X) = -(m • X) := fun m X => by
      induction m with
      | zero => simp
      | succ m ih => rw [succ_nsmul, succ_nsmul, ih]; abel
    have heq : neronTateSeq82 (-P) = neronTateSeq82 P := by
      ext n; unfold neronTateSeq82; rw [hnsmul_neg, quadHeight82_neg]
    dsimp [neronTateHeight82]; rw [heq]
  · intro P
    have hshift : ∀ n, neronTateSeq82 (P + P) n = 4 * neronTateSeq82 P (n + 1) := by
      intro n; dsimp [neronTateSeq82]
      rw [show (2 ^ n) • (P + P) = (2 ^ (n + 1)) • P by rw [← two_nsmul, ← mul_nsmul', ← pow_succ],
        pow_succ]
      have h4 : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [h4]; ring
    exact tendsto_nhds_unique (neronTateSeq82_tendsto (P + P))
      ((((neronTateSeq82_tendsto P).comp (tendsto_add_atTop_nat 1)).const_mul 4).congr
        fun n => (hshift n).symm)
  · intro P
    have hev : ∀ᶠ n in atTop, neronTateSeq82 (P + lem82T0) n = neronTateSeq82 P n := by
      rw [eventually_atTop]
      refine ⟨1, fun n hn => ?_⟩
      dsimp [neronTateSeq82]
      have hkill : (2 ^ n) • (P + lem82T0) = (2 ^ n) • P := by
        rw [nsmul_add, show n = (n - 1) + 1 by omega, pow_succ, mul_nsmul', mul_nsmul', h2T,
          nsmul_zero, add_zero]
      rw [hkill]
    exact tendsto_nhds_unique (neronTateSeq82_tendsto (P + lem82T0))
      ((neronTateSeq82_tendsto P).congr' (hev.mono fun _ h => h.symm))
  · intro P
    have hdiff_le : ∀ n : ℕ,
        |neronTateSeq82 P n - textbookNaiveLogHeight82 ((2 ^ n) • P) / (4 : ℝ) ^ n| ≤
          (Real.log 83 / 2) * (1 / 4 : ℝ) ^ n := by
      intro n
      let Q := (2 ^ n) • P
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := pow_pos (by norm_num) n
      have h24pos : (0 : ℝ) < 2 * (4 : ℝ) ^ n := by positivity
      have hrhs_eq : Real.log 83 / (2 * (4 : ℝ) ^ n) = (Real.log 83 / 2) * (1 / 4 : ℝ) ^ n := by
        rw [one_div_pow]; field_simp [h4pos.ne']
      rw [← hrhs_eq]
      change |Real.log ((max 1 (quadHeight82 Q) : ℕ) : ℝ) / (2 * (4 : ℝ) ^ n) -
          textbookNaiveLogHeight82 Q / (4 : ℝ) ^ n| ≤ Real.log 83 / (2 * (4 : ℝ) ^ n)
      cases Q with
      | zero =>
          change |Real.log ((max 1 0 : ℕ) : ℝ) / (2 * (4 : ℝ) ^ n) - 0 / (4 : ℝ) ^ n| ≤ _
          simp only [Nat.max_zero, Nat.cast_one, Real.log_one, zero_div, sub_zero, abs_zero]
          exact div_nonneg (Real.log_nonneg (by norm_num)) h24pos.le
      | @some x y _ =>
          dsimp [quadHeight82, textbookNaiveLogHeight82]
          let M : ℕ := max x.num.natAbs x.den
          have hM_ge1 : 1 ≤ M := le_trans x.pos (le_max_right _ _)
          have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
          let S : ℕ := x.num.natAbs ^ 2 + 82 * x.den ^ 2
          have hlo_nat : M ^ 2 ≤ S := by
            dsimp [M, S]
            rcases max_choice x.num.natAbs x.den with hM | hM <;> rw [hM] <;> nlinarith
          have hhi_nat : S ≤ 83 * M ^ 2 := by
            have ha : x.num.natAbs ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (le_max_left _ _) 2
            have hb : x.den ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (le_max_right _ _) 2
            dsimp [S]; omega
          have hS_ge1 : 1 ≤ S := le_trans (by nlinarith) hlo_nat
          rw [show max 1 S = S from max_eq_right hS_ge1]
          have hdiff_eq :
              Real.log (S : ℝ) / (2 * (4 : ℝ) ^ n) - Real.log (M : ℝ) / (4 : ℝ) ^ n =
                (Real.log (S : ℝ) - Real.log ((M : ℝ) ^ 2)) / (2 * (4 : ℝ) ^ n) := by
            rw [Real.log_pow]; push_cast; field_simp [h4pos.ne']
          rw [hdiff_eq, abs_div, abs_of_pos h24pos]
          apply div_le_div_of_nonneg_right _ h24pos.le
          have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
          have hlog_lo : Real.log ((M : ℝ) ^ 2) ≤ Real.log (S : ℝ) :=
            Real.log_le_log (pow_pos hM_pos 2) (by exact_mod_cast hlo_nat)
          have hlog_hi : Real.log (S : ℝ) ≤ Real.log 83 + Real.log ((M : ℝ) ^ 2) := by
            rw [← Real.log_mul (by norm_num) (pow_pos hM_pos 2).ne']
            exact Real.log_le_log hS_pos (by exact_mod_cast hhi_nat)
          rw [abs_of_nonneg (by linarith)]
          linarith
    have ht_zero : Tendsto (fun n : ℕ => (Real.log 83 / 2) * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = (Real.log 83 / 2) * 0 by ring]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (Real.log 83 / 2)
    have hdiff0 : Tendsto (fun n : ℕ =>
        neronTateSeq82 P n - textbookNaiveLogHeight82 ((2 ^ n) • P) / (4 : ℝ) ^ n)
        atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hdiff_le n) ht_zero
    have hsub := (neronTateSeq82_tendsto P).sub hdiff0
    rw [sub_zero] at hsub
    exact hsub.congr fun n => by ring

/-- All-cases two-sided multiplicative parallelogram sandwich for `S₈₂(P) = max 1 (quadHeight82 P)`:
`S₈₂(P)² S₈₂(R)² ≤ 8821888² · S₈₂(P + R) S₈₂(P - R)` and
`S₈₂(P + R) S₈₂(P - R) ≤ 8821888² · S₈₂(P)² S₈₂(R)²` (Wait: `17643776 = 2 * 8821888`, so `17643776 ^ 2`
dominates `8821888 ^ 2`, `82 ^ 4`, and `2`!). -/
private lemma quadHeight82_allCases_parallelogram_sandwich
    (P R : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) :
    let S := fun X => max 1 (quadHeight82 X)
    S P ^ 2 * S R ^ 2 ≤ 17643776 ^ 2 * (S (P + R) * S (P - R)) ∧
    S (P + R) * S (P - R) ≤ 17643776 ^ 2 * (S P ^ 2 * S R ^ 2) := by
  intro S
  have hS_neg : ∀ X, S (-X) = S X := fun X => by dsimp [S]; rw [quadHeight82_neg]
  have hS_pos : ∀ X, 1 ≤ S X := fun X => le_max_left 1 _
  have hd82 : (82 : ℚ) ≠ 0 := by norm_num
  have h2T : lem82T0 + lem82T0 = 0 := cmTwoTorsionPt_add_self hd82
  have hnegT : -lem82T0 = lem82T0 := by
    calc -lem82T0 = (lem82T0 + lem82T0) - lem82T0 := by rw [h2T, zero_sub]
      _ = lem82T0 := by abel
  by_cases hP0 : P = 0
  · subst hP0
    have hS0 : S 0 = 1 := by simp [S, quadHeight82]
    rw [zero_add, zero_sub, hS_neg, hS0]
    exact ⟨by nlinarith, by nlinarith⟩
  · by_cases hR0 : R = 0
    · subst hR0
      have hS0 : S 0 = 1 := by simp [S, quadHeight82]
      rw [add_zero, sub_zero, hS0]
      exact ⟨by nlinarith, by nlinarith⟩
    · by_cases hPT : P = lem82T0
      · subst hPT
        have hST : S lem82T0 = 82 := by dsimp [S]; rw [quadHeight82_T0]; decide
        by_cases hRT : R = lem82T0
        · subst hRT
          rw [h2T, sub_self, hST]
          have hS0 : S 0 = 1 := by simp [S, quadHeight82]
          rw [hS0]; decide
        · cases R with
          | zero => exact absurd rfl hR0
          | @some xr yr hR =>
              have hxr : xr ≠ 0 := by
                intro h0
                have hy0 : yr = 0 := by
                  have heq := (lemniscaticTwist_nonsingular_iff hd82 xr yr).mp hR
                  rw [h0] at heq; nlinarith
                apply hRT
                dsimp [lem82T0, cmTwoTorsionPt]; rw [WeierstrassCurve.Affine.Point.some.injEq]
                exact ⟨h0, hy0⟩
              rcases quadHeight82_torsion_shift_general hR hxr with ⟨hhi, hlo⟩
              have hsub_eq : lem82T0 - .some hR = -(lem82T0 + .some hR) := by
                calc lem82T0 - .some hR = -lem82T0 - .some hR := by rw [hnegT]
                  _ = -(lem82T0 + .some hR) := by abel
              have hSR : S (.some hR) = quadHeight82 (.some hR) :=
                max_eq_right (le_trans (by decide) (quadHeight82_ge_82_of_ne_zero hR0))
              have hSTR_ne0 : lem82T0 + .some hR ≠ 0 := by
                intro h0
                apply hRT
                calc WeierstrassCurve.Affine.Point.some hR
                    = (lem82T0 + .some hR) - lem82T0 := by abel
                  _ = -lem82T0 := by rw [h0, zero_sub]
                  _ = lem82T0 := hnegT
              have hSTR : S (lem82T0 + .some hR) = quadHeight82 (lem82T0 + .some hR) :=
                max_eq_right (le_trans (by decide) (quadHeight82_ge_82_of_ne_zero hSTR_ne0))
              rw [hsub_eq, hS_neg, hST, hSR, hSTR]
              refine ⟨?_, ?_⟩
              · calc 82 ^ 2 * quadHeight82 (.some hR) ^ 2
                    ≤ 82 ^ 2 * (82 * quadHeight82 (lem82T0 + .some hR)) ^ 2 :=
                      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlo 2)
                  _ = 82 ^ 4 * (quadHeight82 (lem82T0 + .some hR) *
                        quadHeight82 (lem82T0 + .some hR)) := by ring
                  _ ≤ 17643776 ^ 2 * (quadHeight82 (lem82T0 + .some hR) *
                        quadHeight82 (lem82T0 + .some hR)) :=
                      Nat.mul_le_mul_right _ (by decide)
              · calc quadHeight82 (lem82T0 + .some hR) * quadHeight82 (lem82T0 + .some hR)
                    ≤ (82 * quadHeight82 (.some hR)) * (82 * quadHeight82 (.some hR)) :=
                      Nat.mul_le_mul hhi hhi
                  _ = 1 * (82 ^ 2 * quadHeight82 (.some hR) ^ 2) := by ring
                  _ ≤ 17643776 ^ 2 * (82 ^ 2 * quadHeight82 (.some hR) ^ 2) :=
                      Nat.mul_le_mul_right _ (by decide)
      · by_cases hRT : R = lem82T0
        · subst hRT
          have hST : S lem82T0 = 82 := by dsimp [S]; rw [quadHeight82_T0]; decide
          cases P with
          | zero => exact absurd rfl hP0
          | @some xp yp hP =>
              have hxp : xp ≠ 0 := by
                intro h0
                have hy0 : yp = 0 := by
                  have heq := (lemniscaticTwist_nonsingular_iff hd82 xp yp).mp hP
                  rw [h0] at heq; nlinarith
                apply hPT
                dsimp [lem82T0, cmTwoTorsionPt]; rw [WeierstrassCurve.Affine.Point.some.injEq]
                exact ⟨h0, hy0⟩
              rcases quadHeight82_torsion_shift_general hP hxp with ⟨hhi, hlo⟩
              have hsub_eq : (WeierstrassCurve.Affine.Point.some hP : _) - lem82T0 =
                  lem82T0 + .some hP := by
                rw [sub_eq_add_neg, hnegT, add_comm]
              have hadd_eq : (WeierstrassCurve.Affine.Point.some hP : _) + lem82T0 =
                  lem82T0 + .some hP := add_comm _ _
              have hSP : S (.some hP) = quadHeight82 (.some hP) :=
                max_eq_right (le_trans (by decide) (quadHeight82_ge_82_of_ne_zero hP0))
              have hSTP_ne0 : lem82T0 + .some hP ≠ 0 := by
                intro h0
                apply hPT
                calc WeierstrassCurve.Affine.Point.some hP
                    = (lem82T0 + .some hP) - lem82T0 := by abel
                  _ = -lem82T0 := by rw [h0, zero_sub]
                  _ = lem82T0 := hnegT
              have hSTP : S (lem82T0 + .some hP) = quadHeight82 (lem82T0 + .some hP) :=
                max_eq_right (le_trans (by decide) (quadHeight82_ge_82_of_ne_zero hSTP_ne0))
              rw [hadd_eq, hsub_eq, hST, hSP, hSTP]
              refine ⟨?_, ?_⟩
              · calc quadHeight82 (.some hP) ^ 2 * 82 ^ 2
                    ≤ (82 * quadHeight82 (lem82T0 + .some hP)) ^ 2 * 82 ^ 2 :=
                      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlo 2)
                  _ = 82 ^ 4 * (quadHeight82 (lem82T0 + .some hP) *
                        quadHeight82 (lem82T0 + .some hP)) := by ring
                  _ ≤ 17643776 ^ 2 * (quadHeight82 (lem82T0 + .some hP) *
                        quadHeight82 (lem82T0 + .some hP)) :=
                      Nat.mul_le_mul_right _ (by decide)
              · calc quadHeight82 (lem82T0 + .some hP) * quadHeight82 (lem82T0 + .some hP)
                    ≤ (82 * quadHeight82 (.some hP)) * (82 * quadHeight82 (.some hP)) :=
                      Nat.mul_le_mul hhi hhi
                  _ = 1 * (quadHeight82 (.some hP) ^ 2 * 82 ^ 2) := by ring
                  _ ≤ 17643776 ^ 2 * (quadHeight82 (.some hP) ^ 2 * 82 ^ 2) :=
                      Nat.mul_le_mul_right _ (by decide)
        · -- Both `P` and `R` are affine with nonzero abscissas!
          cases P with
          | zero => exact absurd rfl hP0
          | @some x y hP =>
              cases R with
              | zero => exact absurd rfl hR0
              | @some x₀ y₀ hR =>
                  have hx : x ≠ 0 := by
                    intro h0
                    have hy0 : y = 0 := by
                      have heq := (lemniscaticTwist_nonsingular_iff hd82 x y).mp hP
                      rw [h0] at heq; nlinarith
                    apply hPT; dsimp [lem82T0, cmTwoTorsionPt]
                    rw [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨h0, hy0⟩
                  have hx₀ : x₀ ≠ 0 := by
                    intro h0
                    have hy0 : y₀ = 0 := by
                      have heq := (lemniscaticTwist_nonsingular_iff hd82 x₀ y₀).mp hR
                      rw [h0] at heq; nlinarith
                    apply hRT; dsimp [lem82T0, cmTwoTorsionPt]
                    rw [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨h0, hy0⟩
                  have hSP : S (.some hP) = quadHeight82 (.some hP) :=
                    max_eq_right (le_trans (by decide) (quadHeight82_ge_82_of_ne_zero hP0))
                  have hSR : S (.some hR) = quadHeight82 (.some hR) :=
                    max_eq_right (le_trans (by decide) (quadHeight82_ge_82_of_ne_zero hR0))
                  by_cases hxx : x = x₀
                  · -- `R = P` or `R = -P`, reducing to `quadHeight82_duplication_sandwich`!
                    subst hxx
                    have heqP := (lemniscaticTwist_nonsingular_iff hd82 x y).mp hP
                    have heqR := (lemniscaticTwist_nonsingular_iff hd82 x y₀).mp hR
                    have hfac : (y₀ - y) * (y₀ + y) = 0 := by linear_combination heqR - heqP
                    have h2P_ne0 : (WeierstrassCurve.Affine.Point.some hP : _) + .some hP ≠ 0 := by
                      intro h20
                      rcases (lemniscaticTwist82_torsion_eq_twoTorsion (.some hP)).mp
                        ⟨2, by decide, by rw [two_nsmul]; exact h20⟩ with h0 | hT
                      · exact hP0 h0
                      · exact hPT hT
                    rcases quadHeight82_duplication_sandwich (.some hP) h2P_ne0 with
                      ⟨_, h2P_ge82, hdup_hi, hdup_lo, _⟩
                    have hS2P : S (WeierstrassCurve.Affine.Point.some hP + .some hP) =
                        quadHeight82 (WeierstrassCurve.Affine.Point.some hP + .some hP) :=
                      max_eq_right (by omega)
                    have hS0 : S 0 = 1 := by simp [S, quadHeight82]
                    rcases mul_eq_zero.mp hfac with hy_eq | hy_neg
                    · have hRP : (WeierstrassCurve.Affine.Point.some hR : _) = .some hP := by
                        rw [WeierstrassCurve.Affine.Point.some.injEq]
                        exact ⟨rfl, sub_eq_zero.mp hy_eq⟩
                      rw [hRP, sub_self, hSP, hS2P, hS0, mul_one]
                      refine ⟨?_, ?_⟩
                      · calc quadHeight82 (.some hP) ^ 2 * quadHeight82 (.some hP) ^ 2
                            = quadHeight82 (.some hP) ^ 4 := by ring
                          _ ≤ 8821888 ^ 2 *
                                quadHeight82 (WeierstrassCurve.Affine.Point.some hP + .some hP) := hdup_lo
                          _ ≤ 17643776 ^ 2 *
                                quadHeight82 (WeierstrassCurve.Affine.Point.some hP + .some hP) :=
                              Nat.mul_le_mul_right _ (by decide)
                      · calc quadHeight82 (WeierstrassCurve.Affine.Point.some hP + .some hP)
                            ≤ 2 * quadHeight82 (.some hP) ^ 4 := hdup_hi
                          _ ≤ 17643776 ^ 2 *
                                (quadHeight82 (.some hP) ^ 2 * quadHeight82 (.some hP) ^ 2) := by
                              rw [show quadHeight82 (.some hP) ^ 2 * quadHeight82 (.some hP) ^ 2 =
                                quadHeight82 (.some hP) ^ 4 by ring]
                              exact Nat.mul_le_mul_right _ (by decide)
                    · have hRP : (WeierstrassCurve.Affine.Point.some hR : _) = -(.some hP) := by
                        rw [WeierstrassCurve.Affine.Point.neg_some,
                          WeierstrassCurve.Affine.Point.some.injEq]
                        refine ⟨rfl, ?_⟩
                        dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]; linarith
                      rw [hRP, add_neg_cancel, sub_neg_eq_add, hS_neg, hSP, hS2P, hS0, one_mul]
                      refine ⟨?_, ?_⟩
                      · calc quadHeight82 (.some hP) ^ 2 * quadHeight82 (.some hP) ^ 2
                            = quadHeight82 (.some hP) ^ 4 := by ring
                          _ ≤ 8821888 ^ 2 *
                                quadHeight82 (WeierstrassCurve.Affine.Point.some hP + .some hP) := hdup_lo
                          _ ≤ 17643776 ^ 2 *
                                quadHeight82 (WeierstrassCurve.Affine.Point.some hP + .some hP) :=
                              Nat.mul_le_mul_right _ (by decide)
                      · calc quadHeight82 (WeierstrassCurve.Affine.Point.some hP + .some hP)
                            ≤ 2 * quadHeight82 (.some hP) ^ 4 := hdup_hi
                          _ ≤ 17643776 ^ 2 *
                                (quadHeight82 (.some hP) ^ 2 * quadHeight82 (.some hP) ^ 2) := by
                              rw [show quadHeight82 (.some hP) ^ 2 * quadHeight82 (.some hP) ^ 2 =
                                quadHeight82 (.some hP) ^ 4 by ring]
                              exact Nat.mul_le_mul_right _ (by decide)
                  · -- Generic `x ≠ x₀`: both `P + R` and `P - R` are affine (hence `≠ 0`), so `S = quadHeight82`!
                    rcases quadHeight82_distinct_parallelogram_sandwich hP hR hx hx₀ hxx with
                      ⟨hup, hdn⟩
                    have hPR_ne0 : (WeierstrassCurve.Affine.Point.some hP : _) + .some hR ≠ 0 := by
                      rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxx]; intro h; cases h
                    have hPmR_ne0 : (WeierstrassCurve.Affine.Point.some hP : _) - .some hR ≠ 0 := by
                      rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some,
                        WeierstrassCurve.Affine.Point.add_of_X_ne hxx]; intro h; cases h
                    have hSPR : S (WeierstrassCurve.Affine.Point.some hP + .some hR) =
                        quadHeight82 (WeierstrassCurve.Affine.Point.some hP + .some hR) :=
                      max_eq_right (le_trans (by decide) (quadHeight82_ge_82_of_ne_zero hPR_ne0))
                    have hSPmR : S (WeierstrassCurve.Affine.Point.some hP - .some hR) =
                        quadHeight82 (WeierstrassCurve.Affine.Point.some hP - .some hR) :=
                      max_eq_right (le_trans (by decide) (quadHeight82_ge_82_of_ne_zero hPmR_ne0))
                    rw [hSP, hSR, hSPR, hSPmR]
                    exact ⟨hdn, le_trans hup (Nat.mul_le_mul_right _ (by decide))⟩

/-- **Tate's Canonical Height Parallelogram Law on `E₈₂`**:
`neronTateHeight82 (P + R) + neronTateHeight82 (P - R) = 2 * neronTateHeight82 P + 2 * neronTateHeight82 R`. -/
theorem neronTateHeight82_parallelogram
    (P R : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) :
    neronTateHeight82 (P + R) + neronTateHeight82 (P - R) =
      2 * neronTateHeight82 P + 2 * neronTateHeight82 R := by
  let S := fun X => max 1 (quadHeight82 X)
  let diffSeq : ℕ → ℝ := fun n =>
    (neronTateSeq82 (P + R) n + neronTateSeq82 (P - R) n) -
      (2 * neronTateSeq82 P n + 2 * neronTateSeq82 R n)
  have htend1 : Tendsto diffSeq atTop
      (𝓝 ((neronTateHeight82 (P + R) + neronTateHeight82 (P - R)) -
        (2 * neronTateHeight82 P + 2 * neronTateHeight82 R))) :=
    (((neronTateSeq82_tendsto (P + R)).add (neronTateSeq82_tendsto (P - R))).sub
      (((neronTateSeq82_tendsto P).const_mul 2).add ((neronTateSeq82_tendsto R).const_mul 2)))
  let C_log : ℝ := Real.log ((17643776 ^ 2 : ℕ) : ℝ) / 2
  have hbound : ∀ n : ℕ, ‖diffSeq n‖ ≤ C_log * (1 / 4 : ℝ) ^ n := by
    intro n
    let Pn := (2 ^ n) • P
    let Rn := (2 ^ n) • R
    have hns_add : (2 ^ n) • (P + R) = Pn + Rn := nsmul_add P R (2 ^ n)
    have hns_sub : (2 ^ n) • (P - R) = Pn - Rn := by
      dsimp [Pn, Rn]; rw [sub_eq_add_neg, nsmul_add]
      have hneg : ∀ (m : ℕ) (X : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point),
          m • (-X) = -(m • X) := fun m X => by
        induction m with
        | zero => simp
        | succ m ih => rw [succ_nsmul, succ_nsmul, ih]; abel
      rw [hneg]; rfl
    rcases quadHeight82_allCases_parallelogram_sandwich Pn Rn with ⟨hlo_n, hhi_n⟩
    have hposP : (0 : ℝ) < (S Pn : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
    have hposR : (0 : ℝ) < (S Rn : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
    have hposPR : (0 : ℝ) < (S (Pn + Rn) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
    have hposPmR : (0 : ℝ) < (S (Pn - Rn) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
    have hlo_r : (S Pn : ℝ) ^ 2 * (S Rn : ℝ) ^ 2 ≤
        ((17643776 ^ 2 : ℕ) : ℝ) * ((S (Pn + Rn) : ℝ) * (S (Pn - Rn) : ℝ)) := by
      exact_mod_cast hlo_n
    have hhi_r : (S (Pn + Rn) : ℝ) * (S (Pn - Rn) : ℝ) ≤
        ((17643776 ^ 2 : ℕ) : ℝ) * ((S Pn : ℝ) ^ 2 * (S Rn : ℝ) ^ 2) := by
      exact_mod_cast hhi_n
    have hlog_lo := Real.log_le_log (mul_pos (pow_pos hposP 2) (pow_pos hposR 2)) hlo_r
    have hlog_hi := Real.log_le_log (mul_pos hposPR hposPmR) hhi_r
    have hC_pos : (0 : ℝ) < ((17643776 ^ 2 : ℕ) : ℝ) := by positivity
    rw [Real.log_mul (pow_pos hposP 2).ne' (pow_pos hposR 2).ne',
      Real.log_mul hC_pos.ne' (mul_pos hposPR hposPmR).ne',
      Real.log_mul hposPR.ne' hposPmR.ne', Real.log_pow, Real.log_pow] at hlog_lo
    rw [Real.log_mul hposPR.ne' hposPmR.ne',
      Real.log_mul hC_pos.ne' (mul_pos (pow_pos hposP 2) (pow_pos hposR 2)).ne',
      Real.log_mul (pow_pos hposP 2).ne' (pow_pos hposR 2).ne',
      Real.log_pow, Real.log_pow] at hlog_hi
    push_cast at hlog_lo hlog_hi
    have hdiff_eq : diffSeq n =
        (((Real.log (S (Pn + Rn) : ℝ) + Real.log (S (Pn - Rn) : ℝ)) -
          (2 * Real.log (S Pn : ℝ) + 2 * Real.log (S Rn : ℝ))) / 2) * (1 / 4 : ℝ) ^ n := by
      dsimp [diffSeq, neronTateSeq82, S]
      rw [hns_add, hns_sub, one_div_pow]
      have h4 : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [h4]; dsimp [Pn, Rn]
    rw [Real.norm_eq_abs, hdiff_eq, abs_mul,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n)]
    have habs : |((Real.log (S (Pn + Rn) : ℝ) + Real.log (S (Pn - Rn) : ℝ)) -
        (2 * Real.log (S Pn : ℝ) + 2 * Real.log (S Rn : ℝ))) / 2| ≤ C_log := by
      dsimp [C_log]; rw [abs_le]; constructor <;> linarith
    exact mul_le_mul_of_nonneg_right habs (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n)
  have htend0 : Tendsto diffSeq atTop (𝓝 0) :=
    squeeze_zero_norm hbound
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).const_mul C_log)
  have hsub0 := tendsto_nhds_unique htend1 htend0
  linarith

/-- Symmetric Néron–Tate canonical height pairing
`⟨P, Q⟩_NT = (ĥ(P + Q) - ĥ(P) - ĥ(Q)) / 2` on `E₈₂(ℚ)` (`⟨P, P⟩_NT = ĥ(P)`). -/
def neronTatePairing82 (P Q : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) : ℝ :=
  (neronTateHeight82 (P + Q) - neronTateHeight82 P - neronTateHeight82 Q) / 2

/-- `3 × 3` Néron–Tate regulator `det ⟨Q_i, Q_j⟩_NT` on the saturated Rank-`3` basis `(Q₁, Q₂, Q₃)`
of `E₈₂ : y² = x³ - 82 x`. -/
def neronTateRegulator82 : ℝ :=
  let b00 := neronTateHeight82 lem82Q1
  let b11 := neronTateHeight82 lem82Q2
  let b22 := neronTateHeight82 lem82Q3
  let b01 := neronTatePairing82 lem82Q1 lem82Q2
  let b02 := neronTatePairing82 lem82Q1 lem82Q3
  let b12 := neronTatePairing82 lem82Q2 lem82Q3
  b00 * b11 * b22 + 2 * b01 * b02 * b12 - b00 * b12 ^ 2 - b11 * b02 ^ 2 - b22 * b01 ^ 2

/-- **Quadratic Homogeneity, `ℤ`-Bilinear Pairing, Torsion Annihilation, & Exact `3 × 3` Gram
Quadratic Form on `E₈₂(ℚ)`**:
1. `ĥ(m • P) = (m : ℝ)² * ĥ(P)` for all `m : ℤ`,
2. `neronTatePairing82 P Q = neronTatePairing82 Q P` and
   `neronTatePairing82 P Q = (ĥ(P) + ĥ(Q) - ĥ(P - Q)) / 2`,
3. `neronTatePairing82 (P + P') Q = neronTatePairing82 P Q + neronTatePairing82 P' Q` and
   `neronTatePairing82 (m • P) Q = (m : ℝ) * neronTatePairing82 P Q`,
4. For every `(a, c) : ZMod 2 × (Fin 3 → ℤ)`,
   `ĥ(lem82MordellWeilHom (a, c)) = c₀² ĥ(Q₁) + c₁² ĥ(Q₂) + c₂² ĥ(Q₃) + 2 c₀ c₁ ⟨Q₁, Q₂⟩ + 2 c₀ c₂ ⟨Q₁, Q₃⟩ + 2 c₁ c₂ ⟨Q₂, Q₃⟩`. -/
theorem neronTateHeight82_quadratic_bilinear_and_gram3 :
    (∀ (m : ℤ) (P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point),
      neronTateHeight82 (m • P) = (m : ℝ) ^ 2 * neronTateHeight82 P) ∧
    (∀ P Q : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point,
      neronTatePairing82 P Q = neronTatePairing82 Q P ∧
      neronTatePairing82 P Q =
        (neronTateHeight82 P + neronTateHeight82 Q - neronTateHeight82 (P - Q)) / 2) ∧
    (∀ P P' Q : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point,
      neronTatePairing82 (P + P') Q = neronTatePairing82 P Q + neronTatePairing82 P' Q) ∧
    (∀ (a : ZMod 2) (c : Fin 3 → ℤ),
      neronTateHeight82 (lem82MordellWeilHom (a, c)) =
        (c 0 : ℝ) ^ 2 * neronTateHeight82 lem82Q1 +
        (c 1 : ℝ) ^ 2 * neronTateHeight82 lem82Q2 +
        (c 2 : ℝ) ^ 2 * neronTateHeight82 lem82Q3 +
        2 * (c 0 : ℝ) * (c 1 : ℝ) * neronTatePairing82 lem82Q1 lem82Q2 +
        2 * (c 0 : ℝ) * (c 2 : ℝ) * neronTatePairing82 lem82Q1 lem82Q3 +
        2 * (c 1 : ℝ) * (c 2 : ℝ) * neronTatePairing82 lem82Q2 lem82Q3) := by
  rcases neronTateHeight82_basic_and_textbook_limit.1 with
    ⟨_, hzero, _, hneg, _, hT_inv⟩
  have hnat_pair : ∀ (n : ℕ) (P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point),
      neronTateHeight82 (n • P) = (n : ℝ) ^ 2 * neronTateHeight82 P ∧
      neronTateHeight82 ((n + 1) • P) = ((n + 1 : ℕ) : ℝ) ^ 2 * neronTateHeight82 P := by
    intro n P
    induction n with
    | zero =>
        refine ⟨by rw [zero_nsmul, hzero]; norm_num, by rw [zero_add, one_nsmul]; norm_num⟩
    | succ n ih =>
        refine ⟨ih.2, ?_⟩
        have hpar := neronTateHeight82_parallelogram ((n + 1) • P) P
        rw [show (n + 1) • P + P = (n + 2) • P by rw [← succ_nsmul],
          show (n + 1) • P - P = n • P by rw [succ_nsmul, add_sub_cancel_right],
          ih.1, ih.2] at hpar
        push_cast at hpar ⊢; linarith
  have hzpow : ∀ (m : ℤ) (P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point),
      neronTateHeight82 (m • P) = (m : ℝ) ^ 2 * neronTateHeight82 P := by
    intro m P
    cases m with
    | ofNat n =>
        change neronTateHeight82 ((n : ℤ) • P) = ((n : ℤ) : ℝ) ^ 2 * neronTateHeight82 P
        rw [natCast_zsmul, (hnat_pair n P).1]; push_cast; rfl
    | negSucc n =>
        rw [negSucc_zsmul, hneg, (hnat_pair (n + 1) P).1]; push_cast; ring
  have hsymm : ∀ P Q, neronTatePairing82 P Q = neronTatePairing82 Q P := fun P Q => by
    dsimp [neronTatePairing82]; rw [add_comm P Q]; ring
  have hsub_form : ∀ P Q, neronTatePairing82 P Q =
      (neronTateHeight82 P + neronTateHeight82 Q - neronTateHeight82 (P - Q)) / 2 := fun P Q => by
    have hpar := neronTateHeight82_parallelogram P Q
    dsimp [neronTatePairing82]; linarith
  have hadd_pair : ∀ P P' Q,
      neronTatePairing82 (P + P') Q = neronTatePairing82 P Q + neronTatePairing82 P' Q := by
    intro P P' Q
    have hp1 := neronTateHeight82_parallelogram (P + Q) P'
    have hp2 := neronTateHeight82_parallelogram (P + P') Q
    have hp3 := neronTateHeight82_parallelogram P (P' - Q)
    have hp4 := neronTateHeight82_parallelogram P' Q
    have hp5 := neronTateHeight82_parallelogram P P'
    have e1 : (P + Q) + P' = (P + P') + Q := by abel
    have e2 : (P + Q) - P' = P - (P' - Q) := by abel
    have e3 : (P + P') - Q = P + (P' - Q) := by abel
    have e4 : neronTateHeight82 (P - (P' - Q)) = neronTateHeight82 ((P' - Q) - P) := by
      rw [← hneg (P - (P' - Q))]; congr 1; abel
    rw [e1, e2] at hp1
    rw [e3] at hp2
    dsimp [neronTatePairing82]
    linarith
  have hsmul_l : ∀ (m : ℤ) (X Y : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point),
      neronTatePairing82 (m • X) Y = (m : ℝ) * neronTatePairing82 X Y := by
    have hnat_l : ∀ (n : ℕ) (X Y : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point),
        neronTatePairing82 (n • X) Y = (n : ℝ) * neronTatePairing82 X Y := by
      intro n X Y
      induction n with
      | zero => dsimp [neronTatePairing82]; rw [zero_nsmul, zero_add, hzero]; simp
      | succ n ih => rw [succ_nsmul, hadd_pair, ih]; push_cast; ring
    intro m X Y
    cases m with
    | ofNat n =>
        change neronTatePairing82 ((n : ℤ) • X) Y = ((n : ℤ) : ℝ) * _
        rw [natCast_zsmul, hnat_l]; push_cast; rfl
    | negSucc n =>
        rw [negSucc_zsmul]
        have h0 : neronTatePairing82 (((n + 1) • X) + -((n + 1) • X)) Y = 0 := by
          rw [add_neg_cancel]; dsimp [neronTatePairing82]; rw [zero_add, hzero]; ring
        rw [hadd_pair, hnat_l] at h0
        push_cast at h0 ⊢; linarith
  refine ⟨hzpow, fun P Q => ⟨hsymm P Q, hsub_form P Q⟩, hadd_pair, fun a c => ?_⟩
  dsimp [lem82MordellWeilHom]
  have hkill_T : neronTateHeight82
      (a.val • lem82T0 + c 0 • lem82Q1 + c 1 • lem82Q2 + c 2 • lem82Q3) =
      neronTateHeight82 ((c 0 • lem82Q1 + c 1 • lem82Q2) + c 2 • lem82Q3) := by
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · simp [add_assoc]
    · have h1v : (1 : ZMod 2).val = 1 := rfl
      rw [h1v, one_nsmul,
        show lem82T0 + c 0 • lem82Q1 + c 1 • lem82Q2 + c 2 • lem82Q3 =
          ((c 0 • lem82Q1 + c 1 • lem82Q2) + c 2 • lem82Q3) + lem82T0 by abel,
        hT_inv]
  rw [hkill_T]
  have hexp : ∀ X Y : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point,
      neronTateHeight82 (X + Y) =
        neronTateHeight82 X + neronTateHeight82 Y + 2 * neronTatePairing82 X Y := fun X Y => by
    dsimp [neronTatePairing82]; ring
  rw [hexp, hexp, hadd_pair, hzpow, hzpow, hzpow,
    hsmul_l, hsymm lem82Q1 (c 1 • lem82Q2), hsmul_l, hsymm lem82Q2 lem82Q1,
    hsmul_l, hsymm lem82Q1 (c 2 • lem82Q3), hsmul_l, hsymm lem82Q3 lem82Q1,
    hsmul_l, hsymm lem82Q2 (c 2 • lem82Q3), hsmul_l, hsymm lem82Q3 lem82Q2]
  ring

/-!
## 4. `[4] P` Certified `3 × 3` Regulator Enclosure (`19 / 2 < Reg_NT < 107 / 10`), Strict Non-Torsion Height Gap (`P ∉ {0, T₀} ⟹ 1 < ĥ(P)`), & Two-Component Real Néron Period Integral Bridge
-/

/-- **Sharp `n = 2` (`[4] P`) Telescoping Enclosure for Non-Torsion Points on `E₈₂`**:
For every `P ∈ E₈₂(ℚ)` with `∀ k : ℕ, (2 ^ k) • P ≠ 0`,
`neronTateSeq82 P 2 - Real.log 2 / 24 ≤ neronTateHeight82 P ≤ neronTateSeq82 P 2 + Real.log 2 / 96`. -/
lemma neronTateHeight82_enclosure_at_two
    (P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point)
    (hnt : ∀ k : ℕ, (2 ^ k) • P ≠ 0) :
    neronTateSeq82 P 2 - Real.log 2 / 24 ≤ neronTateHeight82 P ∧
    neronTateHeight82 P ≤ neronTateSeq82 P 2 + Real.log 2 / 96 := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      -(Real.log 2 / (2 * (4 : ℝ) ^ k)) ≤ neronTateSeq82 P (k + 1) - neronTateSeq82 P k ∧
      neronTateSeq82 P (k + 1) - neronTateSeq82 P k ≤ Real.log 2 / (8 * (4 : ℝ) ^ k) := by
    intro k hk
    let Q := (2 ^ k) • P
    have h2Q_ne : Q + Q ≠ 0 := by
      dsimp [Q]; rw [← two_nsmul, ← mul_nsmul', ← pow_succ']; exact hnt (k + 1)
    have hQ_snd0 : (kummerAlpha82 Q).2 = 0 := by
      dsimp [Q]
      rw [show k = (k - 1) + 1 by omega, pow_succ', mul_nsmul', two_nsmul, map_add]
      exact zmod2_add_self _
    rcases quadHeight82_duplication_sandwich Q h2Q_ne with
      ⟨hQ82, h2Q82, hupper, _, hlower_unram⟩
    have hlow16 := hlower_unram hQ_snd0
    have hQ_next : (2 ^ (k + 1)) • P = Q + Q := by rw [pow_succ', mul_nsmul', two_nsmul]
    have hmax1 : max 1 (quadHeight82 Q) = quadHeight82 Q := max_eq_right (by omega)
    have hmax2 : max 1 (quadHeight82 (Q + Q)) = quadHeight82 (Q + Q) := max_eq_right (by omega)
    have hQ_pos : (0 : ℝ) < (quadHeight82 Q : ℝ) := by exact_mod_cast (by omega : 0 < quadHeight82 Q)
    have h2Q_pos : (0 : ℝ) < (quadHeight82 (Q + Q) : ℝ) := by
      exact_mod_cast (by omega : 0 < quadHeight82 (Q + Q))
    have hdiff_eq :
        neronTateSeq82 P (k + 1) - neronTateSeq82 P k =
          (Real.log (quadHeight82 (Q + Q) : ℝ) - Real.log ((quadHeight82 Q : ℝ) ^ 4)) /
            (8 * (4 : ℝ) ^ k) := by
      dsimp [neronTateSeq82]
      change Real.log ((max 1 (quadHeight82 ((2 ^ (k + 1)) • P)) : ℕ) : ℝ) /
          (2 * (4 : ℝ) ^ (k + 1)) -
        Real.log ((max 1 (quadHeight82 Q) : ℕ) : ℝ) / (2 * (4 : ℝ) ^ k) = _
      rw [hQ_next, hmax1, hmax2, pow_succ, Real.log_pow]
      have h4 : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      field_simp [h4]; norm_num; ring
    rw [hdiff_eq]
    have hden_pos : (0 : ℝ) < 8 * (4 : ℝ) ^ k := by positivity
    refine ⟨?_, ?_⟩
    · have hle_r : (quadHeight82 Q : ℝ) ^ 4 ≤ (16 : ℝ) * (quadHeight82 (Q + Q) : ℝ) := by
        exact_mod_cast hlow16
      have hlog_le := Real.log_le_log (pow_pos hQ_pos 4) hle_r
      rw [Real.log_pow, Real.log_mul (by norm_num) h2Q_pos.ne',
        show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow] at hlog_le
      have hnum : -(4 * Real.log 2) ≤
          Real.log (quadHeight82 (Q + Q) : ℝ) - Real.log ((quadHeight82 Q : ℝ) ^ 4) := by
        rw [Real.log_pow]
        push_cast at hlog_le ⊢
        linarith
      have hdiv := div_le_div_of_nonneg_right hnum hden_pos.le
      have hlhs : -(4 * Real.log 2) / (8 * (4 : ℝ) ^ k) = -(Real.log 2 / (2 * (4 : ℝ) ^ k)) := by
        have h4 : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        field_simp [h4]; ring
      linarith
    · have hle_r : (quadHeight82 (Q + Q) : ℝ) ≤ (2 : ℝ) * (quadHeight82 Q : ℝ) ^ 4 := by
        exact_mod_cast hupper
      have hlog_le := Real.log_le_log h2Q_pos hle_r
      rw [Real.log_mul (by norm_num) (pow_pos hQ_pos 4).ne'] at hlog_le
      exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  have htele : ∀ m : ℕ,
      neronTateSeq82 P 2 - (Real.log 2 / 24) * (1 - (1 / 4 : ℝ) ^ m) ≤
        neronTateSeq82 P (m + 2) ∧
      neronTateSeq82 P (m + 2) ≤
        neronTateSeq82 P 2 + (Real.log 2 / 96) * (1 - (1 / 4 : ℝ) ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rcases hstep (m + 2) (by omega) with ⟨hlo, hhi⟩
        have hpow_eq : (1 / 4 : ℝ) ^ m = ((4 : ℝ) ^ m)⁻¹ := by rw [one_div, inv_pow]
        have h4m_ne : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        have h1 : Real.log 2 / (2 * (4 : ℝ) ^ (m + 2)) =
            (Real.log 2 / 24) * ((1 / 4 : ℝ) ^ m - (1 / 4 : ℝ) ^ (m + 1)) := by
          rw [pow_add, pow_succ (1 / 4 : ℝ), hpow_eq]
          field_simp [h4m_ne]; ring
        have h2 : Real.log 2 / (8 * (4 : ℝ) ^ (m + 2)) =
            (Real.log 2 / 96) * ((1 / 4 : ℝ) ^ m - (1 / 4 : ℝ) ^ (m + 1)) := by
          rw [pow_add, pow_succ (1 / 4 : ℝ), hpow_eq]
          field_simp [h4m_ne]; ring
        refine ⟨by linarith [ih.1], by linarith [ih.2]⟩
  have ht_seq : Tendsto (fun m : ℕ => neronTateSeq82 P (m + 2)) atTop (𝓝 (neronTateHeight82 P)) :=
    (neronTateSeq82_tendsto P).comp (tendsto_add_atTop_nat 2)
  have ht_pow : Tendsto (fun m : ℕ => (1 / 4 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht_lo : Tendsto (fun m : ℕ => neronTateSeq82 P 2 - (Real.log 2 / 24) * (1 - (1 / 4 : ℝ) ^ m))
      atTop (𝓝 (neronTateSeq82 P 2 - Real.log 2 / 24)) := by
    rw [show neronTateSeq82 P 2 - Real.log 2 / 24 =
      neronTateSeq82 P 2 - (Real.log 2 / 24) * ((1 : ℝ) - 0) by ring]
    exact tendsto_const_nhds.sub ((tendsto_const_nhds.sub ht_pow).const_mul (Real.log 2 / 24))
  have ht_hi : Tendsto (fun m : ℕ => neronTateSeq82 P 2 + (Real.log 2 / 96) * (1 - (1 / 4 : ℝ) ^ m))
      atTop (𝓝 (neronTateSeq82 P 2 + Real.log 2 / 96)) := by
    rw [show neronTateSeq82 P 2 + Real.log 2 / 96 =
      neronTateSeq82 P 2 + (Real.log 2 / 96) * ((1 : ℝ) - 0) by ring]
    exact tendsto_const_nhds.add ((tendsto_const_nhds.sub ht_pow).const_mul (Real.log 2 / 96))
  exact ⟨le_of_tendsto_of_tendsto ht_lo ht_seq (Eventually.of_forall fun m => (htele m).1),
    le_of_tendsto_of_tendsto ht_seq ht_hi (Eventually.of_forall fun m => (htele m).2)⟩

/-- Helper certifying `neronTateSeq82 P 2 = Real.log (S₄ : ℝ) / 32` and `m * ln 2 / 256 < a₂ < (m + 1) * ln 2 / 256`
from two explicit affine doubling steps! -/
private lemma lem82_fourMul_height_enclosure {x₁ y₁ x₂ y₂ x₄ : ℚ} {S₄ m : ℕ}
    (hP₁ : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular x₁ y₁)
    (hP₂ : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Nonsingular x₂ y₂)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hx₂ : ((3 * x₁ ^ 2 - 82) / (2 * y₁)) ^ 2 - 2 * x₁ = x₂)
    (hy₂_eq : -(((3 * x₁ ^ 2 - 82) / (2 * y₁)) * (x₂ - x₁) + y₁) = y₂)
    (hx₄ : ((3 * x₂ ^ 2 - 82) / (2 * y₂)) ^ 2 - 2 * x₂ = x₄)
    (hS₄ : x₄.num.natAbs ^ 2 + 82 * x₄.den ^ 2 = S₄)
    (hS₄_ge1 : 1 ≤ S₄)
    (hlo_pow : 2 ^ m < S₄ ^ 8)
    (hhi_pow : S₄ ^ 8 < 2 ^ (m + 1))
    (hnt : ∀ k : ℕ, (2 ^ k) • (WeierstrassCurve.Affine.Point.some hP₁ :
      (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point) ≠ 0) :
    ((m : ℝ) / 256 - 1 / 24) * Real.log 2 <
      neronTateHeight82 (.some hP₁) ∧
    neronTateHeight82 (.some hP₁) <
      (((m + 1 : ℕ) : ℝ) / 256 + 1 / 96) * Real.log 2 := by
  let W := (lemniscaticTwistCurve (82 : ℚ)).toAffine
  let P₁ : W.Point := .some hP₁
  let P₂ : W.Point := .some hP₂
  have hy₁_ne : y₁ ≠ W.negY x₁ y₁ := by
    dsimp [W, lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]; intro h; apply hy₁; linarith
  have hy₂_ne : y₂ ≠ W.negY x₂ y₂ := by
    dsimp [W, lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]; intro h; apply hy₂; linarith
  have h2P₁ : P₁ + P₁ = P₂ := by
    dsimp [P₁, P₂]
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy₁_ne,
      WeierstrassCurve.Affine.Point.some.injEq]
    have hsl : W.slope x₁ x₁ y₁ y₁ = (3 * x₁ ^ 2 - 82) / (2 * y₁) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy₁_ne]
      dsimp [W, lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]; ring
    refine ⟨?_, ?_⟩
    · rw [hsl]; dsimp [W, lemniscaticTwistCurve, WeierstrassCurve.Affine.addX]
      linear_combination hx₂
    · rw [hsl]
      dsimp [W, lemniscaticTwistCurve, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.addX]
      rw [show ((3 * x₁ ^ 2 - 82) / (2 * y₁)) ^ 2 + 0 * ((3 * x₁ ^ 2 - 82) / (2 * y₁)) -
        0 - x₁ - x₁ = x₂ by linear_combination hx₂]
      linear_combination hy₂_eq
  have hS_4P₁ : quadHeight82 ((2 ^ 2) • P₁) = S₄ := by
    have h4eq : (2 ^ 2) • P₁ = P₂ + P₂ := by
      rw [show (2 ^ 2 : ℕ) = 2 * 2 by decide, mul_nsmul', two_nsmul P₁, h2P₁, two_nsmul P₂]
    rw [h4eq]
    dsimp [P₂]
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy₂_ne]
    change (W.addX x₂ x₂ (W.slope x₂ x₂ y₂ y₂)).num.natAbs ^ 2 +
      82 * (W.addX x₂ x₂ (W.slope x₂ x₂ y₂ y₂)).den ^ 2 = S₄
    have hsl2 : W.addX x₂ x₂ (W.slope x₂ x₂ y₂ y₂) = x₄ := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy₂_ne]
      dsimp [W, lemniscaticTwistCurve, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.negY]
      linear_combination hx₄
    rw [hsl2, hS₄]
  have ha2_eq : neronTateSeq82 P₁ 2 = Real.log ((S₄ : ℝ) ^ 8) / 256 := by
    unfold neronTateSeq82
    rw [hS_4P₁, max_eq_right hS₄_ge1, Real.log_pow]
    norm_num; ring
  have hS4_pos : (0 : ℝ) < (S₄ : ℝ) := by exact_mod_cast (by omega : 0 < S₄)
  have hlog_lo : (m : ℝ) * Real.log 2 < Real.log ((S₄ : ℝ) ^ 8) := by
    have hlt_r : ((2 : ℝ) ^ m) < (S₄ : ℝ) ^ 8 := by exact_mod_cast hlo_pow
    have hlog := Real.log_lt_log (pow_pos two_pos m) hlt_r
    rwa [Real.log_pow 2 m] at hlog
  have hlog_hi : Real.log ((S₄ : ℝ) ^ 8) < ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
    have hlt_r : (S₄ : ℝ) ^ 8 < (2 : ℝ) ^ (m + 1) := by exact_mod_cast hhi_pow
    have hlog := Real.log_lt_log (pow_pos hS4_pos 8) hlt_r
    rwa [Real.log_pow 2 (m + 1)] at hlog
  rcases neronTateHeight82_enclosure_at_two P₁ hnt with ⟨he_lo, he_hi⟩
  rw [ha2_eq] at he_lo he_hi
  exact ⟨by linarith, by linarith⟩

set_option exponentiation.threshold 2048 in
private lemma lem82_six_fourMul_enclosures :
    ((2461 / 768 : ℝ) * Real.log 2 < neronTateHeight82 lem82Q1 ∧
      neronTateHeight82 lem82Q1 < (313 / 96 : ℝ) * Real.log 2) ∧
    ((37 / 12 : ℝ) * Real.log 2 < neronTateHeight82 lem82Q2 ∧
      neronTateHeight82 lem82Q2 < (2411 / 768 : ℝ) * Real.log 2) ∧
    ((697 / 192 : ℝ) * Real.log 2 < neronTateHeight82 lem82Q3 ∧
      neronTateHeight82 lem82Q3 < (2831 / 768 : ℝ) * Real.log 2) ∧
    ((3001 / 768 : ℝ) * Real.log 2 < neronTateHeight82 lem82G4 ∧
      neronTateHeight82 lem82G4 < (761 / 192 : ℝ) * Real.log 2) ∧
    ((4579 / 768 : ℝ) * Real.log 2 < neronTateHeight82 lem82G5 ∧
      neronTateHeight82 lem82G5 < (2311 / 384 : ℝ) * Real.log 2) ∧
    ((1177 / 192 : ℝ) * Real.log 2 < neronTateHeight82 lem82G6 ∧
      neronTateHeight82 lem82G6 < (4751 / 768 : ℝ) * Real.log 2) := by
  have hd82 : (82 : ℚ) ≠ 0 := by norm_num
  rcases lem82_coset_generators_eq_and_mem with ⟨hG4_eq, hG5_eq, hG6_eq, _, _, _, _, _⟩
  have hnt_of_combo : ∀ {P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point}
      (a b c : ℤ), (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      P = a • lem82Q1 + b • lem82Q2 + c • lem82Q3 →
      ∀ k : ℕ, (2 ^ k) • P ≠ 0 := by
    intro P a b c hne hP k h0
    have hz : (((2 ^ k : ℕ) : ℤ) * a) • lem82Q1 +
        (((2 ^ k : ℕ) : ℤ) * b) • lem82Q2 +
        (((2 ^ k : ℕ) : ℤ) * c) • lem82Q3 = 0 := by
      rw [hP, nsmul_add, nsmul_add, ← natCast_zsmul, ← natCast_zsmul, ← natCast_zsmul,
        ← mul_zsmul, ← mul_zsmul, ← mul_zsmul] at h0
      exact h0
    have hli := Fintype.linearIndependent_iff.mp
      weakMordellWeil82_equiv_and_rational_rank_three.2.2.2.1
      ![((2 ^ k : ℕ) : ℤ) * a, ((2 ^ k : ℕ) : ℤ) * b, ((2 ^ k : ℕ) : ℤ) * c]
      (by simpa [Fin.sum_univ_three, add_assoc] using hz)
    have h2k_ne : ((2 ^ k : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k (by decide))
    have ha0 : a = 0 := (mul_eq_zero.mp (by simpa using hli 0)).resolve_left h2k_ne
    have hb0 : b = 0 := (mul_eq_zero.mp (by simpa using hli 1)).resolve_left h2k_ne
    have hc0 : c = 0 := (mul_eq_zero.mp (by simpa using hli 2)).resolve_left h2k_ne
    rcases hne with h | h | h
    · exact h ha0
    · exact h hb0
    · exact h hc0
  have hS1 : (3143435938720609 / 346860974633616 : ℚ).num.natAbs ^ 2 +
      82 * (3143435938720609 / 346860974633616 : ℚ).den ^ 2 =
      19746817430190440481057614638273 := by
    rw [rat_quadHeight82_of_bezout 3143435938720609 346860974633616 (by norm_num) (by norm_num)
      (-40300850041391) 365227424373445 (by norm_num)]
    norm_num
  have hS2 : (905925300579649 / 81949277077056 : ℚ).num.natAbs ^ 2 +
      82 * (905925300579649 / 81949277077056 : ℚ).den ^ 2 =
      1371386739333399259378246388353 := by
    rw [rat_quadHeight82_of_bezout 905925300579649 81949277077056 (by norm_num) (by norm_num)
      4684402573057 (-51784700980857) (by norm_num)]
    norm_num
  have hS3 : (498461462921189089 / 2700366629362704 : ℚ).num.natAbs ^ 2 +
      82 * (498461462921189089 / 2700366629362704 : ℚ).den ^ 2 =
      249061772372035971689498350960362433 := by
    rw [rat_quadHeight82_of_bezout 498461462921189089 2700366629362704 (by norm_num) (by norm_num)
      455701516373665 (-84118075685385496) (by norm_num)]
    norm_num
  have hS4 : (10589232106871261089 / 102141534183275664 : ℚ).num.natAbs ^ 2 +
      82 * (10589232106871261089 / 102141534183275664 : ℚ).den ^ 2 =
      112987333839628855248604006676406019393 := by
    rw [rat_quadHeight82_of_bezout 10589232106871261089 102141534183275664 (by norm_num) (by norm_num)
      (-9024145463916239) 935552531569718523 (by norm_num)]
    norm_num
  have hS5 : (62418283615042397828412315649 / 6134365824198540431250775104 : ℚ).num.natAbs ^ 2 +
      82 * (62418283615042397828412315649 / 6134365824198540431250775104 : ℚ).den ^ 2 =
      6981738542785663403945338270009179544527348544602879578113 := by
    rw [rat_quadHeight82_of_bezout 62418283615042397828412315649 6134365824198540431250775104
      (by norm_num) (by norm_num)
      (-2002121242906633671104718719) 20371946367866762232331196958 (by norm_num)]
    norm_num
  have hS6 : (386292740870576310917948047009 / 41910385965225691971012785424 : ℚ).num.natAbs ^ 2 +
      82 * (386292740870576310917948047009 / 41910385965225691971012785424 : ℚ).den ^ 2 =
      293253478693145523634282400835417359948511135427392756347713 := by
    rw [rat_quadHeight82_of_bezout 386292740870576310917948047009 41910385965225691971012785424
      (by norm_num) (by norm_num)
      (-7631035384272721738344251279) 70336111357145477562090667263 (by norm_num)]
    norm_num
  have hQ1_enc := lem82_fourMul_height_enclosure
    (hP₁ := (lemniscaticTwist_nonsingular_iff hd82 (-1) 9).mpr (by norm_num))
    (hP₂ := (lemniscaticTwist_nonsingular_iff hd82 (6889 / 324) (517339 / 5832)).mpr (by norm_num))
    (x₄ := 3143435938720609 / 346860974633616)
    (S₄ := 19746817430190440481057614638273) (m := 831)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hS1 (by norm_num) (by norm_num) (by norm_num)
    (hnt_of_combo 1 0 0 (Or.inl one_ne_zero) (by simp; rfl))
  have hQ2_enc := lem82_fourMul_height_enclosure
    (hP₁ := (lemniscaticTwist_nonsingular_iff hd82 (-8) 12).mpr (by norm_num))
    (hP₂ := (lemniscaticTwist_nonsingular_iff hd82 (5329 / 144) (-377191 / 1728)).mpr (by norm_num))
    (x₄ := 905925300579649 / 81949277077056)
    (S₄ := 1371386739333399259378246388353) (m := 800)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hS2 (by norm_num) (by norm_num) (by norm_num)
    (hnt_of_combo 0 1 0 (Or.inr (Or.inl one_ne_zero)) (by simp; rfl))
  have hQ3_enc := lem82_fourMul_height_enclosure
    (hP₁ := (lemniscaticTwist_nonsingular_iff hd82 (-9) 3).mpr (by norm_num))
    (hP₂ := (lemniscaticTwist_nonsingular_iff hd82 (26569 / 36) (-4330421 / 216)).mpr (by norm_num))
    (x₄ := 498461462921189089 / 2700366629362704)
    (S₄ := 249061772372035971689498350960362433) (m := 940)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hS3 (by norm_num) (by norm_num) (by norm_num)
    (hnt_of_combo 0 0 1 (Or.inr (Or.inr one_ne_zero)) (by simp; rfl))
  have hG4_enc := lem82_fourMul_height_enclosure
    (hP₁ := (lemniscaticTwist_nonsingular_iff hd82 18 66).mpr (by norm_num))
    (hP₂ := (lemniscaticTwist_nonsingular_iff hd82 (41209 / 4356) (-2421181 / 287496)).mpr (by norm_num))
    (x₄ := 10589232106871261089 / 102141534183275664)
    (S₄ := 112987333839628855248604006676406019393) (m := 1011)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hS4 (by norm_num) (by norm_num) (by norm_num)
    (hnt_of_combo (-1) 1 0 (Or.inl (by decide)) (by
      change lem82G4 = _; rw [← hG4_eq]; simp; abel))
  have hG5_enc := lem82_fourMul_height_enclosure
    (hP₁ := (lemniscaticTwist_nonsingular_iff hd82 (49 / 4) (-231 / 8)).mpr (by norm_num))
    (hP₂ := (lemniscaticTwist_nonsingular_iff hd82 (13786369 / 853776) (42382138751 / 788889024)).mpr
      (by norm_num))
    (x₄ := 62418283615042397828412315649 / 6134365824198540431250775104)
    (S₄ := 6981738542785663403945338270009179544527348544602879578113) (m := 1537)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hS5 (by norm_num) (by norm_num) (by norm_num)
    (hnt_of_combo 1 0 (-1) (Or.inl one_ne_zero) (by
      change lem82G5 = _; rw [← hG5_eq]; simp; abel))
  have hG6_enc := lem82_fourMul_height_enclosure
    (hP₁ := (lemniscaticTwist_nonsingular_iff hd82 98 (-966)).mpr (by norm_num))
    (hP₂ := (lemniscaticTwist_nonsingular_iff hd82 (23454649 / 933156) (-105962868899 / 901428696)).mpr
      (by norm_num))
    (x₄ := 386292740870576310917948047009 / 41910385965225691971012785424)
    (S₄ := 293253478693145523634282400835417359948511135427392756347713) (m := 1580)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hS6 (by norm_num) (by norm_num) (by norm_num)
    (hnt_of_combo 0 1 1 (Or.inr (Or.inl one_ne_zero)) (by
      change lem82G6 = _; rw [← hG6_eq]; simp))
  change _ < neronTateHeight82 lem82Q1 ∧ neronTateHeight82 lem82Q1 < _ at hQ1_enc
  change _ < neronTateHeight82 lem82Q2 ∧ neronTateHeight82 lem82Q2 < _ at hQ2_enc
  change _ < neronTateHeight82 lem82Q3 ∧ neronTateHeight82 lem82Q3 < _ at hQ3_enc
  change _ < neronTateHeight82 lem82G4 ∧ neronTateHeight82 lem82G4 < _ at hG4_enc
  change _ < neronTateHeight82 lem82G5 ∧ neronTateHeight82 lem82G5 < _ at hG5_enc
  change _ < neronTateHeight82 lem82G6 ∧ neronTateHeight82 lem82G6 < _ at hG6_enc
  push_cast at hQ1_enc hQ2_enc hQ3_enc hG4_enc hG5_enc hG6_enc
  norm_num at hQ1_enc hQ2_enc hQ3_enc hG4_enc hG5_enc hG6_enc
  exact ⟨hQ1_enc, hQ2_enc, hQ3_enc, hG4_enc, hG5_enc, hG6_enc⟩

private lemma lem82_regulator3_box_of_gram_bounds
    {b00 b11 b22 b01 b02 b12 : ℝ}
    (hQ1_lo : (2461 / 768 : ℝ) * Real.log 2 < b00) (hQ1_hi : b00 < (313 / 96 : ℝ) * Real.log 2)
    (hQ2_lo : (37 / 12 : ℝ) * Real.log 2 < b11) (hQ2_hi : b11 < (2411 / 768 : ℝ) * Real.log 2)
    (hQ3_lo : (697 / 192 : ℝ) * Real.log 2 < b22) (hQ3_hi : b22 < (2831 / 768 : ℝ) * Real.log 2)
    (hb01_lo : (595 / 512 : ℝ) * Real.log 2 < b01) (hb01_hi : b01 < (319 / 256 : ℝ) * Real.log 2)
    (hb02_lo : (209 / 512 : ℝ) * Real.log 2 < b02) (hb02_hi : b02 < (63 / 128 : ℝ) * Real.log 2)
    (hb12_lo : -(89 / 256 : ℝ) * Real.log 2 < b12) (hb12_hi : b12 < -(135 / 512 : ℝ) * Real.log 2) :
    (19 / 2 : ℝ) <
      b00 * b11 * b22 + 2 * b01 * b02 * b12 - b00 * b12 ^ 2 - b11 * b02 ^ 2 - b22 * b01 ^ 2 ∧
    b00 * b11 * b22 + 2 * b01 * b02 * b12 - b00 * b12 ^ 2 - b11 * b02 ^ 2 - b22 * b01 ^ 2 <
      (107 / 10 : ℝ) := by
  have hln2_lo : (693147 / 1000000 : ℝ) < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have hln2_hi : Real.log 2 < (693148 / 1000000 : ℝ) :=
    lt_trans Real.log_two_lt_d9 (by norm_num)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb01_pos : 0 < b01 := by nlinarith only [hb01_lo, hln2_pos]
  have hb02_pos : 0 < b02 := by nlinarith only [hb02_lo, hln2_pos]
  have hnb12_pos : 0 < -b12 := by nlinarith only [hb12_hi, hln2_pos]
  have hnb12_lo : (135 / 512 : ℝ) * Real.log 2 < -b12 := by linarith only [hb12_hi]
  have hnb12_hi : -b12 < (89 / 256 : ℝ) * Real.log 2 := by linarith only [hb12_lo]
  have hb00_pos : 0 < b00 := by nlinarith only [hQ1_lo, hln2_pos]
  have hb11_pos : 0 < b11 := by nlinarith only [hQ2_lo, hln2_pos]
  have hb22_pos : 0 < b22 := by nlinarith only [hQ3_lo, hln2_pos]
  have hmain_lo :
      ((2461 / 768 : ℝ) * (37 / 12 : ℝ) * (697 / 192 : ℝ)) * Real.log 2 ^ 3 < b00 * b11 * b22 := by
    have h12 : ((2461 / 768 : ℝ) * Real.log 2) * ((37 / 12 : ℝ) * Real.log 2) < b00 * b11 :=
      mul_lt_mul'' hQ1_lo hQ2_lo (by positivity) (by positivity)
    have h123 : (((2461 / 768 : ℝ) * Real.log 2) * ((37 / 12 : ℝ) * Real.log 2)) *
        ((697 / 192 : ℝ) * Real.log 2) < (b00 * b11) * b22 :=
      mul_lt_mul'' h12 hQ3_lo (by positivity) (by positivity)
    have heq : (((2461 / 768 : ℝ) * Real.log 2) * ((37 / 12 : ℝ) * Real.log 2)) *
        ((697 / 192 : ℝ) * Real.log 2) =
        ((2461 / 768 : ℝ) * (37 / 12 : ℝ) * (697 / 192 : ℝ)) * Real.log 2 ^ 3 := by ring
    linarith only [h123, heq]
  have hmain_hi :
      b00 * b11 * b22 < ((313 / 96 : ℝ) * (2411 / 768 : ℝ) * (2831 / 768 : ℝ)) * Real.log 2 ^ 3 := by
    have h12 : b00 * b11 < ((313 / 96 : ℝ) * Real.log 2) * ((2411 / 768 : ℝ) * Real.log 2) :=
      mul_lt_mul'' hQ1_hi hQ2_hi hb00_pos.le hb11_pos.le
    have h123 : (b00 * b11) * b22 <
        (((313 / 96 : ℝ) * Real.log 2) * ((2411 / 768 : ℝ) * Real.log 2)) *
          ((2831 / 768 : ℝ) * Real.log 2) :=
      mul_lt_mul'' h12 hQ3_hi (mul_pos hb00_pos hb11_pos).le hb22_pos.le
    have heq : (((313 / 96 : ℝ) * Real.log 2) * ((2411 / 768 : ℝ) * Real.log 2)) *
        ((2831 / 768 : ℝ) * Real.log 2) =
        ((313 / 96 : ℝ) * (2411 / 768 : ℝ) * (2831 / 768 : ℝ)) * Real.log 2 ^ 3 := by ring
    linarith only [h123, heq]
  have hcross_hi :
      2 * b01 * b02 * (-b12) < (2 * (319 / 256 : ℝ) * (63 / 128 : ℝ) * (89 / 256 : ℝ)) * Real.log 2 ^ 3 := by
    have h1 : b01 * b02 < ((319 / 256 : ℝ) * Real.log 2) * ((63 / 128 : ℝ) * Real.log 2) :=
      mul_lt_mul'' hb01_hi hb02_hi hb01_pos.le hb02_pos.le
    have h2 : (b01 * b02) * (-b12) <
        (((319 / 256 : ℝ) * Real.log 2) * ((63 / 128 : ℝ) * Real.log 2)) *
          ((89 / 256 : ℝ) * Real.log 2) :=
      mul_lt_mul'' h1 hnb12_hi (mul_pos hb01_pos hb02_pos).le hnb12_pos.le
    have heq1 : 2 * ((((319 / 256 : ℝ) * Real.log 2) * ((63 / 128 : ℝ) * Real.log 2)) *
        ((89 / 256 : ℝ) * Real.log 2)) =
        (2 * (319 / 256 : ℝ) * (63 / 128 : ℝ) * (89 / 256 : ℝ)) * Real.log 2 ^ 3 := by ring
    have heq2 : 2 * b01 * b02 * (-b12) = 2 * ((b01 * b02) * (-b12)) := by ring
    linarith only [h2, heq1, heq2]
  have hcross_lo :
      (2 * (595 / 512 : ℝ) * (209 / 512 : ℝ) * (135 / 512 : ℝ)) * Real.log 2 ^ 3 <
        2 * b01 * b02 * (-b12) := by
    have h1 : ((595 / 512 : ℝ) * Real.log 2) * ((209 / 512 : ℝ) * Real.log 2) < b01 * b02 :=
      mul_lt_mul'' hb01_lo hb02_lo (by positivity) (by positivity)
    have h2 : (((595 / 512 : ℝ) * Real.log 2) * ((209 / 512 : ℝ) * Real.log 2)) *
        ((135 / 512 : ℝ) * Real.log 2) < (b01 * b02) * (-b12) :=
      mul_lt_mul'' h1 hnb12_lo (by positivity) (by positivity)
    have heq1 : 2 * ((((595 / 512 : ℝ) * Real.log 2) * ((209 / 512 : ℝ) * Real.log 2)) *
        ((135 / 512 : ℝ) * Real.log 2)) =
        (2 * (595 / 512 : ℝ) * (209 / 512 : ℝ) * (135 / 512 : ℝ)) * Real.log 2 ^ 3 := by ring
    have heq2 : 2 * b01 * b02 * (-b12) = 2 * ((b01 * b02) * (-b12)) := by ring
    linarith only [h2, heq1, heq2]
  have ht1_hi : b00 * b12 ^ 2 < ((313 / 96 : ℝ) * (89 / 256 : ℝ) ^ 2) * Real.log 2 ^ 3 := by
    have hsq : (-b12) ^ 2 < ((89 / 256 : ℝ) * Real.log 2) ^ 2 :=
      pow_lt_pow_left₀ hnb12_hi hnb12_pos.le (by decide)
    rw [neg_sq] at hsq
    have hm := mul_lt_mul'' hQ1_hi hsq hb00_pos.le (sq_nonneg b12)
    have heq : ((313 / 96 : ℝ) * Real.log 2) * ((89 / 256 : ℝ) * Real.log 2) ^ 2 =
        ((313 / 96 : ℝ) * (89 / 256 : ℝ) ^ 2) * Real.log 2 ^ 3 := by ring
    linarith only [hm, heq]
  have ht1_lo : ((2461 / 768 : ℝ) * (135 / 512 : ℝ) ^ 2) * Real.log 2 ^ 3 < b00 * b12 ^ 2 := by
    have hsq : ((135 / 512 : ℝ) * Real.log 2) ^ 2 < (-b12) ^ 2 :=
      pow_lt_pow_left₀ hnb12_lo (by positivity) (by decide)
    rw [neg_sq] at hsq
    have hm := mul_lt_mul'' hQ1_lo hsq (by positivity) (by positivity)
    have heq : ((2461 / 768 : ℝ) * Real.log 2) * ((135 / 512 : ℝ) * Real.log 2) ^ 2 =
        ((2461 / 768 : ℝ) * (135 / 512 : ℝ) ^ 2) * Real.log 2 ^ 3 := by ring
    linarith only [hm, heq]
  have ht2_hi : b11 * b02 ^ 2 < ((2411 / 768 : ℝ) * (63 / 128 : ℝ) ^ 2) * Real.log 2 ^ 3 := by
    have hsq : b02 ^ 2 < ((63 / 128 : ℝ) * Real.log 2) ^ 2 :=
      pow_lt_pow_left₀ hb02_hi hb02_pos.le (by decide)
    have hm := mul_lt_mul'' hQ2_hi hsq hb11_pos.le (sq_nonneg b02)
    have heq : ((2411 / 768 : ℝ) * Real.log 2) * ((63 / 128 : ℝ) * Real.log 2) ^ 2 =
        ((2411 / 768 : ℝ) * (63 / 128 : ℝ) ^ 2) * Real.log 2 ^ 3 := by ring
    linarith only [hm, heq]
  have ht2_lo : ((37 / 12 : ℝ) * (209 / 512 : ℝ) ^ 2) * Real.log 2 ^ 3 < b11 * b02 ^ 2 := by
    have hsq : ((209 / 512 : ℝ) * Real.log 2) ^ 2 < b02 ^ 2 :=
      pow_lt_pow_left₀ hb02_lo (by positivity) (by decide)
    have hm := mul_lt_mul'' hQ2_lo hsq (by positivity) (by positivity)
    have heq : ((37 / 12 : ℝ) * Real.log 2) * ((209 / 512 : ℝ) * Real.log 2) ^ 2 =
        ((37 / 12 : ℝ) * (209 / 512 : ℝ) ^ 2) * Real.log 2 ^ 3 := by ring
    linarith only [hm, heq]
  have ht3_hi : b22 * b01 ^ 2 < ((2831 / 768 : ℝ) * (319 / 256 : ℝ) ^ 2) * Real.log 2 ^ 3 := by
    have hsq : b01 ^ 2 < ((319 / 256 : ℝ) * Real.log 2) ^ 2 :=
      pow_lt_pow_left₀ hb01_hi hb01_pos.le (by decide)
    have hm := mul_lt_mul'' hQ3_hi hsq hb22_pos.le (sq_nonneg b01)
    have heq : ((2831 / 768 : ℝ) * Real.log 2) * ((319 / 256 : ℝ) * Real.log 2) ^ 2 =
        ((2831 / 768 : ℝ) * (319 / 256 : ℝ) ^ 2) * Real.log 2 ^ 3 := by ring
    linarith only [hm, heq]
  have ht3_lo : ((697 / 192 : ℝ) * (595 / 512 : ℝ) ^ 2) * Real.log 2 ^ 3 < b22 * b01 ^ 2 := by
    have hsq : ((595 / 512 : ℝ) * Real.log 2) ^ 2 < b01 ^ 2 :=
      pow_lt_pow_left₀ hb01_lo (by positivity) (by decide)
    have hm := mul_lt_mul'' hQ3_lo hsq (by positivity) (by positivity)
    have heq : ((697 / 192 : ℝ) * Real.log 2) * ((595 / 512 : ℝ) * Real.log 2) ^ 2 =
        ((697 / 192 : ℝ) * (595 / 512 : ℝ) ^ 2) * Real.log 2 ^ 3 := by ring
    linarith only [hm, heq]
  have hln2_3_lo : (693147 / 1000000 : ℝ) ^ 3 < Real.log 2 ^ 3 :=
    pow_lt_pow_left₀ hln2_lo (by norm_num) (by decide)
  have hln2_3_hi : Real.log 2 ^ 3 < (693148 / 1000000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hln2_hi hln2_pos.le (by decide)
  have hdet_rewrite :
      b00 * b11 * b22 + 2 * b01 * b02 * b12 - b00 * b12 ^ 2 - b11 * b02 ^ 2 - b22 * b01 ^ 2 =
        b00 * b11 * b22 - (2 * b01 * b02 * (-b12)) - b00 * b12 ^ 2 - b11 * b02 ^ 2 - b22 * b01 ^ 2 := by
    ring
  rw [hdet_rewrite]
  let c_det_lo : ℝ :=
    (2461 / 768) * (37 / 12) * (697 / 192) -
      (2 * (319 / 256) * (63 / 128) * (89 / 256)) -
      (313 / 96) * (89 / 256) ^ 2 -
      (2411 / 768) * (63 / 128) ^ 2 -
      (2831 / 768) * (319 / 256) ^ 2
  let c_det_hi : ℝ :=
    (313 / 96) * (2411 / 768) * (2831 / 768) -
      (2 * (595 / 512) * (209 / 512) * (135 / 512)) -
      (2461 / 768) * (135 / 512) ^ 2 -
      (37 / 12) * (209 / 512) ^ 2 -
      (697 / 192) * (595 / 512) ^ 2
  have hdet_lo_c : c_det_lo * Real.log 2 ^ 3 <
      b00 * b11 * b22 - (2 * b01 * b02 * (-b12)) - b00 * b12 ^ 2 - b11 * b02 ^ 2 - b22 * b01 ^ 2 := by
    dsimp [c_det_lo]
    linarith only [hmain_lo, hcross_hi, ht1_hi, ht2_hi, ht3_hi]
  have hdet_hi_c :
      b00 * b11 * b22 - (2 * b01 * b02 * (-b12)) - b00 * b12 ^ 2 - b11 * b02 ^ 2 - b22 * b01 ^ 2 <
        c_det_hi * Real.log 2 ^ 3 := by
    dsimp [c_det_hi]
    linarith only [hmain_hi, hcross_lo, ht1_lo, ht2_lo, ht3_lo]
  have hc_lo_pos : 0 < c_det_lo := by dsimp [c_det_lo]; norm_num
  have hc_hi_pos : 0 < c_det_hi := by dsimp [c_det_hi]; norm_num
  refine ⟨?_, ?_⟩
  · have hnum : (19 / 2 : ℝ) < c_det_lo * (693147 / 1000000 : ℝ) ^ 3 := by
      dsimp [c_det_lo]; norm_num
    exact lt_trans hnum (lt_trans (mul_lt_mul_of_pos_left hln2_3_lo hc_lo_pos) hdet_lo_c)
  · have hnum : c_det_hi * (693148 / 1000000 : ℝ) ^ 3 < (107 / 10 : ℝ) := by
      dsimp [c_det_hi]; norm_num
    exact lt_trans hdet_hi_c (lt_trans (mul_lt_mul_of_pos_left hln2_3_hi hc_hi_pos) hnum)

/-- **Certified `3 × 3` Néron–Tate Regulator Enclosure (`19 / 2 < Reg_NT < 107 / 10`),
Strict Non-Torsion Height Gap (`P ∉ {0, T₀} ⟹ 1 < ĥ(P)`), & Faithfulness on `E₈₂`**:
1. For every `(a, c) : ZMod 2 × (Fin 3 → ℤ)`,
   `(c 0 : ℝ)² + (c 1 : ℝ)² + (c 2 : ℝ)² ≤ neronTateHeight82 (lem82MordellWeilHom (a, c))`,
   with strict inequality `(c 0 : ℝ)² + (c 1 : ℝ)² + (c 2 : ℝ)² < neronTateHeight82 (lem82MordellWeilHom (a, c))`
   whenever `c ≠ 0`!
2. **Strict Non-Torsion Height Discreteness Gap**:
   For every rational point `P ∈ E₈₂(ℚ)`, `P ≠ 0 → P ≠ lem82T0 → 1 < neronTateHeight82 P`, and
   `neronTateHeight82 P = 0 ↔ P = 0 ∨ P = lem82T0`.
3. **Certified `3 × 3` BSD Regulator Interval**:
   `19 / 2 < neronTateRegulator82 ∧ neronTateRegulator82 < 107 / 10` (`9.5 < 10.207744 < 10.7`). -/
theorem neronTateHeight82_heightGap_faithfulness_and_regulator_bounds :
    (∀ (a : ZMod 2) (c : Fin 3 → ℤ),
      (c 0 : ℝ) ^ 2 + (c 1 : ℝ) ^ 2 + (c 2 : ℝ) ^ 2 ≤
        neronTateHeight82 (lem82MordellWeilHom (a, c)) ∧
      (c ≠ 0 →
        (c 0 : ℝ) ^ 2 + (c 1 : ℝ) ^ 2 + (c 2 : ℝ) ^ 2 <
          neronTateHeight82 (lem82MordellWeilHom (a, c)))) ∧
    (∀ P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point,
      (P ≠ 0 → P ≠ lem82T0 → 1 < neronTateHeight82 P) ∧
      (neronTateHeight82 P = 0 ↔ P = 0 ∨ P = lem82T0)) ∧
    ((19 / 2 : ℝ) < neronTateRegulator82 ∧ neronTateRegulator82 < (107 / 10 : ℝ)) := by
  rcases lem82_coset_generators_eq_and_mem with ⟨hG4_eq, hG5_eq, hG6_eq, _, _, _, _, _⟩
  rcases lem82_six_fourMul_enclosures with
    ⟨hQ1_enc, hQ2_enc, hQ3_enc, hG4_enc, hG5_enc, hG6_enc⟩
  set b00 := neronTateHeight82 lem82Q1
  set b11 := neronTateHeight82 lem82Q2
  set b22 := neronTateHeight82 lem82Q3
  set b01 := neronTatePairing82 lem82Q1 lem82Q2
  set b02 := neronTatePairing82 lem82Q1 lem82Q3
  set b12 := neronTatePairing82 lem82Q2 lem82Q3
  have hb01_form : b01 = (b00 + b11 - neronTateHeight82 lem82G4) / 2 := by
    dsimp [b01]
    rw [neronTateHeight82_quadratic_bilinear_and_gram3.2.1 lem82Q1 lem82Q2 |>.1,
      (neronTateHeight82_quadratic_bilinear_and_gram3.2.1 lem82Q2 lem82Q1).2, hG4_eq]
    ring
  have hb02_form : b02 = (b00 + b22 - neronTateHeight82 lem82G5) / 2 := by
    dsimp [b02]
    rw [(neronTateHeight82_quadratic_bilinear_and_gram3.2.1 lem82Q1 lem82Q3).2, hG5_eq]
  have hb12_form : b12 = (neronTateHeight82 lem82G6 - b11 - b22) / 2 := by
    dsimp [b12, neronTatePairing82]; rw [hG6_eq]
  have hln2_lo : (693147 / 1000000 : ℝ) < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have hln2_hi : Real.log 2 < (693148 / 1000000 : ℝ) :=
    lt_trans Real.log_two_lt_d9 (by norm_num)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb01_lo : (595 / 512 : ℝ) * Real.log 2 < b01 := by
    rw [hb01_form]; linarith only [hQ1_enc.1, hQ2_enc.1, hG4_enc.2, hln2_pos]
  have hb01_hi : b01 < (319 / 256 : ℝ) * Real.log 2 := by
    rw [hb01_form]; linarith only [hQ1_enc.2, hQ2_enc.2, hG4_enc.1, hln2_pos]
  have hb02_lo : (209 / 512 : ℝ) * Real.log 2 < b02 := by
    rw [hb02_form]; linarith only [hQ1_enc.1, hQ3_enc.1, hG5_enc.2, hln2_pos]
  have hb02_hi : b02 < (63 / 128 : ℝ) * Real.log 2 := by
    rw [hb02_form]; linarith only [hQ1_enc.2, hQ3_enc.2, hG5_enc.1, hln2_pos]
  have hb12_lo : -(89 / 256 : ℝ) * Real.log 2 < b12 := by
    rw [hb12_form]; linarith only [hG6_enc.1, hQ2_enc.2, hQ3_enc.2, hln2_pos]
  have hb12_hi : b12 < -(135 / 512 : ℝ) * Real.log 2 := by
    rw [hb12_form]; linarith only [hG6_enc.2, hQ2_enc.1, hQ3_enc.1, hln2_pos]
  -- 1. Strict Gershgorin diagonal dominance (`> 101 / 100 > 1` in all 3 rows!)
  have hdd0 : (101 / 100 : ℝ) < b00 - b01 - b02 := by
    have h1 : (1126 / 768 : ℝ) * Real.log 2 < b00 - b01 - b02 := by
      linarith only [hQ1_enc.1, hb01_hi, hb02_hi]
    nlinarith only [h1, hln2_lo]
  have hdd1 : (101 / 100 : ℝ) < b11 - b01 + b12 := by
    have h1 : (1144 / 768 : ℝ) * Real.log 2 < b11 - b01 + b12 := by
      linarith only [hQ2_enc.1, hb01_hi, hb12_lo]
    nlinarith only [h1, hln2_lo]
  have hdd2 : (101 / 100 : ℝ) < b22 - b02 + b12 := by
    have h1 : (2143 / 768 : ℝ) * Real.log 2 < b22 - b02 + b12 := by
      linarith only [hQ3_enc.1, hb02_hi, hb12_lo]
    nlinarith only [h1, hln2_lo]
  have hb01_pos : 0 < b01 := by nlinarith only [hb01_lo, hln2_pos]
  have hb02_pos : 0 < b02 := by nlinarith only [hb02_lo, hln2_pos]
  have hnb12_pos : 0 < -b12 := by nlinarith only [hb12_hi, hln2_pos]
  have hquad_dom : ∀ (a : ZMod 2) (c : Fin 3 → ℤ),
      (c 0 : ℝ) ^ 2 + (c 1 : ℝ) ^ 2 + (c 2 : ℝ) ^ 2 ≤
        neronTateHeight82 (lem82MordellWeilHom (a, c)) ∧
      (c ≠ 0 →
        (c 0 : ℝ) ^ 2 + (c 1 : ℝ) ^ 2 + (c 2 : ℝ) ^ 2 <
          neronTateHeight82 (lem82MordellWeilHom (a, c))) := by
    intro a c
    rw [neronTateHeight82_quadratic_bilinear_and_gram3.2.2.2 a c]
    set x0 : ℝ := (c 0 : ℝ)
    set x1 : ℝ := (c 1 : ℝ)
    set x2 : ℝ := (c 2 : ℝ)
    have hsos :
        x0 ^ 2 * b00 + x1 ^ 2 * b11 + x2 ^ 2 * b22 +
          2 * x0 * x1 * b01 + 2 * x0 * x2 * b02 + 2 * x1 * x2 * b12 =
        (b00 - b01 - b02) * x0 ^ 2 +
        (b11 - b01 + b12) * x1 ^ 2 +
        (b22 - b02 + b12) * x2 ^ 2 +
        b01 * (x0 + x1) ^ 2 + b02 * (x0 + x2) ^ 2 + (-b12) * (x1 - x2) ^ 2 := by ring
    rw [hsos]
    have hnn_sq : 0 ≤ b01 * (x0 + x1) ^ 2 + b02 * (x0 + x2) ^ 2 + (-b12) * (x1 - x2) ^ 2 := by
      positivity
    refine ⟨?_, fun hc_ne => ?_⟩
    · nlinarith only [hdd0, hdd1, hdd2, hnn_sq, sq_nonneg x0, sq_nonneg x1, sq_nonneg x2]
    · have hsum_pos : 0 < x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by
        by_contra hle
        have hx00 : x0 = 0 := by
          nlinarith only [hle, sq_nonneg x0, sq_nonneg x1, sq_nonneg x2]
        have hx10 : x1 = 0 := by
          nlinarith only [hle, sq_nonneg x0, sq_nonneg x1, sq_nonneg x2]
        have hx20 : x2 = 0 := by
          nlinarith only [hle, sq_nonneg x0, sq_nonneg x1, sq_nonneg x2]
        apply hc_ne
        ext i; fin_cases i
        · exact Int.cast_eq_zero.mp hx00
        · exact Int.cast_eq_zero.mp hx10
        · exact Int.cast_eq_zero.mp hx20
      nlinarith only [hdd0, hdd1, hdd2, hnn_sq, hsum_pos,
        sq_nonneg x0, sq_nonneg x1, sq_nonneg x2]
  -- 2. Strict non-torsion height gap `1 < ĥ(P)` & faithfulness
  have hgap_faith : ∀ P : (lemniscaticTwistCurve (82 : ℚ)).toAffine.Point,
      (P ≠ 0 → P ≠ lem82T0 → 1 < neronTateHeight82 P) ∧
      (neronTateHeight82 P = 0 ↔ P = 0 ∨ P = lem82T0) := by
    intro P
    have hgap : P ≠ 0 → P ≠ lem82T0 → 1 < neronTateHeight82 P := by
      intro hP0 hPT
      obtain ⟨⟨a, c⟩, rfl⟩ := lemniscaticTwist82_unconditional_mordellWeil_equiv.surjective P
      change lem82MordellWeilHom (a, c) ≠ 0 at hP0
      change lem82MordellWeilHom (a, c) ≠ lem82T0 at hPT
      have hc_ne : c ≠ 0 := by
        intro hc0
        subst hc0
        rcases zmod2_eq_zero_or_one a with rfl | rfl
        · apply hP0; dsimp [lem82MordellWeilHom]; simp
        · apply hPT; dsimp [lem82MordellWeilHom]
          have h1v : (1 : ZMod 2).val = 1 := rfl
          rw [h1v, one_nsmul]; simp
      have hge1_int : 1 ≤ c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := by
        by_contra hlt
        have hnn0 : 0 ≤ c 0 ^ 2 := sq_nonneg _
        have hnn1 : 0 ≤ c 1 ^ 2 := sq_nonneg _
        have hnn2 : 0 ≤ c 2 ^ 2 := sq_nonneg _
        have hc0 : c 0 = 0 := by nlinarith only [hlt, hnn0, hnn1, hnn2]
        have hc1 : c 1 = 0 := by nlinarith only [hlt, hnn0, hnn1, hnn2]
        have hc2 : c 2 = 0 := by nlinarith only [hlt, hnn0, hnn1, hnn2]
        apply hc_ne; ext i; fin_cases i
        · exact hc0
        · exact hc1
        · exact hc2
      have hge1 : (1 : ℝ) ≤ (c 0 : ℝ) ^ 2 + (c 1 : ℝ) ^ 2 + (c 2 : ℝ) ^ 2 := by
        exact_mod_cast hge1_int
      exact lt_of_le_of_lt hge1 ((hquad_dom a c).2 hc_ne)
    refine ⟨hgap, ⟨?_, ?_⟩⟩
    · intro h0
      by_contra hnot
      push_neg at hnot
      linarith [hgap hnot.1 hnot.2]
    · rintro (rfl | rfl)
      · exact neronTateHeight82_basic_and_textbook_limit.1.2.1
      · exact neronTateHeight82_basic_and_textbook_limit.1.2.2.1
  -- 3. Certified `3 × 3` regulator interval `19 / 2 < neronTateRegulator82 < 107 / 10`!
  refine ⟨hquad_dom, hgap_faith, ?_⟩
  unfold neronTateRegulator82
  exact lem82_regulator3_box_of_gram_bounds
    hQ1_enc.1 hQ1_enc.2 hQ2_enc.1 hQ2_enc.2 hQ3_enc.1 hQ3_enc.2
    hb01_lo hb01_hi hb02_lo hb02_hi hb12_lo hb12_hi

/-- Full two-component real Néron period `Ω_ℝ(E₈₂) = Γ(1/4)² / (82^(1/4) √(2 π)) = 2 ϖ / 82^(1/4)`
(parallel to `lemniscaticTwist17RealPeriod`, equal to `lemniscaticTwistRealPeriod 82 / 2`). -/
def lemniscaticTwist82RealPeriod : ℝ :=
  Real.Gamma (1 / 4) ^ 2 / ((82 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (2 * Real.pi))

/-- Textbook two-component real Néron period integral on `E₈₂ : y² = x³ - 82 x`:
`∫_{-√82}^0 dx / √(x³ - 82 x) + ∫_{√82}^∞ dx / √(x³ - 82 x)`. -/
def realPeriodIntegralE82 : ℝ :=
  (∫ x in Ioo (-Real.sqrt 82) 0, 1 / Real.sqrt (x ^ 3 - 82 * x)) +
    (∫ x in Ioi (Real.sqrt 82), 1 / Real.sqrt (x ^ 3 - 82 * x))

/-- **Two-Component Real Néron Elliptic Integral Evaluation & BSD Period-Regulator Volume Enclosure on `E₈₂`**:
1. `realPeriodIntegralE82 = lemniscaticTwist82RealPeriod` (`= Γ(1/4)² / (82^(1/4) √(2 π))`)
   and `lemniscaticTwistRealPeriod 82 = 2 * lemniscaticTwist82RealPeriod`;
2. `337 / 200 < lemniscaticTwist82RealPeriod ∧ lemniscaticTwist82RealPeriod < 179 / 100`
   (`1.685 < 1.742681 < 1.79`);
3. **`16 < realPeriodIntegralE82 * neronTateRegulator82 ∧ realPeriodIntegralE82 * neronTateRegulator82 < 96 / 5`**
   (`16 < 17.789135 < 19.2`, certifying a tight `(1 / 2, 2)`-ready BSD Part II leading-volume box). -/
theorem realPeriodIntegralE82_eq_and_bsd_volume_enclosure :
    realPeriodIntegralE82 = lemniscaticTwist82RealPeriod ∧
    lemniscaticTwistRealPeriod 82 = 2 * lemniscaticTwist82RealPeriod ∧
    ((337 / 200 : ℝ) < lemniscaticTwist82RealPeriod ∧
      lemniscaticTwist82RealPeriod < (179 / 100 : ℝ)) ∧
    ((16 : ℝ) < realPeriodIntegralE82 * neronTateRegulator82 ∧
      realPeriodIntegralE82 * neronTateRegulator82 < (96 / 5 : ℝ)) := by
  -- 1. Improper real elliptic integral bridge onto `lemniscaticTwist82RealPeriod`
  let J_beta : ℝ := ∫ t in Ioo (0 : ℝ) 1, t ^ (-(3 / 4 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))
  have hr82_pos : 0 < (82 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hs82_pos : 0 < Real.sqrt 82 := Real.sqrt_pos.mpr (by norm_num)
  have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hJ_beta_c : (J_beta : ℂ) = Complex.betaIntegral (1 / 4) (1 / 2) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    dsimp [J_beta]
    symm
    calc (∫ t : ℝ in Ioo 0 1, (t : ℂ) ^ ((1 / 4 : ℂ) - 1) * (1 - (t : ℂ)) ^ ((1 / 2 : ℂ) - 1))
        = ∫ t : ℝ in Ioo 0 1,
            ((t ^ (-(3 / 4 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have he1 : (1 / 4 : ℂ) - 1 = ((-(3 / 4 : ℝ) : ℝ) : ℂ) := by push_cast; norm_num
          have he2 : (1 / 2 : ℂ) - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; norm_num
          have h1mc : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
          rw [he1, he2, h1mc, ← Complex.ofReal_cpow ht.1.le,
            ← Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le), ← Complex.ofReal_mul]
      _ = ((∫ t : ℝ in Ioo 0 1, t ^ (-(3 / 4 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
          integral_ofReal
  have hJ_beta : J_beta = lemniscaticTwist82RealPeriod * (82 : ℝ) ^ (1 / 4 : ℝ) := by
    have hc := Complex.ofReal_inj.mp (hJ_beta_c.trans lemniscate_periodSquare_beta_eq_gamma_quarter)
    rw [hc]
    unfold lemniscaticTwist82RealPeriod
    field_simp [hr82_pos.ne', hpi_pos.ne']
  have hsqrt_sqrt_82 : Real.sqrt (Real.sqrt 82) = (82 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 82)]
    norm_num
  -- Compact oval `Ioo (-√82) 0`
  let φ₁ : ℝ → ℝ := fun t => -Real.sqrt 82 * Real.sqrt t
  let φ₁' : ℝ → ℝ := fun t => -Real.sqrt 82 * (1 / (2 * Real.sqrt t))
  have hφ₁_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ₁ (φ₁' t) (Ioo 0 1) t := fun t ht =>
    ((Real.hasDerivAt_sqrt ht.1.ne').const_mul (-Real.sqrt 82)).hasDerivWithinAt
  have hφ₁_inj : InjOn φ₁ (Ioo (0 : ℝ) 1) := fun a ha b hb hab => by
    have hs : Real.sqrt a = Real.sqrt b :=
      mul_left_cancel₀ (neg_ne_zero.mpr hs82_pos.ne') hab
    rw [← Real.sq_sqrt ha.1.le, ← Real.sq_sqrt hb.1.le, hs]
  have hφ₁_img : φ₁ '' Ioo (0 : ℝ) 1 = Ioo (-Real.sqrt 82) 0 := by
    ext x; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
      have hst_lt1 : Real.sqrt t < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0.le ht1
      dsimp [φ₁]; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hx_lo, hx_hi⟩
      refine ⟨(x / (-Real.sqrt 82)) ^ 2, ?_, ?_⟩
      · have hq_pos : 0 < x / (-Real.sqrt 82) :=
          div_pos_of_neg_of_neg hx_hi (neg_neg_of_pos hs82_pos)
        have hq_lt1 : x / (-Real.sqrt 82) < 1 := by
          rw [div_lt_one_of_neg (neg_neg_of_pos hs82_pos)]; linarith
        exact ⟨pow_pos hq_pos 2, by nlinarith⟩
      · have hq_nn : 0 ≤ x / (-Real.sqrt 82) :=
          (div_pos_of_neg_of_neg hx_hi (neg_neg_of_pos hs82_pos)).le
        dsimp [φ₁]; rw [Real.sqrt_sq hq_nn]; field_simp [hs82_pos.ne']
  have hint₁ : (∫ x in Ioo (-Real.sqrt 82) 0, 1 / Real.sqrt (x ^ 3 - 82 * x)) =
      (1 / (2 * (82 : ℝ) ^ (1 / 4 : ℝ))) * J_beta := by
    rw [← hφ₁_img,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ₁_deriv hφ₁_inj]
    dsimp [J_beta]; rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    dsimp [φ₁, φ₁']
    have habs : |-Real.sqrt 82 * (1 / (2 * Real.sqrt t))| = Real.sqrt 82 / (2 * Real.sqrt t) := by
      rw [show -Real.sqrt 82 * (1 / (2 * Real.sqrt t)) = -(Real.sqrt 82 / (2 * Real.sqrt t)) by ring,
        abs_neg, abs_of_pos (by positivity)]
    have hrad : (-Real.sqrt 82 * Real.sqrt t) ^ 3 - 82 * (-Real.sqrt 82 * Real.sqrt t) =
        (82 * Real.sqrt 82) * (Real.sqrt t * (1 - t)) := by
      calc (-Real.sqrt 82 * Real.sqrt t) ^ 3 - 82 * (-Real.sqrt 82 * Real.sqrt t)
          = (-Real.sqrt 82 * Real.sqrt t) * ((Real.sqrt 82) ^ 2 * (Real.sqrt t) ^ 2 - 82) := by ring
        _ = (-Real.sqrt 82 * Real.sqrt t) * (82 * t - 82) := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt ht0.le]
        _ = (82 * Real.sqrt 82) * (Real.sqrt t * (1 - t)) := by ring
    have hsq_rad : Real.sqrt ((-Real.sqrt 82 * Real.sqrt t) ^ 3 - 82 * (-Real.sqrt 82 * Real.sqrt t)) =
        Real.sqrt 82 * (82 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.sqrt t) * Real.sqrt (1 - t) := by
      rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 82),
        Real.sqrt_mul hst_pos.le, hsqrt_sqrt_82]; ring
    have ht_rpow : 1 / (Real.sqrt t * Real.sqrt (Real.sqrt t)) = t ^ (-(3 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le,
        ← Real.rpow_add ht0, one_div, ← Real.rpow_neg ht0.le]; norm_num
    have h1t_rpow : 1 / Real.sqrt (1 - t) = (1 - t) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg h1t.le]
    rw [habs, hsq_rad, ← ht_rpow, ← h1t_rpow]
    field_simp [hs82_pos.ne', hr82_pos.ne', hst_pos.ne',
      (Real.sqrt_pos.mpr hst_pos).ne', (Real.sqrt_pos.mpr h1t).ne']
  -- Unbounded component `Ioi √82`
  let φ₂ : ℝ → ℝ := fun t => Real.sqrt 82 * (Real.sqrt t)⁻¹
  let φ₂' : ℝ → ℝ := fun t => Real.sqrt 82 * (-(1 / (2 * Real.sqrt t)) / (Real.sqrt t) ^ 2)
  have hφ₂_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ₂ (φ₂' t) (Ioo 0 1) t := fun t ht =>
    (((Real.hasDerivAt_sqrt ht.1.ne').inv (Real.sqrt_pos.mpr ht.1).ne').const_mul
      (Real.sqrt 82)).hasDerivWithinAt
  have hφ₂_inj : InjOn φ₂ (Ioo (0 : ℝ) 1) := fun a ha b hb hab => by
    have hs : Real.sqrt a = Real.sqrt b := inv_inj.mp (mul_left_cancel₀ hs82_pos.ne' hab)
    rw [← Real.sq_sqrt ha.1.le, ← Real.sq_sqrt hb.1.le, hs]
  have hφ₂_img : φ₂ '' Ioo (0 : ℝ) 1 = Ioi (Real.sqrt 82) := by
    ext x; simp only [mem_image, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
      have hst_lt1 : Real.sqrt t < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0.le ht1
      dsimp [φ₂]; rw [← div_eq_mul_inv, lt_div_iff₀ hst_pos]; nlinarith
    · intro hx
      have hx_pos : 0 < x := lt_trans hs82_pos hx
      refine ⟨(Real.sqrt 82 / x) ^ 2, ?_, ?_⟩
      · have hq_pos : 0 < Real.sqrt 82 / x := div_pos hs82_pos hx_pos
        have hq_lt1 : Real.sqrt 82 / x < 1 := (div_lt_one hx_pos).mpr hx
        exact ⟨pow_pos hq_pos 2, by nlinarith⟩
      · dsimp [φ₂]; rw [Real.sqrt_sq (div_pos hs82_pos hx_pos).le]; field_simp [hs82_pos.ne', hx_pos.ne']
  have hint₂ : (∫ x in Ioi (Real.sqrt 82), 1 / Real.sqrt (x ^ 3 - 82 * x)) =
      (1 / (2 * (82 : ℝ) ^ (1 / 4 : ℝ))) * J_beta := by
    rw [← hφ₂_img,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ₂_deriv hφ₂_inj]
    dsimp [J_beta]; rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    dsimp [φ₂, φ₂']
    have habs : |Real.sqrt 82 * (-(1 / (2 * Real.sqrt t)) / (Real.sqrt t) ^ 2)| =
        Real.sqrt 82 / (2 * t * Real.sqrt t) := by
      have hrew : Real.sqrt 82 * (-(1 / (2 * Real.sqrt t)) / (Real.sqrt t) ^ 2) =
          -(Real.sqrt 82 / (2 * t * Real.sqrt t)) := by
        rw [Real.sq_sqrt ht0.le]; field_simp [hst_pos.ne', ht0.ne']
      rw [hrew, abs_neg, abs_of_pos (by positivity)]
    have hrad : (Real.sqrt 82 * (Real.sqrt t)⁻¹) ^ 3 - 82 * (Real.sqrt 82 * (Real.sqrt t)⁻¹) =
        (82 * Real.sqrt 82) * ((1 - t) / (t * Real.sqrt t)) := by
      have hsqt : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0.le
      have hsq82 : (Real.sqrt 82) ^ 2 = 82 := Real.sq_sqrt (by norm_num)
      field_simp [hst_pos.ne', ht0.ne']
      rw [hsq82, hsqt]; ring
    have hsq_rad :
        Real.sqrt ((Real.sqrt 82 * (Real.sqrt t)⁻¹) ^ 3 - 82 * (Real.sqrt 82 * (Real.sqrt t)⁻¹)) =
          (Real.sqrt 82 * (82 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (1 - t)) /
            (Real.sqrt t * Real.sqrt (Real.sqrt t)) := by
      rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_div h1t.le,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 82), Real.sqrt_mul ht0.le, hsqrt_sqrt_82]; ring
    have ht_rpow : 1 / (Real.sqrt t * Real.sqrt (Real.sqrt t)) = t ^ (-(3 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le,
        ← Real.rpow_add ht0, one_div, ← Real.rpow_neg ht0.le]; norm_num
    have h1t_rpow : 1 / Real.sqrt (1 - t) = (1 - t) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg h1t.le]
    rw [habs, hsq_rad]
    have hsimp :
        Real.sqrt 82 / (2 * t * Real.sqrt t) *
            (1 / ((Real.sqrt 82 * (82 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (1 - t)) /
              (Real.sqrt t * Real.sqrt (Real.sqrt t)))) =
          1 / (2 * (82 : ℝ) ^ (1 / 4 : ℝ)) *
            ((1 / (Real.sqrt t * Real.sqrt (Real.sqrt t))) * (1 / Real.sqrt (1 - t))) := by
      have h2t : 2 * t * Real.sqrt t = 2 * (Real.sqrt t) ^ 2 * Real.sqrt t := by
        rw [Real.sq_sqrt ht0.le]
      rw [h2t]
      field_simp [hs82_pos.ne', hr82_pos.ne', hst_pos.ne',
        (Real.sqrt_pos.mpr hst_pos).ne', (Real.sqrt_pos.mpr h1t).ne']
      rw [Real.sq_sqrt hst_pos.le]
    rw [hsimp, ht_rpow, h1t_rpow]
  have hper_eq : realPeriodIntegralE82 = lemniscaticTwist82RealPeriod := by
    dsimp [realPeriodIntegralE82]
    rw [hint₁, hint₂, hJ_beta]
    field_simp [hr82_pos.ne']; ring
  have htwo_eq : lemniscaticTwistRealPeriod 82 = 2 * lemniscaticTwist82RealPeriod := by
    unfold lemniscaticTwistRealPeriod lemniscaticTwist82RealPeriod
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 82)]
    field_simp [hr82_pos.ne', hpi_pos.ne']
  -- 2. Rational enclosure `337 / 200 < Ω_ℝ(82) < 179 / 100` from `Ω_ℝ(17)` scaling!
  have hscale : lemniscaticTwist82RealPeriod =
      lemniscaticTwist17RealPeriod * (17 / 82 : ℝ) ^ (1 / 4 : ℝ) := by
    unfold lemniscaticTwist82RealPeriod lemniscaticTwist17RealPeriod
    change Real.Gamma (1 / 4) ^ 2 / ((82 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (2 * Real.pi)) =
      (Real.Gamma (1 / 4) ^ 2 / ((17 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (2 * Real.pi))) *
        (17 / 82 : ℝ) ^ (1 / 4 : ℝ)
    rw [Real.div_rpow (by norm_num) (by norm_num)]
    have h17_pos : 0 < (17 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    field_simp [h17_pos.ne', hr82_pos.ne', hpi_pos.ne']
  have hrat_lo : (337 / 500 : ℝ) < (17 / 82 : ℝ) ^ (1 / 4 : ℝ) := by
    have h4 : ((337 / 500 : ℝ) ^ (4 : ℝ)) < ((17 / 82 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 17 / 82)]
      norm_num
    by_contra hge
    have hle : (17 / 82 : ℝ) ^ (1 / 4 : ℝ) ≤ 337 / 500 := not_lt.mp hge
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hle (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have hrat_hi : (17 / 82 : ℝ) ^ (1 / 4 : ℝ) < (27 / 40 : ℝ) := by
    have h4 : ((17 / 82 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) < (27 / 40 : ℝ) ^ (4 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 17 / 82)]
      norm_num
    by_contra hle
    have hge : (27 / 40 : ℝ) ≤ (17 / 82 : ℝ) ^ (1 / 4 : ℝ) := not_lt.mp hle
    have hpow := Real.rpow_le_rpow (by norm_num) hge (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have hΩ17_lo : (5 / 2 : ℝ) < lemniscaticTwist17RealPeriod :=
    lemniscaticTwist17RealPeriod_gt_five_halves
  have hΩ17_hi : lemniscaticTwist17RealPeriod < (529 / 200 : ℝ) :=
    lemniscaticTwist17RealPeriod_lt_529_div_200
  have hΩ82_lo : (337 / 200 : ℝ) < lemniscaticTwist82RealPeriod := by
    rw [hscale]
    have hm := mul_lt_mul'' hΩ17_lo hrat_lo (by norm_num) (by norm_num)
    linarith
  have hΩ82_hi : lemniscaticTwist82RealPeriod < (179 / 100 : ℝ) := by
    rw [hscale]
    have hm := mul_lt_mul'' hΩ17_hi hrat_hi (by linarith) (Real.rpow_nonneg (by norm_num) _)
    linarith
  rcases neronTateHeight82_heightGap_faithfulness_and_regulator_bounds.2.2 with ⟨hreg_lo, hreg_hi⟩
  have hvol_lo : (16 : ℝ) < realPeriodIntegralE82 * neronTateRegulator82 := by
    rw [hper_eq]
    have hm := mul_lt_mul'' hΩ82_lo hreg_lo (by norm_num) (by norm_num)
    linarith
  have hvol_hi : realPeriodIntegralE82 * neronTateRegulator82 < (96 / 5 : ℝ) := by
    rw [hper_eq]
    have hm := mul_lt_mul'' hΩ82_hi hreg_hi (by linarith) (by linarith)
    linarith
  exact ⟨hper_eq, htwo_eq, ⟨hΩ82_lo, hΩ82_hi⟩, ⟨hvol_lo, hvol_hi⟩⟩

end

end F1.ThetaLinkModel
