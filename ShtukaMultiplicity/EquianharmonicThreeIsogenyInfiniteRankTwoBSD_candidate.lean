import ShtukaMultiplicity.TwoIsogenySelmerExactRankTwoBSD_candidate
import ShtukaMultiplicity.EllipticBuiumJetsRankTwoPushforward_candidate

/-!
# Infinite Lemniscatic Bi-Square Rank-`≥ 2` Family, Equianharmonic `3`-Isogeny Selmer Collapse (`p ≡ 5 mod 9`), Double-CM `d = 17` Intersection, Catalan `73`, & Infinite Sextic Rank-`≥ 2` BSD Parallax

> **STATUS: ACTIVE FRONTIER (Infinite CM Rank-2 & `3`-Primary Selmer BSD Parallax — Zero Tensor Vocabulary, Zero Placeholders)**

On the unit circle `|g(z)| = 1` of the Absolute Shtuka comparison morphism `g(z) = e^z / z`,
only two branch phases yield elliptic curves with complex multiplication (`UnitCircleCMDichotomy`):
- **`θ = π` (Lemniscatic CM by `ℤ[i]`, `j = 1728`, `Aut ≅ μ_4`, `Γ(1/4)` period)**:
  quartic twists `E_lem^(d) : y^2 = x^3 - d x`, carrying rational degree-`2` CM isogenies
  `(φ_d, φ̂_d)` collapsed over `ℚ(i)` by `(1 + i)^4 = -4 ∈ (ℚ(i)ˣ)^4`;
- **`θ = π / 3` (Equianharmonic CM by `ℤ[ω]`, `j = 0`, `Aut ≅ μ_6`, `Γ(1/3)` period)**:
  sextic twists `E_equi^(D) : y^2 = x^3 + D`, carrying Velu's rational degree-`3` CM isogenies
  `(φ_{3,D}, φ̂_{3,D})` collapsed over `ℚ(ω)` by `(2ω - 1)^6 = (√(-3))^6 = -27 ∈ (ℚ(ω)ˣ)^6`.

This module pushes **both** CM families infinitely across `ℚ` with zero external hypotheses:

1. **Infinite Lemniscatic Bi-Square / Quartic-Norm Rank-`≥ 2` Theorem (`(a^2 + b^2 i)(a^2 - b^2 i)`)**:
   - Proves the ramified `k = 1` seed collision `(1 + i)(1 - i) = 2` on `E_lem^(2) : y^2 = x^3 - 2 x`,
     where `Q₂(1, 1) = (-1, -1) = -Q₁(1, 1)` and `R̂₁(1, 1) = (0, 0)` collapse into `2`-torsion.
   - Proves the **2D Bi-Square Gaussian Norm Rank-`≥ 2` Theorem**
     (`lemniscaticBiSquare_twoPrimaryTorsion_and_rank_ge_two`): for all positive integers `a, b`
     with `Odd a`, `Even b`, and `¬ IsSquare ((a^4 + b^4 : ℤ) : ℚ)`, the quartic twist
     `E_lem^(a^4 + b^4) : y^2 = x^3 - (a^4 + b^4) x` (`a^4 + b^4 = N_{ℚ(i)/ℚ}(a^2 + b^2 i)`) has
     `E(ℚ)[2^∞] = {0, T₀} ≅ ℤ/2ℤ` and two `ℤ`-linearly independent compact-oval points
     `Q₁ = (-a^2, a b^2)` and `Q₂ = (-b^2, -a^2 b)` (`LinearIndependent ℤ ![Q₁, Q₂]`, `rk_ℤ ≥ 2`),
     separated via the real-component character `σ` and the dual `2`-adic parity character `ν₂`
     evaluated on the explicit dual preimage `R̂₁ = (2(a - b)^2, 4(a - b)(a^2 - a b + b^2))`.
   - Discharges `¬ IsSquare (1 + (2 n)^4)` unconditionally via `(4 n^2)^2 < 1 + 16 n^4 < (4 n^2 + 1)^2`
     for **every** `n ≥ 1`, yielding an **infinite unconditional sequence of distinct `j = 1728`
     CM curves over `ℚ` of proved rational Mordell–Weil rank `≥ 2`** (`17, 257, 1297, 4097, …`),
     as well as two-variable primes such as `97 = 3^4 + 2^4 = (9 + 4i)(9 - 4i)`.

2. **General Equianharmonic Rational `3`-Isogeny `(φ_{3,D}, φ̂_{3,D})` & Eisenstein `(2ω - 1)^6 = -27` Collapse**:
   - Constructs Velu's degree-`3` rational CM isogeny homomorphism
     `equiThreeIsogenyHom D hD : E_equi^(D)(ℚ) →+ E_equi^(-27 D)(ℚ)` and its dual
     `equiDualThreeIsogenyHom D hD : E_equi^(-27 D)(ℚ) →+ E_equi^(D)(ℚ)` as exact `AddMonoidHom`s
     for **every** `D ∈ ℚ \ {0}`, proving `φ̂_{3,D} ∘ φ_{3,D} = [3]`, `φ_{3,D} ∘ φ̂_{3,D} = [3]`,
     exact rational kernels (`E_equi^(c^2)(ℚ)[3] = {0, (0, c), (0, -c)}`), and the Eisenstein
     coboundary identity `(2ω - 1)^6 = -27` in `HalfQuadInt 1`.

3. **Exact Cubic Kummer Kernel on `E_equi^(c^2)` & Infinite `p ≡ 5 (mod 9)` `3`-Isogeny Selmer Collapse**:
   - Proves `P ∈ im(φ̂_{3,c^2}) ↔ ∃ t : ℚ, t ≠ 0 ∧ equiCubicKummerVal c P = t ^ 3` for all `c ≠ 0`
     using the explicit rational preimage `(3(t^2 + t s + s^2), (9/2)(t + s)(t^2 + t s + s^2))`.
   - Proves that for **every prime `p` with `p % 9 = 5`** (`5, 23, 41, 59, 113, 131, …`), both
     non-torsion cubic Selmer torsor equations `A^3 - 2 B^3 = p d^3` and `A^3 - p B^3 = 2 d^3`
     are obstructed modulo `9`, forcing every rational point `P ∈ E_equi^(p^2)(ℚ)` into a
     `3`-torsion coset of `im(φ̂_{3,p^2})`, proving `(E_equi^(p^2)(ℚ) ⧸ im φ̂_{3,p^2}) ≃+ ZMod 3`
     and unconditional `3`-Selmer torsor exactness (`Sha[φ̂_{3,p^2}] = 0`).

4. **Infinite Torsion-Free Progression, Double-CM `d = 17` Intersection, Catalan `73`, & Infinite `1729` Sextic Rank-`≥ 2` Family**:
   - Proves `E_equi^(D)(ℚ)_tors = {0}` across all `D ∈ ℤ \ {0}` with `¬(5 ∣ D)` and `D % 7 = 3`
     (`#E(𝔽_5) = 6`, `#E(𝔽_7) = 13`, `13 - 2 * 6 = 1`).
   - Proves unconditional `E(ℚ)_tors = {0}` and `LinearIndependent ℤ ![P₁, P₂]` (`rk_ℤ ≥ 2`) on:
     * **Mordell's Double-CM Curve `E_equi^(17) : y^2 = x^3 + 17`** (`P₁ = (-2, 3), P₂ = (-1, 4)`,
       intersecting `E_lem^(17) : y^2 = x^3 - 17 x` at `(-1, 4)`),
     * **Catalan–Eisenstein Prime Twist `E_equi^(73) : y^2 = x^3 + 73`** (`73 = N_ω(1 + 9ω)`,
       `3^2 - 2^3 = 1`, `P₁ = (2, 9), P₂ = (-4, 3)`), and
     * **The Infinite Taxicab-`1729` Sextic Family `E_equi^(1 + k^6) : y^2 = x^3 + (1 + k^6)`**
       (`1 + k^6 = N_i(1 + k i) · N_ω(1 + k^2 ω)`, `P₁(k) = (-1, k^3), P₂(k) = (-k^2, 1)`) for
       **every** `k = 1729 * m + 3` (`m : ℕ`, `1729 = 7 * 13 * 19`).
-/

namespace F1.ThetaLinkModel

noncomputable section

open WeierstrassCurve

@[simp] private lemma equi_affinePoint_zero_eq {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} :
    (WeierstrassCurve.Affine.Point.zero : W.Point) = 0 := rfl

private instance factPrime2_equi : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance factPrime3_equi : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance factPrime5_equi : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance factPrime7_equi : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance factPrime13_equi : Fact (Nat.Prime 13) := ⟨by decide⟩
private instance factPrime19_equi : Fact (Nat.Prime 19) := ⟨by decide⟩
private instance factPrime73_equi : Fact (Nat.Prime 73) := ⟨by decide⟩

/-!
## 1. Infinite Lemniscatic Bi-Square / Quartic-Norm Rank-`≥ 2` Family (`(a^2 + b^2 i)(a^2 - b^2 i) = a^4 + b^4`)
-/

/-- Real connected-component sign homomorphism `σ_d : E_lem^(d)(ℚ) →+ ZMod 2` (`d ≠ 0`), sending
`0 ↦ 0`, `T₀ = (0, 0) ↦ ratNegBit (-d)` (`= 1` for `d > 0`), and `(x, y) ↦ ratNegBit x` (`x ≠ 0`). -/
def cmRealComponentSignHom (d : ℚ) (hd : d ≠ 0) :
    (lemniscaticTwistCurve d).toAffine.Point →+ ZMod 2 :=
  (AddMonoidHom.fst (ZMod 2) (ZMod 2)).comp
    (kummerConnectingHom d hd (fun q => (ratNegBit q, 0))
      (fun hq hr => Prod.ext (ratNegBit_mul hq hr) (by simp))
      (fun hq => Prod.ext (ratNegBit_sq hq) rfl))

/-- Dual `2`-adic abscissa parity homomorphism `ν_{2,d} : E_lem^(-4 d)(ℚ) →+ ZMod 2` (`d ≠ 0`),
sending `0 ↦ 0`, `T'₀ = (0, 0) ↦ ratPrimeParity 2 (4 d)`, and `(X, Y) ↦ ratPrimeParity 2 X`. -/
def cmDualTwoAdicParityHom (d : ℚ) (hd : d ≠ 0) :
    (lemniscaticTwistCurve (-4 * d)).toAffine.Point →+ ZMod 2 :=
  (AddMonoidHom.fst (ZMod 2) (ZMod 2)).comp
    (kummerConnectingHom (-4 * d) (mul_ne_zero (by norm_num) hd)
      (fun q => (ratPrimeParity 2 q, 0))
      (fun hq hr => Prod.ext (ratPrimeParity_mul 2 hq hr) (by simp))
      (fun hq => Prod.ext (ratPrimeParity_sq 2 hq) rfl))

/-- Bi-square Gaussian norm parameter `d(a, b) = a^4 + b^4 = N_{ℚ(i)/ℚ}(a^2 + b^2 i)`. -/
def biSquareGaussParam (a b : ℤ) : ℚ := ((a ^ 4 + b ^ 4 : ℤ) : ℚ)

lemma biSquareGaussParam_eq_gaussianNorm (a b : ℤ) :
    Zsqrtd.norm (⟨a ^ 2, b ^ 2⟩ : GaussianInt) = a ^ 4 + b ^ 4 := by
  simp [Zsqrtd.norm]
  ring

/-- First compact-oval rational generator `Q₁(a, b) = (-a^2, a b^2)` on `E_lem^(a^4 + b^4)`. -/
def biSquareLemQ1 (a b : ℤ) (hab : (a ^ 4 + b ^ 4 : ℤ) ≠ 0) :
    (lemniscaticTwistCurve (biSquareGaussParam a b)).toAffine.Point :=
  WeierstrassCurve.Affine.Point.some (x := -(a : ℚ) ^ 2) (y := (a : ℚ) * (b : ℚ) ^ 2)
    ((lemniscaticTwist_nonsingular_iff (by
        unfold biSquareGaussParam; exact Int.cast_ne_zero.mpr hab) _ _).mpr (by
      unfold biSquareGaussParam; push_cast; ring))

/-- Second compact-oval rational generator `Q₂(a, b) = (-b^2, -a^2 b)` on `E_lem^(a^4 + b^4)`. -/
def biSquareLemQ2 (a b : ℤ) (hab : (a ^ 4 + b ^ 4 : ℤ) ≠ 0) :
    (lemniscaticTwistCurve (biSquareGaussParam a b)).toAffine.Point :=
  WeierstrassCurve.Affine.Point.some (x := -(b : ℚ) ^ 2) (y := -(a : ℚ) ^ 2 * (b : ℚ))
    ((lemniscaticTwist_nonsingular_iff (by
        unfold biSquareGaussParam; exact Int.cast_ne_zero.mpr hab) _ _).mpr (by
      unfold biSquareGaussParam; push_cast; ring))

/-- Explicit integer point `R̂₁(a, b) = (2(a - b)^2, 4(a - b)(a^2 - a b + b^2))` on the dual
`2`-isogenous curve `E_lem^(-4(a^4 + b^4)) : Y^2 = X^3 + 4(a^4 + b^4) X`. -/
def biSquareLemDualR1 (a b : ℤ) (hab : (a ^ 4 + b ^ 4 : ℤ) ≠ 0) :
    (lemniscaticTwistCurve (-4 * biSquareGaussParam a b)).toAffine.Point :=
  WeierstrassCurve.Affine.Point.some
    (x := 2 * ((a : ℚ) - (b : ℚ)) ^ 2)
    (y := 4 * ((a : ℚ) - (b : ℚ)) * ((a : ℚ) ^ 2 - (a : ℚ) * (b : ℚ) + (b : ℚ) ^ 2))
    ((lemniscaticTwist_nonsingular_iff (mul_ne_zero (by norm_num) (by
        unfold biSquareGaussParam; exact Int.cast_ne_zero.mpr hab)) _ _).mpr (by
      unfold biSquareGaussParam; push_cast; ring))

/-- **Ramified `k = 1` Seed Collision `(1 + i)(1 - i) = 2` on `E_lem^(2) : y^2 = x^3 - 2 x`**:
At `a = b = 1`, `N_{ℚ(i)/ℚ}(1 + i) = 2`, `Q₂(1, 1) = -Q₁(1, 1)` collide into opposites, and the
dual preimage `R̂₁(1, 1)` collapses into the rational `2`-torsion point `(0, 0)`. -/
theorem biSquareLem_ramified_seed_collision_at_one :
    Zsqrtd.norm (⟨1, 1⟩ : GaussianInt) = 2 ∧
    biSquareGaussParam 1 1 = 2 ∧
    biSquareLemQ2 1 1 (by decide) = -biSquareLemQ1 1 1 (by decide) ∧
    biSquareLemDualR1 1 1 (by decide) =
      cmTwoTorsionPt (d := -4 * biSquareGaussParam 1 1) (by unfold biSquareGaussParam; norm_num) := by
  refine ⟨by decide, by unfold biSquareGaussParam; norm_num, ?_, ?_⟩
  · rw [biSquareLemQ1, biSquareLemQ2, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq]
    dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]
    norm_num
  · dsimp [biSquareLemDualR1, cmTwoTorsionPt]
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    norm_num

private lemma biSquareLemDualR1_maps_to_sum {a b : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    let hab : (a ^ 4 + b ^ 4 : ℤ) ≠ 0 := by positivity
    let hd : biSquareGaussParam a b ≠ 0 := by
      unfold biSquareGaussParam; exact Int.cast_ne_zero.mpr hab
    cmDualTwoIsogenyHom (biSquareGaussParam a b) hd (biSquareLemDualR1 a b hab) =
      -(biSquareLemQ1 a b hab + biSquareLemQ2 a b hab) := by
  intro hab hd
  have hsub : (a : ℚ) - (b : ℚ) ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hne)
  have hadd : (a : ℚ) + (b : ℚ) ≠ 0 := by positivity
  have hx12_ne : (-(a : ℚ) ^ 2) ≠ (-(b : ℚ) ^ 2) := by
    intro h
    have hdiff : ((a : ℚ) - (b : ℚ)) * ((a : ℚ) + (b : ℚ)) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).elim hsub hadd
  have hX_ne : 2 * ((a : ℚ) - (b : ℚ)) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hsub)
  have hsl : (lemniscaticTwistCurve (biSquareGaussParam a b)).toAffine.slope
      (-(a : ℚ) ^ 2) (-(b : ℚ) ^ 2) ((a : ℚ) * (b : ℚ) ^ 2) (-(a : ℚ) ^ 2 * (b : ℚ)) =
      -((a : ℚ) * (b : ℚ)) / ((a : ℚ) - (b : ℚ)) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx12_ne,
      div_eq_div_iff (sub_ne_zero.mpr hx12_ne) hsub]
    ring
  rw [biSquareLemDualR1, cmDualTwoIsogenyHom_apply_some hd, dif_neg hX_ne]
  rw [biSquareLemQ1, biSquareLemQ2, WeierstrassCurve.Affine.Point.add_of_X_ne hx12_ne,
    WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
  rw [hsl]
  dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, biSquareGaussParam]
  refine ⟨?_, ?_⟩
  · field_simp [hX_ne, hsub]; ring
  · field_simp [hX_ne, hsub]; push_cast; ring

private lemma int_factor_two_pow_pair {c b : ℤ} (hcb : c ≠ 0 ∨ b ≠ 0) :
    ∃ (r : ℕ) (c' b' : ℤ),
      c = (2 : ℤ) ^ r * c' ∧ b = (2 : ℤ) ^ r * b' ∧ (¬ Even c' ∨ ¬ Even b') := by
  have haux : ∀ (n : ℕ) (c₀ b₀ : ℤ),
      c₀.natAbs + b₀.natAbs = n → (c₀ ≠ 0 ∨ b₀ ≠ 0) →
      ∃ (r : ℕ) (c' b' : ℤ),
        c₀ = (2 : ℤ) ^ r * c' ∧ b₀ = (2 : ℤ) ^ r * b' ∧ (¬ Even c' ∨ ¬ Even b') := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro c₀ b₀ hn_eq hcb₀
        by_cases hev : Even c₀ ∧ Even b₀
        · rcases hev with ⟨⟨c₁, hc₁⟩, ⟨b₁, hb₁⟩⟩
          have hc_eq : c₀ = 2 * c₁ := by omega
          have hb_eq : b₀ = 2 * b₁ := by omega
          have hcb₁ : c₁ ≠ 0 ∨ b₁ ≠ 0 := by
            rcases hcb₀ with hc | hb
            · left; intro h0; apply hc; rw [hc_eq, h0, mul_zero]
            · right; intro h0; apply hb; rw [hb_eq, h0, mul_zero]
          have hpos₁ : 0 < c₁.natAbs + b₁.natAbs := by
            rcases hcb₁ with hc1 | hb1
            · have : 0 < c₁.natAbs := Int.natAbs_pos.mpr hc1; omega
            · have : 0 < b₁.natAbs := Int.natAbs_pos.mpr hb1; omega
          have hn₁_lt : c₁.natAbs + b₁.natAbs < n := by
            have ha1 : c₀.natAbs = 2 * c₁.natAbs := by rw [hc_eq, Int.natAbs_mul]; rfl
            have ha2 : b₀.natAbs = 2 * b₁.natAbs := by rw [hb_eq, Int.natAbs_mul]; rfl
            omega
          rcases ih (c₁.natAbs + b₁.natAbs) hn₁_lt c₁ b₁ rfl hcb₁ with
            ⟨r, c', b', hr_c, hr_b, hodd⟩
          refine ⟨r + 1, c', b', ?_, ?_, hodd⟩
          · rw [hc_eq, hr_c]; ring
          · rw [hb_eq, hr_b]; ring
        · rw [not_and_or] at hev
          exact ⟨0, c₀, b₀, by simp, by simp, hev⟩
  exact haux (c.natAbs + b.natAbs) c b rfl hcb

/-- **2D Bi-Square Gaussian Norm Rank-`≥ 2` Theorem (`d = a^4 + b^4 = N_{ℚ(i)/ℚ}(a^2 + b^2 i)`)**:
For any positive integers `a, b` with `Odd a`, `Even b`, and `¬ IsSquare ((a^4 + b^4 : ℤ) : ℚ)`:
1. Every `2`-power torsion point `P ∈ E_lem^(a^4 + b^4)(ℚ)[2^∞]` lies in `{0, T₀ = (0, 0)}`;
2. `cmDualTwoIsogenyHom (R̂₁(a, b)) = -(Q₁(a, b) + Q₂(a, b))`;
3. `Q₁(a, b) = (-a^2, a b^2)` and `Q₂(a, b) = (-b^2, -a^2 b)` are **`ℤ`-linearly independent**
   in `E_lem^(a^4 + b^4)(ℚ)` (`rk_ℤ E_lem^(a^4 + b^4)(ℚ) ≥ 2`). -/
theorem lemniscaticBiSquare_twoPrimaryTorsion_and_rank_ge_two
    {a b : ℤ} (ha_pos : 0 < a) (hb_pos : 0 < b)
    (ha_odd : Odd a) (hb_even : Even b)
    (hnot_sq : ¬ IsSquare (biSquareGaussParam a b)) :
    let hab : (a ^ 4 + b ^ 4 : ℤ) ≠ 0 := by positivity
    let hd : biSquareGaussParam a b ≠ 0 := by
      unfold biSquareGaussParam; exact Int.cast_ne_zero.mpr hab
    (∀ P : (lemniscaticTwistCurve (biSquareGaussParam a b)).toAffine.Point,
      (∃ m : ℕ, (2 ^ m) • P = 0) → P = 0 ∨ P = cmTwoTorsionPt hd) ∧
    (cmDualTwoIsogenyHom (biSquareGaussParam a b) hd (biSquareLemDualR1 a b hab) =
      -(biSquareLemQ1 a b hab + biSquareLemQ2 a b hab)) ∧
    LinearIndependent ℤ ![biSquareLemQ1 a b hab, biSquareLemQ2 a b hab] := by
  intro hab hd
  have hne : a ≠ b := by
    intro heq; subst heq
    rcases ha_odd with ⟨u, hu⟩
    rcases hb_even with ⟨v, hv⟩
    omega
  let d := biSquareGaussParam a b
  have hd_pos : 0 < d := by
    unfold d biSquareGaussParam
    exact Int.cast_pos.mpr (by positivity)
  have hd_int_odd : Odd (a ^ 4 + b ^ 4) := by
    rcases ha_odd with ⟨u, hu⟩
    rcases hb_even with ⟨v, hv⟩
    refine ⟨8 * u ^ 4 + 16 * u ^ 3 + 12 * u ^ 2 + 4 * u + 8 * v ^ 4, ?_⟩
    rw [hu, hv]; ring
  let σ := cmRealComponentSignHom d hd
  let ν₂ := cmDualTwoAdicParityHom d hd
  have hσ_T0 : σ (cmTwoTorsionPt hd) = 1 := by
    change ratNegBit (-d) = 1
    unfold ratNegBit
    have hneg : -d < 0 := neg_lt_zero.mpr hd_pos
    simp [hneg]
  have hσ_double : ∀ R : (lemniscaticTwistCurve d).toAffine.Point, σ (R + R) = 0 := by
    intro R; rw [map_add]; exact zmod2_add_self _
  have htwo_tors : ∀ P : (lemniscaticTwistCurve d).toAffine.Point,
      P + P = 0 → P = 0 ∨ P = cmTwoTorsionPt hd := by
    intro P h2P
    cases P with
    | zero => exact Or.inl rfl
    | @some x y hP =>
        have heq := (lemniscaticTwist_nonsingular_iff hd x y).mp hP
        by_cases hx : x = 0
        · have hy : y = 0 := by rw [hx] at heq; nlinarith
          right; dsimp [cmTwoTorsionPt]
          rw [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx, hy⟩
        · exfalso
          by_cases hy : y = 0
          · rw [hy] at heq
            have hx2 : x * (x ^ 2 - d) = 0 := by linear_combination -heq
            rcases mul_eq_zero.mp hx2 with hx0 | hxd
            · exact hx hx0
            · apply hnot_sq; refine ⟨x, ?_⟩; linear_combination -hxd
          · have hy_ne : y ≠ (lemniscaticTwistCurve d).toAffine.negY x y := by
              intro hb; apply hy
              dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.negY] at hb; linarith
            rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne] at h2P
            cases h2P
  have htwo_pow_tors : ∀ (m : ℕ) (P : (lemniscaticTwistCurve d).toAffine.Point),
      (2 ^ m) • P = 0 → P = 0 ∨ P = cmTwoTorsionPt hd := by
    intro m
    induction m with
    | zero =>
        intro P hP; rw [pow_zero, one_nsmul] at hP; exact Or.inl hP
    | succ m ih =>
        intro P hP
        have hstep : (2 ^ m) • (P + P) = 0 := by
          rw [← two_nsmul, ← mul_nsmul', ← pow_succ, hP]
        rcases ih (P + P) hstep with h2P0 | h2PT
        · exact htwo_tors P h2P0
        · exfalso
          have h1 := congrArg σ h2PT
          rw [hσ_double, hσ_T0] at h1
          exact zero_ne_one h1
  have hdual_sum : cmDualTwoIsogenyHom d hd (biSquareLemDualR1 a b hab) =
      -(biSquareLemQ1 a b hab + biSquareLemQ2 a b hab) :=
    biSquareLemDualR1_maps_to_sum ha_pos hb_pos hne
  let Q₁ := biSquareLemQ1 a b hab
  let Q₂ := biSquareLemQ2 a b hab
  let S := Q₁ + Q₂
  have hS_dual : cmDualTwoIsogenyHom d hd (-biSquareLemDualR1 a b hab) = S := by
    rw [map_neg, hdual_sum, neg_neg]
  have hσ_Q1 : σ Q₁ = 1 := by
    have ha2_ne : -(a : ℚ) ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (Int.cast_ne_zero.mpr ha_pos.ne'))
    have ha2_neg : -(a : ℚ) ^ 2 < 0 := by
      have : 0 < (a : ℚ) ^ 2 := sq_pos_of_pos (Int.cast_pos.mpr ha_pos)
      linarith
    dsimp [σ, Q₁, biSquareLemQ1, cmRealComponentSignHom, kummerConnectingHom, kummerConnectingFun]
    rw [if_neg ha2_ne]
    unfold ratNegBit; simp [ha2_neg]
  have hσ_Q2 : σ Q₂ = 1 := by
    have hb2_ne : -(b : ℚ) ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (Int.cast_ne_zero.mpr hb_pos.ne'))
    have hb2_neg : -(b : ℚ) ^ 2 < 0 := by
      have : 0 < (b : ℚ) ^ 2 := sq_pos_of_pos (Int.cast_pos.mpr hb_pos)
      linarith
    dsimp [σ, Q₂, biSquareLemQ2, cmRealComponentSignHom, kummerConnectingHom, kummerConnectingFun]
    rw [if_neg hb2_ne]
    unfold ratNegBit; simp [hb2_neg]
  have hσ_S : σ S = 0 := by
    change σ (Q₁ + Q₂) = 0
    rw [map_add, hσ_Q1, hσ_Q2]; decide
  have hQ1_T0_not_im : ¬ ∃ Q, cmDualTwoIsogenyHom d hd Q = Q₁ + cmTwoTorsionPt hd := by
    rintro ⟨Q, hQ⟩
    have ha2_ne : -(a : ℚ) ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (Int.cast_ne_zero.mpr ha_pos.ne'))
    have hns1 : (lemniscaticTwistCurve d).toAffine.Nonsingular (-(a : ℚ) ^ 2) ((a : ℚ) * (b : ℚ) ^ 2) := by
      rw [lemniscaticTwist_nonsingular_iff hd]; dsimp [d, biSquareGaussParam]; push_cast; ring
    rcases cmTwoTorsionPt_add_some hd hns1 ha2_ne with ⟨hP', hadd_T⟩
    have hcomm : Q₁ + cmTwoTorsionPt hd = cmTwoTorsionPt hd + .some hns1 := add_comm _ _
    rw [hcomm, hadd_T] at hQ
    have hx'_ne : -d / -(a : ℚ) ^ 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hd) ha2_ne
    have hsq := ((cmTwoIsogeny_dual_comp_ker_and_image d hd).2.2.2.2.1 hP' hx'_ne).mp ⟨Q, hQ⟩
    rcases hsq with ⟨t, _, ht⟩
    apply hnot_sq
    refine ⟨t * (a : ℚ), ?_⟩
    have ha_ne : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha_pos.ne'
    have hmul : (-d / -(a : ℚ) ^ 2) * (a : ℚ) ^ 2 = d := by field_simp [ha_ne]
    calc d = (-d / -(a : ℚ) ^ 2) * (a : ℚ) ^ 2 := hmul.symm
      _ = t ^ 2 * (a : ℚ) ^ 2 := by rw [ht]
      _ = (t * (a : ℚ)) * (t * (a : ℚ)) := by ring
  have hd'_ne : -4 * d ≠ 0 := mul_ne_zero (by norm_num) hd
  have hν_T0' : ν₂ (cmTwoTorsionPt hd'_ne) = 0 := by
    change ratPrimeParity 2 (-(-4 * d)) = 0
    have hrew : -(-4 * d) = (2 : ℚ) ^ 2 * (((a ^ 4 + b ^ 4).natAbs : ℕ) : ℚ) := by
      have hab_pos : 0 < a ^ 4 + b ^ 4 := by positivity
      have hnat_z : ((a ^ 4 + b ^ 4).natAbs : ℤ) = a ^ 4 + b ^ 4 :=
        Int.ofNat_natAbs_of_nonneg (le_of_lt hab_pos)
      have hnat : (((a ^ 4 + b ^ 4).natAbs : ℕ) : ℚ) = ((a ^ 4 + b ^ 4 : ℤ) : ℚ) := by
        simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) hnat_z
      rw [hnat]; dsimp [d, biSquareGaussParam]; ring
    have hnd2 : ¬ (2 ∣ (a ^ 4 + b ^ 4).natAbs) := by
      intro hdvd
      have hdvd_z : (2 : ℤ) ∣ (a ^ 4 + b ^ 4) := Int.ofNat_dvd_left.mpr hdvd
      rcases hdvd_z with ⟨k, hk⟩
      rcases hd_int_odd with ⟨u, hu⟩
      omega
    have hnat_ne : (((a ^ 4 + b ^ 4).natAbs : ℕ) : ℚ) ≠ 0 := by
      have hab_pos : 0 < a ^ 4 + b ^ 4 := by positivity
      exact Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hab_pos.ne')
    rw [hrew, ratPrimeParity_mul 2 (by norm_num) hnat_ne,
      ratPrimeParity_sq 2 (by norm_num), ratPrimeParity_nat_not_dvd 2 _ hnd2, add_zero]
  have hν_im_phi : ∀ R : (lemniscaticTwistCurve d).toAffine.Point,
      ν₂ (cmTwoIsogenyHom d hd R) = 0 := by
    intro R
    cases hφ : cmTwoIsogenyHom d hd R with
    | zero => exact map_zero ν₂
    | @some X Y hQ =>
        by_cases hX : X = 0
        · have hY : Y = 0 := by
            have heq := (lemniscaticTwist_nonsingular_iff hd'_ne X Y).mp hQ
            rw [hX] at heq; nlinarith
          have hQT : (WeierstrassCurve.Affine.Point.some hQ :
              (lemniscaticTwistCurve (-4 * d)).toAffine.Point) = cmTwoTorsionPt hd'_ne := by
            dsimp [cmTwoTorsionPt]
            rw [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hX, hY⟩
          rw [hQT, hν_T0']
        · rcases ((cmTwoIsogeny_dual_comp_ker_and_image d hd).2.2.2.2.2 hQ hX).mp ⟨R, hφ⟩ with
            ⟨T, hT_ne, hX_sq⟩
          dsimp [ν₂, cmDualTwoAdicParityHom, kummerConnectingHom, kummerConnectingFun]
          rw [if_neg hX, hX_sq]
          exact ratPrimeParity_sq 2 hT_ne
  have hν_R1 : ν₂ (biSquareLemDualR1 a b hab) = 1 := by
    have hsub_ne : (a : ℚ) - (b : ℚ) ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hne)
    have hX_ne : 2 * ((a : ℚ) - (b : ℚ)) ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 hsub_ne)
    dsimp [ν₂, biSquareLemDualR1, cmDualTwoAdicParityHom, kummerConnectingHom, kummerConnectingFun]
    rw [if_neg hX_ne]
    dsimp only
    rw [ratPrimeParity_mul 2 (by norm_num) (pow_ne_zero 2 hsub_ne)]
    change ratPrimeParity 2 ((2 : ℕ) : ℚ) + ratPrimeParity 2 (((a : ℚ) - (b : ℚ)) ^ 2) = 1
    rw [ratPrimeParity_self 2, ratPrimeParity_sq 2 hsub_ne, add_zero]
  refine ⟨fun P ⟨m, hm⟩ => htwo_pow_tors m P hm, hdual_sum, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hrel : g 0 • Q₁ + g 1 • Q₂ = 0 := by
    simpa [Fin.sum_univ_two] using hg
  by_contra hnot_zero
  push_neg at hnot_zero
  have hcb_ne : (g 0 - g 1) ≠ 0 ∨ g 1 ≠ 0 := by
    rcases Fin.exists_fin_two.mp hnot_zero with h0 | h1
    · by_cases hg1 : g 1 = 0
      · left; omega
      · right; exact hg1
    · right; exact h1
  rcases int_factor_two_pow_pair hcb_ne with ⟨r, c', b', hc_eq, hb_eq, hodd_pair⟩
  have hcomb : ((2 : ℤ) ^ r) • (c' • Q₁ + b' • S) = 0 := by
    have h1 : (g 0 - g 1) • Q₁ + g 1 • S = 0 := by
      dsimp [S]
      calc (g 0 - g 1) • Q₁ + g 1 • (Q₁ + Q₂)
          = ((g 0 - g 1) + g 1) • Q₁ + g 1 • Q₂ := by rw [zsmul_add, ← add_assoc, ← add_zsmul]
        _ = g 0 • Q₁ + g 1 • Q₂ := by rw [sub_add_cancel]
        _ = 0 := hrel
    rw [hc_eq, hb_eq, mul_zsmul, mul_zsmul, ← zsmul_add] at h1
    exact h1
  have hcomb_nat : (2 ^ r) • (c' • Q₁ + b' • S) = 0 := by
    have hcast : (((2 ^ r : ℕ) : ℤ)) • (c' • Q₁ + b' • S) = 0 := by
      simpa using hcomb
    rwa [natCast_zsmul] at hcast
  have hmem_tors := htwo_pow_tors r (c' • Q₁ + b' • S) hcomb_nat
  have hzsmul_σ : ∀ (k : ℤ) (P : (lemniscaticTwistCurve d).toAffine.Point),
      σ (k • P) = (k : ZMod 2) * σ P := by
    intro k P
    rw [map_zsmul, zsmul_eq_mul]
  by_cases hc_ev : Even c'
  · have hb_odd : ¬ Even b' := hodd_pair.resolve_left (not_not.mpr hc_ev)
    rcases hc_ev with ⟨c'', hc''⟩
    rcases Int.even_or_odd b' with hb_e | ⟨b'', hb''⟩
    · exact absurd hb_e hb_odd
    · have hσ0 : σ (c' • Q₁ + b' • S) = 0 := by
        rw [map_add, hzsmul_σ, hzsmul_σ, hσ_Q1, hσ_S, mul_zero, add_zero, mul_one]
        rw [show c' = 2 * c'' by omega]; push_cast
        rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
      have h0 : c' • Q₁ + b' • S = 0 := by
        rcases hmem_tors with h0 | hT
        · exact h0
        · exfalso; rw [hT, hσ_T0] at hσ0; exact one_ne_zero hσ0
      let R : (lemniscaticTwistCurve d).toAffine.Point := -(c'' • Q₁ + b'' • S)
      have hS_2R : S = R + R := by
        dsimp [R]
        have hlin : (2 * c'') • Q₁ + (2 * b'' + 1) • S = 0 := by
          simpa [show c' = 2 * c'' by omega, hb''] using h0
        calc S = ((2 * c'') • Q₁ + (2 * b'' + 1) • S) - (2 * c'') • Q₁ - (2 * b'') • S := by
              rw [add_zsmul, one_zsmul]; abel
          _ = 0 - (2 * c'') • Q₁ - (2 * b'') • S := by rw [hlin]
          _ = -(c'' • Q₁ + b'' • S) + -(c'' • Q₁ + b'' • S) := by
              rw [two_mul, two_mul, add_zsmul, add_zsmul]; abel
      have hker_diff : cmDualTwoIsogenyHom d hd
          ((-biSquareLemDualR1 a b hab) - cmTwoIsogenyHom d hd R) = 0 := by
        rw [map_sub, hS_dual, (cmTwoIsogeny_dual_comp_ker_and_image d hd).1 R, hS_2R, sub_self]
      rcases ((cmTwoIsogeny_dual_comp_ker_and_image d hd).2.2.2.1 _).mp hker_diff with hdiff0 | hdiffT
      · have h1 := congrArg ν₂ (sub_eq_zero.mp hdiff0)
        rw [map_neg, hν_R1, hν_im_phi] at h1
        exact absurd h1 (by decide)
      · have h1 := congrArg ν₂ hdiffT
        rw [map_sub, map_neg, hν_R1, hν_im_phi, sub_zero, hν_T0'] at h1
        exact absurd h1 (by decide)
  · rcases Int.even_or_odd c' with hc_e | ⟨c'', hc''⟩
    · exact absurd hc_e hc_ev
    · have hσ1 : σ (c' • Q₁ + b' • S) = 1 := by
        rw [map_add, hzsmul_σ, hzsmul_σ, hσ_Q1, hσ_S, mul_zero, add_zero, mul_one, hc'']
        push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
      have hT : c' • Q₁ + b' • S = cmTwoTorsionPt hd := by
        rcases hmem_tors with h0 | hT
        · exfalso; rw [h0, map_zero] at hσ1; exact zero_ne_one hσ1
        · exact hT
      have hT_neg : -cmTwoTorsionPt hd = cmTwoTorsionPt hd := by
        calc -cmTwoTorsionPt hd
            = (cmTwoTorsionPt hd + cmTwoTorsionPt hd) - cmTwoTorsionPt hd := by
              rw [cmTwoTorsionPt_add_self hd, zero_sub]
          _ = cmTwoTorsionPt hd := by abel
      rcases Int.even_or_odd b' with ⟨b'', hb''⟩ | ⟨b'', hb''⟩
      · let R : (lemniscaticTwistCurve d).toAffine.Point := -(c'' • Q₁ + b'' • S)
        have hQ1T_eq : Q₁ + cmTwoTorsionPt hd = R + R := by
          have hlin : (2 * c'' + 1) • Q₁ + (2 * b'') • S = cmTwoTorsionPt hd := by
            simpa [hc'', show b' = 2 * b'' by omega] using hT
          dsimp [R]
          calc Q₁ + cmTwoTorsionPt hd
              = Q₁ - (-cmTwoTorsionPt hd) := by abel
            _ = Q₁ - cmTwoTorsionPt hd := by rw [hT_neg]
            _ = Q₁ - ((2 * c'' + 1) • Q₁ + (2 * b'') • S) := by rw [← hlin]
            _ = -(c'' • Q₁ + b'' • S) + -(c'' • Q₁ + b'' • S) := by
                rw [add_zsmul, one_zsmul, two_mul, two_mul, add_zsmul, add_zsmul]; abel
        exact hQ1_T0_not_im ⟨cmTwoIsogenyHom d hd R,
          by rw [(cmTwoIsogeny_dual_comp_ker_and_image d hd).1 R, hQ1T_eq]⟩
      · let R : (lemniscaticTwistCurve d).toAffine.Point := -(c'' • Q₁ + b'' • S)
        have hQ1T_eq : Q₁ + cmTwoTorsionPt hd = (R + R) - S := by
          have hlin : (2 * c'' + 1) • Q₁ + (2 * b'' + 1) • S = cmTwoTorsionPt hd := by
            simpa [hc'', hb''] using hT
          dsimp [R]
          calc Q₁ + cmTwoTorsionPt hd
              = Q₁ - (-cmTwoTorsionPt hd) := by abel
            _ = Q₁ - cmTwoTorsionPt hd := by rw [hT_neg]
            _ = Q₁ - ((2 * c'' + 1) • Q₁ + (2 * b'' + 1) • S) := by rw [← hlin]
            _ = (-(c'' • Q₁ + b'' • S) + -(c'' • Q₁ + b'' • S)) - S := by
                rw [add_zsmul, one_zsmul, add_zsmul, one_zsmul, two_mul, two_mul, add_zsmul, add_zsmul]
                abel
        apply hQ1_T0_not_im
        refine ⟨cmTwoIsogenyHom d hd R + biSquareLemDualR1 a b hab, ?_⟩
        rw [map_add, (cmTwoIsogeny_dual_comp_ker_and_image d hd).1 R, hdual_sum, hQ1T_eq]
        rfl

private lemma nat_not_isSquare_rat_of_strict_between {N m : ℕ}
    (hlo : m ^ 2 < N) (hhi : N < (m + 1) ^ 2) :
    ¬ IsSquare (N : ℚ) := by
  rintro ⟨q, hq⟩
  have hden1 : q.den = 1 := by
    by_contra hne1
    have hgt1 : 1 < q.den := Nat.lt_of_le_of_ne q.pos (Ne.symm hne1)
    let p := q.den.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ q.den := Nat.minFac_dvd q.den
    have hdiv : ((q.num : ℚ) / (q.den : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) = (N : ℚ) := by
      have hq' := hq.symm
      rwa [← q.num_div_den] at hq'
    have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hmul_q : (q.num : ℚ) ^ 2 = (N : ℚ) * (q.den : ℚ) ^ 2 := by
      have hqd2 : (q.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hqd_ne
      apply mul_right_cancel₀ (b := ((q.den : ℚ) ^ 2)⁻¹) (inv_ne_zero hqd2)
      calc (q.num : ℚ) ^ 2 * ((q.den : ℚ) ^ 2)⁻¹
          = ((q.num : ℚ) / (q.den : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) := by ring
        _ = (N : ℚ) := hdiv
        _ = (N : ℚ) * (q.den : ℚ) ^ 2 * ((q.den : ℚ) ^ 2)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hqd2, mul_one]
    have hmul_z : q.num ^ 2 = (N : ℤ) * (q.den : ℤ) ^ 2 := by exact_mod_cast hmul_q
    have hp_num2 : (p : ℤ) ∣ q.num ^ 2 := by
      refine ⟨(N : ℤ) * ((q.den / p : ℕ) : ℤ) * (q.den : ℤ), ?_⟩
      have hd : (q.den : ℤ) = (p : ℤ) * ((q.den / p : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hpdvd).symm
      rw [hmul_z, hd]; ring
    have hp_num : (p : ℤ) ∣ q.num := Int.Prime.dvd_pow' hp hp_num2
    have hp_nat : p ∣ q.num.natAbs := Int.ofNat_dvd_left.mp hp_num
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hp_nat hpdvd q.reduced
  have hq_int : q = (q.num : ℚ) := by
    conv_lhs => rw [← q.num_div_den, hden1]
    simp
  have hz : (N : ℤ) = q.num ^ 2 := by
    rw [hq_int] at hq
    have : (N : ℚ) = (q.num : ℚ) ^ 2 := by simpa [sq] using hq
    exact_mod_cast this
  have hnat_sq : N = q.num.natAbs ^ 2 := by
    have := congrArg Int.natAbs hz
    simpa [Int.natAbs_pow] using this
  let u := q.num.natAbs
  change N = u ^ 2 at hnat_sq
  rw [hnat_sq] at hlo hhi
  have hlt1 : m < u := by nlinarith
  have hlt2 : u < m + 1 := by nlinarith
  omega

/-- **Unconditional Infinite Lemniscatic Quartic-Norm Rank-`≥ 2` Sequence (`∀ n ≥ 1`)**:
For **every** natural number `n ≥ 1`, setting `k = 2 n` gives `d_n = (1 + 4 n^2 i)(1 - 4 n^2 i) = 1 + 16 n^4`
(`n = 1 ↦ 17`, `n = 2 ↦ 257`, `n = 3 ↦ 1297`, `n = 4 ↦ 4097`, …), and on
`E_lem^(1 + 16 n^4) : y^2 = x^3 - (1 + 16 n^4) x`:
1. `E_lem^(1 + 16 n^4)(ℚ)[2^∞] = {0, T₀} ≅ ℤ/2ℤ`;
2. `Q₁(1, 2 n) = (-1, 4 n^2)` and `Q₂(1, 2 n) = (-4 n^2, -2 n)` satisfy
   **`LinearIndependent ℤ ![Q₁(1, 2 n), Q₂(1, 2 n)]`** unconditionally (`rk_ℤ ≥ 2`);
3. Moreover, the two-variable prime `97 = (3^2 + 2^2 i)(3^2 - 2^2 i) = 3^4 + 2^4` likewise satisfies
   `LinearIndependent ℤ ![(-9, 12), (-4, -18)]` unconditionally on `E_lem^(97)`. -/
theorem infinite_lemniscatic_evenSquare_rank_ge_two :
    (∀ (n : ℕ), 1 ≤ n →
      let b : ℤ := 2 * (n : ℤ)
      let hab : ((1 : ℤ) ^ 4 + b ^ 4 : ℤ) ≠ 0 := by positivity
      let hd : biSquareGaussParam 1 b ≠ 0 := by
        unfold biSquareGaussParam; exact Int.cast_ne_zero.mpr hab
      Zsqrtd.norm (⟨1, 4 * (n : ℤ) ^ 2⟩ : GaussianInt) = 1 + 16 * (n : ℤ) ^ 4 ∧
      (∀ P : (lemniscaticTwistCurve (biSquareGaussParam 1 b)).toAffine.Point,
        (∃ m : ℕ, (2 ^ m) • P = 0) → P = 0 ∨ P = cmTwoTorsionPt hd) ∧
      LinearIndependent ℤ ![biSquareLemQ1 1 b hab, biSquareLemQ2 1 b hab]) ∧
    (Zsqrtd.norm (⟨9, 4⟩ : GaussianInt) = 97 ∧
      LinearIndependent ℤ
        ![biSquareLemQ1 3 2 (by decide), biSquareLemQ2 3 2 (by decide)]) := by
  refine ⟨?_, ?_⟩
  · intro n hn
    dsimp only
    have hnorm : Zsqrtd.norm (⟨1, 4 * (n : ℤ) ^ 2⟩ : GaussianInt) = 1 + 16 * (n : ℤ) ^ 4 := by
      simp [Zsqrtd.norm]; ring
    have hnot_sq : ¬ IsSquare (biSquareGaussParam 1 (2 * (n : ℤ))) := by
      have hrew : biSquareGaussParam 1 (2 * (n : ℤ)) = ((1 + 16 * n ^ 4 : ℕ) : ℚ) := by
        unfold biSquareGaussParam; push_cast; ring
      rw [hrew]
      exact nat_not_isSquare_rat_of_strict_between (m := 4 * n ^ 2)
        (by nlinarith) (by nlinarith)
    have hthm := lemniscaticBiSquare_twoPrimaryTorsion_and_rank_ge_two
      (a := 1) (b := 2 * (n : ℤ)) (by decide) (by omega)
      ⟨0, by ring⟩ ⟨(n : ℤ), by ring⟩ hnot_sq
    exact ⟨hnorm, hthm.1, hthm.2.2⟩
  · refine ⟨by decide, ?_⟩
    have hnot_sq97 : ¬ IsSquare (biSquareGaussParam 3 2) := by
      have hrew : biSquareGaussParam 3 2 = ((97 : ℕ) : ℚ) := by
        unfold biSquareGaussParam; norm_num
      rw [hrew]
      exact nat_not_isSquare_rat_of_strict_between (m := 9) (by decide) (by decide)
    exact (lemniscaticBiSquare_twoPrimaryTorsion_and_rank_ge_two
      (a := 3) (b := 2) (by decide) (by decide)
      ⟨1, by ring⟩ ⟨1, by ring⟩ hnot_sq97).2.2

/-!
## 2. General Equianharmonic Rational `3`-Isogeny `(φ_{3,D}, φ̂_{3,D})` & Eisenstein `(2ω - 1)^6 = -27` Collapse
-/

/-- The equianharmonic CM sextic-twist curve `E_equi^(D) : y^2 = x^3 + D` (`j = 0`, CM by `ℤ[ω]`). -/
def equianharmonicTwistCurve {R : Type*} [CommRing R] (D : R) : WeierstrassCurve R :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := D }

lemma equianharmonicTwist_delta_eq {R : Type*} [CommRing R] (D : R) :
    (equianharmonicTwistCurve D).Δ = -432 * D ^ 2 := by
  dsimp [equianharmonicTwistCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma equianharmonicTwist_c4_eq {R : Type*} [CommRing R] (D : R) :
    (equianharmonicTwistCurve D).c₄ = 0 := by
  dsimp [equianharmonicTwistCurve, WeierstrassCurve.c₄,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

lemma equianharmonicTwist_delta_ne_zero {D : ℚ} (hD : D ≠ 0) :
    (equianharmonicTwistCurve D).Δ ≠ 0 := by
  rw [equianharmonicTwist_delta_eq D]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hD)

lemma equianharmonicTwist_nonsingular_iff {D : ℚ} (hD : D ≠ 0) (x y : ℚ) :
    (equianharmonicTwistCurve D).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 + D := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (equianharmonicTwist_delta_ne_zero hD), WeierstrassCurve.Affine.equation_iff]
  dsimp [equianharmonicTwistCurve]
  constructor <;> intro h <;> linarith

/-- **Eisenstein `HalfQuadInt 1` Sextic Isogeny Collapse `(2ω - 1)^6 = -27`**:
In `ℤ[ω]` (`HalfQuadInt 1`, `ω^2 = ω - 1`), `π₃ = 2ω - 1 = √(-3)` satisfies `π₃^2 = -3`,
`N(π₃) = 3`, and `π₃^6 = -27`, collapsing the rational `3`-isogeny target `E_equi^(-27 D)` back to
`E_equi^(D)` over `ℚ(ω)` in exact parallel to `(1 + i)^4 = -4` on `E_lem^(d)`. -/
theorem eisenstein_sqrtNegThree_sextic_collapse :
    let π₃ : HalfQuadInt 1 := ⟨-1, 2⟩
    eisensteinQuadNorm π₃ = 3 ∧
    π₃ ^ 2 = (-3 : HalfQuadInt 1) ∧
    π₃ ^ 6 = (-27 : HalfQuadInt 1) := by
  dsimp only
  refine ⟨by decide, ?_, ?_⟩
  · ext <;> decide
  · ext <;> decide

private lemma equiThreeIsogeny_target_eq {D x y : ℚ} (hx : x ≠ 0)
    (heq : y ^ 2 = x ^ 3 + D) :
    (y * (x ^ 3 - 8 * D) / x ^ 3) ^ 2 = ((x ^ 3 + 4 * D) / x ^ 2) ^ 3 + (-27 * D) := by
  have hx6 : x ^ 6 ≠ 0 := pow_ne_zero 6 hx
  apply mul_right_cancel₀ hx6
  calc (y * (x ^ 3 - 8 * D) / x ^ 3) ^ 2 * x ^ 6
      = y ^ 2 * (x ^ 3 - 8 * D) ^ 2 := by field_simp [hx]
    _ = (x ^ 3 + D) * (x ^ 3 - 8 * D) ^ 2 := by rw [heq]
    _ = (x ^ 3 + 4 * D) ^ 3 + -27 * D * x ^ 6 := by ring
    _ = (((x ^ 3 + 4 * D) / x ^ 2) ^ 3 + (-27 * D)) * x ^ 6 := by field_simp [hx]

/-- Point map of Velu's degree-`3` rational CM isogeny `φ_{3,D} : E_equi^(D)(ℚ) → E_equi^(-27 D)(ℚ)`,
sending `O` and any `x = 0` (`3`-torsion) point to `O`, and `(x, y) ↦ ((x^3 + 4 D)/x^2, y(x^3 - 8 D)/x^3)`. -/
def equiThreeIsogenyFun (D : ℚ) (hD : D ≠ 0) :
    (equianharmonicTwistCurve D).toAffine.Point →
      (equianharmonicTwistCurve (-27 * D)).toAffine.Point
  | 0 => 0
  | .some (x := x) (y := y) hP =>
      if hx : x = 0 then 0
      else
        have heq : y ^ 2 = x ^ 3 + D := (equianharmonicTwist_nonsingular_iff hD x y).mp hP
        have hD' : -27 * D ≠ 0 := mul_ne_zero (by norm_num) hD
        have hns : (equianharmonicTwistCurve (-27 * D)).toAffine.Nonsingular
            ((x ^ 3 + 4 * D) / x ^ 2) (y * (x ^ 3 - 8 * D) / x ^ 3) :=
          (equianharmonicTwist_nonsingular_iff hD' _ _).mpr (equiThreeIsogeny_target_eq hx heq)
        .some hns

private lemma equiThreeIsogenyFun_neg (D : ℚ) (hD : D ≠ 0)
    (P : (equianharmonicTwistCurve D).toAffine.Point) :
    equiThreeIsogenyFun D hD (-P) = -equiThreeIsogenyFun D hD P := by
  cases P with
  | zero => simp [equiThreeIsogenyFun]
  | @some x y hP =>
      rw [WeierstrassCurve.Affine.Point.neg_some]
      by_cases hx : x = 0
      · simp [equiThreeIsogenyFun, hx]
      · simp only [equiThreeIsogenyFun, dif_neg hx]
        rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
        dsimp [equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]
        exact ⟨rfl, by ring⟩

private lemma equiThreeIsogeny_zeroAbscissa_coords {D y₀ x y : ℚ}
    (hx : x ≠ 0) (hy0_ne : y₀ ≠ 0)
    (hc2 : y₀ ^ 2 = D) (heq : y ^ 2 = x ^ 3 + D) :
    let x₃ := 2 * y₀ * (y₀ - y) / x ^ 2
    let y₃ := y₀ * (x ^ 3 + 4 * y₀ ^ 2 - 4 * y₀ * y) / x ^ 3
    (x₃ ^ 3 + 4 * D) / x₃ ^ 2 = (x ^ 3 + 4 * D) / x ^ 2 ∧
    y₃ * (x₃ ^ 3 - 8 * D) / x₃ ^ 3 = y * (x ^ 3 - 8 * D) / x ^ 3 := by
  dsimp only
  have hD_eq : D = y₀ ^ 2 := hc2.symm
  have hx3_eq : x ^ 3 = y ^ 2 - y₀ ^ 2 := by linarith
  have hy_add_ne : y + y₀ ≠ 0 := by
    intro h0
    have hx3_0 : x ^ 3 = 0 := by
      calc x ^ 3 = (y - y₀) * (y + y₀) := by rw [hx3_eq]; ring
        _ = 0 := by rw [h0, mul_zero]
    exact hx (eq_zero_of_pow_eq_zero hx3_0)
  have hx3_simp : 2 * y₀ * (y₀ - y) / x ^ 2 = -2 * y₀ * x / (y + y₀) := by
    rw [div_eq_div_iff (pow_ne_zero 2 hx) hy_add_ne]
    linear_combination 2 * y₀ * hx3_eq
  have hy3_simp : y₀ * (x ^ 3 + 4 * y₀ ^ 2 - 4 * y₀ * y) / x ^ 3 =
      y₀ * (y - 3 * y₀) / (y + y₀) := by
    rw [div_eq_div_iff (pow_ne_zero 3 hx) hy_add_ne]
    calc y₀ * (x ^ 3 + 4 * y₀ ^ 2 - 4 * y₀ * y) * (y + y₀)
        = y₀ * (y ^ 2 - y₀ ^ 2 + 4 * y₀ ^ 2 - 4 * y₀ * y) * (y + y₀) := by rw [hx3_eq]
      _ = y₀ * (y - 3 * y₀) * (y ^ 2 - y₀ ^ 2) := by ring
      _ = y₀ * (y - 3 * y₀) * x ^ 3 := by rw [← hx3_eq]
  rw [hx3_simp, hy3_simp, hD_eq]
  refine ⟨?_, ?_⟩
  · field_simp [hx, hy0_ne, hy_add_ne]
    rw [hx3_eq]; ring
  · field_simp [hx, hy0_ne, hy_add_ne]
    rw [hx3_eq]; ring

private lemma equiThreeIsogenyFun_add_zeroAbscissa (D : ℚ) (hD : D ≠ 0)
    {y₀ : ℚ} (h₀ : (equianharmonicTwistCurve D).toAffine.Nonsingular 0 y₀)
    (P : (equianharmonicTwistCurve D).toAffine.Point) :
    equiThreeIsogenyFun D hD (WeierstrassCurve.Affine.Point.some h₀ + P) =
      equiThreeIsogenyFun D hD P := by
  have hc2 : y₀ ^ 2 = D := by
    have h := (equianharmonicTwist_nonsingular_iff hD 0 y₀).mp h₀
    linarith
  have hy0_ne : y₀ ≠ 0 := fun h => hD (by rw [← hc2, h]; ring)
  cases P with
  | zero =>
      rw [equi_affinePoint_zero_eq, add_zero]
      simp [equiThreeIsogenyFun]
  | @some x y hP =>
      have heq : y ^ 2 = x ^ 3 + D := (equianharmonicTwist_nonsingular_iff hD x y).mp hP
      by_cases hx : x = 0
      · have hy_cases : y = y₀ ∨ y = -y₀ := by
          have : (y - y₀) * (y + y₀) = 0 := by rw [hx] at heq; linarith
          rcases mul_eq_zero.mp this with h1 | h2
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        rcases hy_cases with hy_pos | hy_neg
        · have hP_eq : (WeierstrassCurve.Affine.Point.some hP :
              (equianharmonicTwistCurve D).toAffine.Point) = .some h₀ := by
            rw [WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨hx, hy_pos⟩
          rw [hP_eq]
          have hy_ne_neg : y₀ ≠ (equianharmonicTwistCurve D).toAffine.negY 0 y₀ := by
            dsimp [equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]
            exact fun h => hy0_ne (by linarith)
          rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne_neg]
          have hslope0 : (equianharmonicTwistCurve D).toAffine.slope 0 0 y₀ y₀ = 0 := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg]
            dsimp [equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]; ring
          have haddX0 : (equianharmonicTwistCurve D).toAffine.addX 0 0
              ((equianharmonicTwistCurve D).toAffine.slope 0 0 y₀ y₀) = 0 := by
            rw [hslope0]; dsimp [equianharmonicTwistCurve, WeierstrassCurve.Affine.addX]; ring
          rw [equiThreeIsogenyFun, dif_pos haddX0, equiThreeIsogenyFun, dif_pos rfl]
        · have hy_eq_neg : y₀ = (equianharmonicTwistCurve D).toAffine.negY x y := by
            dsimp [equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]; linarith
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx.symm hy_eq_neg]
          simp [equiThreeIsogenyFun, hx]
      · have hx0_ne : (0 : ℚ) ≠ x := Ne.symm hx
        rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx0_ne]
        have hl : (equianharmonicTwistCurve D).toAffine.slope 0 x y₀ y = (y - y₀) / x := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx0_ne]; ring
        have hy_ne_y0 : y ≠ y₀ := by
          intro hy_eq; rw [hy_eq, hc2] at heq
          have hx3 : x ^ 3 = 0 := by linarith
          exact hx (eq_zero_of_pow_eq_zero hx3)
        have hx3_eq : (equianharmonicTwistCurve D).toAffine.addX 0 x
            ((equianharmonicTwistCurve D).toAffine.slope 0 x y₀ y) =
            2 * y₀ * (y₀ - y) / x ^ 2 := by
          rw [WeierstrassCurve.Affine.addX, hl]
          dsimp [equianharmonicTwistCurve]
          field_simp [hx]
          linear_combination heq - hc2
        have hx3_ne : (equianharmonicTwistCurve D).toAffine.addX 0 x
            ((equianharmonicTwistCurve D).toAffine.slope 0 x y₀ y) ≠ 0 := by
          rw [hx3_eq]
          exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hy0_ne)
            (sub_ne_zero.mpr (Ne.symm hy_ne_y0))) (pow_ne_zero 2 hx)
        have hy3_eq : (equianharmonicTwistCurve D).toAffine.addY 0 x y₀
            ((equianharmonicTwistCurve D).toAffine.slope 0 x y₀ y) =
            y₀ * (x ^ 3 + 4 * y₀ ^ 2 - 4 * y₀ * y) / x ^ 3 := by
          rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hx3_eq, hl]
          dsimp [equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]
          field_simp [hx]
          linear_combination 2 * y₀ * (heq - hc2)
        rw [equiThreeIsogenyFun, dif_neg hx3_ne, equiThreeIsogenyFun, dif_neg hx,
          WeierstrassCurve.Affine.Point.some.injEq, hx3_eq, hy3_eq]
        exact equiThreeIsogeny_zeroAbscissa_coords hx hy0_ne hc2 heq

private lemma equianharmonicTwist_collinear_vieta {D x₁ y₁ x₂ y₂ : ℚ} (hD : D ≠ 0)
    (h₁ : (equianharmonicTwistCurve D).toAffine.Nonsingular x₁ y₁)
    (h₂ : (equianharmonicTwistCurve D).toAffine.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (equianharmonicTwistCurve D).toAffine.negY x₂ y₂)) :
    let W := (equianharmonicTwistCurve D).toAffine
    let l := W.slope x₁ x₂ y₁ y₂
    let b := y₁ - l * x₁
    let x₃ := W.addX x₁ x₂ l
    let y₃ := W.negAddY x₁ x₂ y₁ l
    y₁ = l * x₁ + b ∧
    y₂ = l * x₂ + b ∧
    y₃ = l * x₃ + b ∧
    x₁ + x₂ + x₃ = l ^ 2 ∧
    x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = -2 * l * b ∧
    x₁ * x₂ * x₃ = b ^ 2 - D ∧
    (l * x₃ + b) ^ 2 = x₃ ^ 3 + D := by
  let W := (equianharmonicTwistCurve D).toAffine
  let l := W.slope x₁ x₂ y₁ y₂
  let b := y₁ - l * x₁
  let x₃ := W.addX x₁ x₂ l
  let y₃ := W.negAddY x₁ x₂ y₁ l
  have heq₁ : y₁ ^ 2 = x₁ ^ 3 + D := (equianharmonicTwist_nonsingular_iff hD x₁ y₁).mp h₁
  have heq₂ : y₂ ^ 2 = x₂ ^ 3 + D := (equianharmonicTwist_nonsingular_iff hD x₂ y₂).mp h₂
  have hline₁ : y₁ = l * x₁ + b := by dsimp [b]; ring
  have hline₃ : y₃ = l * x₃ + b := by
    dsimp [y₃, x₃, b, W, equianharmonicTwistCurve, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX]
    ring
  have hC2 : x₁ + x₂ + x₃ = l ^ 2 := by
    dsimp [x₃, W, equianharmonicTwistCurve, WeierstrassCurve.Affine.addX]; ring
  by_cases hx12 : x₁ = x₂
  · have hy_ne_neg : y₁ ≠ W.negY x₂ y₂ := fun hy => hxy ⟨hx12, hy⟩
    have hy12 : y₁ = y₂ := by
      have hsq : (y₁ - y₂) * (y₁ + y₂) = 0 := by rw [← hx12] at heq₂; linarith
      rcases mul_eq_zero.mp hsq with h1 | h2
      · linarith
      · exfalso; apply hy_ne_neg
        dsimp [W, equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]; linarith
    have hy1_ne0 : y₁ ≠ 0 := by
      intro h0; apply hy_ne_neg
      dsimp [W, equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]; linarith
    have hline₂ : y₂ = l * x₂ + b := by rw [← hx12, ← hy12]; exact hline₁
    have hy_ne_self : y₁ ≠ W.negY x₁ y₁ := by
      dsimp [W, equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]
      exact fun h => hy1_ne0 (by linarith)
    have hslope_tan : l = 3 * x₁ ^ 2 / (2 * y₁) := by
      dsimp [l]
      have h1 : W.slope x₁ x₂ y₁ y₂ = W.slope x₁ x₁ y₁ y₁ := by
        congr 1; exact hx12.symm; exact hy12.symm
      rw [h1, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_self]
      dsimp [W, equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]
      field_simp [hy1_ne0]; ring
    have htan : 2 * y₁ * l = 3 * x₁ ^ 2 := by
      rw [hslope_tan]; field_simp [hy1_ne0]
    have hx3_eq : x₃ = l ^ 2 - 2 * x₁ := by rw [← hx12] at hC2; linarith
    have he2 : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = -2 * l * b := by
      rw [← hx12, hx3_eq]; dsimp [b]; linear_combination htan
    have he3 : x₁ * x₂ * x₃ = b ^ 2 - D := by
      rw [← hx12, hx3_eq]; dsimp [b]; linear_combination -heq₁ + x₁ * htan
    have h3 : (l * x₃ + b) ^ 2 = x₃ ^ 3 + D := by
      linear_combination -x₃ ^ 2 * hC2 + x₃ * he2 - he3
    exact ⟨hline₁, hline₂, hline₃, hC2, he2, he3, h3⟩
  · have hline₂ : y₂ = l * x₂ + b := by
      dsimp [b, l]
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx12]
      field_simp [sub_ne_zero.mpr hx12]; ring
    have h1 : (l * x₁ + b) ^ 2 = x₁ ^ 3 + D := by rw [← hline₁]; exact heq₁
    have h2 : (l * x₂ + b) ^ 2 = x₂ ^ 3 + D := by rw [← hline₂]; exact heq₂
    have hdiff : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - l ^ 2 * (x₁ + x₂) - 2 * l * b) = 0 := by
      linear_combination h2 - h1
    have hq : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - l ^ 2 * (x₁ + x₂) - 2 * l * b = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hx12)
    have hx3_eq : x₃ = l ^ 2 - x₁ - x₂ := by linarith
    have he2 : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = -2 * l * b := by
      rw [hx3_eq]; linear_combination -hq
    have he3 : x₁ * x₂ * x₃ = b ^ 2 - D := by
      rw [hx3_eq]; linear_combination -h1 - x₁ * hq
    have h3 : (l * x₃ + b) ^ 2 = x₃ ^ 3 + D := by
      linear_combination -x₃ ^ 2 * hC2 + x₃ * he2 - he3
    exact ⟨hline₁, hline₂, hline₃, hC2, he2, he3, h3⟩

private lemma equiThreeIsogeny_collinear_vieta {D x₁ y₁ x₂ y₂ x₃ y₃ l b : ℚ}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0)
    (heq₁ : y₁ ^ 2 = x₁ ^ 3 + D) (heq₂ : y₂ ^ 2 = x₂ ^ 3 + D)
    (hline₁ : y₁ = l * x₁ + b) (hline₂ : y₂ = l * x₂ + b) (hline₃ : y₃ = l * x₃ + b)
    (hC2 : x₁ + x₂ + x₃ = l ^ 2)
    (he2 : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = -2 * l * b)
    (he3 : x₁ * x₂ * x₃ = b ^ 2 - D)
    (heq₃ : (l * x₃ + b) ^ 2 = x₃ ^ 3 + D) :
    let X₁ := (x₁ ^ 3 + 4 * D) / x₁ ^ 2
    let Y₁ := y₁ * (x₁ ^ 3 - 8 * D) / x₁ ^ 3
    let X₂ := (x₂ ^ 3 + 4 * D) / x₂ ^ 2
    let Y₂ := y₂ * (x₂ ^ 3 - 8 * D) / x₂ ^ 3
    let X₃ := (x₃ ^ 3 + 4 * D) / x₃ ^ 2
    let Y₃ := y₃ * (x₃ ^ 3 - 8 * D) / x₃ ^ 3
    let L := l * (b ^ 2 + 3 * D) / (b ^ 2 - D)
    let B := (b * (b ^ 2 - 9 * D) - 4 * D * l ^ 3) / (b ^ 2 - D)
    Y₁ = L * X₁ + B ∧
    Y₂ = L * X₂ + B ∧
    Y₃ = L * X₃ + B ∧
    X₁ + X₂ + X₃ = L ^ 2 ∧
    (X₁ = X₂ → 2 * Y₁ * L = 3 * X₁ ^ 2) := by
  dsimp only
  have hbd_ne : b ^ 2 - D ≠ 0 := by
    rw [← he3]
    exact mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃
  let X₁ := (x₁ ^ 3 + 4 * D) / x₁ ^ 2
  let Y₁ := y₁ * (x₁ ^ 3 - 8 * D) / x₁ ^ 3
  let X₂ := (x₂ ^ 3 + 4 * D) / x₂ ^ 2
  let Y₂ := y₂ * (x₂ ^ 3 - 8 * D) / x₂ ^ 3
  let X₃ := (x₃ ^ 3 + 4 * D) / x₃ ^ 2
  let Y₃ := y₃ * (x₃ ^ 3 - 8 * D) / x₃ ^ 3
  let L := l * (b ^ 2 + 3 * D) / (b ^ 2 - D)
  let B := (b * (b ^ 2 - 9 * D) - 4 * D * l ^ 3) / (b ^ 2 - D)
  have hline_target : ∀ {x y : ℚ}, x ≠ 0 → y = l * x + b →
      (l * x + b) ^ 2 = x ^ 3 + D →
      y * (x ^ 3 - 8 * D) / x ^ 3 = L * ((x ^ 3 + 4 * D) / x ^ 2) + B := by
    intro x y hx hy heq_x
    rw [hy]; dsimp [L, B]
    field_simp [hx, hbd_ne]
    linear_combination 4 * D * (l * x - 2 * b) * heq_x
  have hL₁ : Y₁ = L * X₁ + B := hline_target hx₁ hline₁ (by rw [← hline₁]; exact heq₁)
  have hL₂ : Y₂ = L * X₂ + B := hline_target hx₂ hline₂ (by rw [← hline₂]; exact heq₂)
  have hL₃ : Y₃ = L * X₃ + B := hline_target hx₃ hline₃ heq₃
  have hprod_ne : x₁ * x₂ * x₃ ≠ 0 := mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃
  have hsumX : X₁ + X₂ + X₃ = L ^ 2 := by
    have hsym1 : X₁ + X₂ + X₃ =
        ((x₁ + x₂ + x₃) * (x₁ * x₂ * x₃) ^ 2 +
          4 * D * ((x₁ * x₂ + x₂ * x₃ + x₃ * x₁) ^ 2 -
            2 * (x₁ + x₂ + x₃) * (x₁ * x₂ * x₃))) /
          (x₁ * x₂ * x₃) ^ 2 := by
      dsimp [X₁, X₂, X₃]
      rw [div_add_div _ _ (pow_ne_zero 2 hx₁) (pow_ne_zero 2 hx₂),
        div_add_div _ _ (mul_ne_zero (pow_ne_zero 2 hx₁) (pow_ne_zero 2 hx₂)) (pow_ne_zero 2 hx₃),
        div_eq_div_iff
          (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx₁) (pow_ne_zero 2 hx₂)) (pow_ne_zero 2 hx₃))
          (pow_ne_zero 2 hprod_ne)]
      ring
    rw [hsym1, hC2, he2, he3]
    dsimp [L]
    rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hbd_ne) (pow_ne_zero 2 hbd_ne)]
    ring
  have he2X : X₁ * X₂ + X₂ * X₃ + X₃ * X₁ = -2 * L * B := by
    have hsym2 : X₁ * X₂ + X₂ * X₃ + X₃ * X₁ =
        ((x₁ * x₂ * x₃) ^ 2 * (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) +
          4 * D * ((x₁ + x₂ + x₃) * ((x₁ * x₂ + x₂ * x₃ + x₃ * x₁) ^ 2 -
            2 * (x₁ + x₂ + x₃) * (x₁ * x₂ * x₃)) -
            (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) * (x₁ * x₂ * x₃)) +
          16 * D ^ 2 * ((x₁ + x₂ + x₃) ^ 2 -
            2 * (x₁ * x₂ + x₂ * x₃ + x₃ * x₁))) /
          (x₁ * x₂ * x₃) ^ 2 := by
      dsimp [X₁, X₂, X₃]
      rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
        div_add_div _ _ (mul_ne_zero (pow_ne_zero 2 hx₁) (pow_ne_zero 2 hx₂))
          (mul_ne_zero (pow_ne_zero 2 hx₂) (pow_ne_zero 2 hx₃)),
        div_add_div _ _
          (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx₁) (pow_ne_zero 2 hx₂))
            (mul_ne_zero (pow_ne_zero 2 hx₂) (pow_ne_zero 2 hx₃)))
          (mul_ne_zero (pow_ne_zero 2 hx₃) (pow_ne_zero 2 hx₁)),
        div_eq_div_iff
          (mul_ne_zero
            (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx₁) (pow_ne_zero 2 hx₂))
              (mul_ne_zero (pow_ne_zero 2 hx₂) (pow_ne_zero 2 hx₃)))
            (mul_ne_zero (pow_ne_zero 2 hx₃) (pow_ne_zero 2 hx₁)))
          (pow_ne_zero 2 hprod_ne)]
      ring
    rw [hsym2, hC2, he2, he3]
    dsimp [L, B]
    field_simp [hbd_ne]
    ring
  have htanL : X₁ = X₂ → 2 * Y₁ * L = 3 * X₁ ^ 2 := by
    intro hX12
    have hX3_eq : X₃ = L ^ 2 - 2 * X₁ := by rw [← hX12] at hsumX; linarith
    have hB_eq : B = Y₁ - L * X₁ := by linarith [hL₁]
    have he2X' : X₁ * X₁ + X₁ * (L ^ 2 - 2 * X₁) + (L ^ 2 - 2 * X₁) * X₁ =
        -2 * L * (Y₁ - L * X₁) := by
      calc X₁ * X₁ + X₁ * (L ^ 2 - 2 * X₁) + (L ^ 2 - 2 * X₁) * X₁
          = X₁ * X₂ + X₂ * X₃ + X₃ * X₁ := by rw [← hX12, ← hX3_eq]
        _ = -2 * L * B := he2X
        _ = -2 * L * (Y₁ - L * X₁) := by rw [hB_eq]
    linear_combination he2X'
  exact ⟨hL₁, hL₂, hL₃, hsumX, htanL⟩

/-- **General Equianharmonic Degree-`3` Isogeny Homomorphism `φ_{3,D} : E_equi^(D)(ℚ) →+ E_equi^(-27 D)(ℚ)`**:
For every `D ∈ ℚ \ {0}`, Velu's degree-`3` map `equiThreeIsogenyFun D hD` is an exact group
homomorphism on Mathlib's `WeierstrassCurve.Affine.Point`. -/
def equiThreeIsogenyHom (D : ℚ) (hD : D ≠ 0) :
    (equianharmonicTwistCurve D).toAffine.Point →+
      (equianharmonicTwistCurve (-27 * D)).toAffine.Point where
  toFun := equiThreeIsogenyFun D hD
  map_zero' := rfl
  map_add' := by
    intro P₁ P₂
    let W := (equianharmonicTwistCurve D).toAffine
    let W' := (equianharmonicTwistCurve (-27 * D)).toAffine
    cases P₁ with
    | zero =>
        rw [equi_affinePoint_zero_eq, zero_add]
        exact (zero_add _).symm
    | @some x₁ y₁ h₁ =>
        cases P₂ with
        | zero =>
            rw [equi_affinePoint_zero_eq, add_zero]
            exact (add_zero _).symm
        | @some x₂ y₂ h₂ =>
            by_cases hx₁ : x₁ = 0
            · have h₁0 : W.Nonsingular 0 y₁ := by rwa [← hx₁]
              have hP1 : (WeierstrassCurve.Affine.Point.some h₁ : W.Point) = .some h₁0 := by
                rw [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx₁, rfl⟩
              have hφ1 : equiThreeIsogenyFun D hD (.some h₁0) = 0 := by simp [equiThreeIsogenyFun]
              rw [hP1, hφ1, zero_add]
              exact equiThreeIsogenyFun_add_zeroAbscissa D hD h₁0 (.some h₂)
            · by_cases hx₂ : x₂ = 0
              · have h₂0 : W.Nonsingular 0 y₂ := by rwa [← hx₂]
                have hP2 : (WeierstrassCurve.Affine.Point.some h₂ : W.Point) = .some h₂0 := by
                  rw [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx₂, rfl⟩
                have hφ2 : equiThreeIsogenyFun D hD (.some h₂0) = 0 := by simp [equiThreeIsogenyFun]
                rw [hP2, hφ2, add_zero, add_comm]
                exact equiThreeIsogenyFun_add_zeroAbscissa D hD h₂0 (.some h₁)
              · by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
                · have hneg : (WeierstrassCurve.Affine.Point.some h₁ : W.Point) = -(.some h₂) := by
                    rw [WeierstrassCurve.Affine.Point.neg_some,
                      WeierstrassCurve.Affine.Point.some.injEq]
                    exact hxy
                  have hadd0 : (WeierstrassCurve.Affine.Point.some h₁ : W.Point) + .some h₂ = 0 :=
                    WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2
                  rw [hadd0, hneg, equiThreeIsogenyFun_neg, neg_add_cancel]
                  rfl
                · let l := W.slope x₁ x₂ y₁ y₂
                  let b := y₁ - l * x₁
                  let x₃ := W.addX x₁ x₂ l
                  let y₃ := W.negAddY x₁ x₂ y₁ l
                  by_cases hx₃ : x₃ = 0
                  · have h₃ : W.Nonsingular 0 (W.addY x₁ x₂ y₁ l) := by
                      have hns : W.Nonsingular x₃ (W.addY x₁ x₂ y₁ l) :=
                        WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
                      rwa [hx₃] at hns
                    have hsum_0 : (WeierstrassCurve.Affine.Point.some h₁ : W.Point) + .some h₂ =
                        .some h₃ := by
                      rw [WeierstrassCurve.Affine.Point.add_some hxy]
                      rw [WeierstrassCurve.Affine.Point.some.injEq]
                      exact ⟨hx₃, rfl⟩
                    have hP₁_eq : (WeierstrassCurve.Affine.Point.some h₁ : W.Point) =
                        .some h₃ + -(.some h₂) := by
                      calc (WeierstrassCurve.Affine.Point.some h₁ : W.Point)
                          = ((WeierstrassCurve.Affine.Point.some h₁ : W.Point) + .some h₂) +
                              -(.some h₂) := by abel
                        _ = .some h₃ + -(.some h₂) := by rw [hsum_0]
                    rw [hsum_0, hP₁_eq, equiThreeIsogenyFun_add_zeroAbscissa D hD h₃,
                      equiThreeIsogenyFun_neg]
                    dsimp [equiThreeIsogenyFun]
                    exact (neg_add_cancel _).symm
                  · have heq₁ : y₁ ^ 2 = x₁ ^ 3 + D :=
                      (equianharmonicTwist_nonsingular_iff hD x₁ y₁).mp h₁
                    have heq₂ : y₂ ^ 2 = x₂ ^ 3 + D :=
                      (equianharmonicTwist_nonsingular_iff hD x₂ y₂).mp h₂
                    rcases equianharmonicTwist_collinear_vieta hD h₁ h₂ hxy with
                      ⟨hline₁, hline₂, hline₃, hC2, he2, he3, heq₃⟩
                    rcases equiThreeIsogeny_collinear_vieta hx₁ hx₂ hx₃ heq₁ heq₂
                      hline₁ hline₂ hline₃ hC2 he2 he3 heq₃ with
                      ⟨hL₁, hL₂, hL₃, hsumX, htanL⟩
                    let X₁ := (x₁ ^ 3 + 4 * D) / x₁ ^ 2
                    let Y₁ := y₁ * (x₁ ^ 3 - 8 * D) / x₁ ^ 3
                    let X₂ := (x₂ ^ 3 + 4 * D) / x₂ ^ 2
                    let Y₂ := y₂ * (x₂ ^ 3 - 8 * D) / x₂ ^ 3
                    let X₃ := (x₃ ^ 3 + 4 * D) / x₃ ^ 2
                    let Y₃ := y₃ * (x₃ ^ 3 - 8 * D) / x₃ ^ 3
                    let L := l * (b ^ 2 + 3 * D) / (b ^ 2 - D)
                    let B := (b * (b ^ 2 - 9 * D) - 4 * D * l ^ 3) / (b ^ 2 - D)
                    change Y₁ = L * X₁ + B at hL₁
                    change Y₂ = L * X₂ + B at hL₂
                    change Y₃ = L * X₃ + B at hL₃
                    change X₁ + X₂ + X₃ = L ^ 2 at hsumX
                    change X₁ = X₂ → 2 * Y₁ * L = 3 * X₁ ^ 2 at htanL
                    rw [WeierstrassCurve.Affine.Point.add_some hxy]
                    have hy₃_add : W.addY x₁ x₂ y₁ l = -y₃ := by
                      dsimp [y₃, W, equianharmonicTwistCurve, WeierstrassCurve.Affine.addY,
                        WeierstrassCurve.Affine.negY]
                      ring
                    have hY₃_add : (W.addY x₁ x₂ y₁ l) * (x₃ ^ 3 - 8 * D) / x₃ ^ 3 = -Y₃ := by
                      rw [hy₃_add]; dsimp [Y₃]; ring
                    have hx₃' : W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) ≠ 0 := hx₃
                    simp only [equiThreeIsogenyFun, dif_neg hx₁, dif_neg hx₂, dif_neg hx₃']
                    by_cases hXY_opp : X₁ = X₂ ∧ Y₁ = W'.negY X₂ Y₂
                    · exfalso
                      have hY12_eq : Y₁ = Y₂ := by rw [hL₁, hL₂, hXY_opp.1]
                      have hY1_neg : Y₁ = -Y₂ := by
                        have hn := hXY_opp.2
                        dsimp [W', equianharmonicTwistCurve, WeierstrassCurve.Affine.negY] at hn
                        linarith
                      have hY1_0 : Y₁ = 0 := by linarith
                      have htan0 : 2 * Y₁ * L = 3 * X₁ ^ 2 := htanL hXY_opp.1
                      have hX1_sq0 : X₁ ^ 2 = 0 := by rw [hY1_0] at htan0; linarith
                      have hX1_0 : X₁ = 0 := eq_zero_of_pow_eq_zero hX1_sq0
                      have hE1 : Y₁ ^ 2 = X₁ ^ 3 + (-27 * D) :=
                        equiThreeIsogeny_target_eq hx₁ heq₁
                      have hE1' : (0 : ℚ) ^ 2 = (0 : ℚ) ^ 3 + (-27 * D) := by
                        simpa only [hY1_0, hX1_0] using hE1
                      apply hD; linarith
                    · rw [WeierstrassCurve.Affine.Point.add_some hXY_opp,
                        WeierstrassCurve.Affine.Point.some.injEq]
                      have hslope_L : W'.slope X₁ X₂ Y₁ Y₂ = L := by
                        by_cases hX12 : X₁ = X₂
                        · have hY_ne : Y₁ ≠ W'.negY X₂ Y₂ := fun hy => hXY_opp ⟨hX12, hy⟩
                          have hY12_eq : Y₁ = Y₂ := by rw [hL₁, hL₂, hX12]
                          have hY1_ne0 : Y₁ ≠ 0 := by
                            intro h0; apply hY_ne
                            dsimp [W', equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]
                            linarith
                          have hY1_ne_self : Y₁ ≠ W'.negY X₁ Y₁ := by
                            dsimp [W', equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]
                            exact fun h => hY1_ne0 (by linarith)
                          have hslope1 : W'.slope X₁ X₂ Y₁ Y₂ = W'.slope X₁ X₁ Y₁ Y₁ := by
                            congr 1; exact hX12.symm; exact hY12_eq.symm
                          rw [hslope1, WeierstrassCurve.Affine.slope_of_Y_ne rfl hY1_ne_self]
                          dsimp [W', equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]
                          have htan := htanL hX12
                          have h2Y : Y₁ - (-Y₁ - 0 * X₁ - 0) ≠ 0 := by
                            intro h0; apply hY1_ne0; linarith
                          rw [div_eq_iff h2Y]
                          linear_combination -htan
                        · rw [WeierstrassCurve.Affine.slope_of_X_ne hX12]
                          rw [hL₁, hL₂, div_eq_iff (sub_ne_zero.mpr hX12)]
                          ring
                      have hX₃_def : ((W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)) ^ 3 + 4 * D) /
                          (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)) ^ 2 = X₃ := rfl
                      have hY₃_add' : (W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂)) *
                          ((W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)) ^ 3 - 8 * D) /
                          (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)) ^ 3 = -Y₃ := hY₃_add
                      rw [hslope_L, hX₃_def, hY₃_add']
                      rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
                        WeierstrassCurve.Affine.negAddY]
                      dsimp [W', equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]
                      have hX3_eq : X₃ = L ^ 2 - X₁ - X₂ := by linarith [hsumX]
                      rw [hL₁, hL₃, hX3_eq]
                      exact ⟨by ring, by ring⟩

/-- Scaling isomorphism `(X', Y') ↦ (X' / 9, Y' / 27)` from `E_equi^(729 D)` to `E_equi^(D)`. -/
def equiSexticScaleHom (D : ℚ) (hD : D ≠ 0) :
    (equianharmonicTwistCurve (729 * D)).toAffine.Point →+
      (equianharmonicTwistCurve D).toAffine.Point where
  toFun
    | 0 => 0
    | .some (x := X') (y := Y') hP =>
        have hns : (equianharmonicTwistCurve D).toAffine.Nonsingular (X' / 9) (Y' / 27) := by
          have hD729 : 729 * D ≠ 0 := mul_ne_zero (by norm_num) hD
          have heq := (equianharmonicTwist_nonsingular_iff hD729 X' Y').mp hP
          rw [equianharmonicTwist_nonsingular_iff hD]
          linear_combination (1 / 729 : ℚ) * heq
        .some hns
  map_zero' := rfl
  map_add' := by
    intro P₁ P₂
    let W729 := (equianharmonicTwistCurve (729 * D)).toAffine
    let W := (equianharmonicTwistCurve D).toAffine
    cases P₁ with
    | zero =>
        rw [equi_affinePoint_zero_eq, zero_add]
        exact (zero_add _).symm
    | @some x₁ y₁ h₁ =>
        cases P₂ with
        | zero =>
            rw [equi_affinePoint_zero_eq, add_zero]
            exact (add_zero _).symm
        | @some x₂ y₂ h₂ =>
            by_cases hxy : x₁ = x₂ ∧ y₁ = W729.negY x₂ y₂
            · have hxy' : x₁ / 9 = x₂ / 9 ∧ y₁ / 27 = W.negY (x₂ / 9) (y₂ / 27) := by
                dsimp [W729, W, equianharmonicTwistCurve, WeierstrassCurve.Affine.negY] at hxy ⊢
                exact ⟨by linarith [hxy.1], by linarith [hxy.2]⟩
              rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
                WeierstrassCurve.Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
            · have hxy' : ¬(x₁ / 9 = x₂ / 9 ∧ y₁ / 27 = W.negY (x₂ / 9) (y₂ / 27)) := by
                intro h; apply hxy
                dsimp [W729, W, equianharmonicTwistCurve, WeierstrassCurve.Affine.negY] at h ⊢
                exact ⟨by linarith [h.1], by linarith [h.2]⟩
              rw [WeierstrassCurve.Affine.Point.add_some hxy,
                WeierstrassCurve.Affine.Point.add_some hxy']
              dsimp only
              rw [WeierstrassCurve.Affine.Point.some.injEq]
              have hslope : W.slope (x₁ / 9) (x₂ / 9) (y₁ / 27) (y₂ / 27) =
                  W729.slope x₁ x₂ y₁ y₂ / 3 := by
                by_cases hx12 : x₁ = x₂
                · have hy_ne : y₁ ≠ W729.negY x₂ y₂ := fun hy => hxy ⟨hx12, hy⟩
                  have hy_ne' : y₁ / 27 ≠ W.negY (x₂ / 9) (y₂ / 27) := fun hy =>
                    hxy' ⟨by rw [hx12], hy⟩
                  rw [WeierstrassCurve.Affine.slope_of_Y_ne (by rw [hx12]) hy_ne',
                    WeierstrassCurve.Affine.slope_of_Y_ne hx12 hy_ne]
                  dsimp [W729, W, equianharmonicTwistCurve, WeierstrassCurve.Affine.negY] at hy_ne ⊢
                  have hden : y₁ - (-y₂ - 0 * x₂ - 0) ≠ 0 := sub_ne_zero.mpr hy_ne
                  field_simp [hden]; ring
                · have hx12' : x₁ / 9 ≠ x₂ / 9 := fun h => hx12 (by linarith)
                  rw [WeierstrassCurve.Affine.slope_of_X_ne hx12',
                    WeierstrassCurve.Affine.slope_of_X_ne hx12]
                  field_simp [sub_ne_zero.mpr hx12]; ring
              rw [hslope]
              dsimp [W729, W, equianharmonicTwistCurve, WeierstrassCurve.Affine.addX,
                WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
                WeierstrassCurve.Affine.negY]
              exact ⟨by ring, by ring⟩

private def castEquianharmonicTwistHom {D₁ D₂ : ℚ} (h : D₁ = D₂) :
    (equianharmonicTwistCurve D₁).toAffine.Point →+
      (equianharmonicTwistCurve D₂).toAffine.Point :=
  h ▸ AddMonoidHom.id _

/-- **Dual Degree-`3` Isogeny Homomorphism `φ̂_{3,D} : E_equi^(-27 D)(ℚ) →+ E_equi^(D)(ℚ)`**:
Defined as `equiSexticScaleHom D ∘ equiThreeIsogenyHom (-27 * D)`, sending `(0, Y) ↦ O` and
`(X, Y) ↦ ((X^3 - 108 D) / (9 X^2), Y (X^3 + 216 D) / (27 X^3))` for `X ≠ 0`. -/
def equiDualThreeIsogenyHom (D : ℚ) (hD : D ≠ 0) :
    (equianharmonicTwistCurve (-27 * D)).toAffine.Point →+
      (equianharmonicTwistCurve D).toAffine.Point :=
  (equiSexticScaleHom D hD).comp
    ((castEquianharmonicTwistHom (by ring : -27 * (-27 * D) = 729 * D)).comp
      (equiThreeIsogenyHom (-27 * D) (mul_ne_zero (by norm_num) hD)))

lemma equiDualThreeIsogenyHom_apply_some {D X Y : ℚ} (hD : D ≠ 0)
    (hQ : (equianharmonicTwistCurve (-27 * D)).toAffine.Nonsingular X Y) :
    equiDualThreeIsogenyHom D hD (.some hQ) =
      if hX : X = 0 then 0
      else
        .some ((equianharmonicTwist_nonsingular_iff hD
            ((X ^ 3 - 108 * D) / (9 * X ^ 2))
            (Y * (X ^ 3 + 216 * D) / (27 * X ^ 3))).mpr (by
          have hD' : -27 * D ≠ 0 := mul_ne_zero (by norm_num) hD
          have heq := (equianharmonicTwist_nonsingular_iff hD' X Y).mp hQ
          have h729 := equiThreeIsogeny_target_eq (D := -27 * D) hX heq
          linear_combination (1 / 729 : ℚ) * h729)) := by
  have hring : -27 * (-27 * D) = 729 * D := by ring
  dsimp [equiDualThreeIsogenyHom]
  by_cases hX : X = 0
  · simp only [equiThreeIsogenyHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, equiThreeIsogenyFun,
      dif_pos hX, map_zero]
  · simp only [equiThreeIsogenyHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, equiThreeIsogenyFun,
      dif_neg hX]
    have hcast_some : ∀ {D₁ D₂ : ℚ} (he : D₁ = D₂) {u v : ℚ}
        (hu : (equianharmonicTwistCurve D₁).toAffine.Nonsingular u v)
        (hu' : (equianharmonicTwistCurve D₂).toAffine.Nonsingular u v),
        castEquianharmonicTwistHom he (.some hu) = .some hu' := by
      intro D₁ D₂ he u v hu hu'
      subst he; rfl
    have hD729 : 729 * D ≠ 0 := mul_ne_zero (by norm_num) hD
    have hns729 : (equianharmonicTwistCurve (729 * D)).toAffine.Nonsingular
        ((X ^ 3 + 4 * (-27 * D)) / X ^ 2) (Y * (X ^ 3 - 8 * (-27 * D)) / X ^ 3) := by
      rw [equianharmonicTwist_nonsingular_iff hD729]
      have hD' : -27 * D ≠ 0 := mul_ne_zero (by norm_num) hD
      have heq := (equianharmonicTwist_nonsingular_iff hD' X Y).mp hQ
      have h729 := equiThreeIsogeny_target_eq (D := -27 * D) hX heq
      linear_combination h729
    rw [hcast_some hring _ hns729]
    dsimp [equiSexticScaleHom]
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨by ring, by ring⟩

/-- **Composition Laws `φ̂_{3,D} ∘ φ_{3,D} = [3]`, `φ_{3,D} ∘ φ̂_{3,D} = [3]`, & Exact Kernels**:
1. For every `P : E_equi^(D)(ℚ)`, `equiDualThreeIsogenyHom D hD (equiThreeIsogenyHom D hD P) = P + P + P`.
2. For every `Q : E_equi^(-27 D)(ℚ)`, `equiThreeIsogenyHom D hD (equiDualThreeIsogenyHom D hD Q) = Q + Q + Q`.
3. `equiThreeIsogenyHom D hD P = 0 ↔ P = 0 ∨ ∃ y hP, P = .some (x := 0) (y := y) hP`.
4. When `¬ IsSquare D`, `equiThreeIsogenyHom D hD` is **injective** (`ker = {0}`). -/
theorem equiThreeIsogeny_dual_comp_and_ker (D : ℚ) (hD : D ≠ 0) :
    (∀ P : (equianharmonicTwistCurve D).toAffine.Point,
      equiDualThreeIsogenyHom D hD (equiThreeIsogenyHom D hD P) = P + P + P) ∧
    (∀ Q : (equianharmonicTwistCurve (-27 * D)).toAffine.Point,
      equiThreeIsogenyHom D hD (equiDualThreeIsogenyHom D hD Q) = Q + Q + Q) ∧
    (∀ P : (equianharmonicTwistCurve D).toAffine.Point,
      equiThreeIsogenyHom D hD P = 0 ↔
        P = 0 ∨ ∃ (y : ℚ) (hP : (equianharmonicTwistCurve D).toAffine.Nonsingular 0 y),
          P = .some hP) ∧
    (¬ IsSquare D → ∀ P : (equianharmonicTwistCurve D).toAffine.Point,
      equiThreeIsogenyHom D hD P = 0 ↔ P = 0) := by
  have hcomp_gen : ∀ {C : ℚ} (hC : C ≠ 0)
      (P : (equianharmonicTwistCurve C).toAffine.Point),
      equiDualThreeIsogenyHom C hC (equiThreeIsogenyHom C hC P) = P + P + P := by
    intro C hC P
    let W := (equianharmonicTwistCurve C).toAffine
    cases P with
    | zero =>
        rw [equi_affinePoint_zero_eq, map_zero, map_zero, add_zero, add_zero]
    | @some x y hP =>
        have heq : y ^ 2 = x ^ 3 + C := (equianharmonicTwist_nonsingular_iff hC x y).mp hP
        by_cases hx : x = 0
        · have hy_ne0 : y ≠ 0 := fun h => hC (by rw [hx, h] at heq; linarith)
          have hP0 : W.Nonsingular 0 y := by rwa [← hx]
          have hP_eq : (WeierstrassCurve.Affine.Point.some hP : W.Point) = .some hP0 := by
            rw [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx, rfl⟩
          rw [hP_eq]
          have hy_ne_neg : y ≠ W.negY 0 y := by
            dsimp [W, equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]
            exact fun h => hy_ne0 (by linarith)
          have h2P : (WeierstrassCurve.Affine.Point.some hP0 : W.Point) + .some hP0 = -(.some hP0) := by
            rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne_neg,
              WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg]
            dsimp [W, equianharmonicTwistCurve, WeierstrassCurve.Affine.addX,
              WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
              WeierstrassCurve.Affine.negY]
            exact ⟨by ring, by ring⟩
          have hφ0 : equiThreeIsogenyHom C hC (.some hP0) = 0 := by
            change equiThreeIsogenyFun C hC (.some hP0) = 0
            simp [equiThreeIsogenyFun]
          rw [hφ0, map_zero, h2P, neg_add_cancel]
        · by_cases hy : y = 0
          · have hy_eq_neg : y = W.negY x y := by
              dsimp [W, equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]; linarith
            rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy_eq_neg, zero_add]
            change equiDualThreeIsogenyHom C hC (equiThreeIsogenyFun C hC (.some hP)) = _
            simp only [equiThreeIsogenyFun, dif_neg hx]
            rw [equiDualThreeIsogenyHom_apply_some hC]
            have hC_eq : C = -x ^ 3 := by rw [hy] at heq; linarith
            have hX_ne : (x ^ 3 + 4 * C) / x ^ 2 ≠ 0 := by
              have hnum : x ^ 3 + 4 * C = -3 * x ^ 3 := by rw [hC_eq]; ring
              rw [hnum]
              exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hx)) (pow_ne_zero 2 hx)
            rw [dif_neg hX_ne, WeierstrassCurve.Affine.Point.some.injEq]
            rw [hy, hC_eq]
            refine ⟨?_, ?_⟩
            · field_simp [hx]; ring
            · field_simp [hx]; ring
          · have hy_ne_neg : y ≠ W.negY x y := by
              dsimp [W, equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]
              exact fun h => hy (by linarith)
            by_cases hX0 : x ^ 3 + 4 * C = 0
            · have h2P : (WeierstrassCurve.Affine.Point.some hP : W.Point) + .some hP = -(.some hP) := by
                rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne_neg,
                  WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
                rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg]
                dsimp [W, equianharmonicTwistCurve, WeierstrassCurve.Affine.addX,
                  WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
                  WeierstrassCurve.Affine.negY]
                simp only [zero_mul, mul_zero, add_zero, sub_zero]
                have hy2 : y ^ 2 = -3 * C := by linarith
                have hx3 : x ^ 3 = -4 * C := by linarith
                have h2y : y - -y ≠ 0 := by intro h0; apply hy; linarith
                have haddX_x : (3 * x ^ 2 / (y - -y)) ^ 2 - x - x = x := by
                  apply mul_right_cancel₀ (pow_ne_zero 2 h2y)
                  calc ((3 * x ^ 2 / (y - -y)) ^ 2 - x - x) * (y - -y) ^ 2
                      = 9 * x * x ^ 3 - 8 * x * y ^ 2 := by field_simp [h2y]; ring
                    _ = 9 * x * (-4 * C) - 8 * x * (-3 * C) := by rw [hx3, hy2]
                    _ = 4 * x * (-3 * C) := by ring
                    _ = 4 * x * y ^ 2 := by rw [← hy2]
                    _ = x * (y - -y) ^ 2 := by ring
                exact ⟨haddX_x, by rw [haddX_x]; ring⟩
              rw [h2P, neg_add_cancel]
              change equiDualThreeIsogenyHom C hC (equiThreeIsogenyFun C hC (.some hP)) = 0
              simp only [equiThreeIsogenyFun, dif_neg hx]
              rw [equiDualThreeIsogenyHom_apply_some hC]
              have hdiv0 : (x ^ 3 + 4 * C) / x ^ 2 = 0 := by rw [hX0, zero_div]
              rw [dif_pos hdiv0]
            · have hX_ne : (x ^ 3 + 4 * C) / x ^ 2 ≠ 0 := div_ne_zero hX0 (pow_ne_zero 2 hx)
              let l₁ := W.slope x x y y
              let x₂ := W.addX x x l₁
              let y₂ := W.addY x x y l₁
              have hl₁ : l₁ = 3 * x ^ 2 / (2 * y) := by
                dsimp [l₁]
                rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg]
                dsimp [W, equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]
                field_simp [hy]; ring
              have hx2_ne_x : x₂ ≠ x := by
                dsimp [x₂, W, equianharmonicTwistCurve, WeierstrassCurve.Affine.addX]
                rw [hl₁]
                intro h_eq
                have hclear : 9 * x ^ 4 - 12 * x * y ^ 2 = 0 := by
                  have h4y : 4 * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
                  field_simp [hy] at h_eq
                  linarith
                have hC_eq : C = y ^ 2 - x ^ 3 := by linarith
                apply hX0
                rw [hC_eq]
                have : -3 * x * (x ^ 3 + 4 * (y ^ 2 - x ^ 3)) = 9 * x ^ 4 - 12 * x * y ^ 2 := by
                  ring
                have hmul0 : -3 * x * (x ^ 3 + 4 * (y ^ 2 - x ^ 3)) = 0 := by rw [this, hclear]
                rcases mul_eq_zero.mp hmul0 with h3x | hfac
                · exfalso; apply hx; linarith
                · exact hfac
              rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne_neg]
              rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx2_ne_x]
              change equiDualThreeIsogenyHom C hC (equiThreeIsogenyFun C hC (.some hP)) = _
              simp only [equiThreeIsogenyFun, dif_neg hx]
              rw [equiDualThreeIsogenyHom_apply_some hC, dif_neg hX_ne,
                WeierstrassCurve.Affine.Point.some.injEq]
              rw [WeierstrassCurve.Affine.slope_of_X_ne hx2_ne_x]
              have hy2_def : W.addY x x y (W.slope x x y y) = y₂ := rfl
              rw [hy2_def]
              have hx2_val : x₂ = (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x := by
                dsimp [x₂, W, equianharmonicTwistCurve, WeierstrassCurve.Affine.addX]
                rw [hl₁]; ring
              have hy2_val : y₂ = -((3 * x ^ 2 / (2 * y)) * (x₂ - x) + y) := by
                dsimp [y₂, x₂, W, equianharmonicTwistCurve, WeierstrassCurve.Affine.addY,
                  WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
                  WeierstrassCurve.Affine.negY]
                rw [hl₁]; ring
              dsimp [W, equianharmonicTwistCurve, WeierstrassCurve.Affine.addX,
                WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
                WeierstrassCurve.Affine.negY]
              have hdiff_ne : x₂ - x ≠ 0 := sub_ne_zero.mpr hx2_ne_x
              have hC_eq : C = y ^ 2 - x ^ 3 := by linarith
              have hX_4y3 : x ^ 3 + 4 * C = 4 * y ^ 2 - 3 * x ^ 3 := by rw [hC_eq]; ring
              generalize hU_def : 4 * y ^ 2 - 3 * x ^ 3 = U
              have hU : U ≠ 0 := by rw [← hU_def, ← hX_4y3]; exact hX0
              have hX_U : x ^ 3 + 4 * C = U := hX_4y3.trans hU_def
              have hslope2 : (y₂ - y) / (x₂ - x) =
                  -(3 * x ^ 2) / (2 * y) + 8 * y ^ 3 / (3 * x * U) := by
                rw [div_eq_iff hdiff_ne, hy2_val, hx2_val]
                field_simp [hx, hy, hU]
                rw [← hU_def]; ring
              refine ⟨?_, ?_⟩
              · rw [hX_U, hslope2, hx2_val, hC_eq]
                field_simp [hx, hy, hU]
                rw [← hU_def]; ring
              · rw [hX_U, hslope2, hy2_val, hx2_val, hC_eq]
                field_simp [hx, hy, hU]
                rw [← hU_def]; ring
  have hcomp_dual : ∀ Q : (equianharmonicTwistCurve (-27 * D)).toAffine.Point,
      equiThreeIsogenyHom D hD (equiDualThreeIsogenyHom D hD Q) = Q + Q + Q := by
    intro Q
    let W' := (equianharmonicTwistCurve (-27 * D)).toAffine
    have hD' : -27 * D ≠ 0 := mul_ne_zero (by norm_num) hD
    have h3 := hcomp_gen hD' Q
    -- Note `equiThreeIsogenyHom D hD ∘ equiSexticScaleHom D hD` vs `equiDualThreeIsogenyHom (-27 D)`:
    -- Directly evaluate via `hcomp_gen`: `equiSexticScaleHom (-27 D)` scales by `(1/9, 1/27)`, which
    -- commutes with `equiThreeIsogenyHom`! Prove directly on `Q`:
    cases Q with
    | zero =>
        rw [equi_affinePoint_zero_eq, map_zero, map_zero, add_zero, add_zero]
    | @some X Y hQ =>
        have hcomm : ∀ P729 : (equianharmonicTwistCurve (729 * D)).toAffine.Point,
            equiThreeIsogenyHom D hD (equiSexticScaleHom D hD P729) =
              equiSexticScaleHom (-27 * D) hD'
                (castEquianharmonicTwistHom (by ring : -27 * (729 * D) = 729 * (-27 * D))
                  (equiThreeIsogenyHom (729 * D) (mul_ne_zero (by norm_num) hD) P729)) := by
          intro P729
          cases P729 with
          | zero => rw [equi_affinePoint_zero_eq]; simp only [map_zero]
          | @some u v huv =>
              dsimp [equiSexticScaleHom, equiThreeIsogenyHom]
              by_cases hu : u = 0
              · simp [equiThreeIsogenyFun, hu]
              · have hu9 : u / 9 ≠ 0 := div_ne_zero hu (by norm_num)
                simp only [equiThreeIsogenyFun, dif_neg hu, dif_neg hu9]
                have hcast_s : ∀ {D₁ D₂ : ℚ} (he : D₁ = D₂) {a b : ℚ}
                    (ha : (equianharmonicTwistCurve D₁).toAffine.Nonsingular a b)
                    (ha' : (equianharmonicTwistCurve D₂).toAffine.Nonsingular a b),
                    castEquianharmonicTwistHom he (.some ha) = .some ha' := by
                  intro D₁ D₂ he a b ha ha'; subst he; rfl
                have hring2 : -27 * (729 * D) = 729 * (-27 * D) := by ring
                have hD2 : 729 * (-27 * D) ≠ 0 := mul_ne_zero (by norm_num) hD'
                have hns2 : (equianharmonicTwistCurve (729 * (-27 * D))).toAffine.Nonsingular
                    ((u ^ 3 + 4 * (729 * D)) / u ^ 2) (v * (u ^ 3 - 8 * (729 * D)) / u ^ 3) := by
                  rw [equianharmonicTwist_nonsingular_iff hD2]
                  have heq_uv := (equianharmonicTwist_nonsingular_iff
                    (mul_ne_zero (by norm_num) hD) u v).mp huv
                  have ht := equiThreeIsogeny_target_eq hu heq_uv
                  linear_combination ht
                rw [hcast_s hring2 _ hns2]
                dsimp [equiSexticScaleHom]
                rw [WeierstrassCurve.Affine.Point.some.injEq]
                exact ⟨by field_simp [hu]; ring, by field_simp [hu]; ring⟩
        have hcast_phi : ∀ (R : (equianharmonicTwistCurve (-27 * (-27 * D))).toAffine.Point),
            castEquianharmonicTwistHom (by ring : -27 * (729 * D) = 729 * (-27 * D))
              (equiThreeIsogenyHom (729 * D) (mul_ne_zero (by norm_num) hD)
                (castEquianharmonicTwistHom (by ring : -27 * (-27 * D) = 729 * D) R)) =
              castEquianharmonicTwistHom (by ring : -27 * (-27 * (-27 * D)) = 729 * (-27 * D))
                (equiThreeIsogenyHom (-27 * (-27 * D)) (mul_ne_zero (by norm_num) hD') R) := by
          intro R
          have h729 : -27 * (-27 * D) = 729 * D := by ring
          cases R with
          | zero => rw [equi_affinePoint_zero_eq]; simp only [map_zero]
          | @some a b hab =>
              have hcast_s : ∀ {D₁ D₂ : ℚ} (he : D₁ = D₂) {u v : ℚ}
                  (hu : (equianharmonicTwistCurve D₁).toAffine.Nonsingular u v)
                  (hu' : (equianharmonicTwistCurve D₂).toAffine.Nonsingular u v),
                  castEquianharmonicTwistHom he (.some hu) = .some hu' := by
                intro D₁ D₂ he u v hu hu'; subst he; rfl
              by_cases ha0 : a = 0
              · have hc1 : castEquianharmonicTwistHom h729 (.some hab) =
                    .some (by rw [← h729]; exact hab) := hcast_s h729 hab _
                rw [hc1]
                dsimp [equiThreeIsogenyHom]
                simp [equiThreeIsogenyFun, ha0]
              · have hc1 : castEquianharmonicTwistHom h729 (.some hab) =
                    .some (by rw [← h729]; exact hab) := hcast_s h729 hab _
                rw [hc1]
                dsimp [equiThreeIsogenyHom]
                simp only [equiThreeIsogenyFun, dif_neg ha0]
                have hrA : -27 * (729 * D) = 729 * (-27 * D) := by ring
                have hrB : -27 * (-27 * (-27 * D)) = 729 * (-27 * D) := by ring
                have hD_t : 729 * (-27 * D) ≠ 0 := mul_ne_zero (by norm_num) hD'
                have hnsA : (equianharmonicTwistCurve (729 * (-27 * D))).toAffine.Nonsingular
                    ((a ^ 3 + 4 * (729 * D)) / a ^ 2) (b * (a ^ 3 - 8 * (729 * D)) / a ^ 3) := by
                  rw [equianharmonicTwist_nonsingular_iff hD_t]
                  have heq_ab := (equianharmonicTwist_nonsingular_iff
                    (mul_ne_zero (by norm_num) hD') a b).mp hab
                  have ht := equiThreeIsogeny_target_eq ha0 heq_ab
                  linear_combination ht
                have hnsB : (equianharmonicTwistCurve (729 * (-27 * D))).toAffine.Nonsingular
                    ((a ^ 3 + 4 * (-27 * (-27 * D))) / a ^ 2)
                    (b * (a ^ 3 - 8 * (-27 * (-27 * D))) / a ^ 3) := by
                  convert hnsA using 1 <;> ring
                rw [hcast_s hrA _ hnsA, hcast_s hrB _ hnsB]
                rw [WeierstrassCurve.Affine.Point.some.injEq]
                exact ⟨by ring, by ring⟩
        dsimp [equiDualThreeIsogenyHom] at h3 ⊢
        rw [hcomm, hcast_phi]
        exact h3
  have hker : ∀ P : (equianharmonicTwistCurve D).toAffine.Point,
      equiThreeIsogenyHom D hD P = 0 ↔
        P = 0 ∨ ∃ (y : ℚ) (hP : (equianharmonicTwistCurve D).toAffine.Nonsingular 0 y),
          P = .some hP := by
    intro P
    cases P with
    | zero =>
        rw [equi_affinePoint_zero_eq, map_zero]
        exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    | @some x y hP =>
        change equiThreeIsogenyFun D hD (.some hP) = 0 ↔ _
        by_cases hx : x = 0
        · simp only [equiThreeIsogenyFun, dif_pos hx, true_iff]
          have hP0 : (equianharmonicTwistCurve D).toAffine.Nonsingular 0 y := by rwa [← hx]
          refine Or.inr ⟨y, hP0, ?_⟩
          rw [WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨hx, rfl⟩
        · simp only [equiThreeIsogenyFun, dif_neg hx]
          constructor
          · intro h; cases h
          · rintro (h | ⟨y', hP', h⟩)
            · cases h
            · rw [WeierstrassCurve.Affine.Point.some.injEq] at h
              exact absurd h.1 hx
  refine ⟨hcomp_gen hD, hcomp_dual, hker, ?_⟩
  intro hnot_sq P
  rw [hker]
  constructor
  · rintro (rfl | ⟨y, hP, rfl⟩)
    · rfl
    · exfalso
      have heq := (equianharmonicTwist_nonsingular_iff hD 0 y).mp hP
      exact hnot_sq ⟨y, by linarith⟩
  · intro h; exact Or.inl h

/-!
## 3. Exact Cubic Kummer Kernel on `E_equi^(c^2)` & Infinite `p ≡ 5 (mod 9)` `3`-Isogeny Selmer Collapse
-/

/-- Rational `3`-torsion point `T₃(c) = (0, c)` on `E_equi^(c^2) : y^2 = x^3 + c^2` (`c ≠ 0`). -/
def equiThreeTorsionPt {c : ℚ} (hc : c ≠ 0) :
    (equianharmonicTwistCurve (c ^ 2)).toAffine.Point :=
  WeierstrassCurve.Affine.Point.some (x := 0) (y := c)
    ((equianharmonicTwist_nonsingular_iff (pow_ne_zero 2 hc) 0 c).mpr (by ring))

lemma equiThreeTorsionPt_order_three {c : ℚ} (hc : c ≠ 0) :
    equiThreeTorsionPt hc + equiThreeTorsionPt hc = -equiThreeTorsionPt hc ∧
    equiThreeTorsionPt hc + equiThreeTorsionPt hc + equiThreeTorsionPt hc = 0 := by
  let W := (equianharmonicTwistCurve (c ^ 2)).toAffine
  have hy_ne : c ≠ W.negY 0 c := by
    dsimp [W, equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]
    exact fun h => hc (by linarith)
  have h2 : equiThreeTorsionPt hc + equiThreeTorsionPt hc = -equiThreeTorsionPt hc := by
    rw [equiThreeTorsionPt, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne,
      WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
    dsimp [W, equianharmonicTwistCurve, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY]
    exact ⟨by ring, by ring⟩
  exact ⟨h2, by rw [h2, neg_add_cancel]⟩

/-- Cubic Kummer point evaluation on `E_equi^(c^2) : y^2 = x^3 + c^2` (`c ≠ 0`):
`0 ↦ 1`, `(0, c) ↦ 2 c`, `(0, -c) ↦ 4 c^2`, and `(x, y) ↦ y + c` for `x ≠ 0`. -/
def equiCubicKummerVal (c : ℚ) :
    (equianharmonicTwistCurve (c ^ 2)).toAffine.Point → ℚ
  | 0 => 1
  | .some (x := x) (y := y) _ =>
      if x = 0 then (if y = c then 2 * c else 4 * c ^ 2) else y + c

/-- **Exact Cubic Kummer Kernel & Preimage Theorem on `E_equi^(c^2) : y^2 = x^3 + c^2`**:
For every `c ∈ ℚ \ {0}` and every rational point `P ∈ E_equi^(c^2)(ℚ)`:
1. `E_equi^(c^2)(ℚ)[3] = {0, T₃(c), -T₃(c)}`;
2. `P ∈ im(equiDualThreeIsogenyHom (c^2))` **if and only if** `equiCubicKummerVal c P` is a nonzero
   rational cube `t^3` (`∃ t : ℚ, t ≠ 0 ∧ equiCubicKummerVal c P = t ^ 3`). -/
theorem equiCubicKummer_exact_image_and_threeTorsion {c : ℚ} (hc : c ≠ 0) :
    let hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    (∀ P : (equianharmonicTwistCurve (c ^ 2)).toAffine.Point,
      P + P + P = 0 ↔ P = 0 ∨ P = equiThreeTorsionPt hc ∨ P = -equiThreeTorsionPt hc) ∧
    (∀ P : (equianharmonicTwistCurve (c ^ 2)).toAffine.Point,
      (∃ Q, equiDualThreeIsogenyHom (c ^ 2) hc2 Q = P) ↔
        ∃ t : ℚ, t ≠ 0 ∧ equiCubicKummerVal c P = t ^ 3) := by
  intro hc2
  have hcomp := equiThreeIsogeny_dual_comp_and_ker (c ^ 2) hc2
  -- Part 1: Exact rational `3`-torsion `{0, T₃, -T₃}`
  have h3tors : ∀ P : (equianharmonicTwistCurve (c ^ 2)).toAffine.Point,
      P + P + P = 0 ↔ P = 0 ∨ P = equiThreeTorsionPt hc ∨ P = -equiThreeTorsionPt hc := by
    intro P
    constructor
    · intro h3P
      have hdual0 : equiDualThreeIsogenyHom (c ^ 2) hc2
          (equiThreeIsogenyHom (c ^ 2) hc2 P) = 0 := by
        rw [hcomp.1 P, h3P]
      have hφ0 : equiThreeIsogenyHom (c ^ 2) hc2 P = 0 := by
        cases hQ : equiThreeIsogenyHom (c ^ 2) hc2 P with
        | zero => rfl
        | @some X Y hnsQ =>
            exfalso
            rw [hQ, equiDualThreeIsogenyHom_apply_some hc2] at hdual0
            by_cases hX : X = 0
            · have heqQ := (equianharmonicTwist_nonsingular_iff
                (mul_ne_zero (by norm_num : (-27 : ℚ) ≠ 0) hc2) 0 Y).mp (by rwa [hX] at hnsQ)
              have hc_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
              nlinarith [sq_nonneg Y]
            · rw [dif_neg hX] at hdual0; cases hdual0
      rcases (hcomp.2.2.1 P).mp hφ0 with rfl | ⟨y, hns0, rfl⟩
      · exact Or.inl rfl
      · have heq0 := (equianharmonicTwist_nonsingular_iff hc2 0 y).mp hns0
        have hy_cases : y = c ∨ y = -c := by
          have : (y - c) * (y + c) = 0 := by linarith
          rcases mul_eq_zero.mp this with h1 | h2
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        rcases hy_cases with rfl | rfl
        · right; left; rfl
        · right; right
          rw [equiThreeTorsionPt, WeierstrassCurve.Affine.Point.neg_some,
            WeierstrassCurve.Affine.Point.some.injEq]
          dsimp [equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]
          exact ⟨rfl, by ring⟩
    · rintro (rfl | rfl | rfl)
      · simp
      · exact (equiThreeTorsionPt_order_three hc).2
      · calc -equiThreeTorsionPt hc + -equiThreeTorsionPt hc + -equiThreeTorsionPt hc
            = -(equiThreeTorsionPt hc + equiThreeTorsionPt hc + equiThreeTorsionPt hc) := by abel
          _ = 0 := by rw [(equiThreeTorsionPt_order_three hc).2, neg_zero]
  -- Part 2: Exact cubic Kummer image `im(φ̂_{3,c^2}) = {P | equiCubicKummerVal c P ∈ (ℚˣ)^3}`
  refine ⟨h3tors, ?_⟩
  intro P
  have hD' : -27 * c ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hc2
  constructor
  · rintro ⟨Q, rfl⟩
    cases Q with
    | zero =>
        rw [equi_affinePoint_zero_eq, map_zero]
        exact ⟨1, one_ne_zero, by simp [equiCubicKummerVal]⟩
    | @some X Y hQ =>
        have heqQ : Y ^ 2 = X ^ 3 + (-27 * c ^ 2) :=
          (equianharmonicTwist_nonsingular_iff hD' X Y).mp hQ
        have hX_ne : X ≠ 0 := by
          intro h0; rw [h0] at heqQ
          nlinarith [sq_pos_of_ne_zero hc, sq_nonneg Y]
        rw [equiDualThreeIsogenyHom_apply_some hc2, dif_neg hX_ne]
        dsimp [equiCubicKummerVal]
        by_cases hX3 : (X ^ 3 - 108 * c ^ 2) / (9 * X ^ 2) = 0
        · have hX3_eq : X ^ 3 = 108 * c ^ 2 := by
            have h9 : 9 * X ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hX_ne)
            field_simp [h9] at hX3; linarith
          have hY2_eq : Y ^ 2 = (9 * c) ^ 2 := by linarith
          have hY_cases : Y = 9 * c ∨ Y = -9 * c := by
            have : (Y - 9 * c) * (Y + 9 * c) = 0 := by linarith
            rcases mul_eq_zero.mp this with h1 | h2
            · exact Or.inl (by linarith)
            · exact Or.inr (by linarith)
          rw [if_pos hX3]
          rcases hY_cases with hYpos | hYneg
          · have hy_eq : Y * (X ^ 3 + 216 * c ^ 2) / (27 * X ^ 3) = c := by
              rw [hYpos, hX3_eq]; field_simp [hc]; ring
            rw [if_pos hy_eq]
            refine ⟨6 * c / X, div_ne_zero (mul_ne_zero (by norm_num) hc) hX_ne, ?_⟩
            rw [div_pow, hX3_eq]; field_simp [hc]; ring
          · have hy_ne : Y * (X ^ 3 + 216 * c ^ 2) / (27 * X ^ 3) ≠ c := by
              rw [hYneg, hX3_eq]
              have hval : (-9 * c) * (108 * c ^ 2 + 216 * c ^ 2) / (27 * (108 * c ^ 2)) = -c := by
                field_simp [hc]; ring
              rw [hval]; exact fun h => hc (by linarith)
            rw [if_neg hy_ne]
            refine ⟨X / 3, div_ne_zero hX_ne (by norm_num), ?_⟩
            rw [div_pow, hX3_eq]; ring
        · rw [if_neg hX3]
          have hYp_ne : Y + 9 * c ≠ 0 := by
            intro h0
            have hY_eq : Y = -9 * c := by linarith
            rw [hY_eq] at heqQ
            have : X ^ 3 - 108 * c ^ 2 = 0 := by linarith
            apply hX3; rw [this, zero_div]
          refine ⟨(Y + 9 * c) / (3 * X), div_ne_zero hYp_ne (mul_ne_zero (by norm_num) hX_ne), ?_⟩
          have hX3_eq : X ^ 3 = Y ^ 2 + 27 * c ^ 2 := by linarith
          have hnum : Y * (X ^ 3 + 216 * c ^ 2) + 27 * c * X ^ 3 = (Y + 9 * c) ^ 3 := by
            rw [hX3_eq]; ring
          have h27X : (27 : ℚ) * X ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hX_ne)
          calc Y * (X ^ 3 + 216 * c ^ 2) / (27 * X ^ 3) + c
              = (Y * (X ^ 3 + 216 * c ^ 2) + 27 * c * X ^ 3) / (27 * X ^ 3) := by
                field_simp [h27X]
            _ = (Y + 9 * c) ^ 3 / (27 * X ^ 3) := by rw [hnum]
            _ = ((Y + 9 * c) / (3 * X)) ^ 3 := by ring
  · -- Converse: construct explicit rational preimage `Q ∈ E_equi^(-27 c^2)(ℚ)` from `t^3`!
    rintro ⟨t, ht_ne, ht_eq⟩
    cases P with
    | zero => exact ⟨0, map_zero _⟩
    | @some x y hP =>
        have heqP : y ^ 2 = x ^ 3 + c ^ 2 := (equianharmonicTwist_nonsingular_iff hc2 x y).mp hP
        dsimp [equiCubicKummerVal] at ht_eq
        by_cases hx : x = 0
        · rw [if_pos hx] at ht_eq
          have hy_cases : y = c ∨ y = -c := by
            rw [hx] at heqP
            have : (y - c) * (y + c) = 0 := by linarith
            rcases mul_eq_zero.mp this with h1 | h2
            · exact Or.inl (by linarith)
            · exact Or.inr (by linarith)
          rcases hy_cases with hy_pos | hy_neg
          · rw [if_pos hy_pos] at ht_eq
            have hX_ne : 3 * t ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ht_ne)
            have ht6 : t ^ 6 = 4 * c ^ 2 := by
              calc t ^ 6 = (t ^ 3) ^ 2 := by ring
                _ = (2 * c) ^ 2 := by rw [← ht_eq]
                _ = 4 * c ^ 2 := by ring
            have hcube : (3 * t ^ 2) ^ 3 = 108 * c ^ 2 := by linear_combination 27 * ht6
            have hnsQ : (equianharmonicTwistCurve (-27 * c ^ 2)).toAffine.Nonsingular
                (3 * t ^ 2) (9 * c) := by
              rw [equianharmonicTwist_nonsingular_iff hD']
              linear_combination -27 * ht6
            refine ⟨.some hnsQ, ?_⟩
            rw [equiDualThreeIsogenyHom_apply_some hc2, dif_neg hX_ne,
              WeierstrassCurve.Affine.Point.some.injEq]
            refine ⟨?_, ?_⟩
            · rw [hx, hcube]; ring
            · rw [hy_pos, hcube]; field_simp [hc]; ring
          · have hy_ne_c : y ≠ c := by rw [hy_neg]; exact fun h => hc (by linarith)
            rw [if_neg hy_ne_c] at ht_eq
            let t' : ℚ := t ^ 2 / (2 * c)
            have ht'_ne : t' ≠ 0 := div_ne_zero (pow_ne_zero 2 ht_ne) (mul_ne_zero (by norm_num) hc)
            have ht'3 : t' ^ 3 = 2 * c := by
              dsimp [t']
              have ht6_raw : t ^ 6 = 16 * c ^ 4 := by
                calc t ^ 6 = (t ^ 3) ^ 2 := by ring
                  _ = (4 * c ^ 2) ^ 2 := by rw [← ht_eq]
                  _ = 16 * c ^ 4 := by ring
              rw [div_pow, show (t ^ 2) ^ 3 = t ^ 6 by ring, ht6_raw]
              field_simp [hc]; ring
            have hX_ne : 3 * t' ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ht'_ne)
            have ht'6 : t' ^ 6 = 4 * c ^ 2 := by
              calc t' ^ 6 = (t' ^ 3) ^ 2 := by ring
                _ = (2 * c) ^ 2 := by rw [ht'3]
                _ = 4 * c ^ 2 := by ring
            have hcube' : (3 * t' ^ 2) ^ 3 = 108 * c ^ 2 := by linear_combination 27 * ht'6
            have hnsQ : (equianharmonicTwistCurve (-27 * c ^ 2)).toAffine.Nonsingular
                (3 * t' ^ 2) (-9 * c) := by
              rw [equianharmonicTwist_nonsingular_iff hD']
              linear_combination -27 * ht'6
            refine ⟨.some hnsQ, ?_⟩
            rw [equiDualThreeIsogenyHom_apply_some hc2, dif_neg hX_ne,
              WeierstrassCurve.Affine.Point.some.injEq]
            refine ⟨?_, ?_⟩
            · rw [hx, hcube']; ring
            · rw [hy_neg, hcube']; field_simp [hc]; ring
        · rw [if_neg hx] at ht_eq
          let s : ℚ := x / t
          have hts : t * s = x := mul_div_cancel₀ x ht_ne
          have hs3 : y - c = s ^ 3 := by
            have hprod : (y + c) * (y - c) = x ^ 3 := by linear_combination heqP
            rw [ht_eq, ← hts] at hprod
            have ht3_ne : t ^ 3 ≠ 0 := pow_ne_zero 3 ht_ne
            apply mul_left_cancel₀ ht3_ne
            linear_combination hprod
          have h2c : t ^ 3 - s ^ 3 = 2 * c := by linarith
          let X : ℚ := 3 * (t ^ 2 + t * s + s ^ 2)
          let Y : ℚ := (9 / 2 : ℚ) * (t + s) * (t ^ 2 + t * s + s ^ 2)
          have hquad_pos : 0 < t ^ 2 + t * s + s ^ 2 := by
            have hsq : t ^ 2 + t * s + s ^ 2 = (t + s / 2) ^ 2 + (3 / 4 : ℚ) * s ^ 2 := by ring
            rw [hsq]
            by_cases hs0 : s = 0
            · rw [hs0]; simp [sq_pos_of_ne_zero ht_ne]
            · have : 0 < (3 / 4 : ℚ) * s ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hs0)
              nlinarith [sq_nonneg (t + s / 2)]
          have hX_ne : X ≠ 0 := by dsimp [X]; linarith
          have hnsQ : (equianharmonicTwistCurve (-27 * c ^ 2)).toAffine.Nonsingular X Y := by
            rw [equianharmonicTwist_nonsingular_iff hD']
            dsimp [X, Y]
            have hc_eq : c = (t ^ 3 - s ^ 3) / 2 := by linarith
            rw [hc_eq]; ring
          refine ⟨.some hnsQ, ?_⟩
          rw [equiDualThreeIsogenyHom_apply_some hc2, dif_neg hX_ne,
            WeierstrassCurve.Affine.Point.some.injEq]
          have hc_eq : c = (t ^ 3 - s ^ 3) / 2 := by linarith
          have hy_eq : y = (t ^ 3 + s ^ 3) / 2 := by linarith
          have hden2_ne : 9 * (3 * (t ^ 2 + t * s + s ^ 2)) ^ 2 ≠ 0 :=
            mul_ne_zero (by norm_num) (pow_ne_zero 2 hX_ne)
          have hden3_ne : 27 * (3 * (t ^ 2 + t * s + s ^ 2)) ^ 3 ≠ 0 :=
            mul_ne_zero (by norm_num) (pow_ne_zero 3 hX_ne)
          dsimp [X, Y]
          refine ⟨?_, ?_⟩
          · rw [← hts, hc_eq, div_eq_iff hden2_ne]; ring
          · rw [hy_eq, hc_eq, div_eq_iff hden3_ne]; ring

private lemma nat_isCube_of_all_padicValNat_dvd_three :
    ∀ (n : ℕ), n ≠ 0 → (∀ q : ℕ, Nat.Prime q → 3 ∣ padicValNat q n) →
      ∃ m : ℕ, n = m ^ 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn0 hdvd
      rcases eq_or_ne n 1 with rfl | hn1
      · exact ⟨1, by ring⟩
      · let q := n.minFac
        have hq : Nat.Prime q := Nat.minFac_prime hn1
        haveI : Fact q.Prime := ⟨hq⟩
        have hqdvd : q ∣ n := Nat.minFac_dvd n
        have hpos_val : 1 ≤ padicValNat q n := by
          rw [← padicValNat_dvd_iff_le hn0, pow_one]; exact hqdvd
        rcases hdvd q hq with ⟨k, hk⟩
        have h3_val : 3 ≤ padicValNat q n := by omega
        have hq3_dvd : q ^ 3 ∣ n := (padicValNat_dvd_iff_le hn0).mpr h3_val
        rcases hq3_dvd with ⟨n', hn'⟩
        have hn'0 : n' ≠ 0 := by intro h0; rw [h0, mul_zero] at hn'; exact hn0 hn'
        have hq3_gt1 : 1 < q ^ 3 := by
          have : 2 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq.two_le 3
          omega
        have hn'_lt : n' < n := by rw [hn']; nlinarith [Nat.pos_of_ne_zero hn'0]
        have hdvd' : ∀ r : ℕ, Nat.Prime r → 3 ∣ padicValNat r n' := by
          intro r hr
          haveI : Fact r.Prime := ⟨hr⟩
          have hmul : padicValNat r n = padicValNat r (q ^ 3) + padicValNat r n' := by
            rw [hn']; exact padicValNat.mul (pow_ne_zero 3 hq.ne_zero) hn'0
          have hpow : padicValNat r (q ^ 3) = 3 * padicValNat r q :=
            padicValNat.pow 3 hq.ne_zero
          rcases hdvd r hr with ⟨s, hs⟩
          refine ⟨s - padicValNat r q, ?_⟩; omega
        rcases ih n' hn'_lt hn'0 hdvd' with ⟨m', hm'⟩
        refine ⟨q * m', ?_⟩
        rw [hn', hm']; ring

private lemma equianharmonic_rat_point_cube_denom {C : ℤ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (C : ℚ)) :
    ∃ (u v : ℤ) (d : ℕ), 0 < d ∧ Nat.Coprime v.natAbs d ∧
      x = (u : ℚ) / (d : ℚ) ^ 2 ∧ y = (v : ℚ) / (d : ℚ) ^ 3 ∧
      v ^ 2 = u ^ 3 + C * (d : ℤ) ^ 6 := by
  have hWeq : ((equianharmonicTwistCurve C).map (Int.castRingHom ℚ)).toAffine.Equation x y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp [equianharmonicTwistCurve, WeierstrassCurve.map]
    linarith
  have hdvd3 : ∀ q : ℕ, Nat.Prime q → 3 ∣ padicValNat q y.den := by
    intro q hq
    exact ⟨padicValNat q y.den - padicValNat q x.den,
      (weierstrass_rat_denom_padicVal_balance (equianharmonicTwistCurve C) hq hWeq).2.2.1⟩
  rcases nat_isCube_of_all_padicValNat_dvd_three y.den y.pos.ne' hdvd3 with ⟨d, hd_eq⟩
  have hd_pos : 0 < d := by
    by_contra hle
    have hd0 : d = 0 := by omega
    rw [hd0] at hd_eq; simp at hd_eq
  let v : ℤ := y.num
  have hy_eq : y = (v : ℚ) / (d : ℚ) ^ 3 := by
    conv_lhs => rw [← y.num_div_den, hd_eq]
    push_cast; rfl
  have hcop_vd : Nat.Coprime v.natAbs d := by
    have hred : Nat.Coprime v.natAbs (d ^ 3) := by rw [← hd_eq]; exact y.reduced
    exact Nat.Coprime.coprime_dvd_right (⟨d ^ 2, by ring⟩ : d ∣ d ^ 3) hred
  let x_scaled : ℚ := x * (d : ℚ) ^ 2
  have hxs_cube : x_scaled ^ 3 = ((v ^ 2 - C * (d : ℤ) ^ 6 : ℤ) : ℚ) := by
    dsimp [x_scaled]
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hx3 : x ^ 3 = y ^ 2 - (C : ℚ) := by linarith
    calc (x * (d : ℚ) ^ 2) ^ 3 = x ^ 3 * (d : ℚ) ^ 6 := by ring
      _ = (y ^ 2 - (C : ℚ)) * (d : ℚ) ^ 6 := by rw [hx3]
      _ = ((v : ℚ) / (d : ℚ) ^ 3) ^ 2 * (d : ℚ) ^ 6 - (C : ℚ) * (d : ℚ) ^ 6 := by
            rw [hy_eq]; ring
      _ = (v : ℚ) ^ 2 - (C : ℚ) * (d : ℚ) ^ 6 := by field_simp [hd_ne]
      _ = ((v ^ 2 - C * (d : ℤ) ^ 6 : ℤ) : ℚ) := by push_cast; ring
  have hxs_den1 : x_scaled.den = 1 := by
    by_contra hne1
    have hgt1 : 1 < x_scaled.den := Nat.lt_of_le_of_ne x_scaled.pos (Ne.symm hne1)
    let q := x_scaled.den.minFac
    have hq : Nat.Prime q := Nat.minFac_prime (by omega)
    have hqdvd : q ∣ x_scaled.den := Nat.minFac_dvd x_scaled.den
    have hqd_ne : (x_scaled.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x_scaled.pos.ne'
    have hdiv : ((x_scaled.num : ℚ) / (x_scaled.den : ℚ)) ^ 3 =
        ((v ^ 2 - C * (d : ℤ) ^ 6 : ℤ) : ℚ) := by
      simpa [x_scaled.num_div_den] using hxs_cube
    have hmul_q : (x_scaled.num : ℚ) ^ 3 =
        ((v ^ 2 - C * (d : ℤ) ^ 6 : ℤ) : ℚ) * (x_scaled.den : ℚ) ^ 3 := by
      field_simp [hqd_ne] at hdiv; linarith
    have hmul_z : x_scaled.num ^ 3 =
        (v ^ 2 - C * (d : ℤ) ^ 6) * (x_scaled.den : ℤ) ^ 3 := by exact_mod_cast hmul_q
    have hq_num3 : (q : ℤ) ∣ x_scaled.num ^ 3 := by
      refine ⟨(v ^ 2 - C * (d : ℤ) ^ 6) * ((x_scaled.den / q : ℕ) : ℤ) *
        (x_scaled.den : ℤ) ^ 2, ?_⟩
      have hdq : (x_scaled.den : ℤ) = (q : ℤ) * ((x_scaled.den / q : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hqdvd).symm
      rw [hmul_z]
      conv_lhs => rw [show (x_scaled.den : ℤ) ^ 3 = (x_scaled.den : ℤ) * (x_scaled.den : ℤ) ^ 2 by ring]
      rw [hdq]; ring
    have hq_num : (q : ℤ) ∣ x_scaled.num := Int.Prime.dvd_pow' hq hq_num3
    exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt
      (Int.ofNat_dvd_left.mp hq_num) hqdvd x_scaled.reduced
  let u : ℤ := x_scaled.num
  have hxs_int : x_scaled = (u : ℚ) := by
    conv_lhs => rw [← x_scaled.num_div_den, hxs_den1]
    simp [u]
  have hx_eq : x = (u : ℚ) / (d : ℚ) ^ 2 := by
    have hd2_ne : (d : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd_pos.ne')
    calc x = x_scaled / (d : ℚ) ^ 2 := by dsimp [x_scaled]; field_simp [hd2_ne]
      _ = (u : ℚ) / (d : ℚ) ^ 2 := by rw [hxs_int]
  have hrel_z : v ^ 2 = u ^ 3 + C * (d : ℤ) ^ 6 := by
    rw [hxs_int] at hxs_cube
    have hz : u ^ 3 = v ^ 2 - C * (d : ℤ) ^ 6 := by exact_mod_cast hxs_cube
    linarith
  exact ⟨u, v, d, hd_pos, hcop_vd, hx_eq, hy_eq, hrel_z⟩

/-- **Mod-`9` Non-Torsion Cubic Selmer Obstruction (`p ≡ 5 mod 9`)**:
Whenever `p % 9 = 5`, neither `A^3 - 2 B^3 = p d^3` nor `A^3 - p B^3 = 2 d^3` has any nonzero
integer solution `(A, B, d) ∈ ℤ³`. -/
theorem mod9_cubic_selmer_torsor_obstruction {p : ℕ} (hp9 : p % 9 = 5) :
    (∀ A B d : ℤ, A ^ 3 - 2 * B ^ 3 = (p : ℤ) * d ^ 3 → A = 0 ∧ B = 0 ∧ d = 0) ∧
    (∀ A B d : ℤ, A ^ 3 - (p : ℤ) * B ^ 3 = 2 * d ^ 3 → A = 0 ∧ B = 0 ∧ d = 0) := by
  have hp_zmod9 : ((p : ℤ) : ZMod 9) = (5 : ZMod 9) := by
    have hdiv : p = 9 * (p / 9) + 5 := by
      have := Nat.div_add_mod p 9
      omega
    rw [hdiv]; push_cast
    have h9 : (9 : ZMod 9) = 0 := by decide
    rw [h9, zero_mul, zero_add]
  have hdec1 : ∀ x y z : ZMod 9,
      x ^ 3 - 2 * y ^ 3 = 5 * z ^ 3 → 3 * x = 0 ∧ 3 * y = 0 ∧ 3 * z = 0 := by decide
  have hdec2 : ∀ x y z : ZMod 9,
      x ^ 3 - 5 * y ^ 3 = 2 * z ^ 3 → 3 * x = 0 ∧ 3 * y = 0 ∧ 3 * z = 0 := by decide
  have hdvd3_of_zmod9 : ∀ m : ℤ, (3 : ZMod 9) * (m : ZMod 9) = 0 → (3 : ℤ) ∣ m := by
    intro m hm
    have hm9 : ((3 * m : ℤ) : ZMod 9) = 0 := by push_cast; exact hm
    have hd9 : (9 : ℤ) ∣ 3 * m := (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * m) 9).mp hm9
    rcases hd9 with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hdesc1 : ∀ (n : ℕ) (A B d : ℤ),
      A.natAbs + B.natAbs + d.natAbs = n →
      A ^ 3 - 2 * B ^ 3 = (p : ℤ) * d ^ 3 → A = 0 ∧ B = 0 ∧ d = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro A B d hn heq
        by_cases h0 : n = 0
        · rw [h0] at hn
          have hA : A.natAbs = 0 := by omega
          have hB : B.natAbs = 0 := by omega
          have hd : d.natAbs = 0 := by omega
          exact ⟨Int.natAbs_eq_zero.mp hA, Int.natAbs_eq_zero.mp hB, Int.natAbs_eq_zero.mp hd⟩
        · exfalso
          have hmod := congrArg (Int.castRingHom (ZMod 9)) heq
          simp only [map_sub, map_mul, map_pow, map_ofNat, Int.coe_castRingHom, hp_zmod9] at hmod
          rcases hdec1 (A : ZMod 9) (B : ZMod 9) (d : ZMod 9) hmod with ⟨hx, hy, hz⟩
          rcases hdvd3_of_zmod9 A hx with ⟨A₁, rfl⟩
          rcases hdvd3_of_zmod9 B hy with ⟨B₁, rfl⟩
          rcases hdvd3_of_zmod9 d hz with ⟨d₁, rfl⟩
          have heq₁ : A₁ ^ 3 - 2 * B₁ ^ 3 = (p : ℤ) * d₁ ^ 3 := by
            have : (27 : ℤ) * (A₁ ^ 3 - 2 * B₁ ^ 3 - (p : ℤ) * d₁ ^ 3) = 0 := by linarith
            rcases mul_eq_zero.mp this with h27 | hsub
            · norm_num at h27
            · linarith
          have hlt : A₁.natAbs + B₁.natAbs + d₁.natAbs < n := by
            rw [← hn, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
            change _ < 3 * A₁.natAbs + 3 * B₁.natAbs + 3 * d₁.natAbs
            have hsum_pos : 0 < 3 * A₁.natAbs + 3 * B₁.natAbs + 3 * d₁.natAbs := by omega
            omega
          rcases ih _ hlt A₁ B₁ d₁ rfl heq₁ with ⟨rfl, rfl, rfl⟩
          simp at hn; exact h0 hn.symm
  have hdesc2 : ∀ (n : ℕ) (A B d : ℤ),
      A.natAbs + B.natAbs + d.natAbs = n →
      A ^ 3 - (p : ℤ) * B ^ 3 = 2 * d ^ 3 → A = 0 ∧ B = 0 ∧ d = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro A B d hn heq
        by_cases h0 : n = 0
        · rw [h0] at hn
          have hA : A.natAbs = 0 := by omega
          have hB : B.natAbs = 0 := by omega
          have hd : d.natAbs = 0 := by omega
          exact ⟨Int.natAbs_eq_zero.mp hA, Int.natAbs_eq_zero.mp hB, Int.natAbs_eq_zero.mp hd⟩
        · exfalso
          have hmod := congrArg (Int.castRingHom (ZMod 9)) heq
          simp only [map_sub, map_mul, map_pow, map_ofNat, Int.coe_castRingHom, hp_zmod9] at hmod
          rcases hdec2 (A : ZMod 9) (B : ZMod 9) (d : ZMod 9) hmod with ⟨hx, hy, hz⟩
          rcases hdvd3_of_zmod9 A hx with ⟨A₁, rfl⟩
          rcases hdvd3_of_zmod9 B hy with ⟨B₁, rfl⟩
          rcases hdvd3_of_zmod9 d hz with ⟨d₁, rfl⟩
          have heq₁ : A₁ ^ 3 - (p : ℤ) * B₁ ^ 3 = 2 * d₁ ^ 3 := by
            have : (27 : ℤ) * (A₁ ^ 3 - (p : ℤ) * B₁ ^ 3 - 2 * d₁ ^ 3) = 0 := by linarith
            rcases mul_eq_zero.mp this with h27 | hsub
            · norm_num at h27
            · linarith
          have hlt : A₁.natAbs + B₁.natAbs + d₁.natAbs < n := by
            rw [← hn, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
            change _ < 3 * A₁.natAbs + 3 * B₁.natAbs + 3 * d₁.natAbs
            omega
          rcases ih _ hlt A₁ B₁ d₁ rfl heq₁ with ⟨rfl, rfl, rfl⟩
          simp at hn; exact h0 hn.symm
  exact ⟨fun A B d h => hdesc1 _ A B d rfl h, fun A B d h => hdesc2 _ A B d rfl h⟩

private lemma int_two_prime_cube_decomp {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {M : ℤ} (hM : M ≠ 0)
    (hdvd3 : ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q ≠ p → 3 ∣ padicValNat q M.natAbs) :
    ∃ (a b : ℕ) (z : ℤ), a < 3 ∧ b < 3 ∧ z ≠ 0 ∧
      M = (2 : ℤ) ^ a * (p : ℤ) ^ b * z ^ 3 := by
  haveI : Fact p.Prime := ⟨hp⟩
  let N := M.natAbs
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mpr hM
  rcases nat_eq_prime_pow_mul_not_dvd Nat.prime_two hN0 with ⟨N₁, hN₁_eq, hN₁_ne, hN₁_nd2⟩
  rcases nat_eq_prime_pow_mul_not_dvd hp hN₁_ne with ⟨N₂, hN₂_eq, hN₂_ne, hN₂_ndp⟩
  let e₂ := padicValNat 2 N
  let ep := padicValNat p N₁
  change N = 2 ^ e₂ * N₁ at hN₁_eq
  change N₁ = p ^ ep * N₂ at hN₂_eq
  have hN₂_cube : ∀ q : ℕ, Nat.Prime q → 3 ∣ padicValNat q N₂ := by
    intro q hq
    by_cases hq2 : q = 2
    · subst hq2
      have hnd : ¬ (2 ∣ N₂) := fun hd => hN₁_nd2 (by rw [hN₂_eq]; exact dvd_mul_of_dvd_right hd _)
      rw [padicValNat.eq_zero_of_not_dvd hnd]; exact ⟨0, rfl⟩
    · by_cases hqp : q = p
      · subst hqp
        rw [padicValNat.eq_zero_of_not_dvd hN₂_ndp]; exact ⟨0, rfl⟩
      · haveI : Fact q.Prime := ⟨hq⟩
        have hvN : padicValNat q N = padicValNat q N₂ := by
          rw [hN₁_eq, hN₂_eq, padicValNat.mul (pow_ne_zero e₂ (by decide)) (mul_ne_zero (pow_ne_zero ep hp.ne_zero) hN₂_ne),
            padicValNat.mul (pow_ne_zero ep hp.ne_zero) hN₂_ne]
          have h0_2 : padicValNat q (2 ^ e₂) = 0 := by
            rw [padicValNat.pow e₂ (by decide),
              padicValNat.eq_zero_of_not_dvd (fun hd => hq2 (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hq.ne_one)),
              mul_zero]
          have h0_p : padicValNat q (p ^ ep) = 0 := by
            rw [padicValNat.pow ep hp.ne_zero,
              padicValNat.eq_zero_of_not_dvd (fun hd => hqp (((Nat.dvd_prime hp).mp hd).resolve_left hq.ne_one)),
              mul_zero]
          omega
        rw [← hvN]
        exact hdvd3 q hq hq2 hqp
  rcases nat_isCube_of_all_padicValNat_dvd_three N₂ hN₂_ne hN₂_cube with ⟨m, hm⟩
  have hm0 : m ≠ 0 := by intro h0; rw [h0] at hm; simp at hm; exact hN₂_ne hm
  let a := e₂ % 3
  let b := ep % 3
  let z_nat : ℕ := 2 ^ (e₂ / 3) * p ^ (ep / 3) * m
  have hz_nat_ne : z_nat ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hp.ne_zero)) hm0
  have hN_decomp : N = 2 ^ a * p ^ b * z_nat ^ 3 := by
    have he₂ : e₂ = 3 * (e₂ / 3) + a := (Nat.div_add_mod e₂ 3).symm
    have hep : ep = 3 * (ep / 3) + b := (Nat.div_add_mod ep 3).symm
    have h2_pow : 2 ^ e₂ = (2 ^ (e₂ / 3)) ^ 3 * 2 ^ a := by
      conv_lhs => rw [he₂]
      rw [pow_add, mul_comm 3 (e₂ / 3), pow_mul]
    have hp_pow : p ^ ep = (p ^ (ep / 3)) ^ 3 * p ^ b := by
      conv_lhs => rw [hep]
      rw [pow_add, mul_comm 3 (ep / 3), pow_mul]
    rw [hN₁_eq, hN₂_eq, hm, h2_pow, hp_pow]
    dsimp [z_nat]
    ring
  rcases Int.natAbs_eq M with hM_pos | hM_neg
  · refine ⟨a, b, (z_nat : ℤ), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
      Nat.cast_ne_zero.mpr hz_nat_ne, ?_⟩
    rw [hM_pos]
    exact_mod_cast hN_decomp
  · refine ⟨a, b, -(z_nat : ℤ), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
      neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hz_nat_ne), ?_⟩
    rw [hM_neg]
    have hcast : ((N : ℤ)) = (2 : ℤ) ^ a * (p : ℤ) ^ b * (z_nat : ℤ) ^ 3 := by
      exact_mod_cast hN_decomp
    rw [hcast]; ring

private lemma two_mul_prime_not_rat_cube {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ¬ ∃ t : ℚ, t ≠ 0 ∧ (2 * (p : ℚ)) = t ^ 3 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rintro ⟨t, ht_ne, ht_eq⟩
  have hval : padicValRat p (2 * (p : ℚ)) = padicValRat p (t ^ 3) := congrArg (padicValRat p) ht_eq
  have hlhs : padicValRat p (2 * (p : ℚ)) = 1 := by
    have hnd : ¬ (p ∣ 2) := fun hd =>
      hp2 (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one)
    have h2 : padicValRat p ((2 : ℕ) : ℚ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd]; rfl
    have hp1 : padicValRat p (p : ℚ) = 1 := by
      rw [padicValRat.of_nat, padicValNat.self hp.one_lt]; rfl
    have hmul := padicValRat.mul (p := p) (q := (2 : ℚ)) (r := (p : ℚ))
      (by norm_num) (Nat.cast_ne_zero.mpr hp.ne_zero)
    change padicValRat p (2 * (p : ℚ)) = padicValRat p ((2 : ℕ) : ℚ) + padicValRat p (p : ℚ) at hmul
    rw [hmul, h2, hp1]; ring
  have hrhs : padicValRat p (t ^ 3) = 3 * padicValRat p t := by
    have h1 := padicValRat.mul (p := p) ht_ne (pow_ne_zero 2 ht_ne)
    have h2 := padicValRat.mul (p := p) ht_ne ht_ne
    have h3 : t ^ 3 = t * (t * t) := by ring
    have hsq : t ^ 2 = t * t := by ring
    rw [h3, ← hsq, h1, hsq, h2]; ring
  omega

/-- **Infinite `p ≡ 5 (mod 9)` Equianharmonic `3`-Isogeny Selmer Collapse (`Sha[φ̂_3] = 0` Torsion Quotient)**:
For **every** prime `p` with `p % 9 = 5` (`p ∈ {5, 23, 41, 59, 113, 131, …}`):
1. `T₃(p) = (0, p) ∉ im(equiDualThreeIsogenyHom (p^2))`;
2. Every rational point `P ∈ E_equi^(p^2)(ℚ)` lies in one of the three `3`-torsion cosets of
   `im(φ̂_{3,p^2})`: `P ∈ im(φ̂_3) ∨ (P - T₃ ∈ im(φ̂_3)) ∨ (P + T₃ ∈ im(φ̂_3))`;
3. Consequently, the `3`-isogeny quotient `E_equi^(p^2)(ℚ) ⧸ (equiDualThreeIsogenyHom (p^2)).range`
   is canonically isomorphic to `ZMod 3` (spanned purely by `T₃(p)`), with **zero** non-torsion
   cubic Selmer classes surviving modulo `9`. -/
theorem infinite_equianharmonic_mod9_five_threeIsogeny_selmer_collapse
    {p : ℕ} (hp : Nat.Prime p) (hp9 : p % 9 = 5) :
    let hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    let hp2_ne : (p : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne
    (¬ ∃ Q, equiDualThreeIsogenyHom ((p : ℚ) ^ 2) hp2_ne Q = equiThreeTorsionPt hp_ne) ∧
    (∀ P : (equianharmonicTwistCurve ((p : ℚ) ^ 2)).toAffine.Point,
      (∃ Q, equiDualThreeIsogenyHom ((p : ℚ) ^ 2) hp2_ne Q = P) ∨
      (∃ Q, equiDualThreeIsogenyHom ((p : ℚ) ^ 2) hp2_ne Q = P - equiThreeTorsionPt hp_ne) ∨
      (∃ Q, equiDualThreeIsogenyHom ((p : ℚ) ^ 2) hp2_ne Q = P + equiThreeTorsionPt hp_ne)) ∧
    Nonempty
      (((equianharmonicTwistCurve ((p : ℚ) ^ 2)).toAffine.Point ⧸
          (equiDualThreeIsogenyHom ((p : ℚ) ^ 2) hp2_ne).range) ≃+ ZMod 3) := by
  intro hp_ne hp2_ne
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2_nat : p ≠ 2 := by intro h; subst h; omega
  have hkummer := (equiCubicKummer_exact_image_and_threeTorsion hp_ne).2
  have hobs := mod9_cubic_selmer_torsor_obstruction hp9
  -- Part 1: `T₃(p) ∉ im(φ̂_{3,p^2})`
  have hT_not_im : ¬ ∃ Q, equiDualThreeIsogenyHom ((p : ℚ) ^ 2) hp2_ne Q =
      equiThreeTorsionPt hp_ne := by
    rw [hkummer]
    dsimp [equiThreeTorsionPt, equiCubicKummerVal]
    rw [if_pos rfl]
    exact two_mul_prime_not_rat_cube hp hp2_nat
  -- Part 2: Every `P ∈ E_equi^(p^2)(ℚ)` lies in `im(φ̂_3)`, `T₃ + im(φ̂_3)`, or `-T₃ + im(φ̂_3)`
  have hcoset : ∀ P : (equianharmonicTwistCurve ((p : ℚ) ^ 2)).toAffine.Point,
      (∃ Q, equiDualThreeIsogenyHom ((p : ℚ) ^ 2) hp2_ne Q = P) ∨
      (∃ Q, equiDualThreeIsogenyHom ((p : ℚ) ^ 2) hp2_ne Q = P - equiThreeTorsionPt hp_ne) ∨
      (∃ Q, equiDualThreeIsogenyHom ((p : ℚ) ^ 2) hp2_ne Q = P + equiThreeTorsionPt hp_ne) := by
    intro P
    cases P with
    | zero =>
        left; exact ⟨0, map_zero _⟩
    | @some x y hP =>
        have heqP : y ^ 2 = x ^ 3 + (p : ℚ) ^ 2 :=
          (equianharmonicTwist_nonsingular_iff hp2_ne x y).mp hP
        by_cases hx : x = 0
        · have hy_cases : y = (p : ℚ) ∨ y = -(p : ℚ) := by
            have : (y - (p : ℚ)) * (y + (p : ℚ)) = 0 := by rw [hx] at heqP; linarith
            rcases mul_eq_zero.mp this with h1 | h2
            · exact Or.inl (by linarith)
            · exact Or.inr (by linarith)
          rcases hy_cases with hy_pos | hy_neg
          · right; left
            have hPT : (WeierstrassCurve.Affine.Point.some hP :
                (equianharmonicTwistCurve ((p : ℚ) ^ 2)).toAffine.Point) =
                equiThreeTorsionPt hp_ne := by
              rw [equiThreeTorsionPt, WeierstrassCurve.Affine.Point.some.injEq]
              exact ⟨hx, hy_pos⟩
            rw [hPT, sub_self]; exact ⟨0, map_zero _⟩
          · right; right
            have hPT : (WeierstrassCurve.Affine.Point.some hP :
                (equianharmonicTwistCurve ((p : ℚ) ^ 2)).toAffine.Point) =
                -equiThreeTorsionPt hp_ne := by
              rw [equiThreeTorsionPt, WeierstrassCurve.Affine.Point.neg_some,
                WeierstrassCurve.Affine.Point.some.injEq]
              dsimp [equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]
              exact ⟨hx, by linarith⟩
            rw [hPT, neg_add_cancel]; exact ⟨0, map_zero _⟩
        · have heq_intC : y ^ 2 = x ^ 3 + (((p : ℤ) ^ 2 : ℤ) : ℚ) := by push_cast; exact heqP
          rcases equianharmonic_rat_point_cube_denom heq_intC with
            ⟨u, v, d, hd_pos, hcop_vd, hx_eq, hy_eq, hrel_z⟩
          have hu_ne0 : u ≠ 0 := by
            intro hu0; rw [hu0] at hx_eq; simp at hx_eq; exact hx hx_eq
          let A_plus : ℤ := v + (p : ℤ) * (d : ℤ) ^ 3
          let A_minus : ℤ := v - (p : ℤ) * (d : ℤ) ^ 3
          have hprod_u3 : A_plus * A_minus = u ^ 3 := by
            dsimp [A_plus, A_minus]; linear_combination hrel_z
          have hAp_ne : A_plus ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at hprod_u3; exact hu_ne0 (eq_zero_of_pow_eq_zero hprod_u3.symm)
          have hAm_ne : A_minus ≠ 0 := fun h0 => by
            rw [h0, mul_zero] at hprod_u3; exact hu_ne0 (eq_zero_of_pow_eq_zero hprod_u3.symm)
          have hcommon_prime : ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q ≠ p →
              ¬ (q ∣ A_plus.natAbs ∧ q ∣ A_minus.natAbs) := by
            intro q hq hq2 hqp ⟨hd1, hd2⟩
            have hz1 : (q : ℤ) ∣ A_plus := Int.ofNat_dvd_left.mpr hd1
            have hz2 : (q : ℤ) ∣ A_minus := Int.ofNat_dvd_left.mpr hd2
            have hsum : (q : ℤ) ∣ 2 * v := by
              have : A_plus + A_minus = 2 * v := by dsimp [A_plus, A_minus]; ring
              rw [← this]; exact dvd_add hz1 hz2
            have hdiff : (q : ℤ) ∣ 2 * (p : ℤ) * (d : ℤ) ^ 3 := by
              have : A_plus - A_minus = 2 * (p : ℤ) * (d : ℤ) ^ 3 := by
                dsimp [A_plus, A_minus]; ring
              rw [← this]; exact dvd_sub hz1 hz2
            have hnot_q2 : ¬ ((q : ℤ) ∣ 2) := by
              intro hd; have hnat : q ∣ 2 := Int.ofNat_dvd.mp hd
              exact hq2 (((Nat.dvd_prime Nat.prime_two).mp hnat).resolve_left hq.ne_one)
            have hnot_qp : ¬ ((q : ℤ) ∣ (p : ℤ)) := by
              intro hd; have hnat : q ∣ p := Int.ofNat_dvd.mp hd
              exact hqp (((Nat.dvd_prime hp).mp hnat).resolve_left hq.ne_one)
            have hq_v : (q : ℤ) ∣ v := (Int.Prime.dvd_mul' hq hsum).resolve_left hnot_q2
            have hq_pd3 : (q : ℤ) ∣ (p : ℤ) * (d : ℤ) ^ 3 := by
              rw [mul_assoc] at hdiff
              exact (Int.Prime.dvd_mul' hq hdiff).resolve_left hnot_q2
            have hq_d3 : (q : ℤ) ∣ (d : ℤ) ^ 3 :=
              (Int.Prime.dvd_mul' hq hq_pd3).resolve_left hnot_qp
            have hq_d : (q : ℤ) ∣ (d : ℤ) := Int.Prime.dvd_pow' hq hq_d3
            exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt
              (Int.ofNat_dvd_left.mp hq_v) (Int.ofNat_dvd.mp hq_d) hcop_vd
          have hdvd3_Ap : ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q ≠ p → 3 ∣ padicValNat q A_plus.natAbs := by
            intro q hq hq2 hqp
            haveI : Fact q.Prime := ⟨hq⟩
            by_cases hdq : q ∣ A_plus.natAbs
            · have hnd_Am : ¬ (q ∣ A_minus.natAbs) := fun h => hcommon_prime q hq hq2 hqp ⟨hdq, h⟩
              have hnat_prod : A_plus.natAbs * A_minus.natAbs = u.natAbs ^ 3 := by
                have := congrArg Int.natAbs hprod_u3
                simpa [Int.natAbs_mul, Int.natAbs_pow] using this
              have hv : padicValNat q (A_plus.natAbs * A_minus.natAbs) =
                  padicValNat q (u.natAbs ^ 3) := congrArg (padicValNat q) hnat_prod
              rw [padicValNat.mul (Int.natAbs_ne_zero.mpr hAp_ne) (Int.natAbs_ne_zero.mpr hAm_ne),
                padicValNat.eq_zero_of_not_dvd hnd_Am, add_zero,
                padicValNat.pow 3 (Int.natAbs_ne_zero.mpr hu_ne0)] at hv
              exact ⟨padicValNat q u.natAbs, hv⟩
            · rw [padicValNat.eq_zero_of_not_dvd hdq]; exact ⟨0, rfl⟩
          have hdvd3_Am : ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q ≠ p → 3 ∣ padicValNat q A_minus.natAbs := by
            intro q hq hq2 hqp
            haveI : Fact q.Prime := ⟨hq⟩
            by_cases hdq : q ∣ A_minus.natAbs
            · have hnd_Ap : ¬ (q ∣ A_plus.natAbs) := fun h => hcommon_prime q hq hq2 hqp ⟨h, hdq⟩
              have hnat_prod : A_plus.natAbs * A_minus.natAbs = u.natAbs ^ 3 := by
                have := congrArg Int.natAbs hprod_u3
                simpa [Int.natAbs_mul, Int.natAbs_pow] using this
              have hv : padicValNat q (A_plus.natAbs * A_minus.natAbs) =
                  padicValNat q (u.natAbs ^ 3) := congrArg (padicValNat q) hnat_prod
              rw [padicValNat.mul (Int.natAbs_ne_zero.mpr hAp_ne) (Int.natAbs_ne_zero.mpr hAm_ne),
                padicValNat.eq_zero_of_not_dvd hnd_Ap, zero_add,
                padicValNat.pow 3 (Int.natAbs_ne_zero.mpr hu_ne0)] at hv
              exact ⟨padicValNat q u.natAbs, hv⟩
            · rw [padicValNat.eq_zero_of_not_dvd hdq]; exact ⟨0, rfl⟩
          rcases int_two_prime_cube_decomp hp hp2_nat hAp_ne hdvd3_Ap with
            ⟨a₁, b₁, z₁, ha₁_lt, hb₁_lt, hz₁_ne, hAp_eq⟩
          rcases int_two_prime_cube_decomp hp hp2_nat hAm_ne hdvd3_Am with
            ⟨a₂, b₂, z₂, ha₂_lt, hb₂_lt, hz₂_ne, hAm_eq⟩
          -- `3 ∣ (a₁ + a₂)` and `3 ∣ (b₁ + b₂)` from `A_plus * A_minus = u^3`
          have hprod_nat_eq : 2 ^ (a₁ + a₂) * p ^ (b₁ + b₂) * (z₁ * z₂).natAbs ^ 3 = u.natAbs ^ 3 := by
            have hprod_z : (2 : ℤ) ^ (a₁ + a₂) * (p : ℤ) ^ (b₁ + b₂) * (z₁ * z₂) ^ 3 = u ^ 3 := by
              calc (2 : ℤ) ^ (a₁ + a₂) * (p : ℤ) ^ (b₁ + b₂) * (z₁ * z₂) ^ 3
                  = ((2 : ℤ) ^ a₁ * (p : ℤ) ^ b₁ * z₁ ^ 3) *
                      ((2 : ℤ) ^ a₂ * (p : ℤ) ^ b₂ * z₂ ^ 3) := by
                    rw [pow_add, pow_add]; ring
                _ = u ^ 3 := by rw [← hAp_eq, ← hAm_eq, hprod_u3]
            have hnat_eq := congrArg Int.natAbs hprod_z
            simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using hnat_eq
          have hzz_ne : (z₁ * z₂).natAbs ≠ 0 :=
            Int.natAbs_ne_zero.mpr (mul_ne_zero hz₁_ne hz₂_ne)
          have hval2_sum : 3 ∣ (a₁ + a₂) := by
            have hv := congrArg (padicValNat 2) hprod_nat_eq
            rw [padicValNat.mul (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hp.ne_zero))
                (pow_ne_zero 3 hzz_ne),
              padicValNat.mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ hp.ne_zero),
              padicValNat.pow (a₁ + a₂) (by decide), padicValNat.self (by decide), mul_one,
              padicValNat.pow (b₁ + b₂) hp.ne_zero,
              padicValNat.eq_zero_of_not_dvd (fun hd =>
                hp2_nat (((Nat.dvd_prime hp).mp hd).resolve_left (by decide)).symm),
              mul_zero, add_zero,
              padicValNat.pow 3 hzz_ne,
              padicValNat.pow 3 (Int.natAbs_ne_zero.mpr hu_ne0)] at hv
            exact ⟨padicValNat 2 u.natAbs - padicValNat 2 (z₁ * z₂).natAbs, by omega⟩
          have hvalp_sum : 3 ∣ (b₁ + b₂) := by
            have hv := congrArg (padicValNat p) hprod_nat_eq
            rw [padicValNat.mul (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hp.ne_zero))
                (pow_ne_zero 3 hzz_ne),
              padicValNat.mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ hp.ne_zero),
              padicValNat.pow (a₁ + a₂) (by decide),
              padicValNat.eq_zero_of_not_dvd (fun hd =>
                hp2_nat (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one)),
              mul_zero, zero_add,
              padicValNat.pow (b₁ + b₂) hp.ne_zero, padicValNat.self hp.one_lt, mul_one,
              padicValNat.pow 3 hzz_ne,
              padicValNat.pow 3 (Int.natAbs_ne_zero.mpr hu_ne0)] at hv
            exact ⟨padicValNat p u.natAbs - padicValNat p (z₁ * z₂).natAbs, by omega⟩
          have hdiff_2pd : A_plus - A_minus = 2 * (p : ℤ) * (d : ℤ) ^ 3 := by
            dsimp [A_plus, A_minus]; ring
          have hd_z_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          have hd_q_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          have hp_z_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          -- Off-diagonal combinations (`a₁ ≠ b₁`) are all killed by `hobs`!
          have ha_cases : (a₁ = 0 ∧ a₂ = 0) ∨ (a₁ = 1 ∧ a₂ = 2) ∨ (a₁ = 2 ∧ a₂ = 1) := by
            rcases hval2_sum with ⟨k, hk⟩; omega
          have hb_cases : (b₁ = 0 ∧ b₂ = 0) ∨ (b₁ = 1 ∧ b₂ = 2) ∨ (b₁ = 2 ∧ b₂ = 1) := by
            rcases hvalp_sum with ⟨k, hk⟩; omega
          rcases ha_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hb_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · -- `(0, 0) + (0, 0)`: `A_plus = z₁^3`, `P ∈ im(φ̂_3)`
            left
            rw [hkummer]
            dsimp [equiCubicKummerVal]
            rw [if_neg hx]
            refine ⟨(z₁ : ℚ) / (d : ℚ), div_ne_zero (Int.cast_ne_zero.mpr hz₁_ne) hd_q_ne, ?_⟩
            have hAp_q : (v : ℚ) + (p : ℚ) * (d : ℚ) ^ 3 = (z₁ : ℚ) ^ 3 := by
              have : A_plus = z₁ ^ 3 := by simpa using hAp_eq
              exact_mod_cast this
            rw [hy_eq]; field_simp [hd_q_ne]; linear_combination hAp_q
          · -- `(0, 0) + (1, 2)`: `p z₁^3 - p^2 z₂^3 = 2 p d^3` ==> `z₁^3 - p z₂^3 = 2 d^3`
            exfalso
            rw [hAp_eq, hAm_eq] at hdiff_2pd
            have hdiv_p : z₁ ^ 3 - (p : ℤ) * z₂ ^ 3 = 2 * (d : ℤ) ^ 3 := by
              apply mul_left_cancel₀ hp_z_ne; linear_combination hdiff_2pd
            exact hd_z_ne (hobs.2 z₁ z₂ (d : ℤ) hdiv_p).2.2
          · -- `(0, 0) + (2, 1)`: `(-z₂)^3 - p (-z₁)^3 = 2 d^3`
            exfalso
            rw [hAp_eq, hAm_eq] at hdiff_2pd
            have hdiv_p : (-z₂) ^ 3 - (p : ℤ) * (-z₁) ^ 3 = 2 * (d : ℤ) ^ 3 := by
              apply mul_left_cancel₀ hp_z_ne; linear_combination hdiff_2pd
            exact hd_z_ne (hobs.2 (-z₂) (-z₁) (d : ℤ) hdiv_p).2.2
          · -- `(1, 2) + (0, 0)`: `z₁^3 - 2 z₂^3 = p d^3`
            exfalso
            rw [hAp_eq, hAm_eq] at hdiff_2pd
            have hdiv_2 : z₁ ^ 3 - 2 * z₂ ^ 3 = (p : ℤ) * (d : ℤ) ^ 3 := by linarith
            exact hd_z_ne (hobs.1 z₁ z₂ (d : ℤ) hdiv_2).2.2
          · -- `(1, 2) + (1, 2)`: `A_minus = 4 p^2 z₂^3`, so `P - T₃ ∈ im(φ̂_3)`!
            right; left
            rw [hkummer]
            let W := (equianharmonicTwistCurve ((p : ℚ) ^ 2)).toAffine
            have hnegT : -equiThreeTorsionPt hp_ne =
                WeierstrassCurve.Affine.Point.some (x := 0) (y := -(p : ℚ))
                  ((equianharmonicTwist_nonsingular_iff hp2_ne 0 (-(p : ℚ))).mpr (by ring)) := by
              rw [equiThreeTorsionPt, WeierstrassCurve.Affine.Point.neg_some,
                WeierstrassCurve.Affine.Point.some.injEq]
              dsimp [equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]
              exact ⟨rfl, by ring⟩
            have hsub_eq : (WeierstrassCurve.Affine.Point.some hP : W.Point) -
                equiThreeTorsionPt hp_ne = (-equiThreeTorsionPt hp_ne) + .some hP := by abel
            rw [hsub_eq, hnegT]
            have hx0_ne : (0 : ℚ) ≠ x := Ne.symm hx
            rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx0_ne]
            have hy_ne_mp : y ≠ -(p : ℚ) := by
              intro hy_eq; rw [hy_eq] at heqP
              have hx3 : x ^ 3 = 0 := by linarith
              exact hx (eq_zero_of_pow_eq_zero hx3)
            have hy_ne_pp : y ≠ (p : ℚ) := by
              intro hy_eq; rw [hy_eq] at heqP
              have hx3 : x ^ 3 = 0 := by linarith
              exact hx (eq_zero_of_pow_eq_zero hx3)
            have hl : W.slope 0 x (-(p : ℚ)) y = (y + (p : ℚ)) / x := by
              rw [WeierstrassCurve.Affine.slope_of_X_ne hx0_ne]; ring
            have hx'_val : W.addX 0 x (W.slope 0 x (-(p : ℚ)) y) =
                2 * (p : ℚ) * (y + (p : ℚ)) / x ^ 2 := by
              rw [WeierstrassCurve.Affine.addX, hl]
              dsimp [W, equianharmonicTwistCurve]
              field_simp [hx]; linear_combination heqP
            have hx'_ne : W.addX 0 x (W.slope 0 x (-(p : ℚ)) y) ≠ 0 := by
              rw [hx'_val]
              exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp_ne)
                (by intro h0; exact hy_ne_mp (by linarith))) (pow_ne_zero 2 hx)
            dsimp only [equiCubicKummerVal]
            have hx'_ne' : (equianharmonicTwistCurve ((p : ℚ) ^ 2)).toAffine.addX 0 x
                ((equianharmonicTwistCurve ((p : ℚ) ^ 2)).toAffine.slope 0 x (-(p : ℚ)) y) ≠ 0 := hx'_ne
            rw [if_neg hx'_ne']
            have hyp_ne : y - (p : ℚ) ≠ 0 := sub_ne_zero.mpr hy_ne_pp
            have hy'_plus_p : W.addY 0 x (-(p : ℚ)) (W.slope 0 x (-(p : ℚ)) y) + (p : ℚ) =
                -4 * (p : ℚ) ^ 2 / (y - (p : ℚ)) := by
              rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hx'_val, hl]
              dsimp [W, equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]
              have hx3_fac : x ^ 3 = (y - (p : ℚ)) * (y + (p : ℚ)) := by linear_combination -heqP
              field_simp [hx, hyp_ne]
              rw [hx3_fac]; ring
            rw [hy'_plus_p]
            have hAm_q : (v : ℚ) - (p : ℚ) * (d : ℚ) ^ 3 = 4 * (p : ℚ) ^ 2 * (z₂ : ℚ) ^ 3 := by
              have : A_minus = 4 * (p : ℤ) ^ 2 * z₂ ^ 3 := by
                simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using hAm_eq
              exact_mod_cast this
            have hz₂_q_ne : (z₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz₂_ne
            refine ⟨-(d : ℚ) / (z₂ : ℚ), div_ne_zero (neg_ne_zero.mpr hd_q_ne) hz₂_q_ne, ?_⟩
            have hy_sub : y - (p : ℚ) = 4 * (p : ℚ) ^ 2 * (z₂ : ℚ) ^ 3 / (d : ℚ) ^ 3 := by
              rw [hy_eq]; field_simp [hd_q_ne]; linear_combination hAm_q
            rw [hy_sub]; field_simp [hp_ne, hz₂_q_ne, hd_q_ne]
          · -- `(1, 2) + (2, 1)`: `2 p^2 z₁^3 - 4 p z₂^3 = 2 p d^3` ==> `d^3 - p z₁^3 = 2 (-z₂)^3`
            exfalso
            rw [hAp_eq, hAm_eq] at hdiff_2pd
            have hdiv_2p : (d : ℤ) ^ 3 - (p : ℤ) * z₁ ^ 3 = 2 * (-z₂) ^ 3 := by
              apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℤ) ≠ 0) hp_z_ne)
              linear_combination -hdiff_2pd
            exact hd_z_ne (hobs.2 (d : ℤ) z₁ (-z₂) hdiv_2p).1
          · -- `(2, 1) + (0, 0)`: `(-z₂)^3 - 2 (-z₁)^3 = p d^3`
            exfalso
            rw [hAp_eq, hAm_eq] at hdiff_2pd
            have hdiv_2 : (-z₂) ^ 3 - 2 * (-z₁) ^ 3 = (p : ℤ) * (d : ℤ) ^ 3 := by linarith
            exact hd_z_ne (hobs.1 (-z₂) (-z₁) (d : ℤ) hdiv_2).2.2
          · -- `(2, 1) + (1, 2)`: `(-d)^3 - p (-z₂)^3?`: `4 p z₁^3 - 2 p^2 z₂^3 = 2 p d^3` ==> `(-d)^3 - p z₂^3 = 2 (-z₁)^3`
            exfalso
            rw [hAp_eq, hAm_eq] at hdiff_2pd
            have hdiv_2p : (-(d : ℤ)) ^ 3 - (p : ℤ) * z₂ ^ 3 = 2 * (-z₁) ^ 3 := by
              apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℤ) ≠ 0) hp_z_ne)
              linear_combination hdiff_2pd
            exact (neg_ne_zero.mpr hd_z_ne) (hobs.2 (-(d : ℤ)) z₂ (-z₁) hdiv_2p).1
          · -- `(2, 1) + (2, 1)`: `A_plus = 4 p^2 z₁^3`, `A_minus = 2 p z₂^3`, so `P + T₃ ∈ im(φ̂_3)`!
            right; right
            rw [hkummer]
            let W := (equianharmonicTwistCurve ((p : ℚ) ^ 2)).toAffine
            have hadd_comm : (WeierstrassCurve.Affine.Point.some hP : W.Point) +
                equiThreeTorsionPt hp_ne = equiThreeTorsionPt hp_ne + .some hP := add_comm _ _
            rw [hadd_comm, equiThreeTorsionPt]
            have hx0_ne : (0 : ℚ) ≠ x := Ne.symm hx
            rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx0_ne]
            have hy_ne_pp : y ≠ (p : ℚ) := by
              intro hy_eq; rw [hy_eq] at heqP
              have hx3 : x ^ 3 = 0 := by linarith
              exact hx (eq_zero_of_pow_eq_zero hx3)
            have hy_ne_mp : y ≠ -(p : ℚ) := by
              intro hy_eq; rw [hy_eq] at heqP
              have hx3 : x ^ 3 = 0 := by linarith
              exact hx (eq_zero_of_pow_eq_zero hx3)
            have hl : W.slope 0 x (p : ℚ) y = (y - (p : ℚ)) / x := by
              rw [WeierstrassCurve.Affine.slope_of_X_ne hx0_ne]; ring
            have hx'_val : W.addX 0 x (W.slope 0 x (p : ℚ) y) =
                2 * (p : ℚ) * ((p : ℚ) - y) / x ^ 2 := by
              rw [WeierstrassCurve.Affine.addX, hl]
              dsimp [W, equianharmonicTwistCurve]
              field_simp [hx]; linear_combination heqP
            have hx'_ne : W.addX 0 x (W.slope 0 x (p : ℚ) y) ≠ 0 := by
              rw [hx'_val]
              exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp_ne)
                (sub_ne_zero.mpr (Ne.symm hy_ne_pp))) (pow_ne_zero 2 hx)
            dsimp only [equiCubicKummerVal]
            have hx'_ne' : (equianharmonicTwistCurve ((p : ℚ) ^ 2)).toAffine.addX 0 x
                ((equianharmonicTwistCurve ((p : ℚ) ^ 2)).toAffine.slope 0 x (p : ℚ) y) ≠ 0 := hx'_ne
            rw [if_neg hx'_ne']
            have hyp_plus_ne : y + (p : ℚ) ≠ 0 := fun h0 => hy_ne_mp (by linarith)
            have hy'_plus_p : W.addY 0 x (p : ℚ) (W.slope 0 x (p : ℚ) y) + (p : ℚ) =
                2 * (p : ℚ) * (y - (p : ℚ)) / (y + (p : ℚ)) := by
              rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hx'_val, hl]
              dsimp [W, equianharmonicTwistCurve, WeierstrassCurve.Affine.negY]
              have hx3_fac : x ^ 3 = (y - (p : ℚ)) * (y + (p : ℚ)) := by linear_combination -heqP
              field_simp [hx, hyp_plus_ne]
              rw [hx3_fac]; ring
            rw [hy'_plus_p]
            have hAp_q : (v : ℚ) + (p : ℚ) * (d : ℚ) ^ 3 = 4 * (p : ℚ) ^ 2 * (z₁ : ℚ) ^ 3 := by
              have : A_plus = 4 * (p : ℤ) ^ 2 * z₁ ^ 3 := by
                simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using hAp_eq
              exact_mod_cast this
            have hAm_q : (v : ℚ) - (p : ℚ) * (d : ℚ) ^ 3 = 2 * (p : ℚ) * (z₂ : ℚ) ^ 3 := by
              have : A_minus = 2 * (p : ℤ) * z₂ ^ 3 := by simpa using hAm_eq
              exact_mod_cast this
            have hz₁_q_ne : (z₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz₁_ne
            have hz₂_q_ne : (z₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz₂_ne
            refine ⟨(z₂ : ℚ) / (z₁ : ℚ), div_ne_zero hz₂_q_ne hz₁_q_ne, ?_⟩
            have hy_add : y + (p : ℚ) = 4 * (p : ℚ) ^ 2 * (z₁ : ℚ) ^ 3 / (d : ℚ) ^ 3 := by
              rw [hy_eq]; field_simp [hd_q_ne]; linear_combination hAp_q
            have hy_sub : y - (p : ℚ) = 2 * (p : ℚ) * (z₂ : ℚ) ^ 3 / (d : ℚ) ^ 3 := by
              rw [hy_eq]; field_simp [hd_q_ne]; linear_combination hAm_q
            rw [hy_add, hy_sub]
            field_simp [hp_ne, hz₁_q_ne, hd_q_ne]; ring
  -- Part 3: Quotient isomorphism `(E_equi^(p^2)(ℚ) ⧸ im(φ̂_{3,p^2})) ≃+ ZMod 3`
  refine ⟨hT_not_im, hcoset, ?_⟩
  let H := (equiDualThreeIsogenyHom ((p : ℚ) ^ 2) hp2_ne).range
  let T₃ := equiThreeTorsionPt hp_ne
  have h2T : T₃ + T₃ = -T₃ := (equiThreeTorsionPt_order_three hp_ne).1
  let ψFun : ZMod 3 → ((equianharmonicTwistCurve ((p : ℚ) ^ 2)).toAffine.Point ⧸ H) :=
    fun a => if a = 0 then 0 else if a = 1 then QuotientAddGroup.mk T₃ else QuotientAddGroup.mk (-T₃)
  have hψ0 : ψFun 0 = 0 := rfl
  have hψ1 : ψFun 1 = QuotientAddGroup.mk T₃ := rfl
  have hψ2 : ψFun 2 = QuotientAddGroup.mk (-T₃) := rfl
  let ψ : ZMod 3 →+ ((equianharmonicTwistCurve ((p : ℚ) ^ 2)).toAffine.Point ⧸ H) :=
    { toFun := ψFun
      map_zero' := hψ0
      map_add' := by
        intro a b
        fin_cases a <;> fin_cases b
        · change ψFun 0 = ψFun 0 + ψFun 0; rw [hψ0, add_zero]
        · change ψFun 1 = ψFun 0 + ψFun 1; rw [hψ0, zero_add]
        · change ψFun 2 = ψFun 0 + ψFun 2; rw [hψ0, zero_add]
        · change ψFun 1 = ψFun 1 + ψFun 0; rw [hψ0, add_zero]
        · change ψFun 2 = ψFun 1 + ψFun 1
          rw [hψ1, hψ2, ← QuotientAddGroup.mk_add, h2T]
        · change ψFun 0 = ψFun 1 + ψFun 2
          rw [hψ0, hψ1, hψ2, ← QuotientAddGroup.mk_add, add_neg_cancel, QuotientAddGroup.mk_zero]
        · change ψFun 2 = ψFun 2 + ψFun 0; rw [hψ0, add_zero]
        · change ψFun 0 = ψFun 2 + ψFun 1
          rw [hψ0, hψ1, hψ2, ← QuotientAddGroup.mk_add, neg_add_cancel, QuotientAddGroup.mk_zero]
        · change ψFun 1 = ψFun 2 + ψFun 2
          have hneg2T : -T₃ + -T₃ = T₃ := by
            calc -T₃ + -T₃ = -(T₃ + T₃) := by abel
              _ = -(-T₃) := by rw [h2T]
              _ = T₃ := neg_neg T₃
          rw [hψ1, hψ2, ← QuotientAddGroup.mk_add, hneg2T] }
  have hψ_surj : Function.Surjective ψ := by
    intro q
    rcases QuotientAddGroup.mk_surjective q with ⟨P, rfl⟩
    rcases hcoset P with ⟨Q, hQ⟩ | ⟨Q, hQ⟩ | ⟨Q, hQ⟩
    · refine ⟨0, ?_⟩
      change ψFun 0 = _
      rw [hψ0]; symm; rw [QuotientAddGroup.eq_zero_iff]; exact ⟨Q, hQ⟩
    · refine ⟨1, ?_⟩
      change ψFun 1 = _
      rw [hψ1, QuotientAddGroup.eq]
      change -T₃ + P ∈ H
      exact ⟨Q, by rw [hQ]; abel⟩
    · refine ⟨2, ?_⟩
      change ψFun 2 = _
      rw [hψ2, QuotientAddGroup.eq]
      change -(-T₃) + P ∈ H
      exact ⟨Q, by rw [hQ]; abel⟩
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    fin_cases a
    · rfl
    · exfalso
      change ψFun 1 = 0 at ha
      rw [hψ1, QuotientAddGroup.eq_zero_iff] at ha
      exact hT_not_im ha
    · exfalso
      change ψFun 2 = 0 at ha
      rw [hψ2, QuotientAddGroup.eq_zero_iff] at ha
      rcases ha with ⟨Q, hQ⟩
      exact hT_not_im ⟨-Q, by rw [map_neg, hQ, neg_neg]⟩
  exact ⟨(AddEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm⟩

/-!
## 4. Infinite Torsion-Free Progression, Double-CM `d = 17` Intersection, Catalan `73`, & Infinite `1729` Sextic Family
-/

private lemma equianharmonic_map_zmod_eq (D : ℤ) (q : ℕ) :
    (equianharmonicTwistCurve D).map (Int.castRingHom (ZMod q)) =
      equianharmonicTwistCurve (D : ZMod q) := by
  ext <;> simp [equianharmonicTwistCurve]

private lemma equianharmonic_map_rat_eq (D : ℤ) :
    (equianharmonicTwistCurve D).map (Int.castRingHom ℚ) =
      equianharmonicTwistCurve (D : ℚ) := by
  ext <;> simp [equianharmonicTwistCurve]

private lemma natCard_equianharmonic_zmod_eq {p : ℕ} [NeZero p] (c : ZMod p)
    (hΔ : (equianharmonicTwistCurve c).Δ ≠ 0) :
    Nat.card (equianharmonicTwistCurve c).toAffine.Point =
      Fintype.card { q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 3 + c } + 1 := by
  have heq : { q : ZMod p × ZMod p // (equianharmonicTwistCurve c).toAffine.Equation q.1 q.2 } ≃
      { q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 3 + c } := by
    refine Equiv.subtypeEquivRight fun q => ?_
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp [equianharmonicTwistCurve]
    constructor <;> intro h <;> linear_combination h
  rw [natCard_weierstrassZModPoint _ hΔ, Nat.card_congr heq, Nat.card_eq_fintype_card]

private lemma natCard_equianharmonic_zmod5 {c : ZMod 5} (hc : c ≠ 0) :
    (equianharmonicTwistCurve c).Δ ≠ 0 ∧
    Nat.card (equianharmonicTwistCurve c).toAffine.Point = 6 := by
  fin_cases c
  · exact absurd rfl hc
  · change (equianharmonicTwistCurve (1 : ZMod 5)).Δ ≠ 0 ∧
      Nat.card (equianharmonicTwistCurve (1 : ZMod 5)).toAffine.Point = 6
    have hΔ : (equianharmonicTwistCurve (1 : ZMod 5)).Δ ≠ 0 := by
      rw [equianharmonicTwist_delta_eq (1 : ZMod 5)]; decide
    refine ⟨hΔ, ?_⟩
    rw [natCard_equianharmonic_zmod_eq (1 : ZMod 5) hΔ]; decide
  · change (equianharmonicTwistCurve (2 : ZMod 5)).Δ ≠ 0 ∧
      Nat.card (equianharmonicTwistCurve (2 : ZMod 5)).toAffine.Point = 6
    have hΔ : (equianharmonicTwistCurve (2 : ZMod 5)).Δ ≠ 0 := by
      rw [equianharmonicTwist_delta_eq (2 : ZMod 5)]; decide
    refine ⟨hΔ, ?_⟩
    rw [natCard_equianharmonic_zmod_eq (2 : ZMod 5) hΔ]; decide
  · change (equianharmonicTwistCurve (3 : ZMod 5)).Δ ≠ 0 ∧
      Nat.card (equianharmonicTwistCurve (3 : ZMod 5)).toAffine.Point = 6
    have hΔ : (equianharmonicTwistCurve (3 : ZMod 5)).Δ ≠ 0 := by
      rw [equianharmonicTwist_delta_eq (3 : ZMod 5)]; decide
    refine ⟨hΔ, ?_⟩
    rw [natCard_equianharmonic_zmod_eq (3 : ZMod 5) hΔ]; decide
  · change (equianharmonicTwistCurve (4 : ZMod 5)).Δ ≠ 0 ∧
      Nat.card (equianharmonicTwistCurve (4 : ZMod 5)).toAffine.Point = 6
    have hΔ : (equianharmonicTwistCurve (4 : ZMod 5)).Δ ≠ 0 := by
      rw [equianharmonicTwist_delta_eq (4 : ZMod 5)]; decide
    refine ⟨hΔ, ?_⟩
    rw [natCard_equianharmonic_zmod_eq (4 : ZMod 5) hΔ]; decide

private lemma natCard_equianharmonic_zmod7_three :
    (equianharmonicTwistCurve (3 : ZMod 7)).Δ ≠ 0 ∧
    Nat.card (equianharmonicTwistCurve (3 : ZMod 7)).toAffine.Point = 13 := by
  have hΔ : (equianharmonicTwistCurve (3 : ZMod 7)).Δ ≠ 0 := by
    rw [equianharmonicTwist_delta_eq (3 : ZMod 7)]; decide
  refine ⟨hΔ, ?_⟩
  rw [natCard_equianharmonic_zmod_eq (3 : ZMod 7) hΔ]; decide

private lemma natCard_equianharmonic_zmod7_two :
    (equianharmonicTwistCurve (2 : ZMod 7)).Δ ≠ 0 ∧
    Nat.card (equianharmonicTwistCurve (2 : ZMod 7)).toAffine.Point = 9 := by
  have hΔ : (equianharmonicTwistCurve (2 : ZMod 7)).Δ ≠ 0 := by
    rw [equianharmonicTwist_delta_eq (2 : ZMod 7)]; decide
  refine ⟨hΔ, ?_⟩
  rw [natCard_equianharmonic_zmod_eq (2 : ZMod 7) hΔ]; decide

private lemma natCard_equianharmonic_zmod13_two :
    (equianharmonicTwistCurve (2 : ZMod 13)).Δ ≠ 0 ∧
    Nat.card (equianharmonicTwistCurve (2 : ZMod 13)).toAffine.Point = 19 := by
  have hΔ : (equianharmonicTwistCurve (2 : ZMod 13)).Δ ≠ 0 := by
    rw [equianharmonicTwist_delta_eq (2 : ZMod 13)]; decide
  refine ⟨hΔ, ?_⟩
  rw [natCard_equianharmonic_zmod_eq (2 : ZMod 13) hΔ]; decide

/-- **Infinite Equianharmonic Torsion-Free Arithmetic Progression (`5 ∤ D ∧ D % 7 = 3`)**:
For **every** integer `D` with `¬((5 : ℤ) ∣ D)` and `(D : ZMod 7) = 3` (covering both `D = 17` and
`D = 73`, plus infinitely many `D = 35 m + r` for `r ∈ {3, 17, 24, 31}`), the rational Mordell–Weil
group `E_equi^(D)(ℚ)` is **completely torsion-free** (`E_equi^(D)(ℚ)_tors = {0}`). -/
theorem infinite_equianharmonic_torsionFree_of_mod5_mod7 {D : ℤ}
    (hD5 : ¬ ((5 : ℤ) ∣ D)) (hD7 : (D : ZMod 7) = 3) :
    ∀ T : (equianharmonicTwistCurve (D : ℚ)).toAffine.Point,
      (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) → T = 0 := by
  have hc5 : (D : ZMod 5) ≠ 0 := fun h0 =>
    hD5 ((ZMod.intCast_zmod_eq_zero_iff_dvd D 5).mp h0)
  have hΔ5 : ((equianharmonicTwistCurve D).map (Int.castRingHom (ZMod 5))).Δ ≠ 0 := by
    rw [equianharmonic_map_zmod_eq D 5]
    exact (natCard_equianharmonic_zmod5 hc5).1
  have hcard5 : Nat.card (((equianharmonicTwistCurve D).map
      (Int.castRingHom (ZMod 5))).toAffine.Point) = 6 := by
    rw [equianharmonic_map_zmod_eq D 5]
    exact (natCard_equianharmonic_zmod5 hc5).2
  have hΔ7 : ((equianharmonicTwistCurve D).map (Int.castRingHom (ZMod 7))).Δ ≠ 0 := by
    rw [equianharmonic_map_zmod_eq D 7, hD7]
    exact natCard_equianharmonic_zmod7_three.1
  have hcard7 : Nat.card (((equianharmonicTwistCurve D).map
      (Int.castRingHom (ZMod 7))).toAffine.Point) = 13 := by
    rw [equianharmonic_map_zmod_eq D 7, hD7]
    exact natCard_equianharmonic_zmod7_three.2
  have htors_map : ∀ T' : ((equianharmonicTwistCurve D).map (Int.castRingHom ℚ)).toAffine.Point,
      (∃ n : ℕ, n ≠ 0 ∧ n • T' = 0) → (1 : ℕ) • T' = 0 := by
    intro T' ⟨n, hn0, hnT'⟩
    rw [one_nsmul]
    have h6_T' : (6 : ℕ) • T' = 0 := by
      have hker5 : weierstrassGoodReductionHom (equianharmonicTwistCurve D) 5 hΔ5
          ((6 : ℕ) • T') = 0 := by
        rw [map_nsmul, ← hcard5, card_nsmul_eq_zero']
      exact formalGroupKernel_torsionFree_of_a1_zero (equianharmonicTwistCurve D) 5 hΔ5 rfl hker5
        ⟨n, hn0, by rw [← mul_nsmul', mul_comm, mul_nsmul', hnT', nsmul_zero]⟩
    have h13_T' : (13 : ℕ) • T' = 0 := by
      have hker7 : weierstrassGoodReductionHom (equianharmonicTwistCurve D) 7 hΔ7
          ((13 : ℕ) • T') = 0 := by
        rw [map_nsmul, ← hcard7, card_nsmul_eq_zero']
      exact formalGroupKernel_torsionFree_of_a1_zero (equianharmonicTwistCurve D) 7 hΔ7 rfl hker7
        ⟨n, hn0, by rw [← mul_nsmul', mul_comm, mul_nsmul', hnT', nsmul_zero]⟩
    have h12_T' : (12 : ℕ) • T' = 0 := by
      rw [show (12 : ℕ) = 2 * 6 by decide, mul_nsmul', h6_T', nsmul_zero]
    calc T' = (12 + 1 : ℕ) • T' - (12 : ℕ) • T' := by rw [add_nsmul, one_nsmul, add_sub_cancel_left]
      _ = (13 : ℕ) • T' - (12 : ℕ) • T' := rfl
      _ = 0 := by rw [h13_T', h12_T', sub_zero]
  intro T hT
  have hmapQ := equianharmonic_map_rat_eq D
  have hcast : ∀ {W₁ W₂ : WeierstrassCurve ℚ} (h : W₁ = W₂),
      (∀ T' : W₁.toAffine.Point, (∃ n : ℕ, n ≠ 0 ∧ n • T' = 0) → (1 : ℕ) • T' = 0) →
      ∀ T'' : W₂.toAffine.Point, (∃ n : ℕ, n ≠ 0 ∧ n • T'' = 0) → T'' = 0 := by
    intro W₁ W₂ h h1 T'' hT''
    subst h
    simpa using h1 T'' hT''
  exact hcast hmapQ htors_map T hT

private lemma equi_zmod_no_double_of_decide {p : ℕ} [Fact (Nat.Prime p)] {D : ℤ}
    {xA xB xC : ZMod p}
    (hdbl : ∀ x : ZMod p,
      x ^ 4 - 8 * (D : ZMod p) * x ≠ 4 * xA * (x ^ 3 + (D : ZMod p)) ∧
      x ^ 4 - 8 * (D : ZMod p) * x ≠ 4 * xB * (x ^ 3 + (D : ZMod p)) ∧
      x ^ 4 - 8 * (D : ZMod p) * x ≠ 4 * xC * (x ^ 3 + (D : ZMod p)))
    {x₀ y₀ : ZMod p}
    (h₀ : ((equianharmonicTwistCurve D).map (Int.castRingHom (ZMod p))).toAffine.Nonsingular x₀ y₀)
    (hx₀ : x₀ = xA ∨ x₀ = xB ∨ x₀ = xC) :
    ∀ Q : ((equianharmonicTwistCurve D).map (Int.castRingHom (ZMod p))).toAffine.Point,
      Q + Q ≠ WeierstrassCurve.Affine.Point.some h₀ := by
  let Wp := ((equianharmonicTwistCurve D).map (Int.castRingHom (ZMod p))).toAffine
  intro Q hQQ
  cases Q with
  | zero =>
      rw [equi_affinePoint_zero_eq, zero_add] at hQQ; cases hQQ
  | @some x y hQ =>
      by_cases hy : y = Wp.negY x y
      · rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy] at hQQ; cases hQQ
      · rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy,
          WeierstrassCurve.Affine.Point.some.injEq] at hQQ
        have heq_c : y ^ 2 = x ^ 3 + (D : ZMod p) := by
          have hE : Wp.Equation x y := hQ.1
          simp [Wp, equianharmonicTwistCurve, WeierstrassCurve.map,
            WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.evalEval_polynomial] at hE
          linear_combination hE
        have hy_sub_ne : y - -y ≠ 0 := by
          intro h0; apply hy
          simp [Wp, equianharmonicTwistCurve, WeierstrassCurve.map, WeierstrassCurve.Affine.negY]
          exact sub_eq_zero.mp h0
        have hx_eq : ((3 * x ^ 2) / (y - -y)) ^ 2 - x - x = x₀ := by
          have h1 := hQQ.1
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy] at h1
          simpa [Wp, equianharmonicTwistCurve, WeierstrassCurve.map, WeierstrassCurve.Affine.addX,
            WeierstrassCurve.Affine.negY] using h1
        have hpoly : x ^ 4 - 8 * (D : ZMod p) * x = 4 * x₀ * (x ^ 3 + (D : ZMod p)) := by
          have h2ne : (y - -y) ^ 2 ≠ 0 := pow_ne_zero 2 hy_sub_ne
          have hclear : (3 * x ^ 2) ^ 2 - 2 * x * (y - -y) ^ 2 = x₀ * (y - -y) ^ 2 := by
            calc (3 * x ^ 2) ^ 2 - 2 * x * (y - -y) ^ 2
                = ((3 * x ^ 2) ^ 2 / (y - -y) ^ 2 - x - x) * (y - -y) ^ 2 := by
                    rw [sub_mul, sub_mul, div_mul_cancel₀ _ h2ne]; ring
              _ = (((3 * x ^ 2) / (y - -y)) ^ 2 - x - x) * (y - -y) ^ 2 := by rw [div_pow]
              _ = x₀ * (y - -y) ^ 2 := by rw [hx_eq]
          have h2y_sq : (y - -y) ^ 2 = 4 * y ^ 2 := by ring
          rw [h2y_sq, heq_c] at hclear
          linear_combination hclear
        have hnot := hdbl x
        rcases hx₀ with rfl | rfl | rfl
        · exact hnot.1 hpoly
        · exact hnot.2.1 hpoly
        · exact hnot.2.2 hpoly

/-- **Double-CM `d = 17` Intersection (`E_lem^(17) ∩ E_equi^(17)` at `(-1, 4)`), Catalan–Eisenstein
`E_equi^(73)` (`73 = N_ω(1 + 9ω)`, `3^2 - 2^3 = 1`), & Unconditional Rational Rank `≥ 2`**:
1. At `x = -1, y = 4`, `(-1, 4)` lies simultaneously on `E_lem^(17) : y^2 = x^3 - 17 x` (`j = 1728`)
   and on Mordell's curve `E_equi^(17) : y^2 = x^3 + 17` (`j = 0`), and `E_equi^(17)(ℚ)` satisfies
   `E_equi^(17)(ℚ)_tors = {0}` and `LinearIndependent ℤ ![(-2, 3), (-1, 4)]` (`rk_ℤ ≥ 2`);
2. In `ℤ[ω]` (`HalfQuadInt 1`), `N_ω(1 - 9ω) = 1 - 9 + 81 = 73` with Catalan's `3^2 - 2^3 = 1`, and
   `E_equi^(73) : y^2 = x^3 + 73` satisfies `E_equi^(73)(ℚ)_tors = {0}` and
   `LinearIndependent ℤ ![(2, 9), (-4, 3)]` (`rk_ℤ ≥ 2`). -/
theorem doubleCM_intersection17_and_catalan73_unconditional_rank_ge_two :
    (((lemniscaticTwistCurve (17 : ℚ)).toAffine.Nonsingular (-1) 4 ∧
      (equianharmonicTwistCurve (17 : ℚ)).toAffine.Nonsingular (-1) 4) ∧
     (∀ T : (equianharmonicTwistCurve (17 : ℚ)).toAffine.Point,
        (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) → T = 0) ∧
     (∃ P₁ P₂ : (equianharmonicTwistCurve (17 : ℚ)).toAffine.Point,
        LinearIndependent ℤ ![P₁, P₂])) ∧
    ((eisensteinQuadNorm (⟨1, -9⟩ : HalfQuadInt 1) = 73 ∧ (3 : ℤ) ^ 2 - 2 ^ 3 = 1) ∧
     (∀ T : (equianharmonicTwistCurve (73 : ℚ)).toAffine.Point,
        (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) → T = 0) ∧
     (∃ P₁ P₂ : (equianharmonicTwistCurve (73 : ℚ)).toAffine.Point,
        LinearIndependent ℤ ![P₁, P₂])) := by
  have hcast_li : ∀ {D : ℤ} {Q₁ Q₂ : ((equianharmonicTwistCurve D).map
      (Int.castRingHom ℚ)).toAffine.Point},
      LinearIndependent ℤ ![Q₁, Q₂] →
      ∃ P₁ P₂ : (equianharmonicTwistCurve (D : ℚ)).toAffine.Point,
        LinearIndependent ℤ ![P₁, P₂] := by
    intro D Q₁ Q₂ hli
    have hmap := equianharmonic_map_rat_eq D
    let e : ((equianharmonicTwistCurve D).map (Int.castRingHom ℚ)).toAffine.Point ≃+
        (equianharmonicTwistCurve (D : ℚ)).toAffine.Point := hmap ▸ AddEquiv.refl _
    refine ⟨e Q₁, e Q₂, ?_⟩
    cases hmap; exact hli
  refine ⟨?_, ?_⟩
  · -- Part 1: `E_equi^(17) : y^2 = x^3 + 17`, witness prime `p = 73`!
    have hlem17 : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Nonsingular (-1) 4 :=
      (lemniscaticTwist_nonsingular_iff (by norm_num) (-1) 4).mpr (by norm_num)
    have hequi17 : (equianharmonicTwistCurve (17 : ℚ)).toAffine.Nonsingular (-1) 4 :=
      (equianharmonicTwist_nonsingular_iff (by norm_num) (-1) 4).mpr (by norm_num)
    have htors17 : ∀ T : (equianharmonicTwistCurve (17 : ℚ)).toAffine.Point,
        (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) → T = 0 :=
      infinite_equianharmonic_torsionFree_of_mod5_mod7 (D := 17) (by omega) (by decide)
    have htors17_map : ∀ T' : ((equianharmonicTwistCurve (17 : ℤ)).map
        (Int.castRingHom ℚ)).toAffine.Point,
        (∃ n : ℕ, n ≠ 0 ∧ n • T' = 0) → (1 : ℕ) • T' = 0 := by
      intro T' hT'
      rw [one_nsmul]
      have hmap := equianharmonic_map_rat_eq 17
      cases hmap; exact htors17 T' hT'
    have hΔ73 : ((equianharmonicTwistCurve (17 : ℤ)).map (Int.castRingHom (ZMod 73))).Δ ≠ 0 := by
      rw [equianharmonic_map_zmod_eq 17 73, equianharmonicTwist_delta_eq]; decide
    have hnsQ1 : ((equianharmonicTwistCurve (17 : ℤ)).map
        (Int.castRingHom ℚ)).toAffine.Nonsingular ((-2 : ℤ) : ℚ) ((3 : ℤ) : ℚ) := by
      rw [equianharmonic_map_rat_eq 17, equianharmonicTwist_nonsingular_iff (by norm_num)]
      norm_num
    have hnsQ2 : ((equianharmonicTwistCurve (17 : ℤ)).map
        (Int.castRingHom ℚ)).toAffine.Nonsingular ((-1 : ℤ) : ℚ) ((4 : ℤ) : ℚ) := by
      rw [equianharmonic_map_rat_eq 17, equianharmonicTwist_nonsingular_iff (by norm_num)]
      norm_num
    let W73 := ((equianharmonicTwistCurve (17 : ℤ)).map (Int.castRingHom (ZMod 73))).toAffine
    have hnsFp1 : W73.Nonsingular ((-2 : ℤ) : ZMod 73) ((3 : ℤ) : ZMod 73) := by
      rw [WeierstrassCurve.Affine.nonsingular_iff]
      simp [W73, equianharmonicTwistCurve, WeierstrassCurve.map,
        WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.evalEval_polynomial]; decide
    have hnsFp2 : W73.Nonsingular ((-1 : ℤ) : ZMod 73) ((4 : ℤ) : ZMod 73) := by
      rw [WeierstrassCurve.Affine.nonsingular_iff]
      simp [W73, equianharmonicTwistCurve, WeierstrassCurve.map,
        WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.evalEval_polynomial]; decide
    have hnsFp12 : W73.Nonsingular ((4 : ℤ) : ZMod 73) ((-9 : ℤ) : ZMod 73) := by
      rw [WeierstrassCurve.Affine.nonsingular_iff]
      simp [W73, equianharmonicTwistCurve, WeierstrassCurve.map,
        WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.evalEval_polynomial]; decide
    have hadd12 : (WeierstrassCurve.Affine.Point.some hnsFp1 : W73.Point) + .some hnsFp2 =
        .some hnsFp12 := by
      have hx_ne : ((-2 : ℤ) : ZMod 73) ≠ ((-1 : ℤ) : ZMod 73) := by decide
      rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne,
        WeierstrassCurve.Affine.Point.some.injEq]
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
      simp [W73, equianharmonicTwistCurve, WeierstrassCurve.map, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY]
      decide
    have hdbl73 : ∀ x : ZMod 73,
        x ^ 4 - 8 * ((17 : ℤ) : ZMod 73) * x ≠ 4 * ((-2 : ℤ) : ZMod 73) * (x ^ 3 + ((17 : ℤ) : ZMod 73)) ∧
        x ^ 4 - 8 * ((17 : ℤ) : ZMod 73) * x ≠ 4 * ((-1 : ℤ) : ZMod 73) * (x ^ 3 + ((17 : ℤ) : ZMod 73)) ∧
        x ^ 4 - 8 * ((17 : ℤ) : ZMod 73) * x ≠ 4 * ((4 : ℤ) : ZMod 73) * (x ^ 3 + ((17 : ℤ) : ZMod 73)) := by
      decide
    let Q₁ := WeierstrassCurve.Affine.Point.some hnsQ1
    let Q₂ := WeierstrassCurve.Affine.Point.some hnsQ2
    let red73 := weierstrassGoodReductionHom (equianharmonicTwistCurve (17 : ℤ)) 73 hΔ73
    have hred1 := weierstrassGoodReductionHom_some_int (equianharmonicTwistCurve (17 : ℤ)) 73
      hΔ73 (-2) 3 hnsQ1 hnsFp1
    have hred2 := weierstrassGoodReductionHom_some_int (equianharmonicTwistCurve (17 : ℤ)) 73
      hΔ73 (-1) 4 hnsQ2 hnsFp2
    have hli17 : LinearIndependent ℤ ![Q₁, Q₂] := by
      apply nonDouble_mod_group_certifies_rank_two (by decide : Odd 1) htors17_map Q₁ Q₂ red73
      · change ∀ Q : W73.Point, Q + Q ≠ red73 Q₁
        rw [hred1]; exact equi_zmod_no_double_of_decide hdbl73 hnsFp1 (Or.inl rfl)
      · change ∀ Q : W73.Point, Q + Q ≠ red73 Q₂
        rw [hred2]; exact equi_zmod_no_double_of_decide hdbl73 hnsFp2 (Or.inr (Or.inl rfl))
      · change ∀ Q : W73.Point, Q + Q ≠ red73 Q₁ + red73 Q₂
        rw [hred1, hred2, hadd12]
        exact equi_zmod_no_double_of_decide hdbl73 hnsFp12 (Or.inr (Or.inr rfl))
    exact ⟨⟨hlem17, hequi17⟩, htors17, hcast_li hli17⟩
  · -- Part 2: `E_equi^(73) : y^2 = x^3 + 73`, witness prime `p = 13`!
    have htors73 : ∀ T : (equianharmonicTwistCurve (73 : ℚ)).toAffine.Point,
        (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) → T = 0 :=
      infinite_equianharmonic_torsionFree_of_mod5_mod7 (D := 73) (by omega) (by decide)
    have htors73_map : ∀ T' : ((equianharmonicTwistCurve (73 : ℤ)).map
        (Int.castRingHom ℚ)).toAffine.Point,
        (∃ n : ℕ, n ≠ 0 ∧ n • T' = 0) → (1 : ℕ) • T' = 0 := by
      intro T' hT'
      rw [one_nsmul]
      have hmap := equianharmonic_map_rat_eq 73
      cases hmap; exact htors73 T' hT'
    have hΔ13 : ((equianharmonicTwistCurve (73 : ℤ)).map (Int.castRingHom (ZMod 13))).Δ ≠ 0 := by
      rw [equianharmonic_map_zmod_eq 73 13, equianharmonicTwist_delta_eq]; decide
    have hnsQ1 : ((equianharmonicTwistCurve (73 : ℤ)).map
        (Int.castRingHom ℚ)).toAffine.Nonsingular ((2 : ℤ) : ℚ) ((9 : ℤ) : ℚ) := by
      rw [equianharmonic_map_rat_eq 73, equianharmonicTwist_nonsingular_iff (by norm_num)]
      norm_num
    have hnsQ2 : ((equianharmonicTwistCurve (73 : ℤ)).map
        (Int.castRingHom ℚ)).toAffine.Nonsingular ((-4 : ℤ) : ℚ) ((3 : ℤ) : ℚ) := by
      rw [equianharmonic_map_rat_eq 73, equianharmonicTwist_nonsingular_iff (by norm_num)]
      norm_num
    let W13 := ((equianharmonicTwistCurve (73 : ℤ)).map (Int.castRingHom (ZMod 13))).toAffine
    have hnsFp1 : W13.Nonsingular ((2 : ℤ) : ZMod 13) ((9 : ℤ) : ZMod 13) := by
      rw [WeierstrassCurve.Affine.nonsingular_iff]
      simp [W13, equianharmonicTwistCurve, WeierstrassCurve.map,
        WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.evalEval_polynomial]; decide
    have hnsFp2 : W13.Nonsingular ((-4 : ℤ) : ZMod 13) ((3 : ℤ) : ZMod 13) := by
      rw [WeierstrassCurve.Affine.nonsingular_iff]
      simp [W13, equianharmonicTwistCurve, WeierstrassCurve.map,
        WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.evalEval_polynomial]; decide
    have hnsFp12 : W13.Nonsingular ((3 : ℤ) : ZMod 13) ((-10 : ℤ) : ZMod 13) := by
      rw [WeierstrassCurve.Affine.nonsingular_iff]
      simp [W13, equianharmonicTwistCurve, WeierstrassCurve.map,
        WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.evalEval_polynomial]; decide
    have hadd12 : (WeierstrassCurve.Affine.Point.some hnsFp1 : W13.Point) + .some hnsFp2 =
        .some hnsFp12 := by
      have hx_ne : ((2 : ℤ) : ZMod 13) ≠ ((-4 : ℤ) : ZMod 13) := by decide
      rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne,
        WeierstrassCurve.Affine.Point.some.injEq]
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
      simp [W13, equianharmonicTwistCurve, WeierstrassCurve.map, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY]
      decide
    have hdbl13 : ∀ x : ZMod 13,
        x ^ 4 - 8 * ((73 : ℤ) : ZMod 13) * x ≠ 4 * ((2 : ℤ) : ZMod 13) * (x ^ 3 + ((73 : ℤ) : ZMod 13)) ∧
        x ^ 4 - 8 * ((73 : ℤ) : ZMod 13) * x ≠ 4 * ((-4 : ℤ) : ZMod 13) * (x ^ 3 + ((73 : ℤ) : ZMod 13)) ∧
        x ^ 4 - 8 * ((73 : ℤ) : ZMod 13) * x ≠ 4 * ((3 : ℤ) : ZMod 13) * (x ^ 3 + ((73 : ℤ) : ZMod 13)) := by
      decide
    let Q₁ := WeierstrassCurve.Affine.Point.some hnsQ1
    let Q₂ := WeierstrassCurve.Affine.Point.some hnsQ2
    let red13 := weierstrassGoodReductionHom (equianharmonicTwistCurve (73 : ℤ)) 13 hΔ13
    have hred1 := weierstrassGoodReductionHom_some_int (equianharmonicTwistCurve (73 : ℤ)) 13
      hΔ13 2 9 hnsQ1 hnsFp1
    have hred2 := weierstrassGoodReductionHom_some_int (equianharmonicTwistCurve (73 : ℤ)) 13
      hΔ13 (-4) 3 hnsQ2 hnsFp2
    have hli73 : LinearIndependent ℤ ![Q₁, Q₂] := by
      apply nonDouble_mod_group_certifies_rank_two (by decide : Odd 1) htors73_map Q₁ Q₂ red13
      · change ∀ Q : W13.Point, Q + Q ≠ red13 Q₁
        rw [hred1]; exact equi_zmod_no_double_of_decide hdbl13 hnsFp1 (Or.inl rfl)
      · change ∀ Q : W13.Point, Q + Q ≠ red13 Q₂
        rw [hred2]; exact equi_zmod_no_double_of_decide hdbl13 hnsFp2 (Or.inr (Or.inl rfl))
      · change ∀ Q : W13.Point, Q + Q ≠ red13 Q₁ + red13 Q₂
        rw [hred1, hred2, hadd12]
        exact equi_zmod_no_double_of_decide hdbl13 hnsFp12 (Or.inr (Or.inr rfl))
    exact ⟨⟨by decide, by decide⟩, htors73, hcast_li hli73⟩

/-- **Infinite Taxicab-`1729` Sextic Gaussian×Eisenstein Rank-`≥ 2` Family (`E_equi^(1 + k^6)`, `∀ m : ℕ`)**:
1. For **every** integer `k`, the sextic twist parameter `1 + k^6` factors across **both** unit-circle
   CM rings as `Zsqrtd.norm ⟨1, k⟩ * eisensteinNorm ⟨1, -k^2⟩ = (1 + k^2)(1 - k^2 + k^4) = 1 + k^6`;
2. For **every** natural number `m : ℕ`, setting `k_m = 1729 * m + 3` (`1729 = 7 * 13 * 19`, starting
   at `m = 0 ↦ k_0 = 3`, `1 + 3^6 = 730 = 10 * 73`), the curve `E_equi^(1 + k_m^6) : y^2 = x^3 + (1 + k_m^6)`
   has **zero rational torsion** `E_equi^(1 + k_m^6)(ℚ)_tors = {0}` (`#E(𝔽_7) = 9`,
   `#E(𝔽_13) = 19`, `19 - 2 * 9 = 1`) and its universal rational points `P₁(k_m) = (-1, k_m^3)` and
   `P₂(k_m) = (-k_m^2, 1)` satisfy **`LinearIndependent ℤ ![P₁(k_m), P₂(k_m)]`** (`rk_ℤ ≥ 2`). -/
theorem infinite_equianharmonic_sextic_taxicab1729_rank_ge_two :
    (∀ k : ℤ,
      Zsqrtd.norm (⟨1, k⟩ : GaussianInt) * eisensteinQuadNorm (⟨1, -k ^ 2⟩ : HalfQuadInt 1) =
        1 + k ^ 6) ∧
    (∀ m : ℕ,
      let k : ℤ := 1729 * (m : ℤ) + 3
      let D : ℤ := 1 + k ^ 6
      (∀ T : (equianharmonicTwistCurve (D : ℚ)).toAffine.Point,
        (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) → T = 0) ∧
      (∃ P₁ P₂ : (equianharmonicTwistCurve (D : ℚ)).toAffine.Point,
        LinearIndependent ℤ ![P₁, P₂])) := by
  refine ⟨?_, ?_⟩
  · intro k
    simp [Zsqrtd.norm, eisensteinQuadNorm]
    ring
  · intro m
    dsimp only
    let k : ℤ := 1729 * (m : ℤ) + 3
    let D : ℤ := 1 + k ^ 6
    have hk7 : (k : ZMod 7) = (3 : ZMod 7) := by
      dsimp [k]; push_cast
      have : (1729 : ZMod 7) = 0 := by decide
      rw [this, zero_mul, zero_add]
    have hk13 : (k : ZMod 13) = (3 : ZMod 13) := by
      dsimp [k]; push_cast
      have : (1729 : ZMod 13) = 0 := by decide
      rw [this, zero_mul, zero_add]
    have hk19 : (k : ZMod 19) = (3 : ZMod 19) := by
      dsimp [k]; push_cast
      have : (1729 : ZMod 19) = 0 := by decide
      rw [this, zero_mul, zero_add]
    have hD7 : (D : ZMod 7) = (2 : ZMod 7) := by
      dsimp [D]; push_cast; rw [hk7]; decide
    have hD13 : (D : ZMod 13) = (2 : ZMod 13) := by
      dsimp [D]; push_cast; rw [hk13]; decide
    have hD19 : (D : ZMod 19) = (8 : ZMod 19) := by
      dsimp [D]; push_cast; rw [hk19]; decide
    -- Step 1: Unconditional torsion-freeness via `q = 7` (`# = 9`) and `q = 13` (`# = 19`)
    have hΔ7 : ((equianharmonicTwistCurve D).map (Int.castRingHom (ZMod 7))).Δ ≠ 0 := by
      rw [equianharmonic_map_zmod_eq D 7, hD7]
      exact natCard_equianharmonic_zmod7_two.1
    have hcard7 : Nat.card (((equianharmonicTwistCurve D).map
        (Int.castRingHom (ZMod 7))).toAffine.Point) = 9 := by
      rw [equianharmonic_map_zmod_eq D 7, hD7]
      exact natCard_equianharmonic_zmod7_two.2
    have hΔ13 : ((equianharmonicTwistCurve D).map (Int.castRingHom (ZMod 13))).Δ ≠ 0 := by
      rw [equianharmonic_map_zmod_eq D 13, hD13]
      exact natCard_equianharmonic_zmod13_two.1
    have hcard13 : Nat.card (((equianharmonicTwistCurve D).map
        (Int.castRingHom (ZMod 13))).toAffine.Point) = 19 := by
      rw [equianharmonic_map_zmod_eq D 13, hD13]
      exact natCard_equianharmonic_zmod13_two.2
    have htors_map : ∀ T' : ((equianharmonicTwistCurve D).map (Int.castRingHom ℚ)).toAffine.Point,
        (∃ n : ℕ, n ≠ 0 ∧ n • T' = 0) → (1 : ℕ) • T' = 0 := by
      intro T' ⟨n, hn0, hnT'⟩
      rw [one_nsmul]
      have h9_T' : (9 : ℕ) • T' = 0 := by
        have hker7 : weierstrassGoodReductionHom (equianharmonicTwistCurve D) 7 hΔ7
            ((9 : ℕ) • T') = 0 := by
          rw [map_nsmul, ← hcard7, card_nsmul_eq_zero']
        exact formalGroupKernel_torsionFree_of_a1_zero (equianharmonicTwistCurve D) 7 hΔ7 rfl hker7
          ⟨n, hn0, by rw [← mul_nsmul', mul_comm, mul_nsmul', hnT', nsmul_zero]⟩
      have h19_T' : (19 : ℕ) • T' = 0 := by
        have hker13 : weierstrassGoodReductionHom (equianharmonicTwistCurve D) 13 hΔ13
            ((19 : ℕ) • T') = 0 := by
          rw [map_nsmul, ← hcard13, card_nsmul_eq_zero']
        exact formalGroupKernel_torsionFree_of_a1_zero (equianharmonicTwistCurve D) 13 hΔ13 rfl hker13
          ⟨n, hn0, by rw [← mul_nsmul', mul_comm, mul_nsmul', hnT', nsmul_zero]⟩
      have h18_T' : (18 : ℕ) • T' = 0 := by
        rw [show (18 : ℕ) = 2 * 9 by decide, mul_nsmul', h9_T', nsmul_zero]
      calc T' = (18 + 1 : ℕ) • T' - (18 : ℕ) • T' := by
            rw [add_nsmul, one_nsmul, add_sub_cancel_left]
        _ = (19 : ℕ) • T' - (18 : ℕ) • T' := rfl
        _ = 0 := by rw [h19_T', h18_T', sub_zero]
    have htors_Q : ∀ T : (equianharmonicTwistCurve (D : ℚ)).toAffine.Point,
        (∃ n : ℕ, n ≠ 0 ∧ n • T = 0) → T = 0 := by
      intro T hT
      have hmap := equianharmonic_map_rat_eq D
      have hc : ∀ {W₁ W₂ : WeierstrassCurve ℚ} (h : W₁ = W₂),
          (∀ T' : W₁.toAffine.Point, (∃ n : ℕ, n ≠ 0 ∧ n • T' = 0) → (1 : ℕ) • T' = 0) →
          ∀ T'' : W₂.toAffine.Point, (∃ n : ℕ, n ≠ 0 ∧ n • T'' = 0) → T'' = 0 := by
        intro W₁ W₂ h h1 T'' hT''; subst h; simpa using h1 T'' hT''
      exact hc hmap htors_map T hT
    -- Step 2: Uniform mod-`19` non-doubling of `P₁(k) = (-1, k^3)` and `P₂(k) = (-k^2, 1)`
    have hD_q_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by dsimp [D]; positivity)
    have hnsQ1 : ((equianharmonicTwistCurve D).map
        (Int.castRingHom ℚ)).toAffine.Nonsingular ((-1 : ℤ) : ℚ) ((k ^ 3 : ℤ) : ℚ) := by
      rw [equianharmonic_map_rat_eq D, equianharmonicTwist_nonsingular_iff hD_q_ne]
      dsimp [D]; push_cast; ring
    have hnsQ2 : ((equianharmonicTwistCurve D).map
        (Int.castRingHom ℚ)).toAffine.Nonsingular ((-k ^ 2 : ℤ) : ℚ) ((1 : ℤ) : ℚ) := by
      rw [equianharmonic_map_rat_eq D, equianharmonicTwist_nonsingular_iff hD_q_ne]
      dsimp [D]; push_cast; ring
    have hΔ19 : ((equianharmonicTwistCurve D).map (Int.castRingHom (ZMod 19))).Δ ≠ 0 := by
      rw [equianharmonic_map_zmod_eq D 19, hD19, equianharmonicTwist_delta_eq]; decide
    let W19 := ((equianharmonicTwistCurve D).map (Int.castRingHom (ZMod 19))).toAffine
    have hk3_19 : ((k ^ 3 : ℤ) : ZMod 19) = (8 : ZMod 19) := by
      push_cast; rw [hk19]; decide
    have hmk2_19 : ((-k ^ 2 : ℤ) : ZMod 19) = (10 : ZMod 19) := by
      push_cast; rw [hk19]; decide
    have hnsFp1 : W19.Nonsingular ((-1 : ℤ) : ZMod 19) ((k ^ 3 : ℤ) : ZMod 19) := by
      rw [WeierstrassCurve.Affine.nonsingular_iff]
      simp only [W19, equianharmonicTwistCurve, WeierstrassCurve.map,
        WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.evalEval_polynomial,
        Int.coe_castRingHom, hD19, hk3_19]
      decide
    have hnsFp2 : W19.Nonsingular ((-k ^ 2 : ℤ) : ZMod 19) ((1 : ℤ) : ZMod 19) := by
      rw [WeierstrassCurve.Affine.nonsingular_iff]
      simp only [W19, equianharmonicTwistCurve, WeierstrassCurve.map,
        WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.evalEval_polynomial,
        Int.coe_castRingHom, hD19, hmk2_19]
      decide
    -- Sum in `ZMod 19`: `(-1, 8) + (10, 1)`: `l = (1 - 8)/(10 - (-1)) = -7 / 11 = 12 * 7 = 84 ≡ 8 (mod 19)`,
    -- `x₃ = 64 + 1 - 10 = 55 ≡ 17 (mod 19)`, `y₃ = -(8*(17 - (-1)) + 8) = -(8*18 + 8) = -152 ≡ 0 (mod 19)`!
    have hnsFp12 : W19.Nonsingular (17 : ZMod 19) (0 : ZMod 19) := by
      rw [WeierstrassCurve.Affine.nonsingular_iff]
      simp only [W19, equianharmonicTwistCurve, WeierstrassCurve.map,
        WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.evalEval_polynomial,
        Int.coe_castRingHom, hD19]
      decide
    have hadd12 : (WeierstrassCurve.Affine.Point.some hnsFp1 : W19.Point) + .some hnsFp2 =
        .some hnsFp12 := by
      have hx_ne : ((-1 : ℤ) : ZMod 19) ≠ ((-k ^ 2 : ℤ) : ZMod 19) := by
        rw [hmk2_19]; decide
      rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne,
        WeierstrassCurve.Affine.Point.some.injEq]
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
      simp only [W19, equianharmonicTwistCurve, WeierstrassCurve.map,
        WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
        Int.coe_castRingHom, hk3_19, hmk2_19]
      decide
    have hdbl19_8 : ∀ x : ZMod 19,
        x ^ 4 - 8 * (8 : ZMod 19) * x ≠ 4 * ((-1 : ℤ) : ZMod 19) * (x ^ 3 + (8 : ZMod 19)) ∧
        x ^ 4 - 8 * (8 : ZMod 19) * x ≠ 4 * (10 : ZMod 19) * (x ^ 3 + (8 : ZMod 19)) ∧
        x ^ 4 - 8 * (8 : ZMod 19) * x ≠ 4 * (17 : ZMod 19) * (x ^ 3 + (8 : ZMod 19)) := by
      decide
    have hdbl19 : ∀ x : ZMod 19,
        x ^ 4 - 8 * (D : ZMod 19) * x ≠ 4 * ((-1 : ℤ) : ZMod 19) * (x ^ 3 + (D : ZMod 19)) ∧
        x ^ 4 - 8 * (D : ZMod 19) * x ≠ 4 * ((-k ^ 2 : ℤ) : ZMod 19) * (x ^ 3 + (D : ZMod 19)) ∧
        x ^ 4 - 8 * (D : ZMod 19) * x ≠ 4 * (17 : ZMod 19) * (x ^ 3 + (D : ZMod 19)) := by
      rw [hD19, hmk2_19]; exact hdbl19_8
    let Q₁ := WeierstrassCurve.Affine.Point.some hnsQ1
    let Q₂ := WeierstrassCurve.Affine.Point.some hnsQ2
    let red19 := weierstrassGoodReductionHom (equianharmonicTwistCurve D) 19 hΔ19
    have hred1 := weierstrassGoodReductionHom_some_int (equianharmonicTwistCurve D) 19
      hΔ19 (-1) (k ^ 3) hnsQ1 hnsFp1
    have hred2 := weierstrassGoodReductionHom_some_int (equianharmonicTwistCurve D) 19
      hΔ19 (-k ^ 2) 1 hnsQ2 hnsFp2
    have hli_m : LinearIndependent ℤ ![Q₁, Q₂] := by
      apply nonDouble_mod_group_certifies_rank_two (by decide : Odd 1) htors_map Q₁ Q₂ red19
      · change ∀ Q : W19.Point, Q + Q ≠ red19 Q₁
        rw [hred1]; exact equi_zmod_no_double_of_decide hdbl19 hnsFp1 (Or.inl rfl)
      · change ∀ Q : W19.Point, Q + Q ≠ red19 Q₂
        rw [hred2]; exact equi_zmod_no_double_of_decide hdbl19 hnsFp2 (Or.inr (Or.inl rfl))
      · change ∀ Q : W19.Point, Q + Q ≠ red19 Q₁ + red19 Q₂
        rw [hred1, hred2, hadd12]
        exact equi_zmod_no_double_of_decide hdbl19 hnsFp12 (Or.inr (Or.inr rfl))
    refine ⟨htors_Q, ?_⟩
    have hmap := equianharmonic_map_rat_eq D
    let e : ((equianharmonicTwistCurve D).map (Int.castRingHom ℚ)).toAffine.Point ≃+
        (equianharmonicTwistCurve (D : ℚ)).toAffine.Point := hmap ▸ AddEquiv.refl _
    refine ⟨e Q₁, e Q₂, ?_⟩
    cases hmap; exact hli_m

end

end F1.ThetaLinkModel

