import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Community Definition-Vetting Specification: Unconditional Rank-`2` BSD Part I & `(1 / 2, 2)` Part II Ratio Enclosure on `E₁₇ : y² = x³ - 17 x` Over `ℚ`

> **PURPOSE (Palomar / `lake comparator` Pure-Mathlib Specification Target)**
> This file imports **only `Mathlib`** (`0` project imports, `0` custom axioms, `0` placeholders).
> A reviewer auditing our unconditional Rank-`2` BSD formalization only needs to read **this
> ~180-line file** to verify that every mathematical object in the theorem statement
> (`RankTwoBSDPartOneAndEnclosuresCM17`) agrees with its standard textbook definition—and is
> **uniquely determined** by pure-Mathlib uniqueness theorems proved right below:
>
> 1. **Elliptic Curve & Mordell–Weil Group (`E17`)**:
>    Mathlib's native `WeierstrassCurve ℚ` for $E_{17} : y^2 = x^3 - 17 x$, equipped with
>    Mathlib's native chord-and-tangent `AddCommGroup` on `E17.toAffine.Point`.
> 2. **Hasse–Weil Local Point Counts & Dirichlet Coefficients (`IsHasseWeilDirichletCoeffsE17`)**:
>    Uniquely characterized (`hasseWeilDirichletCoeffsE17_unique`) by finite-field point counts
>    $a_p = p - \#\{(x, y) \in \mathbb{F}_p^2 : y^2 = x^3 - 17 x\} = (p + 1) - \#E_{17}(\mathbb{F}_p)$
>    at every good prime $p \notin \{2, 17\}$, $a_2 = a_{17} = 0$ at the two additive primes
>    ($\Delta = 2^6 \cdot 17^3 = 314432$, conductor $N = 2^5 \cdot 17^2 = 9248$), coprime
>    multiplicativity, and the Hasse–Weil Euler recurrence $a_{p^{k+2}} = a_p a_{p^{k+1}} - p a_{p^k}$.
> 3. **Completed Hasse–Weil `L`-Function (`IsCompletedHasseWeilLE17`)**:
>    Uniquely characterized (`completedHasseWeilLE17_unique`, via the complex Identity Theorem) as
>    the unique entire function $\Lambda : \mathbb{C} \to \mathbb{C}$ agreeing on $\operatorname{Re}(s) > 2$
>    with $(\sqrt{9248} / (2\pi))^s \Gamma(s) \sum_{n=1}^\infty a_n(E_{17}) n^{-s}$.
> 4. **Canonical Néron–Tate Height & Regulator (`IsNeronTateHeightE17`)**:
>    Uniquely characterized (`neronTateHeightE17_unique`) as Tate's limit
>    $\hat{h}(P) = \lim_{n \to \infty} 4^{-n} \ln \max(|\mathrm{num}(x([2^n] P))|, \mathrm{den}(x([2^n] P)))$.
> 5. **Two-Component Real Néron Period (`realPeriodIntegralE17`)**:
>    Defined directly as the real elliptic integral $\int_{E_{17}(\mathbb{R})} |\omega_{\min}| =
>    \int_{-\sqrt{17}}^0 \frac{dx}{\sqrt{x^3 - 17 x}} + \int_{\sqrt{17}}^\infty \frac{dx}{\sqrt{x^3 - 17 x}}$
>    across both real connected components of $E_{17}(\mathbb{R})$.
-/

namespace RankTwoBSDCM17Vetting

noncomputable section

open Complex MeasureTheory Filter Topology Set WeierstrassCurve

/-- The elliptic curve $E_{17} : y^2 = x^3 - 17 x$ over $\mathbb{Q}$ (`LMFDB 9248.i2`),
represented natively via Mathlib's `WeierstrassCurve ℚ`. -/
def E17 : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -17
  a₆ := 0

/-- Affine $\mathbb{F}_p$-points $\{(x, y) \in (\mathbb{Z}/p\mathbb{Z})^2 : y^2 = x^3 - 17 x\}$
of $E_{17}$ modulo $p$ (excluding the single projective point at infinity). -/
def E17AffineFp (p : ℕ) : Type :=
  { q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 3 - 17 * q.1 }

instance (p : ℕ) [NeZero p] : Fintype (E17AffineFp p) := by
  dsimp [E17AffineFp]
  infer_instance

/-- Local Hasse–Weil Frobenius trace $a_p(E_{17})$ at a prime $p$:
$0$ at the two additive bad-reduction primes $p \in \{2, 17\}$, and
$(p + 1) - \#E_{17}(\mathbb{F}_p) = p - \#\{(x, y) \in \mathbb{F}_p^2 : y^2 = x^3 - 17 x\}$
at every good-reduction prime $p \notin \{2, 17\}$. -/
def traceApE17 (p : ℕ) [NeZero p] : ℤ :=
  if p = 2 ∨ p = 17 then 0
  else (p : ℤ) - (Fintype.card (E17AffineFp p) : ℤ)

/-- Textbook Hasse–Weil Euler-product specification of the Dirichlet coefficients
$L(E_{17}, s) = \prod_{p \notin \{2, 17\}} (1 - a_p p^{-s} + p^{1 - 2s})^{-1} = \sum_{n \ge 1} a_n n^{-s}$. -/
def IsHasseWeilDirichletCoeffsE17 (a : ℕ → ℤ) : Prop :=
  a 0 = 0 ∧
  a 1 = 1 ∧
  (∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n) ∧
  (∀ k : ℕ, a (2 ^ (k + 1)) = 0 ∧ a (17 ^ (k + 1)) = 0) ∧
  (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 17 →
    haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    a p = traceApE17 p ∧
    ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - (p : ℤ) * a (p ^ k))

/-- **Uniqueness Audit 1**: The Hasse–Weil Euler-product axioms `IsHasseWeilDirichletCoeffsE17`
determine $a : \mathbb{N} \to \mathbb{Z}$ uniquely at every $n \in \mathbb{N}$. -/
theorem hasseWeilDirichletCoeffsE17_unique {a b : ℕ → ℤ}
    (ha : IsHasseWeilDirichletCoeffsE17 a) (hb : IsHasseWeilDirichletCoeffsE17 b) :
    a = b := by
  have hpp : ∀ (p : ℕ), p.Prime → ∀ k : ℕ, a (p ^ k) = b (p ^ k) := by
    intro p hp
    haveI : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · subst hp2
      intro k
      cases k with
      | zero => simp [ha.2.1, hb.2.1]
      | succ k => rw [(ha.2.2.2.1 k).1, (hb.2.2.2.1 k).1]
    · by_cases hp17 : p = 17
      · subst hp17
        intro k
        cases k with
        | zero => simp [ha.2.1, hb.2.1]
        | succ k => rw [(ha.2.2.2.1 k).2, (hb.2.2.2.1 k).2]
      · intro k
        induction k using Nat.strongRecOn with
        | ind k ih =>
          match k with
          | 0 => simp [ha.2.1, hb.2.1]
          | 1 =>
              simpa using (ha.2.2.2.2 p hp2 hp17).1.trans (hb.2.2.2.2 p hp2 hp17).1.symm
          | k + 2 =>
              have ih1 : a p = b p := by simpa using ih 1 (by omega)
              rw [(ha.2.2.2.2 p hp2 hp17).2 k, (hb.2.2.2.2 p hp2 hp17).2 k,
                ih1, ih (k + 1) (by omega), ih k (by omega)]
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  by_cases hn0 : n = 0
  · subst hn0; exact ha.1.trans hb.1.symm
  · by_cases hn1 : n = 1
    · subst hn1; exact ha.2.1.trans hb.2.1.symm
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      haveI : Fact p.Prime := ⟨hp⟩
      let k := padicValNat p n
      have hk1 : 1 ≤ k := one_le_padicValNat_of_dvd hn0 (Nat.minFac_dvd n)
      have hdvd : p ^ k ∣ n := pow_padicValNat_dvd
      let m := n / p ^ k
      have hmul : p ^ k * m = n := Nat.mul_div_cancel' hdvd
      have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; exact hn0 hmul.symm
      have hnot_dvd : ¬ p ∣ m := by
        intro hpm
        have hpk1 : p ^ (k + 1) ∣ n := by
          rcases hpm with ⟨q, hmq⟩
          exact ⟨q, by rw [← hmul, hmq, pow_succ]; ring⟩
        have hle : k + 1 ≤ padicValNat p n :=
          (padicValNat_dvd_iff_le hn0).mp hpk1
        omega
      have hcop_pm : Nat.Coprime p m :=
        (hp.coprime_iff_not_dvd).mpr hnot_dvd
      have hcop : Nat.Coprime (p ^ k) m := hcop_pm.pow_left k
      by_cases hm1 : m = 1
      · rw [← hmul, hm1, mul_one]
        exact hpp p hp k
      · have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        have hm_lt : m < n := by
          calc m = 1 * m := (one_mul m).symm
            _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 (Nat.pos_of_ne_zero hm0)
            _ = n := hmul
        rw [← hmul, ha.2.2.1 _ _ hcop, hb.2.2.1 _ _ hcop, hpp p hp k, ih m hm_lt]

/-- Textbook completed Hasse–Weil $L$-function $\Lambda(E_{17}, s)$: an entire function on $\mathbb{C}$
that agrees on the absolute-convergence half-plane $\operatorname{Re}(s) > 2$ with
$(\sqrt{9248} / (2\pi))^s\,\Gamma(s)\,\sum_{n=1}^\infty a_n(E_{17})\,n^{-s}$ (conductor $N = 9248$). -/
def IsCompletedHasseWeilLE17 (a : ℕ → ℤ) (Λ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Λ ∧
  ∀ s : ℂ, 2 < s.re →
    Λ s = ((Real.sqrt 9248 / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s *
      ∑' n : ℕ, (a (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s

/-- **Uniqueness Audit 2 (Identity Theorem Rigidity)**: Any two entire functions $\Lambda_1, \Lambda_2$
satisfying `IsCompletedHasseWeilLE17 a` are **identical everywhere on $\mathbb{C}$**. -/
theorem completedHasseWeilLE17_unique {a : ℕ → ℤ} {Λ₁ Λ₂ : ℂ → ℂ}
    (h₁ : IsCompletedHasseWeilLE17 a Λ₁) (h₂ : IsCompletedHasseWeilLE17 a Λ₂) :
    Λ₁ = Λ₂ := by
  have han₁ : AnalyticOnNhd ℂ Λ₁ univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr h₁.1
  have han₂ : AnalyticOnNhd ℂ Λ₂ univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr h₂.1
  have hopen : IsOpen {s : ℂ | 2 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hmem : (3 : ℂ) ∈ {s : ℂ | 2 < s.re} := by simp; norm_num
  have hev : Λ₁ =ᶠ[𝓝 (3 : ℂ)] Λ₂ :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun s hs =>
      (h₁.2 s hs).trans (h₂.2 s hs).symm
  ext z
  exact han₁.eqOn_of_preconnected_of_eventuallyEq han₂ isPreconnected_univ
    (mem_univ (3 : ℂ)) hev (mem_univ z)

/-- Textbook naive logarithmic height $h(x(P))$ on $E_{17}(\mathbb{Q})$:
$0$ at $\mathcal{O}$, and $\ln \max(|\mathrm{num}(x)|, \mathrm{den}(x))$ for $P = (x, y)$
with $x = \mathrm{num}(x) / \mathrm{den}(x)$ in lowest terms. -/
def textbookNaiveLogHeight : E17.toAffine.Point → ℝ
  | 0 => 0
  | .some (x := x) (y := _) _ => Real.log ((max x.num.natAbs x.den : ℕ) : ℝ)

/-- Textbook Tate limit specification of the canonical Néron–Tate height
$\hat{h}(P) = \lim_{n \to \infty} 4^{-n} h(x([2^n] P))$ on $E_{17}(\mathbb{Q})$
(normalized to match the standard BSD / LMFDB height pairing $\hat{h}(P) = \langle P, P \rangle_{\mathrm{NT}}$). -/
def IsNeronTateHeightE17 (h : E17.toAffine.Point → ℝ) : Prop :=
  ∀ P : E17.toAffine.Point,
    Tendsto (fun n : ℕ => textbookNaiveLogHeight ((2 ^ n) • P) / (4 : ℝ) ^ n) atTop (𝓝 (h P))

/-- **Uniqueness Audit 3**: Tate's limit determines $\hat{h} : E_{17}(\mathbb{Q}) \to \mathbb{R}$ uniquely. -/
theorem neronTateHeightE17_unique {h₁ h₂ : E17.toAffine.Point → ℝ}
    (hh₁ : IsNeronTateHeightE17 h₁) (hh₂ : IsNeronTateHeightE17 h₂) :
    h₁ = h₂ := by
  ext P
  exact tendsto_nhds_unique (hh₁ P) (hh₂ P)

/-- Standard bilinear Néron–Tate height pairing $\langle P, Q \rangle_{\mathrm{NT}} =
(\hat{h}(P + Q) - \hat{h}(P) - \hat{h}(Q)) / 2$. -/
def neronTatePairingSpec (h : E17.toAffine.Point → ℝ) (P Q : E17.toAffine.Point) : ℝ :=
  (h (P + Q) - h P - h Q) / 2

/-- Standard $2 \times 2$ Néron–Tate regulator $\det \langle P_i, P_j \rangle_{\mathrm{NT}} =
\hat{h}(P_1)\hat{h}(P_2) - \langle P_1, P_2 \rangle_{\mathrm{NT}}^2$. -/
def neronTateRegulatorSpec (h : E17.toAffine.Point → ℝ) (P₁ P₂ : E17.toAffine.Point) : ℝ :=
  h P₁ * h P₂ - neronTatePairingSpec h P₁ P₂ ^ 2

/-- Textbook two-component real Néron period $\Omega_{\mathbb{R}}(E_{17}) = \int_{E_{17}(\mathbb{R})} |dx / (2y)|$,
summed directly over both real connected components of $y^2 = x^3 - 17 x$:
the compact oval $x \in (-\sqrt{17}, 0)$ (upper + lower branch $= 2 \cdot \frac{dx}{2\sqrt{x^3 - 17x}}$)
and the unbounded identity component $x \in (\sqrt{17}, \infty)$. -/
def realPeriodIntegralE17 : ℝ :=
  (∫ x in Ioo (-Real.sqrt 17) 0, 1 / Real.sqrt (x ^ 3 - 17 * x)) +
    (∫ x in Ioi (Real.sqrt 17), 1 / Real.sqrt (x ^ 3 - 17 * x))

/-- **Pure-Mathlib Community-Vetting Target Statement**:
Unconditional Rank-`2` Birch and Swinnerton-Dyer Conjecture Part I
($\operatorname{ord}_{s=1} \Lambda(E_{17}, s) = \operatorname{rk}_{\mathbb{Z}} E_{17}(\mathbb{Q}) = 2$)
and `(1 / 2, 2)` BSD Part II leading-term ratio enclosure (forcing unique `#Sha = 1` over all `ℕ`)
for the globally minimal elliptic curve $E_{17} : y^2 = x^3 - 17 x$ over $\mathbb{Q}$. -/
def RankTwoBSDPartOneAndEnclosuresCM17 : Prop :=
  -- 1. Global minimality of `y² = x³ - 17 x` over `ℤ` (`Δ = 314432 = 2⁶ · 17³`)
  (E17.Δ = (314432 : ℚ) ∧ ∀ p : ℕ, p.Prime → padicValNat p 314432 < 12) ∧
  -- 2. Unconditional rank-`2` Mordell–Weil isomorphism + unique textbook `a_n`, `Λ(s)`, and `ĥ`
  ∃ (φ : ZMod 2 × (Fin 2 → ℤ) ≃+ E17.toAffine.Point)
    (a : ℕ → ℤ) (Λ : ℂ → ℂ) (ĥ : E17.toAffine.Point → ℝ),
    IsHasseWeilDirichletCoeffsE17 a ∧
    IsCompletedHasseWeilLE17 a Λ ∧
    IsNeronTateHeightE17 ĥ ∧
    -- 3. Unconditional Rank-`2` BSD Part I: functional equation & exact order of vanishing `= 2` at `s = 1`
    (Differentiable ℂ (deriv Λ) ∧
      (∀ s : ℂ, Λ (2 - s) = Λ s) ∧
      Λ 1 = 0 ∧
      iteratedDeriv 1 Λ 1 = 0 ∧
      iteratedDeriv 2 Λ 1 ≠ 0 ∧
      (iteratedDeriv 2 Λ 1).im = 0 ∧
      0 < (iteratedDeriv 2 Λ 1).re) ∧
    -- 4. Unconditional BSD Part II `(1 / 2, 2)` leading-term ratio enclosure & unique `shaOrder = 1` in `ℕ`
    (let P₁ := φ (0, ![1, 0])
     let P₂ := φ (0, ![0, 1])
     let A₁₇ := Real.sqrt 9248 / (2 * Real.pi)
     let L2 := (iteratedDeriv 2 Λ 1).re / A₁₇
     let Reg := neronTateRegulatorSpec ĥ P₁ P₂
     (5 / 2 : ℝ) < realPeriodIntegralE17 ∧
     realPeriodIntegralE17 < (529 / 200 : ℝ) ∧
     (163 / 100 : ℝ) < Reg ∧
     Reg < (1933 / 1000 : ℝ) ∧
     (1 / 2 : ℝ) < (L2 / 2) / (realPeriodIntegralE17 * Reg) ∧
     (L2 / 2) / (realPeriodIntegralE17 * Reg) < 2 ∧
     ∀ shaOrder : ℕ,
       L2 / 2 = realPeriodIntegralE17 * Reg * (shaOrder : ℝ) → shaOrder = 1)

end

end RankTwoBSDCM17Vetting
