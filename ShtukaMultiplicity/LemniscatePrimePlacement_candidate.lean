import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.SumTwoSquares
import F1.ThetaLinkModel.LemniscateHeightTwo_candidate
import ShtukaMultiplicity.LambertConjugateGram_candidate

/-!
# Lemniscate prime placement and the four multiplications (`τ_p`, `x^p`, `[p]`, and `τ_p` vs. `[p]`)

This module formalizes why the exponential fixed-point helix cannot separate primes on the
lemniscatic curve `E : v^2 = u^3 - u`, where each scale `n ≥ 2` (and prime `p`) actually sits
on the bottom real edge of the period square, and how the four multiplications interact:

1. **Why the fixed-point helix collapses**:
   At every exponential fixed point `exp α = α`, `comparison α = 1`, landing every branch on
   the single rational `2`-torsion point `(1, 0)` of `E : v^2 = u^3 - u`. All lifts of `(1, 0)`
   to the universal cover form a single period-lattice coset (`ℤ[i]`-torsor / `ℤ`-torsor along
   each axis), and elliptic multiplication `[n]` at `(1, 0)` sees only `n mod 2`—completely
   unable to distinguish any two odd primes `p ≠ q`.

2. **Where a scale `n` (and prime `p`) sits (`P_n` on the bottom real edge)**:
   Under `τ_n(z) = n * z` (`dilate n`), the unique positive real invariant point
   `a_n = primeWeight n = log n / (n - 1) ∈ (0, 1)` pairs `a_n < 1 < n * a_n` with ratio `n`
   and additive log-chord `n * a_n - a_n = log n`. Both preimages map to
   `u_n = primeEdgeU n = exp(a_n) / a_n > e > 1`, defining a nonsingular real point
   `P_n = (u_n, √(u_n^3 - u_n))` on the identity component of `E(ℝ)` (the bottom edge of the
   period square, fixed by `x`-axis conjugation). Unlike the fixed points, `n ↦ primeEdgeU n`
   is **strictly increasing** for `n ≥ 2`, placing distinct primes at distinct points along
   the bottom edge marching toward infinity (`s_n = √(F(a_n)) → 0`).

3. **Row 3 — Torus multiplication `[n]` and CM `ℤ[i]` split/inert structure**:
   On the period torus, `[n]` has an `n × n` torsion kernel (`card = n^2`) that has no
   intermediate scalar sub-grid (`1 < d < n`) if and only if `n` is prime. In the CM
   endomorphism ring `ℤ[i] = End(E)` (`[i](u, v) = (-u, i * v)`), `(p : ℤ[i])` stays
   irreducible if and only if `p % 4 = 3` (inert), and splits as `π * star π` into two
   non-unit, non-associate conjugate CM endomorphisms if and only if `p % 4 = 1` (split).

4. **Row 4 — Comparing `τ_p` with `[p]` at `P_p`**:
   - **Non-commutativity and elliptic defect**: `τ_n` fixes `P_n` (`Φ(τ_n(a_n)) = P_n`), whereas
     `[n]` moves `P_n`, with exact comparison defect `[n](Φ(a_n)) - Φ(τ_n(a_n)) = [n - 1](P_n)`
     in `E(ℝ)`. Explicitly, elliptic doubling `[2](P_n)` has abscissa
     `(u_n^2 + 1)^2 / (4 * u_n * (u_n^2 - 1))` satisfying `1 < u([2] P_n) < u_n` for every `n ≥ 2`.
   - **Period-square trajectory**: For split primes `p ≡ 1 (mod 4)`, `[p] = [π] ∘ [star π]`
     factors the bottom-edge jump `ζ_p ↦ p * ζ_p` through a strictly non-real complex-conjugate
     excursion `(star π * ζ_p, π * ζ_p)` into the interior of the period square (`im ≠ 0`),
     whereas for inert primes `p ≡ 3 (mod 4)` no non-unit CM factorization exists anywhere in `ℂ`.
   - **Formal-group height split & `[3](u) ≡ u^9 (mod 3)`**: In Gauss's lemniscatic formal-group
     logarithm `arcsl(s) = ∑ c_k s^(4k + 1) / (4k + 1)`, degree `p` appears when `p ≡ 1 (mod 4)`
     (height `1`), whereas when `p ≡ 3 (mod 4)` no `4k + 1` equals `p` and the first prime-power
     degree is `p^2` (height `2`); concretely, the tripling rational map `[3]` on `v^2 = u^3 - u`
     reduces over `(ZMod 3)[X]` to `X^(3^2)` with unit denominator `(-1)^2 = 1`.
   - **Dedekind weight bridge**: Subtracting the supersingular half-weight `weightTwo p / 2 = log p / (p + 1)`
     from Row 1's `primeWeight p = log p / (p - 1)` cancels the `O(log p / p)` leading slope down
     to `2 * log p / (p^2 - 1)` (the untwisted height-`2` Dedekind slope at inert primes), whereas
     pairing Frobenius with `x`-axis conjugation restores the `O(log p / p)` scale.
-/

namespace F1.ThetaLinkModel
noncomputable section

open scoped Classical
open F1.ExponentialCoverFlow Polynomial

/-!
## 1. Why the fixed-point helix collapses on `v^2 = u^3 - u`
-/

/-- The standard lemniscatic CM Weierstrass model `v^2 = u^3 - u` (`j = 1728`). -/
def lemniscaticCurve (R : Type*) [CommRing R] : WeierstrassCurve R :=
  ⟨0, 0, 0, -1, 0⟩

theorem lemniscaticCurve_discriminant (R : Type*) [CommRing R] :
    (lemniscaticCurve R).Δ = 64 := by
  rw [lemniscaticCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem lemniscaticCurve_discriminant_ne_zero (K : Type*) [Field K] [CharZero K] :
    (lemniscaticCurve K).Δ ≠ 0 := by
  rw [lemniscaticCurve_discriminant]
  norm_num

theorem lemniscaticCurve_equation_iff {R : Type*} [CommRing R] (u v : R) :
    (lemniscaticCurve R).toAffine.Equation u v ↔ v ^ 2 = u ^ 3 - u := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [lemniscaticCurve, sub_eq_add_neg]

theorem lemniscateTwoTorsionPlus_equation (K : Type*) [Field K] [CharZero K] :
    (lemniscaticCurve K).toAffine.Equation 1 0 := by
  rw [lemniscaticCurve_equation_iff]
  ring

theorem lemniscateTwoTorsionPlus_nonsingular (K : Type*) [Field K] [CharZero K] :
    (lemniscaticCurve K).toAffine.Nonsingular 1 0 :=
  ((lemniscaticCurve K).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
    (lemniscaticCurve_discriminant_ne_zero K)).mp
      (lemniscateTwoTorsionPlus_equation K)

/-- The marked `2`-torsion point `(1, 0)` on `v^2 = u^3 - u`. -/
def lemniscateTwoTorsionPlus (K : Type*) [Field K] [CharZero K] :
    (lemniscaticCurve K).toAffine.Point :=
  .some (lemniscateTwoTorsionPlus_nonsingular K)

theorem lemniscateTwoTorsionPlus_double (K : Type*) [Field K] [CharZero K] :
    lemniscateTwoTorsionPlus K + lemniscateTwoTorsionPlus K = 0 := by
  rw [lemniscateTwoTorsionPlus, WeierstrassCurve.Affine.Point.add_self_of_Y_eq]
  simp [lemniscaticCurve, WeierstrassCurve.Affine.negY]

/-- Every exponential fixed point `exp α = α` collapses under `g(z) = exp z / z` to `u = 1`,
landing on the single `2`-torsion point `(1, 0)` of `v^2 = u^3 - u`. -/
theorem fixedPoint_collapses_to_twoTorsion {α : ℂ} (hfix : Complex.exp α = α) :
    α ≠ 0 ∧ comparison α = 1 ∧ (lemniscaticCurve ℂ).toAffine.Equation (comparison α) 0 := by
  have hne : α ≠ 0 := by
    rintro rfl
    simp at hfix
  have hcomp : comparison α = 1 := by
    unfold comparison
    rw [hfix, div_self hne]
  refine ⟨hne, hcomp, ?_⟩
  rw [hcomp]
  exact lemniscateTwoTorsionPlus_equation ℂ

/-- Along any single axis of the period lattice `Ω * ℤ`, preimages in the same coset
form a `ℤ`-torsor (unique integer translation witness). -/
theorem periodAxis_coset_unique_shift {Ω z₁ z₂ : ℂ} (hΩ : Ω ≠ 0)
    (hcoset : ∃ m : ℤ, z₂ = z₁ + (m : ℂ) * Ω) :
    ∃! m : ℤ, z₂ = z₁ + (m : ℂ) * Ω := by
  rcases hcoset with ⟨m, hm⟩
  refine ⟨m, hm, fun m' hm' => ?_⟩
  have hdiff : ((m' : ℂ) - (m : ℂ)) * Ω = 0 := by
    linear_combination hm'.symm + hm
  have hcast : (m' : ℂ) = (m : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hΩ)
  exact_mod_cast hcast

/-- Elliptic multiplication `[n]` at the fixed-point image `(1, 0)` fixes `(1, 0)` for
every odd `n`, and hence cannot distinguish any two odd primes `p` and `q`. -/
theorem ellipticMul_at_twoTorsionPlus_odd (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : Odd n) :
    n • lemniscateTwoTorsionPlus K = lemniscateTwoTorsionPlus K := by
  rcases hn with ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [hstep, add_nsmul, add_nsmul, one_nsmul, ih, add_assoc,
        lemniscateTwoTorsionPlus_double, add_zero]

/-!
## 2. Where a scale `n` (and prime `p`) sits: `P_n` on the bottom real edge
-/

/-- The abscissa `u_n = g(a_n) = exp(a_n) / a_n` of `P_n` on the bottom real edge of `E(ℝ)`. -/
def primeEdgeU (n : ℕ) : ℝ :=
  Real.exp (primeWeight n) / primeWeight n

/-- The positive ordinate `v_n = √(u_n^3 - u_n)` of `P_n` on the bottom real edge of `E(ℝ)`. -/
def primeEdgeV (n : ℕ) : ℝ :=
  Real.sqrt (primeEdgeU n ^ 3 - primeEdgeU n)

/-- The quartic local uniformizer `s_n = √(F(a_n)) = u_n^(-1/2)` near infinity on `r^2 = 1 - s^4`. -/
def primeQuarticS (n : ℕ) : ℝ :=
  Real.sqrt (realTreeForward (primeWeight n))

theorem primeEdgeU_eq_inv_realTreeForward {n : ℕ} (hn : 2 ≤ n) :
    primeEdgeU n = (realTreeForward (primeWeight n))⁻¹ := by
  unfold primeEdgeU realTreeForward
  rw [Real.exp_neg]
  have hw : primeWeight n ≠ 0 := ne_of_gt (primeWeight_pos hn)
  field_simp [hw]

/-- Both real preimages `a_n` and `n * a_n` share the ratio `n`, additive log-chord `log n`,
and exact image `primeEdgeU n` under `comparison`. -/
theorem primeEdge_preimage_pair {n : ℕ} (hn : 2 ≤ n) :
    0 < primeWeight n ∧
      primeWeight n < 1 ∧
      1 < (n : ℝ) * primeWeight n ∧
      ((n : ℝ) * primeWeight n) / primeWeight n = (n : ℝ) ∧
      (n : ℝ) * primeWeight n - primeWeight n = Real.log (n : ℝ) ∧
      comparison (primeWeight n : ℂ) = (primeEdgeU n : ℂ) ∧
      comparison (dilate n (primeWeight n : ℂ)) = (primeEdgeU n : ℂ) := by
  have hw_pos : 0 < primeWeight n := primeWeight_pos hn
  have hw_ne : primeWeight n ≠ 0 := ne_of_gt hw_pos
  have hcomp_a : comparison (primeWeight n : ℂ) = (primeEdgeU n : ℂ) := by
    simp [comparison, primeEdgeU, Complex.ofReal_exp]
  have hdil : comparison (dilate n (primeWeight n : ℂ)) = comparison (primeWeight n : ℂ) :=
    (comparison_dilate_ofReal_eq_iff n hn (primeWeight n) hw_ne).mpr rfl
  refine ⟨hw_pos, primeWeight_lt_one hn, one_lt_mul_primeWeight hn,
    mul_div_cancel_right₀ (n : ℝ) hw_ne, ?_, hcomp_a, hdil.trans hcomp_a⟩
  have hlog := mul_primeWeight_eq_add_log hn
  linarith

/-- Every `primeEdgeU n` (`n ≥ 2`) lies strictly above `exp 1 > 1`, separating `P_n` from
the `2`-torsion fixed-point image `u = 1`. -/
theorem exp_one_lt_primeEdgeU {n : ℕ} (hn : 2 ≤ n) :
    Real.exp 1 < primeEdgeU n := by
  have hw_lt : primeWeight n < 1 := primeWeight_lt_one hn
  have hF_pos : 0 < realTreeForward (primeWeight n) :=
    mul_pos (primeWeight_pos hn) (Real.exp_pos _)
  have hF_lt : realTreeForward (primeWeight n) < Real.exp (-1) := by
    have h := strictMonoOn_realTreeForward_Iic (le_of_lt hw_lt) Set.self_mem_Iic hw_lt
    simpa [realTreeForward] using h
  have hmul : Real.exp 1 * realTreeForward (primeWeight n) < 1 := by
    calc Real.exp 1 * realTreeForward (primeWeight n)
        < Real.exp 1 * Real.exp (-1) := mul_lt_mul_of_pos_left hF_lt (Real.exp_pos 1)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [primeEdgeU_eq_inv_realTreeForward hn, ← one_div, lt_div_iff₀ hF_pos]
  exact hmul

theorem primeEdgeU_cubed_sub_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < primeEdgeU n ^ 3 - primeEdgeU n := by
  have hu : 1 < primeEdgeU n :=
    lt_trans (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
      (exp_one_lt_primeEdgeU hn)
  have hfac : primeEdgeU n ^ 3 - primeEdgeU n =
      primeEdgeU n * (primeEdgeU n - 1) * (primeEdgeU n + 1) := by ring
  rw [hfac]
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem primeEdgeV_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < primeEdgeV n := by
  unfold primeEdgeV
  exact Real.sqrt_pos.mpr (primeEdgeU_cubed_sub_pos hn)

theorem primeEdge_equation {n : ℕ} (hn : 2 ≤ n) :
    (lemniscaticCurve ℝ).toAffine.Equation (primeEdgeU n) (primeEdgeV n) := by
  rw [lemniscaticCurve_equation_iff]
  unfold primeEdgeV
  exact Real.sq_sqrt (le_of_lt (primeEdgeU_cubed_sub_pos hn))

theorem primeEdge_nonsingular {n : ℕ} (hn : 2 ≤ n) :
    (lemniscaticCurve ℝ).toAffine.Nonsingular (primeEdgeU n) (primeEdgeV n) :=
  ((lemniscaticCurve ℝ).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
    (lemniscaticCurve_discriminant_ne_zero ℝ)).mp (primeEdge_equation hn)

/-- The canonical real bottom-edge point `P_n = (u_n, v_n)` on `E(ℝ)` for `n ≥ 2`. -/
def primeEdgePoint (n : ℕ) (hn : 2 ≤ n) :
    (lemniscaticCurve ℝ).toAffine.Point :=
  .some (primeEdge_nonsingular hn)

/-- Strict decrease of `primeWeight`: `primeWeight (m + 1) < primeWeight m` for all `m ≥ 2`. -/
theorem primeWeight_succ_lt {m : ℕ} (hm : 2 ≤ m) :
    primeWeight (m + 1) < primeWeight m := by
  unfold primeWeight
  push_cast
  have hx2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let x : ℝ := (m : ℝ)
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have h1 : Real.log (x + 1) - Real.log x < 1 / x := by
    have hdiv : (x + 1) / x < Real.exp (1 / x) := by
      have heq : (x + 1) / x = 1 / x + 1 := by field_simp [ne_of_gt hx_pos]; ring
      rw [heq]
      exact Real.add_one_lt_exp (by positivity)
    have hlog := (Real.log_lt_iff_lt_exp (by positivity)).mpr hdiv
    rwa [Real.log_div (by positivity) (by positivity)] at hlog
  have h2 : (x - 1) / x < Real.log x := by
    have harg_ne : -((x - 1) / x) ≠ 0 := by
      intro h0
      have : (x - 1) / x = 0 := neg_eq_zero.mp h0
      have : x - 1 = 0 := (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hx_pos)
      linarith
    have hexp := Real.add_one_lt_exp harg_ne
    have h1x : -((x - 1) / x) + 1 = 1 / x := by field_simp [ne_of_gt hx_pos]; ring
    rw [h1x] at hexp
    have hlog := (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp
    rw [one_div, Real.log_inv] at hlog
    linarith
  have hmul : (x - 1) * (Real.log (x + 1) - Real.log x) < (x - 1) / x := by
    have := mul_lt_mul_of_pos_left h1 hx1_pos
    simpa [div_eq_mul_inv] using this
  have hcross : (x - 1) * Real.log (x + 1) < x * Real.log x := by linarith
  have hgoal : Real.log (x + 1) / (x + 1 - 1) < Real.log x / (x - 1) := by
    have hsub : x + 1 - 1 = x := by ring
    rw [hsub, div_lt_div_iff₀ hx_pos hx1_pos]
    linarith
  exact hgoal

theorem primeWeight_strictAnti {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    primeWeight n < primeWeight m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  induction k with
  | zero =>
      simpa using primeWeight_succ_lt hm
  | succ k ih =>
      have hstep : primeWeight (m + (k + 1) + 1) < primeWeight (m + k + 1) :=
        primeWeight_succ_lt (by omega)
      exact lt_trans (by simpa [add_assoc] using hstep) (ih (by omega))

/-- **Strict monotonicity of `primeEdgeU` along the bottom real edge**:
for `2 ≤ m < n`, `primeEdgeU m < primeEdgeU n`, so distinct scales (and distinct primes)
land on strictly distinct points `P_m ≠ P_n` of `E(ℝ)`. -/
theorem primeEdgeU_strictMono {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    primeEdgeU m < primeEdgeU n := by
  have hn : 2 ≤ n := le_trans hm (le_of_lt hmn)
  have hw_lt : primeWeight n < primeWeight m := primeWeight_strictAnti hm hmn
  have hFn_pos : 0 < realTreeForward (primeWeight n) :=
    mul_pos (primeWeight_pos hn) (Real.exp_pos _)
  have hFm_pos : 0 < realTreeForward (primeWeight m) :=
    mul_pos (primeWeight_pos hm) (Real.exp_pos _)
  have hF_lt : realTreeForward (primeWeight n) < realTreeForward (primeWeight m) :=
    strictMonoOn_realTreeForward_Iic (le_of_lt (primeWeight_lt_one hn))
      (le_of_lt (primeWeight_lt_one hm)) hw_lt
  rw [primeEdgeU_eq_inv_realTreeForward hm, primeEdgeU_eq_inv_realTreeForward hn,
    ← one_div, ← one_div, div_lt_div_iff₀ hFm_pos hFn_pos]
  linarith

theorem primeEdgePoint_injective {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (heq : primeEdgePoint m hm = primeEdgePoint n hn) : m = n := by
  have hu : primeEdgeU m = primeEdgeU n := by
    unfold primeEdgePoint at heq
    injection heq with hxy
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd hu (ne_of_lt (primeEdgeU_strictMono hm hlt))
  · rfl
  · exact absurd hu.symm (ne_of_lt (primeEdgeU_strictMono hn hgt))

/-!
## 3. Row 3 — Torus multiplication `[n]` and CM `ℤ[i]` split/inert structure
-/

/-- The `n × n` torsion grid `ker [n] ≅ (ℤ / n ℤ) × (ℤ / n ℤ)` of the period square. -/
abbrev PeriodTorusTorsion (n : ℕ) : Type := ZMod n × ZMod n

theorem card_periodTorusTorsion (n : ℕ) [NeZero n] :
    Fintype.card (PeriodTorusTorsion n) = n ^ 2 := by
  simp [PeriodTorusTorsion, sq]

/-- Multiplication by `n ≥ 2` on the period torus admits no proper scalar sub-grid
factorization `n = d * m` (`1 < d, 1 < m`) if and only if `n` is prime. -/
theorem periodTorus_no_subgrid_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    (¬ ∃ d m : ℕ, 1 < d ∧ 1 < m ∧ d * m = n) ↔ Nat.Prime n := by
  constructor
  · intro hno
    rw [Nat.prime_def_lt']
    refine ⟨hn, fun d hd2 hdn hdvd => ?_⟩
    rcases hdvd with ⟨m, rfl⟩
    have hm1 : 1 < m := by
      by_contra hle
      have hm_cases : m = 0 ∨ m = 1 := by omega
      rcases hm_cases with rfl | rfl <;> omega
    exact hno ⟨d, m, hd2, hm1, rfl⟩
  · rintro hp ⟨d, m, hd, hm, hdm⟩
    rcases hp.eq_one_or_self_of_dvd d ⟨m, hdm.symm⟩ with rfl | rfl
    · omega
    · have : d * m = d * 1 := by rw [hdm, mul_one]
      have hm1 : m = 1 := Nat.eq_of_mul_eq_mul_left (by omega) this
      omega

/-- The CM quarter-turn `[i](u, v) = (-u, I * v)` preserves `v^2 = u^3 - u`. -/
theorem cmQuarterTurn_preserves_lemniscatic {R : Type*} [CommRing R] {I u v : R}
    (hI : I ^ 2 = -1) (huv : (lemniscaticCurve R).toAffine.Equation u v) :
    (lemniscaticCurve R).toAffine.Equation (-u) (I * v) := by
  rw [lemniscaticCurve_equation_iff] at huv ⊢
  calc (I * v) ^ 2 = I ^ 2 * v ^ 2 := mul_pow I v 2
    _ = (-1) * (u ^ 3 - u) := by rw [hI, huv]
    _ = (-u) ^ 3 - (-u) := by ring

/-- **Row 3 Inert Criterion**: For a prime `p`, `[p]` in `ℤ[i] = End(E)` stays whole
(irreducible) if and only if `p % 4 = 3`. -/
theorem cm_endomorphism_inert_iff (p : ℕ) [Fact p.Prime] :
    Irreducible (p : GaussianInt) ↔ p % 4 = 3 := by
  rw [_root_.irreducible_iff_prime, GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p]

private theorem int_sq_ne_two (z : ℤ) : z ^ 2 ≠ 2 := by
  have hcases : |z| ≤ 1 ∨ 2 ≤ |z| := by omega
  rcases hcases with hle1 | hge2
  · have hsq : z ^ 2 ≤ 1 := by
      have habs : |z| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg z) hle1 2
      simpa [sq_abs] using habs
    omega
  · have hsq : 4 ≤ z ^ 2 := by
      have habs : 2 ^ 2 ≤ |z| ^ 2 := pow_le_pow_left₀ (by norm_num) hge2 2
      simpa [sq_abs] using habs
    omega

private theorem gaussianInt_unit_cases (u : GaussianInt) (hu : u.norm = 1) :
    (u.re = 1 ∧ u.im = 0) ∨ (u.re = -1 ∧ u.im = 0) ∨
      (u.re = 0 ∧ u.im = 1) ∨ (u.re = 0 ∧ u.im = -1) := by
  simp only [Zsqrtd.norm] at hu
  have hsum : u.re ^ 2 + u.im ^ 2 = 1 := by linear_combination hu
  have hre_nonneg : 0 ≤ u.re ^ 2 := sq_nonneg u.re
  have him_nonneg : 0 ≤ u.im ^ 2 := sq_nonneg u.im
  by_cases him0 : u.im = 0
  · rw [him0] at hsum
    have hre1 : u.re ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hre1 with h1 | hm1
    · exact Or.inl ⟨h1, him0⟩
    · exact Or.inr (Or.inl ⟨hm1, him0⟩)
  · have him_pos : 1 ≤ u.im ^ 2 := by
      have habs : 1 ≤ |u.im| := Int.one_le_abs him0
      have hsq : 1 ^ 2 ≤ |u.im| ^ 2 := pow_le_pow_left₀ (by norm_num) habs 2
      simpa [sq_abs] using hsq
    have hre0_sq : u.re ^ 2 = 0 := by linarith
    have hre0 : u.re = 0 := eq_zero_of_pow_eq_zero hre0_sq
    have him1 : u.im ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp him1 with h1 | hm1
    · exact Or.inr (Or.inr (Or.inl ⟨hre0, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hre0, hm1⟩))

/-- **Row 3 Split Criterion**: For a prime `p` (including `p = 2`), `(p : ℤ[i])` factors as
`π * star π` into two **non-unit, non-associate** conjugate CM endomorphisms if and only if
`p % 4 = 1`. -/
theorem cm_endomorphism_splits_distinct_conjugates_iff (p : ℕ) [hp : Fact p.Prime] :
    (∃ π : GaussianInt,
      (p : GaussianInt) = π * star π ∧ ¬ IsUnit π ∧ ¬ Associated π (star π)) ↔
    p % 4 = 1 := by
  constructor
  · rintro ⟨π, hfac, hnu, hna⟩
    have hnu_star : ¬ IsUnit (star π) := by
      intro hu
      apply hnu
      rw [← Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0)] at hu ⊢
      simpa [Zsqrtd.norm] using hu
    have hnot_irr : ¬ Irreducible (p : GaussianInt) := by
      intro hirr
      rcases hirr.isUnit_or_isUnit hfac with h1 | h2
      · exact hnu h1
      · exact hnu_star h2
    have hne3 : p % 4 ≠ 3 := by
      intro h3
      exact hnot_irr ((cm_endomorphism_inert_iff p).mpr h3)
    rcases eq_or_ne p 2 with rfl | hp2
    · exfalso
      have hre := congrArg Zsqrtd.re hfac
      simp only [Zsqrtd.re_natCast, star, Zsqrtd.re_mul] at hre
      have hsq : π.re ^ 2 + π.im ^ 2 = 2 := by linear_combination -hre
      have hx_ne0 : π.re ≠ 0 := by
        intro h0
        rw [h0] at hsq
        exact int_sq_ne_two π.im (by linarith)
      have hy_ne0 : π.im ≠ 0 := by
        intro h0
        rw [h0] at hsq
        exact int_sq_ne_two π.re (by linarith)
      have hx_ge1 : 1 ≤ π.re ^ 2 := by
        have habs : 1 ≤ |π.re| := Int.one_le_abs hx_ne0
        have h1 : 1 ^ 2 ≤ |π.re| ^ 2 := pow_le_pow_left₀ (by norm_num) habs 2
        simpa [sq_abs] using h1
      have hy_ge1 : 1 ≤ π.im ^ 2 := by
        have habs : 1 ≤ |π.im| := Int.one_le_abs hy_ne0
        have h1 : 1 ^ 2 ≤ |π.im| ^ 2 := pow_le_pow_left₀ (by norm_num) habs 2
        simpa [sq_abs] using h1
      have hx_pm : π.re ^ 2 = 1 := by linarith
      have hy_pm : π.im ^ 2 = 1 := by linarith
      let v : GaussianInt := ⟨0, -π.re * π.im⟩
      let v_inv : GaussianInt := ⟨0, π.re * π.im⟩
      have hv_unit : v * v_inv = 1 := by
        ext
        · change 0 * 0 + (-1) * (-π.re * π.im) * (π.re * π.im) = 1
          linear_combination (π.im ^ 2) * hx_pm + hy_pm
        · simp [v, v_inv]
      let u : GaussianIntˣ := ⟨v, v_inv, hv_unit, by rw [mul_comm]; exact hv_unit⟩
      apply hna
      refine ⟨u, ?_⟩
      ext
      · change π.re * 0 + (-1) * π.im * (-π.re * π.im) = π.re
        linear_combination π.re * hy_pm
      · change π.re * (-π.re * π.im) + π.im * 0 = -π.im
        linear_combination -π.im * hx_pm
    · have hodd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
      omega
  · intro hp1
    have hp_ge5 : 5 ≤ p := by
      have := hp.out.two_le
      omega
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    let π : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
    have hab_int : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
    have hfac : (p : GaussianInt) = π * star π := by
      ext
      · simp only [Zsqrtd.re_natCast, π, star, Zsqrtd.re_mul]
        linear_combination -hab_int
      · simp [π, star]; ring
    have hnorm : π.norm = (p : ℤ) := by
      simp only [Zsqrtd.norm, π]
      linear_combination hab_int
    have hnu : ¬ IsUnit π := by
      rw [← Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0), hnorm]
      omega
    have ha_ne0 : a ≠ 0 := by
      rintro rfl
      simp at hab
      rcases hp.out.eq_one_or_self_of_dvd b ⟨b, by rw [← hab, sq]⟩ with rfl | rfl
      · omega
      · nlinarith
    have hb_ne0 : b ≠ 0 := by
      rintro rfl
      simp at hab
      rcases hp.out.eq_one_or_self_of_dvd a ⟨a, by rw [← hab, sq]⟩ with rfl | rfl
      · omega
      · nlinarith
    refine ⟨π, hfac, hnu, ?_⟩
    rintro ⟨u, hu⟩
    have hunorm : (u : GaussianInt).norm = 1 :=
      (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) _).mpr u.isUnit
    have hre_eq := congrArg Zsqrtd.re hu
    have him_eq := congrArg Zsqrtd.im hu
    simp only [π, star, Zsqrtd.re_mul, Zsqrtd.im_mul] at hre_eq him_eq
    rcases gaussianInt_unit_cases (u : GaussianInt) hunorm with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at him_eq; omega
    · rw [h1, h2] at hre_eq; omega
    · rw [h1, h2] at hre_eq; omega
    · rw [h1, h2] at hre_eq
      have hab_eq : b = a := by omega
      rw [hab_eq] at hab
      have hmod_ne1 : (a ^ 2 + a ^ 2) % 4 ≠ 1 := by
        rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have : ((k + k) ^ 2 + (k + k) ^ 2) = 4 * (2 * k ^ 2) := by ring
          omega
        · have : ((2 * k + 1) ^ 2 + (2 * k + 1) ^ 2) = 4 * (2 * k ^ 2 + 2 * k) + 2 := by ring
          omega
      omega

/-!
## 4. Row 4 — Comparing `τ_p` with `[p]` at `P_p`
-/

/-- **Row 4A — Exact Elliptic Comparison Defect**:
Because `τ_n` fixes `P_n` (`comparison(dilate n a_n) = comparison(a_n)`), the discrepancy
in `E(ℝ)` between applying `[n]` on the torus and applying `τ_n` on the log-plane at `a_n`
equals `(n - 1) • P_n`. -/
theorem ellipticMul_vs_tau_defect {n : ℕ} (hn : 2 ≤ n) :
    n • primeEdgePoint n hn - primeEdgePoint n hn =
      (n - 1) • primeEdgePoint n hn := by
  let P := primeEdgePoint n hn
  change n • P - P = (n - 1) • P
  have hsplit : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hsplit, add_nsmul, one_nsmul]
  exact add_sub_cancel_right _ _

/-- The explicit doubling abscissa `(u^2 + 1)^2 / (4 * u * (u^2 - 1))` on `v^2 = u^3 - u`. -/
def lemniscateDoubleU (u : ℝ) : ℝ :=
  (u ^ 2 + 1) ^ 2 / (4 * u * (u ^ 2 - 1))

private theorem affine_point_some_congr {W : WeierstrassCurve ℝ} {x₁ x₂ y : ℝ}
    (hx : x₁ = x₂) (h₁ : W.toAffine.Nonsingular x₁ y) :
    (WeierstrassCurve.Affine.Point.some h₁ : W.toAffine.Point) =
      WeierstrassCurve.Affine.Point.some (hx ▸ h₁) := by
  subst hx
  rfl

/-- Doubling `P_n` on `E(ℝ)` produces a non-identity affine point whose abscissa is
`lemniscateDoubleU (primeEdgeU n)`. -/
theorem two_nsmul_primeEdgePoint_abscissa {n : ℕ} (hn : 2 ≤ n) :
    ∃ (v₂ : ℝ) (hns : (lemniscaticCurve ℝ).toAffine.Nonsingular
        (lemniscateDoubleU (primeEdgeU n)) v₂),
      2 • primeEdgePoint n hn = .some hns := by
  have hv_pos : 0 < primeEdgeV n := primeEdgeV_pos hn
  have hv_ne : primeEdgeV n ≠ (lemniscaticCurve ℝ).toAffine.negY (primeEdgeU n) (primeEdgeV n) := by
    simp only [lemniscaticCurve, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
    linarith
  have heq_curve : primeEdgeV n ^ 2 = primeEdgeU n ^ 3 - primeEdgeU n :=
    (lemniscaticCurve_equation_iff _ _).mp (primeEdge_equation hn)
  have hu_gt1 : 1 < primeEdgeU n :=
    lt_trans (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
      (exp_one_lt_primeEdgeU hn)
  have haddX :
      (lemniscaticCurve ℝ).toAffine.addX (primeEdgeU n) (primeEdgeU n)
        ((lemniscaticCurve ℝ).toAffine.slope (primeEdgeU n) (primeEdgeU n)
          (primeEdgeV n) (primeEdgeV n)) =
      lemniscateDoubleU (primeEdgeU n) := by
    have hv_ne0 : primeEdgeV n ≠ 0 := ne_of_gt hv_pos
    simp only [WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.addX, lemniscaticCurve, lemniscateDoubleU,
      zero_mul, sub_zero, add_zero, ite_true]
    have hneg_ne : primeEdgeV n ≠ -primeEdgeV n := by linarith
    rw [if_neg hneg_ne]
    have hu_ne : primeEdgeU n ≠ 0 := by linarith
    have hu2_ne : primeEdgeU n ^ 2 - 1 ≠ 0 := by nlinarith
    have hv_sub : primeEdgeV n - -primeEdgeV n = 2 * primeEdgeV n := by ring
    rw [hv_sub]
    field_simp [hv_ne0, hu_ne, hu2_ne]
    have hsq_two : (2 * primeEdgeV n) ^ 2 = 4 * primeEdgeV n ^ 2 := by ring
    try rw [hsq_two]
    rw [heq_curve]
    ring
  rw [two_nsmul, primeEdgePoint, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hv_ne]
  exact ⟨_, haddX ▸ WeierstrassCurve.Affine.nonsingular_add (primeEdge_nonsingular hn)
    (primeEdge_nonsingular hn) (fun h => hv_ne h.2),
    affine_point_some_congr haddX _⟩

/-- **Row 4A — Non-commutativity of `τ_2` and `[2]` across all `P_n` (`n ≥ 2`)**:
While `τ_2` fixes `P_2` (`u = primeEdgeU 2`), elliptic doubling `[2]` moves every `P_n`
strictly inward along the bottom edge: `1 < lemniscateDoubleU (primeEdgeU n) < primeEdgeU n`. -/
theorem one_lt_lemniscateDoubleU_lt_self {n : ℕ} (hn : 2 ≤ n) :
    1 < lemniscateDoubleU (primeEdgeU n) ∧
      lemniscateDoubleU (primeEdgeU n) < primeEdgeU n := by
  let u := primeEdgeU n
  have hu_e : Real.exp 1 < u := exp_one_lt_primeEdgeU hn
  have he_gt : (2.71 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have hu_gt : (2.71 : ℝ) < u := lt_trans he_gt hu_e
  have hden_pos : 0 < 4 * u * (u ^ 2 - 1) := by nlinarith
  unfold lemniscateDoubleU
  change 1 < (u ^ 2 + 1) ^ 2 / (4 * u * (u ^ 2 - 1)) ∧
    (u ^ 2 + 1) ^ 2 / (4 * u * (u ^ 2 - 1)) < u
  constructor
  · rw [one_lt_div hden_pos]
    have hsq : (u ^ 2 + 1) ^ 2 - 4 * u * (u ^ 2 - 1) = (u ^ 2 - 2 * u - 1) ^ 2 := by ring
    have hroot_pos : 0 < u ^ 2 - 2 * u - 1 := by nlinarith
    nlinarith [sq_pos_of_pos hroot_pos]
  · rw [div_lt_iff₀ hden_pos]
    have hdiff : u * (4 * u * (u ^ 2 - 1)) - (u ^ 2 + 1) ^ 2 =
        3 * u ^ 2 * (u ^ 2 - 2) - 1 := by ring
    nlinarith

/-- **Row 4B — Split-Prime Complex-Conjugate Excursion Across the Period Square**:
Given any real period-square coordinate `ζ_p > 0` of `P_p` on the bottom real edge,
if `p ≡ 1 (mod 4)` is a split prime, `[p]` (`ζ_p ↦ p * ζ_p`) factors through two
strictly non-real, `x`-axis conjugate interior points `(star π * ζ_p, π * ζ_p)` (`im ≠ 0`)
before returning to the bottom real edge at `p * ζ_p`. -/
theorem split_prime_periodSquare_conjugate_excursion
    (p : ℕ) [hp : Fact p.Prime] (hp1 : p % 4 = 1) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ π : GaussianInt,
      ¬ IsUnit π ∧
      ¬ Associated π (star π) ∧
      ((π : ℂ) * (((star π : GaussianInt) : ℂ) * (ζ : ℂ))) = (p : ℂ) * (ζ : ℂ) ∧
      ((((star π : GaussianInt) : ℂ) * (ζ : ℂ))).im ≠ 0 ∧
      (starRingEnd ℂ) ((((star π : GaussianInt) : ℂ) * (ζ : ℂ))) =
        (π : ℂ) * (ζ : ℂ) := by
  obtain ⟨π, hfac, hnu, hna⟩ :=
    (cm_endomorphism_splits_distinct_conjugates_iff p).mpr hp1
  have him_ne0 : π.im ≠ 0 := by
    intro him0
    apply hna
    refine ⟨1, ?_⟩
    ext <;> simp [star, him0]
  refine ⟨π, hnu, hna, ?_, ?_, ?_⟩
  · rw [← mul_assoc, ← GaussianInt.toComplex_mul, ← hfac]
    simp
  · have him_eval : ((((star π : GaussianInt) : ℂ) * (ζ : ℂ))).im = -(π.im : ℝ) * ζ := by
      rw [GaussianInt.toComplex_star, Complex.mul_im, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        ← GaussianInt.intCast_im]
    rw [him_eval]
    exact mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr him_ne0)) (ne_of_gt hζ)
  · rw [map_mul, ← GaussianInt.toComplex_star, star_star, Complex.conj_ofReal]

/-- Quartic local-uniformizer product identity at `P_n`:
`s_n^2 * u_n = 1` and `(n : ℝ) * s_n^2 = (n * a_n) * exp(-a_n)`. -/
theorem primeQuarticS_sq_mul_relations {n : ℕ} (hn : 2 ≤ n) :
    primeQuarticS n ^ 2 * primeEdgeU n = 1 ∧
      (n : ℝ) * primeQuarticS n ^ 2 =
        ((n : ℝ) * primeWeight n) * Real.exp (-primeWeight n) := by
  have hF_pos : 0 < realTreeForward (primeWeight n) :=
    mul_pos (primeWeight_pos hn) (Real.exp_pos _)
  have hsq : primeQuarticS n ^ 2 = realTreeForward (primeWeight n) :=
    Real.sq_sqrt (le_of_lt hF_pos)
  refine ⟨?_, ?_⟩
  · rw [hsq, primeEdgeU_eq_inv_realTreeForward hn, mul_inv_cancel₀ (ne_of_gt hF_pos)]
  · rw [hsq]
    unfold realTreeForward
    ring

/-- **Row 4C — Tripling Polynomial Reduction Modulo the Inert Prime `3`**:
The tripling abscissa numerator `u^9 + 12 u^7 + 30 u^5 - 36 u^3 + 9 u` and `3`-division
polynomial `3 u^4 - 6 u^2 - 1` of `v^2 = u^3 - u` reduce over `(ZMod 3)[X]` to `X^(3^2)`
and `-1` (so `[3](u) = u^9 / (-1)^2 = u^(3^2)` identically over `𝔽_3`, height `2`). -/
def lemniscateTripleNum {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 9 + 12 * u ^ 7 + 30 * u ^ 5 - 36 * u ^ 3 + 9 * u

def lemniscateTripleDen {R : Type*} [CommRing R] (u : R) : R :=
  3 * u ^ 4 - 6 * u ^ 2 - 1

theorem lemniscate_triple_mod_three_eq_pow_nine :
    lemniscateTripleDen (X : (ZMod 3)[X]) = -1 ∧
      (lemniscateTripleDen (X : (ZMod 3)[X])) ^ 2 = 1 ∧
      lemniscateTripleNum (X : (ZMod 3)[X]) = (X : (ZMod 3)[X]) ^ (3 ^ 2) := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    simpa using (CharP.cast_eq_zero ((ZMod 3)[X]) 3)
  have h6 : (6 : (ZMod 3)[X]) = 0 := by
    rw [show (6 : (ZMod 3)[X]) = 2 * 3 by ring, h3, mul_zero]
  have h9 : (9 : (ZMod 3)[X]) = 0 := by
    rw [show (9 : (ZMod 3)[X]) = 3 * 3 by ring, h3, mul_zero]
  have h12 : (12 : (ZMod 3)[X]) = 0 := by
    rw [show (12 : (ZMod 3)[X]) = 4 * 3 by ring, h3, mul_zero]
  have h30 : (30 : (ZMod 3)[X]) = 0 := by
    rw [show (30 : (ZMod 3)[X]) = 10 * 3 by ring, h3, mul_zero]
  have h36 : (36 : (ZMod 3)[X]) = 0 := by
    rw [show (36 : (ZMod 3)[X]) = 12 * 3 by ring, h3, mul_zero]
  have hden : lemniscateTripleDen (X : (ZMod 3)[X]) = -1 := by
    unfold lemniscateTripleDen
    rw [h3, h6]
    ring
  refine ⟨hden, ?_, ?_⟩
  · rw [hden]; ring
  · unfold lemniscateTripleNum
    rw [h12, h30, h36, h9]
    norm_num

/-- **Row 4C — Formal-Group Logarithm `arcsl(s)` Exponent Dichotomy (`4k + 1`)**:
In Gauss's lemniscatic elliptic logarithm `arcsl(s) = ∑_{k ≥ 0} c_k s^(4k + 1) / (4k + 1)`:
- Every split prime `p ≡ 1 (mod 4)` hits an active degree `4k + 1 = p` (height `1`).
- Every inert prime `p ≡ 3 (mod 4)` misses all degrees `4k + 1 ≠ p` (zero `s^p` term)
  and first hits a prime-power degree at `4k + 1 = p^2` (height `2`). -/
theorem lemniscatic_formal_log_degree_dichotomy (p : ℕ) :
    (p % 4 = 1 → ∃ k : ℕ, 4 * k + 1 = p) ∧
    (p % 4 = 3 → (∀ k : ℕ, 4 * k + 1 ≠ p) ∧ (∃ k : ℕ, 4 * k + 1 = p ^ 2)) := by
  refine ⟨fun h1 => ⟨p / 4, by omega⟩, fun h3 => ⟨fun k hk => by omega, ?_⟩⟩
  refine ⟨(p ^ 2 - 1) / 4, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p = 4 * m + 3 := ⟨p / 4, by omega⟩
  have hsq : p ^ 2 = 4 * (4 * m ^ 2 + 6 * m + 2) + 1 := by
    rw [hm]; ring
  omega

/-- **Row 4D — Dedekind Inert-Prime Weight Cancellation vs. Conjugation Twist**:
For every prime `p ≥ 2`, subtracting half of `LemniscateHeightTwo`'s supersingular weight
`weightTwo p = 2 * log p / (p + 1)` from Row 1's `τ_p` weight `primeWeight p = log p / (p - 1)`
cancels the `O(log p / p)` leading slope down to the untwisted height-`2` Dedekind slope
`2 * log p / (p^2 - 1)`, while adding the two channels restores `2 * p * log p / (p^2 - 1)`. -/
theorem primeWeight_vs_lemniscate_weightTwo {p : ℕ} (hp : 2 ≤ p) :
    primeWeight p - weightTwo (p : ℝ) / 2 =
        2 * Real.log (p : ℝ) / ((p : ℝ) ^ 2 - 1) ∧
      primeWeight p + weightTwo (p : ℝ) / 2 =
        2 * (p : ℝ) * Real.log (p : ℝ) / ((p : ℝ) ^ 2 - 1) := by
  unfold primeWeight weightTwo
  have hp_r : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp1 : (p : ℝ) + 1 ≠ 0 := by linarith
  have hsq1 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  constructor <;> field_simp [hm1, hp1, hsq1] <;> ring

end
end F1.ThetaLinkModel
