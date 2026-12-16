import ShtukaMultiplicity.CalibratedShtukaRHComparator_candidate

/-!
# Systematic Multi-Route Formalization of Native Absolute Shtuka Horizontal Multiplicity Candidates

> **STATUS: ACTIVE FRONTIER (Native Absolute Shtuka / CM Lemniscatic / Borger `Λ`-Ring / Belyi–Beta Multi-Route Synthesis — Zero Tensor Vocabulary)**

To determine the canonical horizontal-multiplicity mechanism faithful both to the global Absolute
Shtuka on `v^2 = u^3 - u` (`ℤ[i]` CM, Borger `Λ`-ring lifts, Belyi–Beta sections) and to the strict
conservation constraints of the Arakelov product formula, this module systematically formalizes and
tests **all four candidate native routes**, proving both exact conservation/denominator ceilings
where naive shortcuts stall and the surviving noncommutative fast/slow Belyi–Beta + ordered
slope-window + CM power-sharing + scale-shell `(X, q X]` architecture:

1. **Route A — CM Twist Rescaling to Infinity & Two-Point `α^m`-Coset Conservation Ceiling**
   (`cmTwistCurveEquation`, `cmTwistRescaling_isomorphism_and_adelic_balance`,
   `twoPoint_cmCoset_crossDiff_conservation_ceiling`):
   - Rescaling `(u, v) ↦ (α^(2m) u, α^(3m) v)` maps `v^2 = u^3 - u` isomorphically onto the twisted
     lemniscatic model `V^2 = U^3 - α^(4m) U`, is unit-invertible modulo every integer `p` coprime
     to `q = N(α)`, and scales the discriminant factor by `α^(12m)` whose Gaussian norm is `q^(12m)`
     (exact 1-for-1 Arakelov conservation balance).
   - **Two-Point Coset Ceiling**: For points `z_{a, v} = r_a + α^m v ∈ ℤ[i]`, intra-coset differences
     gain `α^m`, whereas **every** cross-coset difference (`¬(α ∣ r₂ - r₁)`) satisfies
     `¬(α ∣ z_{2, v₂} - z_{1, v₁})` (zero `α`-adic saving) while retaining archimedean norm
     `‖z_{2, v₂} - z_{1, v₁}‖_ℂ ≥ (√q)^m ‖v₂ - v₁‖_ℂ - ‖r₂ - r₁‖_ℂ`. Thus 2-point Vandermonde
     cosets cannot create a surplus without a 3-index additive share coupling.

2. **Route B — Unitary CM Theta–Fourier Intertwiner & Quasi-Idempotent Denominator Cost**
   (`cmDftMatrix_unitary_and_dilation_intertwining`,
   `belyiBetaHomog_quasiIdempotent_denominator_cost`):
   - Over `ZMod N`, the discrete Fourier matrix `F_N` is quasi-unitary (`F_N† F_N = N · I`), the
     multiplicative prime-dilation permutation `T_u` (`u ∈ (ZMod N)ˣ`, modeling `τ_p` for `p ∤ N`)
     is unitary (`T_u† T_u = I`), and `F_N * T_u = T_{u⁻¹} * F_N`.
   - **Quasi-Idempotent Denominator Cost**: Whenever a rational character/Fourier projector of
     denominator `d ∈ ℤ` is cleared to an integral quasi-idempotent `M * M = d · M` in **any**
     (possibly noncommutative) ring `A`, homogenized order-`m` Belyi–Beta evaluates identically to
     `belyiBetaQuasiEval m M d = d^(2m - 2) · M`: rational Fourier projectors (`d = N > 1`) pay an
     exponential `N^(2m - 2)` archimedean denominator tax, whereas genuine integral idempotents
     (`d = 1`, `M^2 = M`) pay `1`.

3. **Route C — Conformal `𝔽_{1^4}` Belyi Quotient `x = u^2` & Global Bounded-`[0, 1]` Belyi–Beta Frobenius Lift**
   (`lemniscatic_mu4_belyiQuotient_legs`, `belyiBetaPoly_sub_X_pow_dvd_by_prime`,
   `belyiBetaPoly_half_prime_add_one_frobenius_lift`):
   - The `μ_4 = (𝔽_{1^4})ˣ` quotient invariants `(x, y) = (u^2, u v^2)` on `v^2 = u^3 - u` are
     invariant under the entire CM unit action `[i](u, v) = (-u, i v)`, map `{0, ±1}` onto `{0, 1}`,
     and convert `v^2 = u^3 - u` into `y = x (x - 1)` (and `(u v)^4 = x^3 (x - 1)^2`).
   - **Discovery**: For **every** odd prime `p`, setting `m = (p + 1) / 2` makes `2m - 1 = p`, so
     `C (p : ℤ) ∣ (belyiBetaPoly ((p + 1) / 2) - X^p)` in `ℤ[X]`! Consequently, one single real
     bounded-`[0, 1]` integer polynomial `b_{(p + 1) / 2}(X) ∈ ℤ[X]` reduces to `X^p` in
     `(ZMod p)[X]`, computes Borger's CM `Λ`-ring Frobenius lift `gaussianLambdaPsi p z` modulo `p`
     across **all** split (`p ≡ 1 mod 4`) and inert (`p ≡ 3 mod 4`) primes on `ℤ[i]`, maps
     `[0, 1] → [0, 1]` on `ℝ`, and fixes the symmetric midpoint `b_{(p + 1) / 2}(1 / 2) = 1 / 2`.

4. **Route D — Surviving Canonical Multiplicity Core: CM Torsion Power-Sharing Jump, Unconditional Noncommutative Fast/Slow Belyi–Beta Filter, Ordered Slope-Window Factorization + One-Slot Cancellation, & Scale-Shell `(X, q X]` Calibration**
   (`twoShare_baseline_subtraction_card`, `cmTorsion_powerShare_cardinality_jump`,
   `belyiBetaPoly_noncomm_fastSlow_elimination`, `orderedSlope_threeWindow_uniqueness`,
   `orderedSlope_window_oneSlot_vanishing`, `ScaleCalibratedCMShtukaWindow`,
   `scaleCalibratedCMShtukaWindow_bounds`):
   - Zero-sum two-share baseline subtraction (`|G|` vs. `|G|^2`) and `q`-fold cardinality jump
     (`q^(m + 1)` revealed-shift states vs. `q^(m + 2)` Frobenius power-shared states at constant
     visible share budget `q^(m + 1)`);
   - **Unconditional Noncommutative Fast/Slow Belyi–Beta Elimination**: removes the `Commute M W`
     assumption completely—in **any** noncommutative `[Ring A]`, for **any** `M * M = M` and **any**
     `W : ℕ → A` with `W 0 = 1`, ordered moments `S_n = ∑_{i ≤ n} C(n, i) W_i M^(n - i)` satisfy
     `M = ∑_{n = k}^{2k - 1} a_n S_n + ∑_{i = k}^{2k - 1} W_i (-a_i + (1 + (-1)^i) a_i M)`,
     eliminating `W_1, ..., W_{k - 1}` identically with coefficients bounded by `2 · 3^(2k - 1)`
     and top odd `M`-coefficient equal to `0`;
   - **Atkinson–Spitzer Ordered Slope-Window Uniqueness & One-Slot Cancellation**: unique decreasing
     3-window slope factorization `E = H * M * L` into `[b, ∞)`, `[a, b)`, `(-∞, a)` on
     `PolarizedSeries`, proving `(polInv M) B = 0` for every subset `B` containing an external-slope
     commuting slot `r₀`;
   - **Scale-Shell `(X, q X]` Calibrated CM Window**: localizes split primes to one `q`-adic shell
     `X < p ≤ q X`, proving `|S| · log(q X) > (q / 2) log q` and pairwise log-slope width `< log q`.
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators Classical Matrix Polynomial ZMod
open Polynomial Matrix

/-! ## Section 1. Route A — CM Twist Rescaling to Infinity & Two-Point `α^m`-Coset Conservation Ceiling -/

/-- The CM-rescaled lemniscatic Weierstrass equation `V^2 = U^3 - α^(4m) U`. -/
def cmTwistCurveEquation {R : Type*} [CommRing R] (α : R) (m : ℕ) (U V : R) : Prop :=
  V ^ 2 = U ^ 3 - α ^ (4 * m) * U

/-- **CM Twist Rescaling Isomorphism & Adelic Discriminant Balance**:
1. Over any commutative ring `R`, `(u, v) ↦ (α^(2m) u, α^(3m) v)` maps every solution of
   `v^2 = u^3 - u` to a solution of `V^2 = U^3 - α^(4m) U`.
2. For any Gaussian integer `α ∈ ℤ[i]` of norm `q = N(α)` and any integer `p` coprime to `q`,
   `α^m` has an explicit inverse `β ∈ ℤ[i]` modulo `(p : ℤ[i])` (`(p : ℤ[i]) ∣ α^m * β - 1`),
   so the rescaling is an isomorphism at every prime `p ∤ q`.
3. The discriminant scaling factor `α^(12m)` has Gaussian norm `N(α^(12m)) = q^(12m)` (exact
   1-for-1 Arakelov conservation between `α`-adic valuation and archimedean scale). -/
theorem cmTwistRescaling_isomorphism_and_adelic_balance :
    (∀ {R : Type*} [CommRing R] (α : R) (m : ℕ) {u v : R},
      v ^ 2 = u ^ 3 - u → cmTwistCurveEquation α m (α ^ (2 * m) * u) (α ^ (3 * m) * v)) ∧
    (∀ {α : GaussianInt} {q : ℕ}, Zsqrtd.norm α = (q : ℤ) → ∀ (m p : ℕ),
      Nat.Coprime p q → ∃ β : GaussianInt, (p : GaussianInt) ∣ α ^ m * β - 1) ∧
    (∀ {α : GaussianInt} {q : ℕ}, Zsqrtd.norm α = (q : ℤ) → ∀ m : ℕ,
      Zsqrtd.norm (α ^ (12 * m)) = (q : ℤ) ^ (12 * m)) := by
  have hnorm_pow : ∀ (α : GaussianInt) (k : ℕ), Zsqrtd.norm (α ^ k) = (Zsqrtd.norm α) ^ k := by
    intro α k
    induction k with
    | zero => simp [Zsqrtd.norm]
    | succ k ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]
  refine ⟨?_, ?_, ?_⟩
  · intro R _ α m u v hcurve
    unfold cmTwistCurveEquation
    have hV : (α ^ (3 * m) * v) ^ 2 = α ^ (6 * m) * v ^ 2 := by
      rw [mul_pow, ← pow_mul, show 3 * m * 2 = 6 * m by omega]
    have hU3 : (α ^ (2 * m) * u) ^ 3 = α ^ (6 * m) * u ^ 3 := by
      rw [mul_pow, ← pow_mul, show 2 * m * 3 = 6 * m by omega]
    have hU1 : α ^ (4 * m) * (α ^ (2 * m) * u) = α ^ (6 * m) * u := by
      rw [← mul_assoc, ← pow_add, show 4 * m + 2 * m = 6 * m by omega]
    rw [hV, hU3, hU1, hcurve]
    ring
  · intro α q hnorm m p hcop
    have hmul_star : α * star α = (q : GaussianInt) := by
      have h1 : α * star α = ((Zsqrtd.norm α : ℤ) : GaussianInt) := by
        ext
        · simp [Zsqrtd.norm]
        · simp [Zsqrtd.norm]; ring
      rw [h1, hnorm]
      simp
    have hpow_q : α ^ m * (star α) ^ m = ((q ^ m : ℕ) : GaussianInt) := by
      rw [← mul_pow, hmul_star, Nat.cast_pow]
    have hcop_pow : Nat.Coprime p (q ^ m) := hcop.pow_right m
    have hbez : (1 : ℤ) =
        (p : ℤ) * Nat.gcdA p (q ^ m) + ((q ^ m : ℕ) : ℤ) * Nat.gcdB p (q ^ m) := by
      have hab := Nat.gcd_eq_gcd_ab p (q ^ m)
      rw [hcop_pow] at hab
      simpa using hab
    refine ⟨(Nat.gcdB p (q ^ m) : GaussianInt) * (star α) ^ m, ?_⟩
    refine ⟨-(Nat.gcdA p (q ^ m) : GaussianInt), ?_⟩
    have hbezG : (1 : GaussianInt) =
        (p : GaussianInt) * (Nat.gcdA p (q ^ m) : GaussianInt) +
          ((q ^ m : ℕ) : GaussianInt) * (Nat.gcdB p (q ^ m) : GaussianInt) := by
      have hc := congrArg (Int.cast : ℤ → GaussianInt) hbez
      simpa using hc
    calc α ^ m * ((Nat.gcdB p (q ^ m) : GaussianInt) * (star α) ^ m) - 1
        = (α ^ m * (star α) ^ m) * (Nat.gcdB p (q ^ m) : GaussianInt) - 1 := by ring
      _ = ((q ^ m : ℕ) : GaussianInt) * (Nat.gcdB p (q ^ m) : GaussianInt) - 1 := by rw [hpow_q]
      _ = (p : GaussianInt) * (-(Nat.gcdA p (q ^ m) : GaussianInt)) := by
            linear_combination -hbezG
  · intro α q hnorm m
    rw [hnorm_pow, hnorm]

/-- Evaluation point `z = r + α^m v ∈ ℤ[i]` in the `α^m`-coset of residue `r`. -/
def cmCosetPoint (α : GaussianInt) (m : ℕ) (r v : GaussianInt) : GaussianInt :=
  r + α ^ m * v

/-- **Two-Point `α^m`-Coset Cross-Difference Conservation Ceiling**:
For `z_{a, v} = r_a + α^m v ∈ ℤ[i]` with `Zsqrtd.norm α = q`:
1. *Intra-coset saving*: `α^m ∣ (cmCosetPoint α m r v₂ - cmCosetPoint α m r v₁)`;
2. *Zero cross-coset `α`-adic saving*: whenever `m ≥ 1` and `¬(α ∣ r₂ - r₁)`,
   `¬(α ∣ cmCosetPoint α m r₂ v₂ - cmCosetPoint α m r₁ v₁)` for **all** `v₁, v₂ ∈ ℤ[i]`;
3. *Uncompressed cross-coset archimedean height*:
   `(√q)^m * ‖v₂ - v₁‖_ℂ - ‖r₂ - r₁‖_ℂ ≤ ‖cmCosetPoint α m r₂ v₂ - cmCosetPoint α m r₁ v₁‖_ℂ`. -/
theorem twoPoint_cmCoset_crossDiff_conservation_ceiling
    {α : GaussianInt} {q : ℕ} (hnorm : Zsqrtd.norm α = (q : ℤ)) :
    (∀ (m : ℕ) (r v₁ v₂ : GaussianInt),
      α ^ m ∣ cmCosetPoint α m r v₂ - cmCosetPoint α m r v₁) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ {r₁ r₂ : GaussianInt}, ¬(α ∣ r₂ - r₁) →
      ∀ v₁ v₂ : GaussianInt, ¬(α ∣ cmCosetPoint α m r₂ v₂ - cmCosetPoint α m r₁ v₁)) ∧
    (∀ (m : ℕ) (r₁ r₂ v₁ v₂ : GaussianInt),
      (Real.sqrt (q : ℝ)) ^ m * ‖((v₂ - v₁ : GaussianInt) : ℂ)‖ -
          ‖((r₂ - r₁ : GaussianInt) : ℂ)‖ ≤
        ‖((cmCosetPoint α m r₂ v₂ - cmCosetPoint α m r₁ v₁ : GaussianInt) : ℂ)‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m r v₁ v₂
    refine ⟨v₂ - v₁, ?_⟩
    unfold cmCosetPoint
    ring
  · intro m hm r₁ r₂ hnot v₁ v₂ hdvd
    apply hnot
    have hsplit : α ^ m = α * α ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    have htail : α ∣ α ^ m * (v₂ - v₁) := ⟨α ^ (m - 1) * (v₂ - v₁), by rw [hsplit]; ring⟩
    have hrew : r₂ - r₁ =
        (cmCosetPoint α m r₂ v₂ - cmCosetPoint α m r₁ v₁) - α ^ m * (v₂ - v₁) := by
      unfold cmCosetPoint; ring
    rw [hrew]
    exact dvd_sub hdvd htail
  · intro m r₁ r₂ v₁ v₂
    have hα_norm : ‖(α : ℂ)‖ = Real.sqrt (q : ℝ) := by
      have hsq : ‖(α : ℂ)‖ ^ 2 = (q : ℝ) := by
        have h1 : (q : ℝ) = (Zsqrtd.norm α : ℝ) := by exact_mod_cast hnorm.symm
        have h2 : Zsqrtd.norm α = α.re ^ 2 + α.im ^ 2 := by simp only [Zsqrtd.norm]; ring
        rw [h1, h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
        push_cast; ring
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    let Δ : GaussianInt := cmCosetPoint α m r₂ v₂ - cmCosetPoint α m r₁ v₁
    have hcast : (Δ : ℂ) = ((r₂ - r₁ : GaussianInt) : ℂ) +
        (α : ℂ) ^ m * ((v₂ - v₁ : GaussianInt) : ℂ) := by
      have hΔ : Δ = (r₂ - r₁) + α ^ m * (v₂ - v₁) := by unfold Δ cmCosetPoint; ring
      change GaussianInt.toComplex Δ =
        GaussianInt.toComplex (r₂ - r₁) +
          (GaussianInt.toComplex α) ^ m * GaussianInt.toComplex (v₂ - v₁)
      rw [hΔ, map_add, map_mul, map_pow]
    have htri : ‖(α : ℂ) ^ m * ((v₂ - v₁ : GaussianInt) : ℂ)‖ ≤
        ‖(Δ : ℂ)‖ + ‖((r₂ - r₁ : GaussianInt) : ℂ)‖ := by
      have hsub : (α : ℂ) ^ m * ((v₂ - v₁ : GaussianInt) : ℂ) =
          (Δ : ℂ) - ((r₂ - r₁ : GaussianInt) : ℂ) := by linear_combination -hcast
      rw [hsub]
      exact norm_sub_le _ _
    rw [norm_mul, norm_pow, hα_norm] at htri
    dsimp [Δ] at htri
    linarith

/-! ## Section 2. Route B — Unitary CM Theta–Fourier Intertwiner & Quasi-Idempotent Denominator Cost -/

/-- The discrete Fourier / theta matrix `F_N` over `ZMod N`, with `(F_N)_{j, k} = stdAddChar (j * k)`. -/
def cmDftMatrix (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun j k => (ZMod.stdAddChar (j * k) : ℂ)

/-- The multiplicative dilation permutation matrix `T_u` (`u ∈ (ZMod N)ˣ`), modeling `τ_p` on
`N`-torsion classes for `Nat.Coprime p N`. -/
def cmDilationMatrix (N : ℕ) (u : (ZMod N)ˣ) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun j k => if k = (u : ZMod N) * j then 1 else 0

private lemma stdAddChar_star_eq_neg {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar x : ℂ) = (ZMod.stdAddChar (-x) : ℂ) := by
  have hnorm : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe (ZMod.toCircle x)
  have hne0 : (ZMod.stdAddChar x : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hmul_conj : (ZMod.stdAddChar x : ℂ) * star (ZMod.stdAddChar x : ℂ) = 1 := by
    change (ZMod.stdAddChar x : ℂ) * (starRingEnd ℂ) (ZMod.stdAddChar x : ℂ) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  have hmul_neg : (ZMod.stdAddChar x : ℂ) * (ZMod.stdAddChar (-x) : ℂ) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  exact mul_left_cancel₀ hne0 (hmul_conj.trans hmul_neg.symm)

private lemma stdAddChar_orthogonality_sum {N : ℕ} [NeZero N] (d : ZMod N) :
    (∑ k : ZMod N, (ZMod.stdAddChar (k * d) : ℂ)) = if d = 0 then (N : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [AddChar.map_zero_eq_one, ZMod.card N]
  · rw [if_neg hd]
    have hchar_ne1 : (ZMod.stdAddChar d : ℂ) ≠ 1 := by
      intro h1
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply] at h1
      have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d.val : ℂ) / (N : ℂ)) = 1 := by
        simpa using h1
      rw [Complex.exp_eq_one_iff] at hexp
      rcases hexp with ⟨m, hm⟩
      have h2piI_ne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hval_C : (d.val : ℂ) = (m : ℂ) * (N : ℂ) := by
        apply mul_left_cancel₀ h2piI_ne
        have hmulN := congrArg (fun z : ℂ => z * (N : ℂ)) hm
        dsimp at hmulN
        rw [div_mul_cancel₀ _ hN_ne] at hmulN
        linear_combination hmulN
      have hval_Z : (d.val : ℤ) = m * (N : ℤ) := by exact_mod_cast hval_C
      have hlt : (d.val : ℤ) < (N : ℤ) := by exact_mod_cast d.val_lt
      have hnonneg : (0 : ℤ) ≤ (d.val : ℤ) := Nat.cast_nonneg d.val
      have hN_pos : (0 : ℤ) < (N : ℤ) := by
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
      have hm0 : m = 0 := by
        rcases lt_trichotomy m 0 with hneg | hzero | hpos
        · have hm_le : m ≤ -1 := by omega
          have hprod : m * (N : ℤ) ≤ (-1) * (N : ℤ) :=
            Int.mul_le_mul_of_nonneg_right hm_le hN_pos.le
          omega
        · exact hzero
        · have hm_ge : 1 ≤ m := by omega
          have hprod : 1 * (N : ℤ) ≤ m * (N : ℤ) :=
            Int.mul_le_mul_of_nonneg_right hm_ge hN_pos.le
          omega
      rw [hm0, zero_mul] at hval_Z
      have hd_val0 : d.val = 0 := by exact_mod_cast hval_Z
      exact hd ((ZMod.val_eq_zero d).mp hd_val0)
    let S : ℂ := ∑ k : ZMod N, (ZMod.stdAddChar (k * d) : ℂ)
    have hshift : S * (ZMod.stdAddChar d : ℂ) = S := by
      dsimp [S]
      rw [Finset.sum_mul]
      have hstep : (∑ k : ZMod N, (ZMod.stdAddChar (k * d) : ℂ) * (ZMod.stdAddChar d : ℂ)) =
          ∑ k : ZMod N, (ZMod.stdAddChar ((k + 1) * d) : ℂ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← AddChar.map_add_eq_mul, add_one_mul]
      rw [hstep]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
        (fun x : ZMod N => (ZMod.stdAddChar (x * d) : ℂ))
    have hzero_prod : S * ((ZMod.stdAddChar d : ℂ) - 1) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero_prod).resolve_right (sub_ne_zero.mpr hchar_ne1)

/-- **Unitary CM Theta–Fourier Intertwining Theorem**:
For every modulus `N ≥ 1` (`[NeZero N]`) and every invertible multiplier `u ∈ (ZMod N)ˣ`:
1. `(cmDftMatrix N)ᴴ * cmDftMatrix N = (N : ℂ) • 1` (quasi-unitarity of `F_N`, zero height growth
   beyond fixed `N`);
2. `(cmDilationMatrix N u)ᴴ * cmDilationMatrix N u = 1` (exact unitarity of prime-dilation `T_u`);
3. `cmDftMatrix N * cmDilationMatrix N u = cmDilationMatrix N u⁻¹ * cmDftMatrix N`
   (Fourier–dilation intertwining: primal multiplication by `u` becomes dual multiplication by `u⁻¹`). -/
theorem cmDftMatrix_unitary_and_dilation_intertwining (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    (cmDftMatrix N).conjTranspose * cmDftMatrix N =
        (N : ℂ) • (1 : Matrix (ZMod N) (ZMod N) ℂ) ∧
      (cmDilationMatrix N u).conjTranspose * cmDilationMatrix N u = 1 ∧
      cmDftMatrix N * cmDilationMatrix N u = cmDilationMatrix N u⁻¹ * cmDftMatrix N := by
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cmDftMatrix, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hsum : (∑ k : ZMod N, star (ZMod.stdAddChar (k * i) : ℂ) * (ZMod.stdAddChar (k * j) : ℂ)) =
        ∑ k : ZMod N, (ZMod.stdAddChar (k * (j - i)) : ℂ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [stdAddChar_star_eq_neg, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hsum, stdAddChar_orthogonality_sum (j - i)]
    by_cases hij : i = j
    · subst hij; simp
    · have hsub : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
      simp [hij, hsub]
  · apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cmDilationMatrix, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * i)]
    · have hi_eq : i = (u : ZMod N) * (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * i) := by
        rw [← mul_assoc, Units.mul_inv, one_mul]
      rw [if_pos hi_eq, star_one, one_mul]
      have hj_iff : (j = (u : ZMod N) * (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * i)) ↔ (i = j) := by
        rw [← mul_assoc, Units.mul_inv, one_mul, eq_comm]
      by_cases hij : i = j
      · rw [if_pos (hj_iff.mpr hij), if_pos hij]
      · rw [if_neg (mt hj_iff.mp hij), if_neg hij]
    · intro k _ hkne
      have hne_i : i ≠ (u : ZMod N) * k := by
        intro hi
        apply hkne
        rw [hi, ← mul_assoc, Units.inv_mul, one_mul]
      rw [if_neg hne_i, star_zero, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, cmDftMatrix, cmDilationMatrix, Matrix.of_apply]
    have hlhs :
        (∑ k : ZMod N, (ZMod.stdAddChar (i * k) : ℂ) * (if j = (u : ZMod N) * k then 1 else 0)) =
        (ZMod.stdAddChar (i * ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * j) : ℂ) := by
      rw [Finset.sum_eq_single (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * j)]
      · have heq : j = (u : ZMod N) * (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * j) := by
          rw [← mul_assoc, Units.mul_inv, one_mul]
        rw [if_pos heq, mul_one, ← mul_assoc]
      · intro k _ hkne
        have hne : j ≠ (u : ZMod N) * k := by
          intro hj
          apply hkne
          rw [hj, ← mul_assoc, Units.inv_mul, one_mul]
        rw [if_neg hne, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    have hrhs :
        (∑ k : ZMod N,
          (if k = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * i then (1 : ℂ) else 0) *
            (ZMod.stdAddChar (k * j) : ℂ)) =
        (ZMod.stdAddChar ((((u⁻¹ : (ZMod N)ˣ) : ZMod N) * i) * j) : ℂ) := by
      rw [Finset.sum_eq_single (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * i)]
      · simp
      · intro k _ hkne
        rw [if_neg hkne, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hlhs, hrhs]
    congr 1
    ring

/-- Homogenized order-`m` Belyi–Beta evaluation in any (possibly noncommutative) unital ring `A`
with denominator scale `d ∈ ℤ`:
`B_m(M, d) = ∑_{j = 0}^{m - 1} C(2m - 1, m + j) M^(m + j) (d - M)^(m - 1 - j)`. -/
def belyiBetaQuasiEval {A : Type*} [Ring A] (m : ℕ) (M : A) (d : ℤ) : A :=
  ∑ j ∈ Finset.range m,
    ((2 * m - 1).choose (m + j) : A) * M ^ (m + j) * ((d : A) - M) ^ (m - 1 - j)

/-- **Quasi-Idempotent Denominator Cost Theorem**:
In **any** (possibly noncommutative) unital ring `A`, whenever `M ∈ A` satisfies `M * M = (d : A) * M`
(such as an integer-cleared Fourier/character projector of denominator `d = N`), homogenized
order-`m` Belyi–Beta (`m ≥ 1`) collapses identically to
`belyiBetaQuasiEval m M d = ((d^(2m - 2) : ℤ) : A) * M`:
- rational character projectors (`d = N > 1`) pay an exponential denominator tax `N^(2m - 2)`;
- genuine integral idempotents (`d = 1`, `M * M = M`) pay `1^(2m - 2) = 1` (zero denominator tax). -/
theorem belyiBetaHomog_quasiIdempotent_denominator_cost {A : Type*} [Ring A]
    {m : ℕ} (hm : 1 ≤ m) {M : A} (d : ℤ) (hM : M * M = (d : A) * M) :
    belyiBetaQuasiEval m M d = (((d ^ (2 * m - 2) : ℤ)) : A) * M := by
  have hM_pow : ∀ k : ℕ, M ^ (k + 1) = (((d ^ k : ℤ)) : A) * M := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ih, mul_assoc, hM, ← mul_assoc, ← Int.cast_mul, pow_succ]
  have hM_ann : M * ((d : A) - M) = 0 := by
    rw [mul_sub, ← (Commute.intCast_left : Commute (d : A) M).eq, hM, sub_self]
  unfold belyiBetaQuasiEval
  rw [Finset.sum_eq_single (m - 1)]
  · have htop : m + (m - 1) = (2 * m - 2) + 1 := by omega
    have hsub0 : m - 1 - (m - 1) = 0 := Nat.sub_self (m - 1)
    have hchoose : (2 * m - 1).choose (m + (m - 1)) = 1 := by
      rw [show m + (m - 1) = 2 * m - 1 by omega]
      exact Nat.choose_self _
    rw [hchoose, hsub0, pow_zero, mul_one, Nat.cast_one, one_mul, htop, hM_pow (2 * m - 2)]
  · intro j hj hj_ne
    have hj_lt : j < m - 1 := by
      have := Finset.mem_range.mp hj
      omega
    have hpos_left : m + j = (m + j - 1) + 1 := by omega
    have hpos_right : m - 1 - j = 1 + (m - 2 - j) := by omega
    rw [hpos_left, pow_succ, hpos_right, pow_add, pow_one]
    calc ((2 * m - 1).choose (m + j - 1 + 1) : A) * (M ^ (m + j - 1) * M) *
            (((d : A) - M) * ((d : A) - M) ^ (m - 2 - j))
        = ((2 * m - 1).choose (m + j - 1 + 1) : A) * M ^ (m + j - 1) *
            (M * ((d : A) - M)) * ((d : A) - M) ^ (m - 2 - j) := by
              simp only [mul_assoc]
      _ = 0 := by rw [hM_ann, mul_zero, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-! ## Section 3. Route C — Conformal `𝔽_{1^4}` Belyi Quotient `x = u^2` & Global Bounded-`[0, 1]` Belyi–Beta Frobenius Lift -/

/-- **Lemniscatic `μ_4 = (𝔽_{1^4})ˣ` Belyi Quotient `x(u) = u^2` & `y(u, v) = u v^2`**:
On `v^2 = u^3 - u`, the CM quarter-turn automorphism `[i](u, v) = (-u, i v)` generates the
`μ_4 = {1, -1, i, -i}` action (`ker δ_p \ {0}`). The quotient coordinates `x = u^2` and `y = u v^2`:
1. Preserve the curve equation under `[i](u, v) = (-u, gaussianI * v)` and keep both `x = u^2` and
   `y = u * v^2` strictly `μ_4`-invariant;
2. Map the three finite Weierstrass branch points `{0, 1, -1}` onto the two finite Belyi branch
   legs `{0, 1}`;
3. Satisfy `u * v^2 = u^2 * (u^2 - 1)` (`y = x (x - 1)`) and `(u * v)^4 = (u^2)^3 * (u^2 - 1)^2`
   on `v^2 = u^3 - u`. -/
theorem lemniscatic_mu4_belyiQuotient_legs :
    (∀ u v : GaussianInt,
      v ^ 2 = u ^ 3 - u →
        (gaussianI * v) ^ 2 = (-u) ^ 3 - (-u) ∧
        (-u) ^ 2 = u ^ 2 ∧
        (-u) * (gaussianI * v) ^ 2 = u * v ^ 2) ∧
    ((0 : GaussianInt) ^ 2 = 0 ∧ (1 : GaussianInt) ^ 2 = 1 ∧ (-1 : GaussianInt) ^ 2 = 1) ∧
    (∀ {R : Type*} [CommRing R] {u v : R},
      v ^ 2 = u ^ 3 - u →
        u * v ^ 2 = u ^ 2 * (u ^ 2 - 1) ∧
        (u * v) ^ 4 = (u ^ 2) ^ 3 * (u ^ 2 - 1) ^ 2) := by
  have hi2 : gaussianI ^ 2 = -1 := by
    rw [sq]; ext <;> simp [gaussianI]
  refine ⟨?_, ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  · intro u v hcurve
    refine ⟨?_, by ring, ?_⟩
    · calc (gaussianI * v) ^ 2 = gaussianI ^ 2 * v ^ 2 := by ring
        _ = -1 * (u ^ 3 - u) := by rw [hi2, hcurve]
        _ = (-u) ^ 3 - (-u) := by ring
    · calc (-u) * (gaussianI * v) ^ 2 = (-u) * (gaussianI ^ 2 * v ^ 2) := by ring
        _ = (-u) * (-1 * v ^ 2) := by rw [hi2]
        _ = u * v ^ 2 := by ring
  · intro R _ u v hcurve
    refine ⟨?_, ?_⟩
    · rw [hcurve]; ring
    · calc (u * v) ^ 4 = u ^ 4 * (v ^ 2) ^ 2 := by ring
        _ = u ^ 4 * (u ^ 3 - u) ^ 2 := by rw [hcurve]
        _ = (u ^ 2) ^ 3 * (u ^ 2 - 1) ^ 2 := by ring

private lemma nat_prime_dvd_choose_between {p k : ℕ} (hp : Nat.Prime p)
    (hk_pos : 0 < k) (hk_lt : k < p) :
    p ∣ p.choose k := by
  have hnot_fac : ∀ n : ℕ, n < p → ¬(p ∣ n.factorial) := by
    intro n
    induction n with
    | zero =>
        intro _ h
        exact hp.not_dvd_one h
    | succ n ih =>
        intro hlt h
        rw [Nat.factorial_succ] at h
        rcases hp.dvd_mul.mp h with h1 | h2
        · have hle := Nat.le_of_dvd (by omega : 0 < n + 1) h1
          omega
        · exact ih (by omega) h2
  have hfac := Nat.choose_mul_factorial_mul_factorial hk_lt.le
  have hdvd_prod : p ∣ p.choose k * k.factorial * (p - k).factorial := by
    rw [hfac]
    exact Nat.dvd_factorial hp.pos le_rfl
  have hnot_k : ¬(p ∣ k.factorial) := hnot_fac k hk_lt
  have hnot_pk : ¬(p ∣ (p - k).factorial) := hnot_fac (p - k) (by omega)
  rcases hp.dvd_mul.mp hdvd_prod with hleft | hright
  · rcases hp.dvd_mul.mp hleft with hchoose | hk
    · exact hchoose
    · exact absurd hk hnot_k
  · exact absurd hright hnot_pk

/-- **Exact `ℤ[X]` Frobenius Congruence of `belyiBetaPoly ((p + 1) / 2)`**:
For **every** odd prime `p`, setting `m = (p + 1) / 2` gives `2m - 1 = p`, and in `ℤ[X]` the
constant prime polynomial `C (p : ℤ)` divides `belyiBetaPoly ((p + 1) / 2) - X ^ p`. -/
theorem belyiBetaPoly_sub_X_pow_dvd_by_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    C (p : ℤ) ∣ belyiBetaPoly ((p + 1) / 2) - (X : ℤ[X]) ^ p := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  let m : ℕ := (p + 1) / 2
  have hm_ge2 : 2 ≤ m := by dsimp [m]; omega
  have h2m : 2 * m - 1 = p := by dsimp [m]; omega
  have hm_succ : m = (m - 1) + 1 := by omega
  change C (p : ℤ) ∣ belyiBetaPoly m - (X : ℤ[X]) ^ p
  unfold belyiBetaPoly belyiBetaHomog
  have hrange : Finset.range m = Finset.range ((m - 1) + 1) := congrArg Finset.range hm_succ
  rw [hrange, Finset.sum_range_succ, h2m]
  have htop :
      (((p.choose (m + (m - 1)) : ℕ) : ℤ[X]) * X ^ (m + (m - 1)) *
          (1 - X) ^ (m - 1 - (m - 1))) =
        (X : ℤ[X]) ^ p := by
    have hidx : m + (m - 1) = p := by omega
    have hzero : m - 1 - (m - 1) = 0 := Nat.sub_self (m - 1)
    rw [hidx, hzero, Nat.choose_self, pow_zero, mul_one, Nat.cast_one, one_mul]
  rw [htop, add_sub_cancel_right]
  refine Finset.dvd_sum fun j hj => ?_
  have hj_lt : j < m - 1 := Finset.mem_range.mp hj
  have hk_pos : 0 < m + j := by omega
  have hk_lt : m + j < p := by omega
  rcases nat_prime_dvd_choose_between hp hk_pos hk_lt with ⟨q_j, hq_j⟩
  refine ⟨C (q_j : ℤ) * X ^ (m + j) * (1 - X) ^ (m - 1 - j), ?_⟩
  have hC : (((p.choose (m + j) : ℕ) : ℤ[X])) = C (p : ℤ) * C (q_j : ℤ) := by
    rw [hq_j, Nat.cast_mul, ← C_eq_natCast, ← C_eq_natCast]
  rw [hC]
  ring

/-- **Global Bounded-`[0, 1]` Belyi–Beta Polynomial Lifting Borger's CM `Λ`-Ring Frobenius Across All Odd Primes**:
For **every** odd prime `p` (both split `p ≡ 1 (mod 4)` and inert `p ≡ 3 (mod 4)`):
1. In `(ZMod p)[X]`, `b_{(p + 1) / 2}(X) = X^p` identically;
2. On `ℤ[i]`, one single real polynomial `b_{(p + 1) / 2}(z)` computes Borger's CM `Λ`-ring Adams
   operator `gaussianLambdaPsi p z` (`z` at split primes, `star z` at inert primes) modulo `p`:
   `∀ z : GaussianInt, (p : GaussianInt) ∣ aeval z (belyiBetaPoly ((p + 1) / 2)) - gaussianLambdaPsi p z`;
3. On `ℝ`, `b_{(p + 1) / 2}` maps `[0, 1] → [0, 1]` (`0 ≤ b_{(p + 1) / 2}(x) ≤ 1` for all
   `x ∈ [0, 1]`) and fixes the symmetric midpoint `b_{(p + 1) / 2}(1 / 2) = 1 / 2`. -/
theorem belyiBetaPoly_half_prime_add_one_frobenius_lift {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    Polynomial.map (Int.castRingHom (ZMod p)) (belyiBetaPoly ((p + 1) / 2)) =
        (X : (ZMod p)[X]) ^ p ∧
      (∀ z : GaussianInt,
        (p : GaussianInt) ∣ aeval z (belyiBetaPoly ((p + 1) / 2)) - gaussianLambdaPsi p z) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        0 ≤ aeval x (belyiBetaPoly ((p + 1) / 2)) ∧
          aeval x (belyiBetaPoly ((p + 1) / 2)) ≤ 1) ∧
      aeval (1 / 2 : ℝ) (belyiBetaPoly ((p + 1) / 2)) = 1 / 2 := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have hm1 : 1 ≤ (p + 1) / 2 := by omega
  rcases belyiBetaPoly_sub_X_pow_dvd_by_prime hp hp2 with ⟨Q, hQ⟩
  have haeval_real : ∀ x : ℝ,
      aeval x (belyiBetaPoly ((p + 1) / 2)) = belyiBetaHomog ((p + 1) / 2) x (1 : ℝ) := by
    intro x
    simp only [belyiBetaPoly, belyiBetaHomog, map_sum, map_mul, map_pow, map_sub, map_one,
      map_natCast, aeval_X]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hQ
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C] at hmap
    have hp0 : (Int.castRingHom (ZMod p)) (p : ℤ) = 0 := by simp
    rw [hp0, C_0, zero_mul] at hmap
    exact sub_eq_zero.mp hmap
  · intro z
    have hpoly_dvd : (p : GaussianInt) ∣ aeval z (belyiBetaPoly ((p + 1) / 2)) - z ^ p := by
      refine ⟨aeval z Q, ?_⟩
      have hev := congrArg (aeval z) hQ
      rw [map_sub, map_pow, aeval_X, map_mul, aeval_C] at hev
      simpa using hev
    have hcm_dvd : (p : GaussianInt) ∣ gaussianLambdaPsi p z - z ^ p :=
      ⟨gaussianBuiumDeriv p z, (mul_gaussianBuiumDeriv hp hp2 z).symm⟩
    have hrew : aeval z (belyiBetaPoly ((p + 1) / 2)) - gaussianLambdaPsi p z =
        (aeval z (belyiBetaPoly ((p + 1) / 2)) - z ^ p) - (gaussianLambdaPsi p z - z ^ p) := by
      ring
    rw [hrew]
    exact dvd_sub hpoly_dvd hcm_dvd
  · intro x hx0 hx1
    rw [haeval_real x]
    exact belyiBetaHomog_unit_bound hm1 hx0 hx1
  · rw [haeval_real (1 / 2 : ℝ)]
    have hrefl := (belyiBetaHomog_multiplicity hm1 (1 / 2 : ℝ) (1 : ℝ)).2.1
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, one_pow] at hrefl
    linarith

/-! ## Section 4. Route D — Surviving Canonical Multiplicity Core -/

/-- **Zero-Sum Two-Share Baseline Subtraction Theorem**:
On any finite additive group `G`, constraining a two-share state `(w, z) ∈ G × G` to the zero-sum
baseline `w + z = 0` cuts the state space from `|G|^2` down to `|G|`. -/
theorem twoShare_baseline_subtraction_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (Finset.univ.filter (fun wz : G × G => wz.1 + wz.2 = 0)).card = Fintype.card G ∧
      Fintype.card (G × G) = Fintype.card G ^ 2 := by
  refine ⟨?_, by rw [Fintype.card_prod, sq]⟩
  have himg : (Finset.univ : Finset G).image (fun w : G => (w, -w)) =
      Finset.univ.filter (fun wz : G × G => wz.1 + wz.2 = 0) := by
    ext ⟨w, z⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨x, rfl, rfl⟩
      exact add_neg_cancel x
    · intro h0
      exact ⟨w, rfl, (eq_neg_of_add_eq_zero_right h0).symm⟩
  rw [← himg, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Finset.card_univ]

/-- **CM Torsion Power-Sharing Cardinality Jump (`q^(m + 1)` vs. `q^(m + 2)`)**:
For any radix `q ≥ 2` (such as `q = N(α)` for a split Gaussian prime CM endomorphism `[α]` of
`v^2 = u^3 - u`) and level `m : ℕ`:
1. The visible `w`-share state space `Fin (q^m) × Fin q` has cardinality `q^(m + 1)`;
2. Under a revealed shift `(u, c) ↦ (u, c, u + q^m c)`, the triple `(u, c, y)` takes only
   `q^(m + 1)` values (zero rank gain beyond the visible share);
3. Under Frobenius `m`-th power sharing—where `z = b^m` contributes an independent coarse carry
   `t ∈ Fin q` while requiring zero extra visible `z`-share coordinates—the triple
   `(u_w, c_w, u_w + q^m ((c_w + t) mod q))` takes `q^(m + 2) = q · q^(m + 1) > q^(m + 1)`
   distinct values. -/
theorem cmTorsion_powerShare_cardinality_jump {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    Fintype.card (Fin (q ^ m) × Fin q) = q ^ (m + 1) ∧
      ((Finset.univ : Finset (Fin (q ^ m) × Fin q)).image
        (fun uc => (uc.1, uc.2, uc.1.1 + q ^ m * uc.2.1))).card = q ^ (m + 1) ∧
      ((Finset.univ : Finset ((Fin (q ^ m) × Fin q) × Fin q)).image
        (fun uct =>
          (uct.1.1, uct.1.2, uct.1.1.1 + q ^ m * ((uct.1.2.1 + uct.2.1) % q)))).card =
        q ^ (m + 2) ∧
      q ^ (m + 1) < q ^ (m + 2) := by
  have hcard1 : Fintype.card (Fin (q ^ m) × Fin q) = q ^ (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_succ]
  have hinj1 : Function.Injective
      (fun uc : Fin (q ^ m) × Fin q => (uc.1, uc.2, uc.1.1 + q ^ m * uc.2.1)) := by
    intro a b h
    ext
    · exact congrArg (fun x => x.1.1) h
    · exact congrArg (fun x => x.2.1.1) h
  have hinj2 : Function.Injective
      (fun uct : (Fin (q ^ m) × Fin q) × Fin q =>
        (uct.1.1, uct.1.2, uct.1.1.1 + q ^ m * ((uct.1.2.1 + uct.2.1) % q))) := by
    intro ⟨⟨u₁, c₁⟩, t₁⟩ ⟨⟨u₂, c₂⟩, t₂⟩ h
    have hu : u₁ = u₂ := (Prod.mk.inj h).1
    have hc : c₁ = c₂ := (Prod.mk.inj (Prod.mk.inj h).2).1
    have hy : u₁.1 + q ^ m * ((c₁.1 + t₁.1) % q) = u₂.1 + q ^ m * ((c₂.1 + t₂.1) % q) :=
      (Prod.mk.inj (Prod.mk.inj h).2).2
    subst hu; subst hc
    have hmul_eq : q ^ m * ((c₁.1 + t₁.1) % q) = q ^ m * ((c₁.1 + t₂.1) % q) :=
      Nat.add_left_cancel hy
    have hqm_pos : 0 < q ^ m := pow_pos (by omega : 0 < q) m
    have hmod_eq : (c₁.1 + t₁.1) % q = (c₁.1 + t₂.1) % q :=
      Nat.mul_left_cancel hqm_pos hmul_eq
    have ht_eq : t₁.1 = t₂.1 := by
      have hc_lt := c₁.2
      have ht1_lt := t₁.2
      have ht2_lt := t₂.2
      by_cases h1 : c₁.1 + t₁.1 < q <;> by_cases h2 : c₁.1 + t₂.1 < q
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_eq
        omega
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (not_lt.mp h2),
          Nat.mod_eq_of_lt (by omega : c₁.1 + t₂.1 - q < q)] at hmod_eq
        omega
      · rw [Nat.mod_eq_sub_mod (not_lt.mp h1),
          Nat.mod_eq_of_lt (by omega : c₁.1 + t₁.1 - q < q),
          Nat.mod_eq_of_lt h2] at hmod_eq
        omega
      · rw [Nat.mod_eq_sub_mod (not_lt.mp h1),
          Nat.mod_eq_of_lt (by omega : c₁.1 + t₁.1 - q < q),
          Nat.mod_eq_sub_mod (not_lt.mp h2),
          Nat.mod_eq_of_lt (by omega : c₁.1 + t₂.1 - q < q)] at hmod_eq
        omega
    ext
    · rfl
    · rfl
    · exact ht_eq
  refine ⟨hcard1, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj1, Finset.card_univ, hcard1]
  · rw [Finset.card_image_of_injective _ hinj2, Finset.card_univ, Fintype.card_prod,
      hcard1, Fintype.card_fin, ← pow_succ]
  · exact Nat.pow_lt_pow_right (by omega : 1 < q) (by omega : m + 1 < m + 2)

/-- The ordered noncommutative fast/slow degree-`n` moment `S_n = ∑_{i = 0}^n C(n, i) W_i M^(n - i)`
in an arbitrary unital ring `A`, placing all fast-window coefficients `W_i` strictly on the left of
the slow idempotent powers `M^(n - i)`. -/
def fastSlowOrderedMoment {A : Type*} [Ring A] (M : A) (W : ℕ → A) (n : ℕ) : A :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : A) * W i * M ^ (n - i)

private lemma coeff_comp_neg_X (Q : ℤ[X]) (i : ℕ) :
    (Q.comp (-X)).coeff i = (-1 : ℤ) ^ i * Q.coeff i := by
  refine Polynomial.induction_on' Q ?_ ?_
  · intro p q hp hq
    rw [add_comp, coeff_add, hp, hq, coeff_add, mul_add]
  · intro n a
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
    have hneg_pow : (-X : ℤ[X]) ^ n = C ((-1 : ℤ) ^ n) * X ^ n := by
      have h1 : (-X : ℤ[X]) = C (-1 : ℤ) * X := by simp
      rw [h1, mul_pow, ← C_pow]
    rw [hneg_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    by_cases hin : i = n
    · subst hin; simp [mul_comm]
    · simp [hin]

private lemma hasseDeriv_belyiBetaPoly_eval_zero_and_one {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i) :
    (hasseDeriv i (belyiBetaPoly k)).eval 0 = (belyiBetaPoly k).coeff i ∧
      (hasseDeriv i (belyiBetaPoly k)).eval 1 = -((-1 : ℤ) ^ i) * (belyiBetaPoly k).coeff i := by
  have hev0 : (hasseDeriv i (belyiBetaPoly k)).eval 0 = (belyiBetaPoly k).coeff i := by
    rw [← taylor_coeff]
    have ht0 : taylor 0 (belyiBetaPoly k) = belyiBetaPoly k := by simp
    rw [ht0]
  refine ⟨hev0, ?_⟩
  rw [← taylor_coeff, taylor_apply]
  have hcomp_eq : ∀ R : ℤ[X], (belyiBetaPoly k).comp R = belyiBetaHomog k R 1 := by
    intro R
    unfold belyiBetaPoly belyiBetaHomog
    simp only [sum_comp, mul_comp, pow_comp, sub_comp, one_comp, X_comp, natCast_comp]
  have hC1 : (X + C 1 : ℤ[X]) = X + 1 := by simp
  have hduality := (belyiBetaHomog_multiplicity hk (X + 1 : ℤ[X]) (1 : ℤ[X])).2.1
  have hsub : (1 : ℤ[X]) - (X + 1) = -X := by ring
  rw [hsub, one_pow, ← hcomp_eq (X + 1), ← hcomp_eq (-X)] at hduality
  have hcoeff := congrArg (fun P : ℤ[X] => P.coeff i) hduality
  dsimp only at hcoeff
  rw [coeff_add, coeff_comp_neg_X, coeff_one, if_neg (by omega : i ≠ 0)] at hcoeff
  rw [hC1]
  linarith

/-- **Unconditional Noncommutative Fast/Slow Belyi–Beta Window Elimination Theorem**:
In **any** (possibly noncommutative) unital ring `A`, for **any** `k ≥ 1`, **any** idempotent
`M ∈ A` (`M * M = M`), and **any** sequence `W : ℕ → A` with `W 0 = 1` (**zero** commutativity
between `W i` and `M` required!):
1. *Exact Elimination of `W_1, ..., W_{k - 1}`*:
   `M = ∑_{n = k}^{2k - 1} (a_n : A) * S_n + ∑_{i = k}^{2k - 1} W_i * ((-a_i : A) + (((1 + (-1)^i) * a_i : ℤ) : A) * M)`,
   where `a_n = (belyiBetaPoly k).coeff n` and `S_n = fastSlowOrderedMoment M W n`;
2. *Explicit Coefficient Height Bound*:
   `∑_{n = 0}^{2k - 1} |a_n| ≤ 3^(2k - 1)`, and for every `i`,
   `|(1 + (-1)^i) * a_i| ≤ 2 * 3^(2k - 1)`;
3. *Top Odd Trailing Cancellation*: at the top degree `i = 2k - 1`,
   `(1 + (-1 : ℤ)^(2k - 1)) * a_{2k - 1} = 0` (the top fast error term `W_{2k - 1}` carries zero
   trailing `M`-factor). -/
theorem belyiBetaPoly_noncomm_fastSlow_elimination {A : Type*} [Ring A]
    {k : ℕ} (hk : 1 ≤ k) {M : A} (hM : M * M = M) (W : ℕ → A) (hW0 : W 0 = 1) :
    let P := belyiBetaPoly k
    (M =
      (∑ n ∈ Finset.Ico k (2 * k), (P.coeff n : A) * fastSlowOrderedMoment M W n) +
        ∑ i ∈ Finset.Ico k (2 * k),
          W i * (((-P.coeff i : ℤ) : A) +
            ((((1 + (-1 : ℤ) ^ i) * P.coeff i : ℤ)) : A) * M)) ∧
    ((∑ n ∈ Finset.range (2 * k), |P.coeff n|) ≤ (3 : ℤ) ^ (2 * k - 1) ∧
      ∀ i ∈ Finset.Ico k (2 * k),
        |(1 + (-1 : ℤ) ^ i) * P.coeff i| ≤ 2 * (3 : ℤ) ^ (2 * k - 1)) ∧
    (1 + (-1 : ℤ) ^ (2 * k - 1)) * P.coeff (2 * k - 1) = 0 := by
  intro P
  rcases belyiBetaPoly_l1_le_three_pow hk with ⟨hlow, hdeg, hl1⟩
  rcases belyiBetaPoly_idempotent_hasseDeriv_filter hk hM with ⟨hP_M, hzero_low, _⟩
  have hP_sum : P = ∑ n ∈ Finset.range (2 * k), monomial n (P.coeff n) := by
    ext m
    rw [finset_sum_coeff]
    by_cases hm : m < 2 * k
    · rw [Finset.sum_eq_single m]
      · simp
      · intro n _ hnm; rw [coeff_monomial, if_neg hnm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
    · dsimp only [P]
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      symm
      refine Finset.sum_eq_zero fun n hn => ?_
      have hne : n ≠ m := by have := Finset.mem_range.mp hn; omega
      rw [coeff_monomial, if_neg hne]
  have hsplit_range : Finset.range (2 * k) = Finset.range k ∪ Finset.Ico k (2 * k) := by
    ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k (2 * k)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hsum_moments :
      (∑ n ∈ Finset.Ico k (2 * k), (P.coeff n : A) * fastSlowOrderedMoment M W n) =
        ∑ i ∈ Finset.range (2 * k), W i * aeval M (hasseDeriv i P) := by
    have hfull :
        (∑ n ∈ Finset.Ico k (2 * k), (P.coeff n : A) * fastSlowOrderedMoment M W n) =
          ∑ n ∈ Finset.range (2 * k), (P.coeff n : A) * fastSlowOrderedMoment M W n := by
      conv_rhs => rw [hsplit_range, Finset.sum_union hdisj]
      have hhead0 : (∑ n ∈ Finset.range k, (P.coeff n : A) * fastSlowOrderedMoment M W n) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [hlow n (Finset.mem_range.mp hn), Int.cast_zero, zero_mul]
      rw [hhead0, zero_add]
    rw [hfull]
    have hext_inner : ∀ n ∈ Finset.range (2 * k),
        (P.coeff n : A) * fastSlowOrderedMoment M W n =
          ∑ i ∈ Finset.range (2 * k),
            W i * ((((n.choose i : ℤ) * P.coeff n : ℤ) : A) * M ^ (n - i)) := by
      intro n hn
      have hn_lt : n < 2 * k := Finset.mem_range.mp hn
      unfold fastSlowOrderedMoment
      have hpad : (∑ i ∈ Finset.range (n + 1), (n.choose i : A) * W i * M ^ (n - i)) =
          ∑ i ∈ Finset.range (2 * k), (n.choose i : A) * W i * M ^ (n - i) := by
        have hlen : 2 * k = (n + 1) + (2 * k - (n + 1)) := by omega
        conv_rhs => rw [hlen, Finset.sum_range_add]
        have htail : (∑ r ∈ Finset.range (2 * k - (n + 1)),
            (n.choose (n + 1 + r) : A) * W (n + 1 + r) * M ^ (n - (n + 1 + r))) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [Nat.choose_eq_zero_of_lt (by omega : n < n + 1 + r), Nat.cast_zero, zero_mul, zero_mul]
        rw [htail, add_zero]
      rw [hpad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcomm : Commute (((n.choose i : ℤ) * P.coeff n : ℤ) : A) (W i) :=
        Commute.intCast_left
      calc (P.coeff n : A) * ((n.choose i : A) * W i * M ^ (n - i))
          = (((P.coeff n * (n.choose i : ℤ) : ℤ)) : A) * W i * M ^ (n - i) := by
              push_cast; simp only [mul_assoc]
        _ = ((((n.choose i : ℤ) * P.coeff n : ℤ)) : A) * W i * M ^ (n - i) := by
              rw [mul_comm (P.coeff n)]
        _ = W i * ((((n.choose i : ℤ) * P.coeff n : ℤ) : A) * M ^ (n - i)) := by
              rw [hcomm.eq, mul_assoc]
    rw [Finset.sum_congr rfl hext_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    conv_rhs => rw [hP_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hasseDeriv_monomial, aeval_monomial, eq_intCast]
  have hann_M : ∀ G : ℤ[X], G.eval 0 = 0 → G.eval 1 = 0 → aeval M G = 0 := by
    intro G h0 h1
    have hd0 : X - C 0 ∣ G := dvd_iff_isRoot.mpr h0
    simp only [map_zero, sub_zero] at hd0
    rcases hd0 with ⟨Q, hQ⟩
    have hQ1 : Q.eval 1 = 0 := by
      have he := congrArg (Polynomial.eval 1) hQ
      rw [h1, eval_mul, eval_X, one_mul] at he
      exact he.symm
    rcases dvd_iff_isRoot.mpr hQ1 with ⟨R, hR⟩
    have hfac : G = X * (1 - X) * (-R) := by
      rw [hQ, hR]
      have hC1 : (C 1 : ℤ[X]) = 1 := rfl
      rw [hC1]; ring
    rw [hfac, map_mul, map_mul, map_sub, map_one, aeval_X]
    have hM0 : M * (1 - M) = 0 := by rw [mul_sub, mul_one, hM, sub_self]
    rw [hM0, zero_mul]
  have hhigh_eval : ∀ i ∈ Finset.Ico k (2 * k),
      aeval M (hasseDeriv i P) =
        (P.coeff i : A) - ((((1 + (-1 : ℤ) ^ i) * P.coeff i : ℤ)) : A) * M := by
    intro i hi
    have hi1 : 1 ≤ i := by
      have := (Finset.mem_Ico.mp hi).1
      omega
    let H := hasseDeriv i P
    rcases hasseDeriv_belyiBetaPoly_eval_zero_and_one hk hi1 with ⟨hev0, hev1⟩
    have hG : aeval M (H - (C (H.eval 0) + C (H.eval 1 - H.eval 0) * X)) = 0 := by
      apply hann_M <;> simp
    rw [map_sub, map_add, map_mul, aeval_C, aeval_C, aeval_X] at hG
    simp only [eq_intCast] at hG
    have heq := sub_eq_zero.mp hG
    dsimp [H, P] at heq hev0 hev1 ⊢
    rw [heq, hev0, hev1]
    have hdiff : -(-1 : ℤ) ^ i * (belyiBetaPoly k).coeff i - (belyiBetaPoly k).coeff i =
        -((1 + (-1 : ℤ) ^ i) * (belyiBetaPoly k).coeff i) := by ring
    rw [hdiff, Int.cast_neg, neg_mul, sub_eq_add_neg]
  refine ⟨?_, ⟨hl1, ?_⟩, ?_⟩
  · rw [hsum_moments, hsplit_range, Finset.sum_union hdisj]
    have hlow_M : (∑ i ∈ Finset.range k, W i * aeval M (hasseDeriv i P)) = M := by
      rw [Finset.sum_eq_single 0]
      · simp [hW0, P, hP_M]
      · intro i hi hi0
        rw [hzero_low i (by omega) (Finset.mem_range.mp hi), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hlow_M, add_assoc]
    suffices hcancel :
        (∑ i ∈ Finset.Ico k (2 * k), W i * aeval M (hasseDeriv i P)) +
          (∑ i ∈ Finset.Ico k (2 * k),
            W i * (((-P.coeff i : ℤ) : A) +
              ((((1 + (-1 : ℤ) ^ i) * P.coeff i : ℤ)) : A) * M)) = 0 by
      rw [hcancel, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hhigh_eval i hi, ← mul_add]
    have hinner :
        ((P.coeff i : A) - ((((1 + (-1 : ℤ) ^ i) * P.coeff i : ℤ)) : A) * M) +
          (((-P.coeff i : ℤ) : A) + ((((1 + (-1 : ℤ) ^ i) * P.coeff i : ℤ)) : A) * M) = 0 := by
      push_cast; abel
    rw [hinner, mul_zero]
  · intro i hi
    have hi_lt : i < 2 * k := (Finset.mem_Ico.mp hi).2
    have hsingle : |P.coeff i| ≤ (3 : ℤ) ^ (2 * k - 1) := by
      have hle_sum : |P.coeff i| ≤ ∑ n ∈ Finset.range (2 * k), |P.coeff n| :=
        Finset.single_le_sum (f := fun n => |P.coeff n|)
          (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hi_lt)
      exact hle_sum.trans hl1
    have hfac_le : |(1 + (-1 : ℤ) ^ i)| ≤ 2 := by
      rcases Nat.even_or_odd' i with ⟨r, rfl | rfl⟩
      · rw [pow_mul]; norm_num
      · rw [pow_add, pow_mul]; norm_num
    rw [abs_mul]
    exact mul_le_mul hfac_le hsingle (abs_nonneg _) (by norm_num)
  · have hodd : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    have hpow : (-1 : ℤ) ^ (2 * k - 1) = -1 := by
      rw [hodd, pow_succ, pow_mul]; norm_num
    rw [hpow]; norm_num

/-! ### Atkinson–Spitzer Ordered Slope-Window Factorization & One-Slot Cancellation -/

/-- A polarized multilinear matrix series over `n` prime slots `Fin n` with cell index `C` and
coefficient ring `R`: assigns a `C × C` matrix to every subset `B ⊆ Fin n`. -/
abbrev PolarizedSeries (n : ℕ) (C : Type*) (R : Type*) :=
  Finset (Fin n) → Matrix C C R

/-- Multiplicative identity of `PolarizedSeries`: `1` at `∅` and `0` on all nonempty subsets. -/
def polOne {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {R : Type*} [CommRing R] :
    PolarizedSeries n C R :=
  fun B => if B = ∅ then 1 else 0

/-- Disjoint-subset convolution product on `PolarizedSeries`:
`(E₁ * E₂)(B) = ∑_{B₁ ⊆ B} E₁(B₁) · E₂(B \ B₁)`. -/
def polMul {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {R : Type*} [CommRing R]
    (E₁ E₂ : PolarizedSeries n C R) : PolarizedSeries n C R :=
  fun B => ∑ B₁ ∈ B.powerset, E₁ B₁ * E₂ (B \ B₁)

/-- Positive-degree part `E - 1` (`0` at `∅`, `E B` for `B ≠ ∅`). -/
def polSubOne {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {R : Type*} [CommRing R]
    (E : PolarizedSeries n C R) : PolarizedSeries n C R :=
  fun B => if B = ∅ then 0 else E B

/-- Iterated convolution power under `polMul`. -/
def polPow {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {R : Type*} [CommRing R]
    (N : PolarizedSeries n C R) : ℕ → PolarizedSeries n C R
  | 0 => polOne
  | k + 1 => polMul (polPow N k) N

/-- Finite nilpotent geometric inverse `(1 + (E - 1))⁻¹ = ∑_{k = 0}^n (-1)^k (E - 1)^k` for any
normalized series `E ∅ = 1` on `n` slots. -/
def polInv {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {R : Type*} [CommRing R]
    (E : PolarizedSeries n C R) : PolarizedSeries n C R :=
  fun B => ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k • polPow (polSubOne E) k B

/-- Single-slot normalized factor `1 + e_{r₀} A₀` (`1` at `∅`, `A₀` at `{r₀}`, `0` elsewhere). -/
def polSingle {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {R : Type*} [CommRing R]
    (r₀ : Fin n) (A₀ : Matrix C C R) : PolarizedSeries n C R :=
  fun B => if B = ∅ then 1 else if B = {r₀} then A₀ else 0

private lemma polOne_mul {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {R : Type*} [CommRing R]
    (E : PolarizedSeries n C R) : polMul polOne E = E := by
  funext B
  unfold polMul polOne
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro B₁ _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.empty_mem_powerset B) hnot

private lemma mul_polOne {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {R : Type*} [CommRing R]
    (E : PolarizedSeries n C R) : polMul E polOne = E := by
  funext B
  unfold polMul polOne
  rw [Finset.sum_eq_single B]
  · simp
  · intro B₁ hB₁ hne
    have hsub : B₁ ⊆ B := Finset.mem_powerset.mp hB₁
    have hne_empty : B \ B₁ ≠ ∅ := by
      intro hemp
      apply hne
      exact Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    simp [hne_empty]
  · intro hnot; exact absurd (Finset.mem_powerset_self B) hnot

private lemma polMul_assoc {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {R : Type*} [CommRing R]
    (E₁ E₂ E₃ : PolarizedSeries n C R) :
    polMul (polMul E₁ E₂) E₃ = polMul E₁ (polMul E₂ E₃) := by
  funext B
  unfold polMul
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc (∑ A ∈ B.powerset, ∑ B₁ ∈ A.powerset, E₁ B₁ * E₂ (A \ B₁) * E₃ (B \ A))
      = ∑ p ∈ B.powerset.sigma (fun A => A.powerset),
          E₁ p.2 * E₂ (p.1 \ p.2) * E₃ (B \ p.1) :=
        (Finset.sum_sigma B.powerset (fun A => A.powerset)
          (fun p => E₁ p.2 * E₂ (p.1 \ p.2) * E₃ (B \ p.1))).symm
    _ = ∑ q ∈ B.powerset.sigma (fun B₁ => (B \ B₁).powerset),
          E₁ q.1 * (E₂ q.2 * E₃ ((B \ q.1) \ q.2)) := by
        refine Finset.sum_bij'
          (fun p _ => ⟨p.2, p.1 \ p.2⟩)
          (fun q _ => ⟨q.1 ∪ q.2, q.1⟩)
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨A, B₁⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
          exact ⟨hp.2.trans hp.1, Finset.sdiff_subset_sdiff hp.1 Finset.Subset.rfl⟩
        · rintro ⟨B₁, B₂⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_powerset] at hq ⊢
          exact ⟨Finset.union_subset hq.1 (hq.2.trans Finset.sdiff_subset),
            Finset.subset_union_left⟩
        · rintro ⟨A, B₁⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
          exact congrArg (fun X => (⟨X, B₁⟩ : Σ _ : Finset (Fin n), Finset (Fin n)))
            (Finset.union_sdiff_of_subset hp.2)
        · rintro ⟨B₁, B₂⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_powerset] at hq
          have hdisj : Disjoint B₁ B₂ :=
            Disjoint.mono_right hq.2 disjoint_sdiff_self_right
          exact congrArg (fun Y => (⟨B₁, Y⟩ : Σ _ : Finset (Fin n), Finset (Fin n)))
            (Finset.union_sdiff_cancel_left hdisj)
        · rintro ⟨A, B₁⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
          have hsdiff : (B \ B₁) \ (A \ B₁) = B \ A := by
            ext x
            simp only [Finset.mem_sdiff]
            constructor
            · rintro ⟨⟨hxB, hxnotB₁⟩, hnot⟩
              exact ⟨hxB, fun hxA => hnot ⟨hxA, hxnotB₁⟩⟩
            · rintro ⟨hxB, hxnotA⟩
              exact ⟨⟨hxB, fun hxB₁ => hxnotA (hp.2 hxB₁)⟩, fun ⟨hxA, _⟩ => hxnotA hxA⟩
          rw [hsdiff, Matrix.mul_assoc]
    _ = ∑ B₁ ∈ B.powerset, ∑ B₂ ∈ (B \ B₁).powerset,
          E₁ B₁ * (E₂ B₂ * E₃ ((B \ B₁) \ B₂)) :=
        Finset.sum_sigma B.powerset (fun B₁ => (B \ B₁).powerset)
          (fun q => E₁ q.1 * (E₂ q.2 * E₃ ((B \ q.1) \ q.2)))

private lemma polPow_eq_zero_of_card_lt {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {R : Type*} [CommRing R] {N : PolarizedSeries n C R} (hN0 : N ∅ = 0) :
    ∀ (k : ℕ) (B : Finset (Fin n)), B.card < k → polPow N k B = 0 := by
  intro k
  induction k with
  | zero => intro B h; omega
  | succ k ih =>
      intro B hlt
      unfold polPow polMul
      refine Finset.sum_eq_zero fun B₁ hB₁ => ?_
      have hsub : B₁ ⊆ B := Finset.mem_powerset.mp hB₁
      by_cases heq : B₁ = B
      · subst heq; simp [hN0]
      · have hssub : B₁ ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩
        have hcard_lt : B₁.card < B.card := Finset.card_lt_card hssub
        rw [ih B₁ (by omega), zero_mul]

private lemma polMul_comm_self_pow {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {R : Type*} [CommRing R] (N : PolarizedSeries n C R) (k : ℕ) :
    polMul N (polPow N k) = polPow N (k + 1) := by
  induction k with
  | zero =>
      change polMul N polOne = polMul polOne N
      rw [mul_polOne, polOne_mul]
  | succ k ih =>
      change polMul N (polMul (polPow N k) N) = polMul (polPow N (k + 1)) N
      rw [← polMul_assoc, ih]

private lemma polInv_empty {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {R : Type*} [CommRing R] (E : PolarizedSeries n C R) :
    polInv E ∅ = 1 := by
  unfold polInv
  rw [Finset.sum_eq_single 0]
  · simp [polPow, polOne]
  · intro k _ hk0
    have h0 : polPow (polSubOne E) k ∅ = 0 :=
      polPow_eq_zero_of_card_lt (by simp [polSubOne]) k ∅ (by simp; omega)
    rw [h0, smul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma polMul_polInv {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {R : Type*} [CommRing R] {E : PolarizedSeries n C R} (hE : E ∅ = 1) :
    polMul E (polInv E) = polOne ∧ polMul (polInv E) E = polOne := by
  let N := polSubOne E
  have hN0 : N ∅ = 0 := by simp [N, polSubOne]
  have hE_split : ∀ B, E B = polOne B + N B := by
    intro B
    by_cases hB : B = ∅
    · subst hB; simp [polOne, N, polSubOne, hE]
    · simp [polOne, N, polSubOne, hB]
  have hnil : ∀ B : Finset (Fin n), polPow N (n + 1) B = 0 := by
    intro B
    have hle : B.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ B
    exact polPow_eq_zero_of_card_lt hN0 (n + 1) B (by omega)
  have htele : ∀ B : Finset (Fin n),
      (∑ k ∈ Finset.range (n + 1),
        ((-1 : R) ^ k • polPow N k B + (-1 : R) ^ k • polPow N (k + 1) B)) = polOne B := by
    intro B
    rw [Finset.sum_add_distrib,
      Finset.sum_range_succ' (fun k => (-1 : R) ^ k • polPow N k B) n,
      Finset.sum_range_succ (fun k => (-1 : R) ^ k • polPow N (k + 1) B) n]
    have hp0 : (-1 : R) ^ 0 • polPow N 0 B = polOne B := by simp [polPow]
    rw [hp0, hnil B, smul_zero, add_zero]
    have hmid :
        (∑ k ∈ Finset.range n, (-1 : R) ^ (k + 1) • polPow N (k + 1) B) +
          (∑ k ∈ Finset.range n, (-1 : R) ^ k • polPow N (k + 1) B) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← add_smul, pow_succ]
      have h0 : (-1 : R) ^ k * -1 + (-1 : R) ^ k = 0 := by ring
      rw [h0, zero_smul]
    rw [add_comm _ (polOne B), add_assoc, hmid, add_zero]
  refine ⟨?_, ?_⟩
  · funext B
    have hlin : (polMul E (polInv E)) B =
        ∑ k ∈ Finset.range (n + 1),
          ((-1 : R) ^ k • polPow N k B + (-1 : R) ^ k • (polMul N (polPow N k)) B) := by
      calc (polMul E (polInv E)) B
          = ∑ B₁ ∈ B.powerset,
              ((polOne B₁ * ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k • polPow N k (B \ B₁)) +
               (N B₁ * ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k • polPow N k (B \ B₁))) := by
            unfold polMul polInv
            refine Finset.sum_congr rfl fun B₁ _ => ?_
            change E B₁ * (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k • polPow N k (B \ B₁)) = _
            rw [hE_split B₁, add_mul]
        _ = (∑ B₁ ∈ B.powerset, ∑ k ∈ Finset.range (n + 1),
              polOne B₁ * ((-1 : R) ^ k • polPow N k (B \ B₁))) +
            (∑ B₁ ∈ B.powerset, ∑ k ∈ Finset.range (n + 1),
              N B₁ * ((-1 : R) ^ k • polPow N k (B \ B₁))) := by
            rw [Finset.sum_add_distrib]
            congr 1 <;> refine Finset.sum_congr rfl fun B₁ _ => Matrix.mul_sum _ _ _
        _ = ∑ k ∈ Finset.range (n + 1),
              ((-1 : R) ^ k • polPow N k B + (-1 : R) ^ k • (polMul N (polPow N k)) B) := by
            rw [Finset.sum_comm,
              Finset.sum_comm (s := B.powerset) (t := Finset.range (n + 1)),
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            have h1 : (∑ B₁ ∈ B.powerset, polOne B₁ * ((-1 : R) ^ k • polPow N k (B \ B₁))) =
                (-1 : R) ^ k • (polMul polOne (polPow N k)) B := by
              unfold polMul
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun B₁ _ => Matrix.mul_smul _ _ _
            have h2 : (∑ B₁ ∈ B.powerset, N B₁ * ((-1 : R) ^ k • polPow N k (B \ B₁))) =
                (-1 : R) ^ k • (polMul N (polPow N k)) B := by
              unfold polMul
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun B₁ _ => Matrix.mul_smul _ _ _
            rw [h1, h2, polOne_mul]
    rw [hlin]
    simp_rw [polMul_comm_self_pow N]
    exact htele B
  · funext B
    have hlin : (polMul (polInv E) E) B =
        ∑ k ∈ Finset.range (n + 1),
          ((-1 : R) ^ k • polPow N k B + (-1 : R) ^ k • polPow N (k + 1) B) := by
      calc (polMul (polInv E) E) B
          = ∑ B₁ ∈ B.powerset,
              (((∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k • polPow N k B₁) * polOne (B \ B₁)) +
               ((∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k • polPow N k B₁) * N (B \ B₁))) := by
            unfold polMul polInv
            refine Finset.sum_congr rfl fun B₁ _ => ?_
            change (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k • polPow N k B₁) * E (B \ B₁) = _
            rw [hE_split (B \ B₁), mul_add]
        _ = (∑ B₁ ∈ B.powerset, ∑ k ∈ Finset.range (n + 1),
              ((-1 : R) ^ k • polPow N k B₁) * polOne (B \ B₁)) +
            (∑ B₁ ∈ B.powerset, ∑ k ∈ Finset.range (n + 1),
              ((-1 : R) ^ k • polPow N k B₁) * N (B \ B₁)) := by
            rw [Finset.sum_add_distrib]
            congr 1 <;> refine Finset.sum_congr rfl fun B₁ _ => Matrix.sum_mul _ _ _
        _ = ∑ k ∈ Finset.range (n + 1),
              ((-1 : R) ^ k • polPow N k B + (-1 : R) ^ k • polPow N (k + 1) B) := by
            rw [Finset.sum_comm,
              Finset.sum_comm (s := B.powerset) (t := Finset.range (n + 1)),
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            have h1 : (∑ B₁ ∈ B.powerset, ((-1 : R) ^ k • polPow N k B₁) * polOne (B \ B₁)) =
                (-1 : R) ^ k • (polMul (polPow N k) polOne) B := by
              unfold polMul
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun B₁ _ => Matrix.smul_mul _ _ _
            have h2 : (∑ B₁ ∈ B.powerset, ((-1 : R) ^ k • polPow N k B₁) * N (B \ B₁)) =
                (-1 : R) ^ k • polPow N (k + 1) B := by
              change _ = (-1 : R) ^ k • (polMul (polPow N k) N) B
              unfold polMul
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun B₁ _ => Matrix.smul_mul _ _ _
            rw [h1, h2, mul_polOne]
    rw [hlin]
    exact htele B

/-- Total positive slot weight `w(B) = ∑_{r ∈ B} w_r` (for example `w_r = log p_r`). -/
def slotWeight {n : ℕ} (w : Fin n → ℝ) (B : Finset (Fin n)) : ℝ :=
  ∑ r ∈ B, w r

/-- Slope support predicate on `PolarizedSeries`: every nonzero matrix entry `E(B)_{d, c} ≠ 0` on
a nonempty slot set `B ≠ ∅` has normalized slope `(t d - t c) / slotWeight w B` satisfying `P`. -/
def IsSlopeSupported {n : ℕ} {C : Type*} {R : Type*} [Zero R]
    (w : Fin n → ℝ) (t : C → ℝ) (P : ℝ → Prop) (E : PolarizedSeries n C R) : Prop :=
  ∀ B : Finset (Fin n), B ≠ ∅ → ∀ d c : C, E B d c ≠ 0 → P ((t d - t c) / slotWeight w B)

/-- Slot-independence predicate: `E(B) = 0` for every subset `B` containing slot `r₀`. -/
def IsWithoutSlot {n : ℕ} {C : Type*} {R : Type*} [Zero R]
    (r₀ : Fin n) (E : PolarizedSeries n C R) : Prop :=
  ∀ B : Finset (Fin n), r₀ ∈ B → E B = 0

private def IsIntervalConvex (P : ℝ → Prop) : Prop :=
  ∀ {x y a b : ℝ}, P x → P y → 0 < a → 0 < b → a + b = 1 → P (a * x + b * y)

private lemma isIntervalConvex_ge (c₀ : ℝ) : IsIntervalConvex (fun s => c₀ ≤ s) := by
  intro x y a b hx hy ha hb hab
  have h1 := mul_le_mul_of_nonneg_left hx ha.le
  have h2 := mul_le_mul_of_nonneg_left hy hb.le
  have h3 : a * c₀ + b * c₀ = c₀ := by rw [← add_mul, hab, one_mul]
  linarith

private lemma isIntervalConvex_lt (c₀ : ℝ) : IsIntervalConvex (fun s => s < c₀) := by
  intro x y a b hx hy ha hb hab
  have h1 := mul_lt_mul_of_pos_left hx ha
  have h2 := mul_lt_mul_of_pos_left hy hb
  have h3 : a * c₀ + b * c₀ = c₀ := by rw [← add_mul, hab, one_mul]
  linarith

private lemma slotWeight_pos {n : ℕ} {w : Fin n → ℝ} (hw : ∀ r, 0 < w r)
    {B : Finset (Fin n)} (hB : B ≠ ∅) : 0 < slotWeight w B :=
  Finset.sum_pos (fun r _ => hw r) (Finset.nonempty_iff_ne_empty.mpr hB)

private lemma slope_convex_step {n : ℕ} {w : Fin n → ℝ} (hw : ∀ r, 0 < w r)
    {t : α → ℝ} {P : ℝ → Prop} (hP : IsIntervalConvex P)
    {B B₁ : Finset (Fin n)} (hsub : B₁ ⊆ B) (hB₁ : B₁ ≠ ∅) (hB₂ : B \ B₁ ≠ ∅)
    {d k c : α}
    (hs₁ : P ((t d - t k) / slotWeight w B₁))
    (hs₂ : P ((t k - t c) / slotWeight w (B \ B₁))) :
    P ((t d - t c) / slotWeight w B) := by
  have hW₁ : 0 < slotWeight w B₁ := slotWeight_pos hw hB₁
  have hW₂ : 0 < slotWeight w (B \ B₁) := slotWeight_pos hw hB₂
  have hW_add : slotWeight w B = slotWeight w B₁ + slotWeight w (B \ B₁) := by
    unfold slotWeight
    conv_lhs => rw [← Finset.union_sdiff_of_subset hsub]
    exact Finset.sum_union disjoint_sdiff_self_right
  have hW : 0 < slotWeight w B := by linarith
  have ha : 0 < slotWeight w B₁ / slotWeight w B := div_pos hW₁ hW
  have hb : 0 < slotWeight w (B \ B₁) / slotWeight w B := div_pos hW₂ hW
  have hab : slotWeight w B₁ / slotWeight w B + slotWeight w (B \ B₁) / slotWeight w B = 1 := by
    rw [← add_div, ← hW_add, div_self hW.ne']
  have hcomb := hP hs₁ hs₂ ha hb hab
  have heq :
      (slotWeight w B₁ / slotWeight w B) * ((t d - t k) / slotWeight w B₁) +
        (slotWeight w (B \ B₁) / slotWeight w B) * ((t k - t c) / slotWeight w (B \ B₁)) =
      (t d - t c) / slotWeight w B := by
    field_simp [hW₁.ne', hW₂.ne', hW.ne']
    ring
  rwa [heq] at hcomb

private lemma isSlopeSupported_polMul {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {R : Type*} [CommRing R] {w : Fin n → ℝ} (hw : ∀ r, 0 < w r)
    {t : C → ℝ} {P : ℝ → Prop} (hP : IsIntervalConvex P)
    {E₁ E₂ : PolarizedSeries n C R} (hE₁0 : E₁ ∅ = 1) (hE₂0 : E₂ ∅ = 1)
    (hS₁ : IsSlopeSupported w t P E₁) (hS₂ : IsSlopeSupported w t P E₂) :
    IsSlopeSupported w t P (polMul E₁ E₂) := by
  intro B hB d c hne
  have hsum : (∑ B₁ ∈ B.powerset, (E₁ B₁ * E₂ (B \ B₁)) d c) ≠ 0 := by
    unfold polMul at hne
    rwa [Matrix.sum_apply] at hne
  rcases Finset.exists_ne_zero_of_sum_ne_zero hsum with ⟨B₁, hB₁_mem, hprod_ne⟩
  have hsub : B₁ ⊆ B := Finset.mem_powerset.mp hB₁_mem
  rw [Matrix.mul_apply] at hprod_ne
  rcases Finset.exists_ne_zero_of_sum_ne_zero hprod_ne with ⟨k, _, hmul_ne⟩
  have hk₁ : E₁ B₁ d k ≠ 0 := left_ne_zero_of_mul hmul_ne
  have hk₂ : E₂ (B \ B₁) k c ≠ 0 := right_ne_zero_of_mul hmul_ne
  by_cases hB₁_emp : B₁ = ∅
  · subst hB₁_emp
    rw [hE₁0, Matrix.one_apply] at hk₁
    have hdk : d = k := by by_contra h; simp [h] at hk₁
    subst hdk; simp only [Finset.sdiff_empty] at hk₂
    exact hS₂ B hB d c hk₂
  · by_cases hB₂_emp : B \ B₁ = ∅
    · have hB_eq : B₁ = B :=
        Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hB₂_emp)
      rw [hB₂_emp, hE₂0, Matrix.one_apply] at hk₂
      have hkc : k = c := by by_contra h; simp [h] at hk₂
      subst hkc; subst hB_eq
      exact hS₁ B₁ hB₁_emp d k hk₁
    · exact slope_convex_step hw hP hsub hB₁_emp hB₂_emp
        (hS₁ B₁ hB₁_emp d k hk₁) (hS₂ (B \ B₁) hB₂_emp k c hk₂)

private lemma isSlopeSupported_polInv {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {R : Type*} [CommRing R] {w : Fin n → ℝ} (hw : ∀ r, 0 < w r)
    {t : C → ℝ} {P : ℝ → Prop} (hP : IsIntervalConvex P)
    {E : PolarizedSeries n C R} (hS : IsSlopeSupported w t P E) :
    IsSlopeSupported w t P (polInv E) := by
  let N := polSubOne E
  have hN0 : N ∅ = 0 := by simp [N, polSubOne]
  have hSN : IsSlopeSupported w t P N := by
    intro B hB d c hne
    have hNB : N B = E B := by simp [N, polSubOne, hB]
    rw [hNB] at hne
    exact hS B hB d c hne
  have hpow : ∀ k : ℕ, IsSlopeSupported w t P (polPow N k) := by
    intro k
    induction k with
    | zero =>
        intro B hB d c hne
        simp [polPow, polOne, hB] at hne
    | succ k ih =>
        intro B hB d c hne
        have hsum : (∑ B₁ ∈ B.powerset, (polPow N k B₁ * N (B \ B₁)) d c) ≠ 0 := by
          change (polMul (polPow N k) N B) d c ≠ 0 at hne
          unfold polMul at hne
          rwa [Matrix.sum_apply] at hne
        rcases Finset.exists_ne_zero_of_sum_ne_zero hsum with ⟨B₁, hB₁_mem, hprod_ne⟩
        have hsub : B₁ ⊆ B := Finset.mem_powerset.mp hB₁_mem
        rw [Matrix.mul_apply] at hprod_ne
        rcases Finset.exists_ne_zero_of_sum_ne_zero hprod_ne with ⟨k₀, _, hmul_ne⟩
        have hk₁ : polPow N k B₁ d k₀ ≠ 0 := left_ne_zero_of_mul hmul_ne
        have hk₂ : N (B \ B₁) k₀ c ≠ 0 := right_ne_zero_of_mul hmul_ne
        have hB₂_emp : B \ B₁ ≠ ∅ := by
          intro hemp; rw [hemp, hN0] at hk₂; exact hk₂ rfl
        by_cases hB₁_emp : B₁ = ∅
        · subst hB₁_emp
          rcases k with _ | k'
          · simp only [polPow, polOne, ↓reduceIte, Matrix.one_apply] at hk₁
            have hdk : d = k₀ := by by_contra h; simp [h] at hk₁
            subst hdk; simp only [Finset.sdiff_empty] at hk₂
            exact hSN B hB d c hk₂
          · have h0 := polPow_eq_zero_of_card_lt hN0 (k' + 1) ∅ (by simp)
            rw [h0] at hk₁; exact absurd rfl hk₁
        · exact slope_convex_step hw hP hsub hB₁_emp hB₂_emp
            (ih B₁ hB₁_emp d k₀ hk₁) (hSN (B \ B₁) hB₂_emp k₀ c hk₂)
  intro B hB d c hne
  have hsum : (∑ k ∈ Finset.range (n + 1), ((-1 : R) ^ k • polPow N k B) d c) ≠ 0 := by
    unfold polInv at hne
    rwa [Matrix.sum_apply] at hne
  rcases Finset.exists_ne_zero_of_sum_ne_zero hsum with ⟨k, _, hterm_ne⟩
  rw [Matrix.smul_apply, smul_eq_mul] at hterm_ne
  exact hpow k B hB d c (right_ne_zero_of_mul hterm_ne)

private lemma isWithoutSlot_polInv {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {R : Type*} [CommRing R] {r₀ : Fin n} {E : PolarizedSeries n C R}
    (hW : IsWithoutSlot r₀ E) :
    IsWithoutSlot r₀ (polInv E) := by
  let N := polSubOne E
  have hWN : IsWithoutSlot r₀ N := by
    intro B hr₀
    have hB : B ≠ ∅ := Finset.ne_empty_of_mem hr₀
    simp [N, polSubOne, hB, hW B hr₀]
  have hpow : ∀ k : ℕ, IsWithoutSlot r₀ (polPow N k) := by
    intro k
    induction k with
    | zero =>
        intro B hr₀
        have hB : B ≠ ∅ := Finset.ne_empty_of_mem hr₀
        simp [polPow, polOne, hB]
    | succ k ih =>
        intro B hr₀
        unfold polPow polMul
        refine Finset.sum_eq_zero fun B₁ hB₁ => ?_
        by_cases hr₁ : r₀ ∈ B₁
        · rw [ih B₁ hr₁, zero_mul]
        · have hr₂ : r₀ ∈ B \ B₁ := Finset.mem_sdiff.mpr ⟨hr₀, hr₁⟩
          rw [hWN (B \ B₁) hr₂, mul_zero]
  intro B hr₀
  unfold polInv
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [hpow k B hr₀, smul_zero]

private lemma orderedSlope_twoWindow_uniqueness {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {R : Type*} [CommRing R] {w : Fin n → ℝ} (hw : ∀ r, 0 < w r)
    (t : C → ℝ) (c₀ : ℝ)
    {U₁ U₂ V₁ V₂ : PolarizedSeries n C R}
    (hU₁0 : U₁ ∅ = 1) (hU₂0 : U₂ ∅ = 1) (hV₁0 : V₁ ∅ = 1) (hV₂0 : V₂ ∅ = 1)
    (hU₁ : IsSlopeSupported w t (fun s => c₀ ≤ s) U₁)
    (hU₂ : IsSlopeSupported w t (fun s => c₀ ≤ s) U₂)
    (hV₁ : IsSlopeSupported w t (fun s => s < c₀) V₁)
    (hV₂ : IsSlopeSupported w t (fun s => s < c₀) V₂)
    (heq : polMul U₁ V₁ = polMul U₂ V₂) :
    U₁ = U₂ ∧ V₁ = V₂ := by
  have hconv_ge : IsIntervalConvex (fun s => c₀ ≤ s) := isIntervalConvex_ge c₀
  have hconv_lt : IsIntervalConvex (fun s => s < c₀) := isIntervalConvex_lt c₀
  let G := polMul (polInv U₂) U₁
  have hG_eq : G = polMul V₂ (polInv V₁) := by
    calc polMul (polInv U₂) U₁
        = polMul (polMul (polInv U₂) U₁) polOne := (mul_polOne _).symm
      _ = polMul (polMul (polInv U₂) U₁) (polMul V₁ (polInv V₁)) := by
            rw [(polMul_polInv hV₁0).1]
      _ = polMul (polInv U₂) (polMul (polMul U₁ V₁) (polInv V₁)) := by
            rw [polMul_assoc, polMul_assoc]
      _ = polMul (polInv U₂) (polMul (polMul U₂ V₂) (polInv V₁)) := by rw [heq]
      _ = polMul (polMul (polInv U₂) U₂) (polMul V₂ (polInv V₁)) := by
            rw [polMul_assoc U₂ V₂ (polInv V₁),
              ← polMul_assoc (polInv U₂) U₂ (polMul V₂ (polInv V₁))]
      _ = polMul polOne (polMul V₂ (polInv V₁)) := by rw [(polMul_polInv hU₂0).2]
      _ = polMul V₂ (polInv V₁) := polOne_mul _
  have hG_ge : IsSlopeSupported w t (fun s => c₀ ≤ s) G :=
    isSlopeSupported_polMul hw hconv_ge (polInv_empty U₂) hU₁0
      (isSlopeSupported_polInv hw hconv_ge hU₂) hU₁
  have hG_lt : IsSlopeSupported w t (fun s => s < c₀) G := by
    rw [hG_eq]
    exact isSlopeSupported_polMul hw hconv_lt hV₂0 (polInv_empty V₁)
      hV₂ (isSlopeSupported_polInv hw hconv_lt hV₁)
  have hG_one : G = polOne := by
    funext B
    by_cases hB : B = ∅
    · subst hB
      unfold G polMul polOne
      simp [polInv_empty U₂, hU₁0]
    · simp only [polOne, if_neg hB]
      apply Matrix.ext
      intro d c
      by_contra hne
      simp only [Matrix.zero_apply] at hne
      exact not_lt_of_ge (hG_ge B hB d c hne) (hG_lt B hB d c hne)
  refine ⟨?_, ?_⟩
  · calc U₁ = polMul polOne U₁ := (polOne_mul U₁).symm
      _ = polMul (polMul U₂ (polInv U₂)) U₁ := by rw [(polMul_polInv hU₂0).1]
      _ = polMul U₂ G := polMul_assoc U₂ (polInv U₂) U₁
      _ = polMul U₂ polOne := by rw [hG_one]
      _ = U₂ := mul_polOne U₂
  · have hV_one : polMul V₂ (polInv V₁) = polOne := hG_eq.symm.trans hG_one
    calc V₁ = polMul polOne V₁ := (polOne_mul V₁).symm
      _ = polMul (polMul V₂ (polInv V₁)) V₁ := by rw [hV_one]
      _ = polMul V₂ (polMul (polInv V₁) V₁) := polMul_assoc V₂ (polInv V₁) V₁
      _ = polMul V₂ polOne := by rw [(polMul_polInv hV₁0).2]
      _ = V₂ := mul_polOne V₂

/-- **Atkinson–Spitzer Three-Window Decreasing Slope Factorization Uniqueness Theorem**:
For any positive slot weights `w : Fin n → ℝ` (`∀ r, 0 < w r`), cell height function `t : C → ℝ`,
and window thresholds `a ≤ b`, a normalized decreasing 3-window factorization `E = (H * M) * L`
into high slopes `[b, ∞)`, middle window `[a, b)`, and low slopes `(-∞, a)` is **unique**. -/
theorem orderedSlope_threeWindow_uniqueness {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {R : Type*} [CommRing R] {w : Fin n → ℝ} (hw : ∀ r, 0 < w r)
    (t : C → ℝ) {a b : ℝ} (hab : a ≤ b)
    {H₁ M₁ L₁ H₂ M₂ L₂ : PolarizedSeries n C R}
    (hH₁0 : H₁ ∅ = 1) (hM₁0 : M₁ ∅ = 1) (hL₁0 : L₁ ∅ = 1)
    (hH₂0 : H₂ ∅ = 1) (hM₂0 : M₂ ∅ = 1) (hL₂0 : L₂ ∅ = 1)
    (hH₁ : IsSlopeSupported w t (fun s => b ≤ s) H₁)
    (hM₁ : IsSlopeSupported w t (fun s => a ≤ s ∧ s < b) M₁)
    (hL₁ : IsSlopeSupported w t (fun s => s < a) L₁)
    (hH₂ : IsSlopeSupported w t (fun s => b ≤ s) H₂)
    (hM₂ : IsSlopeSupported w t (fun s => a ≤ s ∧ s < b) M₂)
    (hL₂ : IsSlopeSupported w t (fun s => s < a) L₂)
    (heq : polMul (polMul H₁ M₁) L₁ = polMul (polMul H₂ M₂) L₂) :
    H₁ = H₂ ∧ M₁ = M₂ ∧ L₁ = L₂ := by
  have hconv_ge_a : IsIntervalConvex (fun s => a ≤ s) := isIntervalConvex_ge a
  have hHM₁0 : polMul H₁ M₁ ∅ = 1 := by unfold polMul; simp [hH₁0, hM₁0]
  have hHM₂0 : polMul H₂ M₂ ∅ = 1 := by unfold polMul; simp [hH₂0, hM₂0]
  have hHM₁ : IsSlopeSupported w t (fun s => a ≤ s) (polMul H₁ M₁) :=
    isSlopeSupported_polMul hw hconv_ge_a hH₁0 hM₁0
      (fun B hB d c h => hab.trans (hH₁ B hB d c h))
      (fun B hB d c h => (hM₁ B hB d c h).1)
  have hHM₂ : IsSlopeSupported w t (fun s => a ≤ s) (polMul H₂ M₂) :=
    isSlopeSupported_polMul hw hconv_ge_a hH₂0 hM₂0
      (fun B hB d c h => hab.trans (hH₂ B hB d c h))
      (fun B hB d c h => (hM₂ B hB d c h).1)
  rcases orderedSlope_twoWindow_uniqueness hw t a hHM₁0 hHM₂0 hL₁0 hL₂0
      hHM₁ hHM₂ hL₁ hL₂ heq with ⟨hHM_eq, hL_eq⟩
  rcases orderedSlope_twoWindow_uniqueness hw t b hH₁0 hH₂0 hM₁0 hM₂0
      hH₁ hH₂
      (fun B hB d c h => (hM₁ B hB d c h).2)
      (fun B hB d c h => (hM₂ B hB d c h).2) hHM_eq with ⟨hH_eq, hM_eq⟩
  exact ⟨hH_eq, hM_eq, hL_eq⟩

/-- **Polarized One-Slot Window Cancellation Theorem**:
1. *Commuting Single-Slot Mobility*: distinct slots `r₁ ≠ r₂` with commuting cell matrices
   `Commute A₁ A₂` commute in `PolarizedSeries`:
   `polMul (polSingle r₁ A₁) (polSingle r₂ A₂) = polMul (polSingle r₂ A₂) (polSingle r₁ A₁)`.
2. *High-Slope Absorption & Exact Vanishing of `(polInv M) B`*: if slot `r₀` has all nonzero blocks
   at slope `≥ b` (`IsSlopeSupported w t (fun s => b ≤ s) (polSingle r₀ A₀)`), and the remaining
   slots factorize as `E_rest = (H_rest * M_rest) * L_rest` with `IsWithoutSlot r₀ M_rest`, then
   in **any** decreasing 3-window factorization `(polSingle r₀ A₀) * E_rest = (H * M) * L` into
   `[b, ∞)`, `[a, b)`, `(-∞, a)`, we have `M = M_rest` and `(polInv M) B = 0` for **every** subset
   `B` with `r₀ ∈ B` (in particular `B = Finset.univ`).
3. *Low-Slope Absorption & Exact Vanishing of `(polInv M) B`*: symmetrically, if slot `r₀` has all
   nonzero blocks at slope `< a`, then in **any** decreasing 3-window factorization
   `E_rest * (polSingle r₀ A₀) = (H * M) * L`, we have `M = M_rest` and `(polInv M) B = 0` for
   **every** `B` with `r₀ ∈ B`. -/
theorem orderedSlope_window_oneSlot_vanishing {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {R : Type*} [CommRing R] {w : Fin n → ℝ} (hw : ∀ r, 0 < w r)
    (t : C → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∀ {r₁ r₂ : Fin n} {A₁ A₂ : Matrix C C R}, r₁ ≠ r₂ → Commute A₁ A₂ →
      polMul (polSingle r₁ A₁) (polSingle r₂ A₂) =
        polMul (polSingle r₂ A₂) (polSingle r₁ A₁)) ∧
    (∀ {r₀ : Fin n} {A₀ : Matrix C C R}
       {H_rest M_rest L_rest H M L : PolarizedSeries n C R},
      IsSlopeSupported w t (fun s => b ≤ s) (polSingle r₀ A₀) →
      IsWithoutSlot r₀ M_rest →
      H_rest ∅ = 1 → M_rest ∅ = 1 → L_rest ∅ = 1 →
      H ∅ = 1 → M ∅ = 1 → L ∅ = 1 →
      IsSlopeSupported w t (fun s => b ≤ s) H_rest →
      IsSlopeSupported w t (fun s => a ≤ s ∧ s < b) M_rest →
      IsSlopeSupported w t (fun s => s < a) L_rest →
      IsSlopeSupported w t (fun s => b ≤ s) H →
      IsSlopeSupported w t (fun s => a ≤ s ∧ s < b) M →
      IsSlopeSupported w t (fun s => s < a) L →
      polMul (polSingle r₀ A₀) (polMul (polMul H_rest M_rest) L_rest) =
        polMul (polMul H M) L →
      M = M_rest ∧ ∀ B : Finset (Fin n), r₀ ∈ B → polInv M B = 0) ∧
    (∀ {r₀ : Fin n} {A₀ : Matrix C C R}
       {H_rest M_rest L_rest H M L : PolarizedSeries n C R},
      IsSlopeSupported w t (fun s => s < a) (polSingle r₀ A₀) →
      IsWithoutSlot r₀ M_rest →
      H_rest ∅ = 1 → M_rest ∅ = 1 → L_rest ∅ = 1 →
      H ∅ = 1 → M ∅ = 1 → L ∅ = 1 →
      IsSlopeSupported w t (fun s => b ≤ s) H_rest →
      IsSlopeSupported w t (fun s => a ≤ s ∧ s < b) M_rest →
      IsSlopeSupported w t (fun s => s < a) L_rest →
      IsSlopeSupported w t (fun s => b ≤ s) H →
      IsSlopeSupported w t (fun s => a ≤ s ∧ s < b) M →
      IsSlopeSupported w t (fun s => s < a) L →
      polMul (polMul (polMul H_rest M_rest) L_rest) (polSingle r₀ A₀) =
        polMul (polMul H M) L →
      M = M_rest ∧ ∀ B : Finset (Fin n), r₀ ∈ B → polInv M B = 0) := by
  have hconv_ge : IsIntervalConvex (fun s => b ≤ s) := isIntervalConvex_ge b
  have hconv_lt : IsIntervalConvex (fun s => s < a) := isIntervalConvex_lt a
  refine ⟨?_, ?_, ?_⟩
  · intro r₁ r₂ A₁ A₂ _hne hcomm
    funext B
    unfold polMul
    refine Finset.sum_bij'
      (fun B₁ _ => B \ B₁)
      (fun B₂ _ => B \ B₂)
      (fun B₁ _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun B₂ _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun B₁ hB₁ => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB₁))
      (fun B₂ hB₂ => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB₂))
      (fun B₁ hB₁ => ?_)
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB₁)]
    have hcomm_entry : Commute (polSingle r₁ A₁ B₁) (polSingle r₂ A₂ (B \ B₁)) := by
      unfold polSingle
      split_ifs <;>
        simp [Commute.one_left, Commute.one_right, Commute.zero_left, Commute.zero_right, hcomm]
    exact hcomm_entry.eq
  · intro r₀ A₀ H_rest M_rest L_rest H M L hS₀ hW_rest hHr0 hMr0 hLr0 hH0 hM0 hL0
      hHr hMr hLr hH hM hL hfac
    have hS0_empty : polSingle r₀ A₀ ∅ = 1 := by simp [polSingle]
    have hH'_0 : polMul (polSingle r₀ A₀) H_rest ∅ = 1 := by
      unfold polMul; simp [hS0_empty, hHr0]
    have hH'_S : IsSlopeSupported w t (fun s => b ≤ s) (polMul (polSingle r₀ A₀) H_rest) :=
      isSlopeSupported_polMul hw hconv_ge hS0_empty hHr0 hS₀ hHr
    have hfac' : polMul (polMul (polMul (polSingle r₀ A₀) H_rest) M_rest) L_rest =
        polMul (polMul H M) L := by
      rwa [polMul_assoc (polSingle r₀ A₀) H_rest M_rest,
        polMul_assoc (polSingle r₀ A₀) (polMul H_rest M_rest) L_rest]
    rcases orderedSlope_threeWindow_uniqueness hw t hab
        hH'_0 hMr0 hLr0 hH0 hM0 hL0 hH'_S hMr hLr hH hM hL hfac' with ⟨_, hM_eq, _⟩
    refine ⟨hM_eq.symm, ?_⟩
    rw [← hM_eq]
    exact isWithoutSlot_polInv hW_rest
  · intro r₀ A₀ H_rest M_rest L_rest H M L hS₀ hW_rest hHr0 hMr0 hLr0 hH0 hM0 hL0
      hHr hMr hLr hH hM hL hfac
    have hS0_empty : polSingle r₀ A₀ ∅ = 1 := by simp [polSingle]
    have hL'_0 : polMul L_rest (polSingle r₀ A₀) ∅ = 1 := by
      unfold polMul; simp [hLr0, hS0_empty]
    have hL'_S : IsSlopeSupported w t (fun s => s < a) (polMul L_rest (polSingle r₀ A₀)) :=
      isSlopeSupported_polMul hw hconv_lt hLr0 hS0_empty hLr hS₀
    have hfac' : polMul (polMul H_rest M_rest) (polMul L_rest (polSingle r₀ A₀)) =
        polMul (polMul H M) L := by
      rwa [← polMul_assoc (polMul H_rest M_rest) L_rest (polSingle r₀ A₀)]
    rcases orderedSlope_threeWindow_uniqueness hw t hab
        hHr0 hMr0 hL'_0 hH0 hM0 hL0 hHr hMr hL'_S hH hM hL hfac' with ⟨_, hM_eq, _⟩
    refine ⟨hM_eq.symm, ?_⟩
    rw [← hM_eq]
    exact isWithoutSlot_polInv hW_rest

/-! ### Scale-Shell `(X, q X]` Calibrated CM-Shtuka Split-Prime Window -/

/-- **Scale-Calibrated CM-Shtuka Split-Prime Shell Window**:
Localizes `CalibratedCMDworkPrimeWindow` to a single `q`-adic logarithmic shell
`scaleX < p ≤ q · scaleX` (`scaleX ≥ 1`), so all prime log-slopes `log p` sit inside an interval
of width `< log q` suitable for ordered slope-window one-slot cancellation. -/
structure ScaleCalibratedCMShtukaWindow extends CalibratedCMDworkPrimeWindow where
  scaleX : ℝ
  scaleX_ge_one : 1 ≤ scaleX
  primes_in_shell : ∀ p ∈ primes, scaleX < (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) * scaleX

/-- **Scale-Shell Cardinality & Logarithmic Width Bounds**:
For any `W : ScaleCalibratedCMShtukaWindow`:
1. `W.primes.Nonempty`;
2. `((W.q : ℝ) / 2) * log W.q < ∑_{p ∈ W.primes} log p`;
3. `((W.q : ℝ) / 2) * log W.q < |W.primes| * log (W.q * W.scaleX)` (forcing a packet of split primes
   growing with `q / log(q X)`);
4. `∀ p₁, p₂ ∈ W.primes, |log p₂ - log p₁| < log W.q` (all prime log-slopes lie within a single
   window of width `< log q`). -/
theorem scaleCalibratedCMShtukaWindow_bounds (W : ScaleCalibratedCMShtukaWindow) :
    W.primes.Nonempty ∧
      ((W.q : ℝ) / 2) * Real.log (W.q : ℝ) < ∑ p ∈ W.primes, Real.log (p : ℝ) ∧
      ((W.q : ℝ) / 2) * Real.log (W.q : ℝ) <
        (W.primes.card : ℝ) * Real.log ((W.q : ℝ) * W.scaleX) ∧
      (∀ p₁ ∈ W.primes, ∀ p₂ ∈ W.primes,
        |Real.log (p₂ : ℝ) - Real.log (p₁ : ℝ)| < Real.log (W.q : ℝ)) := by
  rcases calibratedCMDworkPrimeWindow_unweighted_sum_lower_bound W.toCalibratedCMDworkPrimeWindow with
    ⟨hne, hsum_gt⟩
  have hq_pos : (0 : ℝ) < (W.q : ℝ) := by exact_mod_cast W.q_prime.pos
  have hX_pos : 0 < W.scaleX := zero_lt_one.trans_le W.scaleX_ge_one
  have hlog_bounds : ∀ p ∈ W.primes,
      Real.log W.scaleX < Real.log (p : ℝ) ∧
        Real.log (p : ℝ) ≤ Real.log ((W.q : ℝ) * W.scaleX) := by
    intro p hp
    rcases W.primes_in_shell p hp with ⟨hgt, hle⟩
    exact ⟨Real.log_lt_log hX_pos hgt, Real.log_le_log (hX_pos.trans hgt) hle⟩
  have hsum_le :
      (∑ p ∈ W.primes, Real.log (p : ℝ)) ≤
        (W.primes.card : ℝ) * Real.log ((W.q : ℝ) * W.scaleX) := by
    calc ∑ p ∈ W.primes, Real.log (p : ℝ)
        ≤ ∑ _p ∈ W.primes, Real.log ((W.q : ℝ) * W.scaleX) :=
          Finset.sum_le_sum fun p hp => (hlog_bounds p hp).2
      _ = (W.primes.card : ℝ) * Real.log ((W.q : ℝ) * W.scaleX) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨hne, hsum_gt, hsum_gt.trans_le hsum_le, ?_⟩
  intro p₁ hp₁ p₂ hp₂
  rcases hlog_bounds p₁ hp₁ with ⟨h1_low, h1_high⟩
  rcases hlog_bounds p₂ hp₂ with ⟨h2_low, h2_high⟩
  have hlog_mul : Real.log ((W.q : ℝ) * W.scaleX) = Real.log (W.q : ℝ) + Real.log W.scaleX :=
    Real.log_mul hq_pos.ne' hX_pos.ne'
  rw [hlog_mul] at h1_high h2_high
  rw [abs_lt]
  constructor <;> linarith

end
end F1.ThetaLinkModel
