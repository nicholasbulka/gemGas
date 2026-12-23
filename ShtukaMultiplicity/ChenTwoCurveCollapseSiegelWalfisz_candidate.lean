import ShtukaMultiplicity.ShtukaAdelicCalculusJensenHierarchy_candidate

/-!
# Chen's `P_2` Switching Endgame & Strict `√(p + 2)`-Separated Two-Curve `(n - 1) f(n)` Shtuka Collapse Under `BombieriVinogradovTheorem` / `SiegelWalfiszTheorem` (`θ = 1 / 2`)

> **STATUS: ACTIVE FRONTIER (Zero Placeholders, Zero Postulates, Zero Tensor Vocabulary)**

In `ChenMobiusSwitchingEndgame_candidate`, replacing the `R^2 ≤ D` 1D Selberg lower sieve with our
combinatorial Rosser linear sieve (`d ≤ D`) and Richert's capped `P_3` weight pushed distribution
level `θ = 1 / 2` (`BombieriVinogradovTheorem` / `MellendijkBombieriVinogradov` /
`SiegelWalfiszTheorem`) to **squarefree `(p, P_3)`**, while squarefree `(p, P_2)` still assumed
`ElliottHalberstamConjecture`.

This module completes Chen's bilinear switching step (`q₁ q₂ q₃ - 2` with `z < q₁ < y ≤ q₂ < q₃`)
entirely inside Lean 4.27, pushing **full squarefree `(p, P_2)`** and **strict two-curve `(n - 1) f(n)`
shtuka collapse** all the way down to **`BombieriVinogradovTheorem` / `MellendijkBombieriVinogradov` /
`SiegelWalfiszTheorem` (`θ = 1 / 2`) alone**—with **zero** `θ > 1 / 2` hypotheses:

1. **Section 1 — Rational Logarithm Majorant `logRat3`, Monotone Riemann–Stieltjes Mertens Calculus,
   & Degree-`3` Combinatorial Rosser Linear Sieve (`B = 3`) Main-Term Surplus**:
   - Proves the exact MVT derivative identity
     `d/dx (logRat3 x - ln x) = (x - 1)^4 / (6 x^2 (x + 1)^2) ≥ 0` (`log_le_logRat3`).
   - Proves universal 1D monotone `C^1` prime-sum bounds (`mertens_stieltjes_increasing_Ioc_le` and
     `mertens_stieltjes_decreasing_Ioc_le`) directly from `mertens_first_theorem_twoSided`.
   - Proves accumulator-division invariance `rosserErrAtDepth_div_acc_eq`, exact `(m + 3)`-power
     vanishing `rosserErrAtDepth_B3_eq_zero_of_pow_le`, and the 1D `du / u^2 = dw / w^2` (`w = u / (1 - u)`)
     polynomial propagation chain (`m = 0 → 1 → 2 → 3 → 4 → 5` plus geometric `(64 / 100)^k`
     contraction on `Φ₅(τ) = 243 τ min(τ, 1 / 3)^4` for all `r ≥ 3`), certifying at
     `D = ⌊X^(4997 / 10000)⌋`, `z = ⌊X^(9 / 100)⌋`, `z_sw = ⌊X^(1665 / 10000)⌋`:
     - Lower sieve (`Term 1`): `rosserListMainTerm false 3 D 1 L ≥ (995 / 1000) · V(L)`;
     - Shifted upper sieve (`Term 2`): `(1 / 2) ∑_{z < q ≤ y} (1 / (q - 1)) rosserListMainTerm true 3 (D / q) 1 L ≤ (799 / 1000) · V(L)`;
     - Switched upper sieve (`Term 3`): `rosserListMainTerm true 3 D 1 L_sw ≤ (1257 / 1000) · V(L_sw)`.

2. **Section 2 — Type-II Prime × Semiprime Hyperbolic Bilinear Progression Equidistribution from
   `BombieriVinogradovTheorem` Alone (`θ = 1 / 2`)**:
   - Constructs the CRT unit `chenCRTUnit` modulo `W * d` (`u_d ≡ 1 (mod W)`, `u_d ≡ 2 (mod d)`),
     strips non-coprime triples (`gcd(d, q₁ q₂ q₃) > 1`) with power saving `O(K₂ / z)`,
     applies `mellendijkDelta_le_nonprincipal_conductor_sum`, bounds large conductors
     `c > D_0 = ⌊(1 + ln K₂)^9⌋` unconditionally via `large_sieve_hyperbolic_bilinear_unconditional`, and
     bounds small conductors `2 ≤ c ≤ D_0` via `mellendijkUniformPsiBV_of_bombieriVinogradov` at `A = 35`.

3. **Section 3 — PNT Chen Triple-Count Majorant `|𝒯_all|` & Pointwise Chen–Rosser Transfer**:
   - Bounds `|𝒯_all|` via `BombieriVinogradovTheorem` at modulus `1` (`maxChebyshevThetaAPError B 1`)
     and a `48`-panel rational majorant (`T3 ≤ (193 / 1000) · ((W X + 1) / φ(W)) · V(L)`,
     leaving `≥ (3 / 1000) · ((W X + 1) / φ(W)) · V(L)` positive main-term surplus), and combines
     pointwise with `chen_buchstab_mobius_P2_lower_bound` and `shifted_rough_nonSquarefree_sum_le`.

4. **Section 4 — Level-Half Squarefree `(p, P_2)` Twins, Strict `√(p + 2)`-Separated Two-Curve
   Shtuka Graph Collapse, & Upgraded `SiegelWalfiszTheorem` Chen–Möbius Endgame**:
   - Proves `almostPrimeTwins_squarefree_P2_of_bombieriVinogradov`,
     `almostPrimeTwins_squarefree_P2_of_mellendijkBombieriVinogradov`, and
     `almostPrimeTwins_squarefree_P2_of_siegelWalfisz` (`(p : ℝ)^(1 / 12) < ((p + 2).minFac : ℝ)` and
     `primeOmega (p + 2) ≤ 2` with **zero** `θ > 1 / 2` hypotheses).
   - Unites level-half `(p, P_2)` with our Module #71 Jensen–Bernoulli `√(p + 2)` locking and adelic
     place-cancellation `H_{r, 0}` sign-flip (`strict_twoCurve_shtukaGraph_P2_collapse_of_siegelWalfisz`),
     and upgrades `twinPrimeConjecture_of_elliottHalberstam_and_chenMobius_constraint` down to
     `SiegelWalfiszTheorem` alone (`twinPrimeConjecture_of_siegelWalfisz_and_chenMobius_constraint`).
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators Classical
open F1.ExponentialCoverFlow

/-!
## 1. Rational Logarithm Majorant `logRat3`, Monotone Riemann–Stieltjes Mertens Calculus, & Degree-`3` Rosser Linear Sieve (`B = 3`)
-/

/-- Third-order rational Padé/artanh logarithm majorant on `[1, ∞)`:
`logRat3 w = (w - 1) * (w^2 + 10 * w + 1) / (6 * w * (w + 1))`
(algebraically equal to `2 * (t + t^3 / (3 * (1 - t^2)))` for `t = (w - 1) / (w + 1)`). -/
def logRat3 (w : ℝ) : ℝ :=
  (w - 1) * (w ^ (2 : ℕ) + 10 * w + 1) / (6 * w * (w + 1))

/-- Exact `ℚ` avatar of `logRat3` for fast kernel/rational panel certification. -/
def logRat3Q (w : ℚ) : ℚ :=
  (w - 1) * (w ^ (2 : ℕ) + 10 * w + 1) / (6 * w * (w + 1))

lemma logRat3Q_cast (w : ℚ) : ((logRat3Q w : ℚ) : ℝ) = logRat3 (w : ℝ) := by
  unfold logRat3Q logRat3
  push_cast
  rfl

/-- Exact derivative of `logRat3`, monotonicity on `(0, ∞)`, artanh-form equivalence, and tight
MVT upper bound `Real.log w ≤ logRat3 w` for all `1 ≤ w`
(via `d/dx (logRat3 x - ln x) = (x - 1)^4 / (6 x^2 (x + 1)^2) ≥ 0`). -/
theorem log_le_logRat3 :
    (∀ {x : ℝ}, 0 < x →
      HasDerivAt logRat3
        ((x ^ (4 : ℕ) + 2 * x ^ (3 : ℕ) + 18 * x ^ (2 : ℕ) + 2 * x + 1) /
          (6 * x ^ (2 : ℕ) * (x + 1) ^ (2 : ℕ))) x) ∧
    (∀ {w : ℝ}, 1 ≤ w → Real.log w ≤ logRat3 w) ∧
    (∀ {w₁ w₂ : ℝ}, 0 < w₁ → w₁ ≤ w₂ → logRat3 w₁ ≤ logRat3 w₂) ∧
    (∀ {w : ℝ}, 0 < w →
      logRat3 w =
        let t : ℝ := (w - 1) / (w + 1)
        2 * (t + t ^ (3 : ℕ) / (3 * (1 - t ^ (2 : ℕ))))) := by
  have hderiv : ∀ {x : ℝ}, 0 < x →
      HasDerivAt logRat3
        ((x ^ (4 : ℕ) + 2 * x ^ (3 : ℕ) + 18 * x ^ (2 : ℕ) + 2 * x + 1) /
          (6 * x ^ (2 : ℕ) * (x + 1) ^ (2 : ℕ))) x := by
    intro x hx
    unfold logRat3
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have hx1_ne : x + 1 ≠ 0 := by linarith
    have hden_ne : 6 * x * (x + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hx_ne) hx1_ne
    have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := by
      convert (hasDerivAt_id' x).sub_const (1 : ℝ) using 1
    have h2 : HasDerivAt (fun y : ℝ => y ^ (2 : ℕ) + 10 * y + 1) (2 * x + 10) x := by
      have hp2 : HasDerivAt (fun y : ℝ => y ^ (2 : ℕ)) (2 * x) x := by
        convert (hasDerivAt_id' x).pow 2 using 1; ring
      have h10 : HasDerivAt (fun y : ℝ => 10 * y) 10 x := by
        convert (hasDerivAt_id' x).const_mul (10 : ℝ) using 1; ring
      convert (hp2.add h10).add_const (1 : ℝ) using 1
    have hnum : HasDerivAt (fun y : ℝ => (y - 1) * (y ^ (2 : ℕ) + 10 * y + 1))
        (1 * (x ^ (2 : ℕ) + 10 * x + 1) + (x - 1) * (2 * x + 10)) x := h1.mul h2
    have hden : HasDerivAt (fun y : ℝ => 6 * y * (y + 1)) (12 * x + 6) x := by
      have hd1 : HasDerivAt (fun y : ℝ => 6 * y) 6 x := by
        convert (hasDerivAt_id' x).const_mul (6 : ℝ) using 1; ring
      have hd2 : HasDerivAt (fun y : ℝ => y + 1) 1 x := by
        convert (hasDerivAt_id' x).add_const (1 : ℝ) using 1
      convert hd1.mul hd2 using 1; ring
    convert hnum.div hden hden_ne using 1
    field_simp
    ring
  have hmono : ∀ {w₁ w₂ : ℝ}, 0 < w₁ → w₁ ≤ w₂ → logRat3 w₁ ≤ logRat3 w₂ := by
    intro w₁ w₂ hw₁ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · let d : ℝ → ℝ := fun x =>
        (x ^ (4 : ℕ) + 2 * x ^ (3 : ℕ) + 18 * x ^ (2 : ℕ) + 2 * x + 1) /
          (6 * x ^ (2 : ℕ) * (x + 1) ^ (2 : ℕ))
      have hcont : ContinuousOn logRat3 (Set.Icc w₁ w₂) :=
        fun x hx => (hderiv (lt_of_lt_of_le hw₁ hx.1)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope logRat3 d hlt hcont
        (fun x hx => hderiv (lt_trans hw₁ hx.1))
      have hc_pos : 0 < c := lt_trans hw₁ hc.1
      have hdc_pos : 0 < d c := by dsimp [d]; positivity
      rw [eq_div_iff (by linarith : w₂ - w₁ ≠ 0)] at hslope
      nlinarith [hslope, hdc_pos, hlt]
  have hlog_le : ∀ {w : ℝ}, 1 ≤ w → Real.log w ≤ logRat3 w := by
    intro w hw
    rcases eq_or_lt_of_le hw with rfl | hgt
    · simp [logRat3]
    · let ψ : ℝ → ℝ := fun x => logRat3 x - Real.log x
      let ψ' : ℝ → ℝ := fun x =>
        (x - 1) ^ (4 : ℕ) / (6 * x ^ (2 : ℕ) * (x + 1) ^ (2 : ℕ))
      have hψ_deriv : ∀ x : ℝ, 0 < x → HasDerivAt ψ (ψ' x) x := by
        intro x hx
        have hx_ne : x ≠ 0 := ne_of_gt hx
        have hx1_ne : x + 1 ≠ 0 := by linarith
        convert (hderiv hx).sub (Real.hasDerivAt_log hx_ne) using 1
        dsimp [ψ']
        field_simp
        ring
      have hcont : ContinuousOn ψ (Set.Icc 1 w) :=
        fun x hx => (hψ_deriv x (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hgt hcont
        (fun x hx => hψ_deriv x (lt_trans zero_lt_one hx.1))
      have hψ1 : ψ 1 = 0 := by simp [ψ, logRat3]
      have hc_pos : 0 < c := lt_trans zero_lt_one hc.1
      have hψ'_nn : 0 ≤ ψ' c := by dsimp [ψ']; positivity
      rw [hψ1, sub_zero, eq_div_iff (by linarith : w - 1 ≠ 0)] at hslope
      have hψw_nn : 0 ≤ ψ w := by nlinarith [hslope, hψ'_nn, hgt]
      dsimp [ψ] at hψw_nn
      linarith
  have hartanh : ∀ {w : ℝ}, 0 < w →
      logRat3 w =
        let t : ℝ := (w - 1) / (w + 1)
        2 * (t + t ^ (3 : ℕ) / (3 * (1 - t ^ (2 : ℕ)))) := by
    intro w hw
    dsimp only
    unfold logRat3
    have hw_ne : w ≠ 0 := ne_of_gt hw
    have hw1_ne : w + 1 ≠ 0 := by linarith
    have h1_sub : 1 - ((w - 1) / (w + 1)) ^ (2 : ℕ) = 4 * w / (w + 1) ^ (2 : ℕ) := by
      field_simp; ring
    rw [h1_sub]
    field_simp
    ring
  exact ⟨hderiv, hlog_le, hmono, hartanh⟩

/-- **Monotone-Increasing Riemann–Stieltjes Mertens Summation Lemma (`mertens_stieltjes_increasing_Ioc_le`)**:
Let `5 ≤ a ≤ b`, and let `g G : ℝ → ℝ` satisfy `0 ≤ g x`, `MonotoneOn g (Set.Icc (ln a) (ln b))`,
and `HasDerivAt G (g x) x` on `Set.Icc (ln a) (ln b)`. Then
`∑_{q ∈ (Ioc a b).filter Prime} (g(ln q) * ln q) / (q - 1) ≤
  (1 + 1 / a) * (G(ln b) - G(ln a) + 12 * g(ln b))`. -/
theorem mertens_stieltjes_increasing_Ioc_le
    {a b : ℕ} (ha5 : 5 ≤ a) (hab : a ≤ b)
    (g G : ℝ → ℝ)
    (hg_nn : ∀ x ∈ Set.Icc (Real.log (a : ℝ)) (Real.log (b : ℝ)), 0 ≤ g x)
    (hg_mono : MonotoneOn g (Set.Icc (Real.log (a : ℝ)) (Real.log (b : ℝ))))
    (hG_deriv : ∀ x ∈ Set.Icc (Real.log (a : ℝ)) (Real.log (b : ℝ)), HasDerivAt G (g x) x) :
    (∑ q ∈ (Finset.Ioc a b).filter Nat.Prime,
        (g (Real.log (q : ℝ)) * Real.log (q : ℝ)) / ((q : ℝ) - 1)) ≤
      (1 + 1 / (a : ℝ)) *
        (G (Real.log (b : ℝ)) - G (Real.log (a : ℝ)) + 12 * g (Real.log (b : ℝ))) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hla_le_lb : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log ha_pos (by exact_mod_cast hab)
  have hgb_nn : 0 ≤ g (Real.log (b : ℝ)) := hg_nn _ ⟨hla_le_lb, le_rfl⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, sub_self, zero_add]
    positivity
  · -- Step 1: Replace `1 / (q - 1)` by `(1 + 1 / a) * (1 / q)`
    have hpt_inv : ∀ q ∈ (Finset.Ioc a b).filter Nat.Prime,
        (g (Real.log (q : ℝ)) * Real.log (q : ℝ)) / ((q : ℝ) - 1) ≤
          (1 + 1 / (a : ℝ)) * (g (Real.log (q : ℝ)) * (Real.log (q : ℝ) / (q : ℝ))) := by
      intro q hq
      have hqa : a < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      have hqb : q ≤ b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
        linarith
      have hlq_mem : Real.log (q : ℝ) ∈ Set.Icc (Real.log (a : ℝ)) (Real.log (b : ℝ)) :=
        ⟨Real.log_le_log ha_pos (by exact_mod_cast (le_of_lt hqa)),
         Real.log_le_log hq_pos (by exact_mod_cast hqb)⟩
      have hinv : (1 : ℝ) / ((q : ℝ) - 1) ≤ (1 + 1 / (a : ℝ)) * (1 / (q : ℝ)) := by
        rw [mul_one_div, div_le_div_iff₀ hqm1_pos hq_pos, one_add_div (ne_of_gt ha_pos),
          div_mul_eq_mul_div, le_div_iff₀ ha_pos]
        have haq : (a : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ q)
        nlinarith
      have hprod_nn : 0 ≤ g (Real.log (q : ℝ)) * Real.log (q : ℝ) :=
        mul_nonneg (hg_nn _ hlq_mem) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)))
      calc (g (Real.log (q : ℝ)) * Real.log (q : ℝ)) / ((q : ℝ) - 1)
          = (g (Real.log (q : ℝ)) * Real.log (q : ℝ)) * (1 / ((q : ℝ) - 1)) := div_eq_mul_one_div _ _
        _ ≤ (g (Real.log (q : ℝ)) * Real.log (q : ℝ)) * ((1 + 1 / (a : ℝ)) * (1 / (q : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv hprod_nn
        _ = (1 + 1 / (a : ℝ)) * (g (Real.log (q : ℝ)) * (Real.log (q : ℝ) / (q : ℝ))) := by ring
    -- Step 2: Decompose `S k = Real.log k + E k` with `-9 ≤ E k ≤ 2`
    let S : ℕ → ℝ := fun k => ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
    let E : ℕ → ℝ := fun k => S k - Real.log (k : ℝ)
    have hlog4_le2 : Real.log (4 : ℝ) ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_lt_d9]
    have hE_bounds : ∀ k : ℕ, 1 ≤ k → -9 ≤ E k ∧ E k ≤ 2 := by
      intro k hk1
      rcases mertens_first_theorem_twoSided hk1 with ⟨hlo, hhi⟩
      dsimp [E, S]
      exact ⟨by linarith, by linarith⟩
    have hsum_eq :
        (∑ q ∈ (Finset.Ioc a b).filter Nat.Prime,
            g (Real.log (q : ℝ)) * (Real.log (q : ℝ) / (q : ℝ))) =
          (∑ k ∈ Finset.Ioc a b,
              g (Real.log (k : ℝ)) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ))) +
            (∑ k ∈ Finset.Ioc a b, g (Real.log (k : ℝ)) * (E k - E (k - 1))) := by
      rw [← Finset.sum_add_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hak : a < k := (Finset.mem_Ioc.mp hk).1
      have hicc : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k ∉ Finset.Icc 2 (k - 1) := by simp only [Finset.mem_Icc]; omega
      have hSk : S k - S (k - 1) = if Nat.Prime k then Real.log (k : ℝ) / (k : ℝ) else 0 := by
        dsimp [S]
        rw [hicc, Finset.filter_insert]
        by_cases hpr : Nat.Prime k
        · rw [if_pos hpr, if_pos hpr,
            Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1), add_sub_cancel_right]
        · rw [if_neg hpr, if_neg hpr, sub_self]
      have hlin : (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) + (E k - E (k - 1)) =
          S k - S (k - 1) := by dsimp [E]; ring
      rw [← mul_add, hlin, hSk]
      split_ifs <;> ring
    -- Step 3: Bound `∑_{k ∈ Ioc a b} g(ln k) * (E k - E(k - 1)) ≤ 11 * g(ln b)` by summation by parts
    have hsbp_E : ∀ M : ℕ, a < M →
        (∑ k ∈ Finset.Ioc a M, g (Real.log (k : ℝ)) * (E k - E (k - 1))) =
          g (Real.log (M : ℝ)) * E M - g (Real.log ((a + 1 : ℕ) : ℝ)) * E a -
            ∑ k ∈ Finset.Icc (a + 1) (M - 1),
              (g (Real.log ((k + 1 : ℕ) : ℝ)) - g (Real.log (k : ℝ))) * E k := by
      intro M
      induction M with
      | zero => intro h; omega
      | succ m ih =>
          intro hm
          rcases eq_or_lt_of_le (show a ≤ m by omega) with rfl | ham
          · have hioc : Finset.Ioc a (a + 1) = {a + 1} := by
              ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
            have hicc : Finset.Icc (a + 1) (a + 1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hioc, hicc, Finset.sum_singleton, Finset.sum_empty, Nat.add_sub_cancel]
            ring
          · have hioc : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by
              ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            have hicc : Finset.Icc (a + 1) (m + 1 - 1) = insert m (Finset.Icc (a + 1) (m - 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot_m : m ∉ Finset.Icc (a + 1) (m - 1) := by simp only [Finset.mem_Icc]; omega
            rw [hioc, Finset.sum_insert (by simp), ih ham, hicc, Finset.sum_insert hnot_m,
              Nat.add_sub_cancel]
            ring
    have hlog_mem : ∀ k : ℕ, a ≤ k → k ≤ b →
        Real.log (k : ℝ) ∈ Set.Icc (Real.log (a : ℝ)) (Real.log (b : ℝ)) := fun k h1 h2 =>
      ⟨Real.log_le_log ha_pos (by exact_mod_cast h1),
       Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast h2)⟩
    have hE_sum_le :
        (∑ k ∈ Finset.Ioc a b, g (Real.log (k : ℝ)) * (E k - E (k - 1))) ≤
          11 * g (Real.log (b : ℝ)) := by
      rw [hsbp_E b hlt]
      have hga1_nn : 0 ≤ g (Real.log ((a + 1 : ℕ) : ℝ)) :=
        hg_nn _ (hlog_mem (a + 1) (by omega) (by omega))
      have hEb : g (Real.log (b : ℝ)) * E b ≤ 2 * g (Real.log (b : ℝ)) := by
        have := (hE_bounds b (by omega)).2
        nlinarith
      have hEa : -(g (Real.log ((a + 1 : ℕ) : ℝ)) * E a) ≤ 9 * g (Real.log ((a + 1 : ℕ) : ℝ)) := by
        have := (hE_bounds a (by omega)).1
        nlinarith
      have hmid :
          -(∑ k ∈ Finset.Icc (a + 1) (b - 1),
              (g (Real.log ((k + 1 : ℕ) : ℝ)) - g (Real.log (k : ℝ))) * E k) ≤
            9 * (g (Real.log (b : ℝ)) - g (Real.log ((a + 1 : ℕ) : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
        have hpt : ∀ k ∈ Finset.Icc (a + 1) (b - 1),
            -((g (Real.log ((k + 1 : ℕ) : ℝ)) - g (Real.log (k : ℝ))) * E k) ≤
              9 * (g (Real.log ((k + 1 : ℕ) : ℝ)) - g (Real.log (k : ℝ))) := by
          intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
          have hdiff_nn : 0 ≤ g (Real.log ((k + 1 : ℕ) : ℝ)) - g (Real.log (k : ℝ)) :=
            sub_nonneg.mpr (hg_mono (hlog_mem k (by omega) (by omega))
              (hlog_mem (k + 1) (by omega) (by omega))
              (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ k)))
          have hEk := (hE_bounds k (by omega)).1
          nlinarith
        have htele : ∀ M : ℕ, a < M →
            (∑ k ∈ Finset.Icc (a + 1) (M - 1),
              9 * (g (Real.log ((k + 1 : ℕ) : ℝ)) - g (Real.log (k : ℝ)))) =
            9 * (g (Real.log (M : ℝ)) - g (Real.log ((a + 1 : ℕ) : ℝ))) := by
          intro M
          induction M with
          | zero => intro h; omega
          | succ m ih =>
              intro hm
              rcases eq_or_lt_of_le (show a ≤ m by omega) with rfl | ham
              · simp
              · have hicc : Finset.Icc (a + 1) (m + 1 - 1) = insert m (Finset.Icc (a + 1) (m - 1)) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnot : m ∉ Finset.Icc (a + 1) (m - 1) := by simp only [Finset.mem_Icc]; omega
                rw [hicc, Finset.sum_insert hnot, ih ham]; ring
        exact le_trans (Finset.sum_le_sum hpt) (le_of_eq (htele b hlt))
      linarith
    -- Step 4: Bound `∑_{k ∈ Ioc a b} g(ln k) * (ln k - ln(k - 1)) ≤ G(ln b) - G(ln a) + g(ln b)`
    have hsmooth_le :
        (∑ k ∈ Finset.Ioc a b,
            g (Real.log (k : ℝ)) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ))) ≤
          G (Real.log (b : ℝ)) - G (Real.log (a : ℝ)) + g (Real.log (b : ℝ)) := by
      have hpt : ∀ k ∈ Finset.Ioc a b,
          g (Real.log (k : ℝ)) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) ≤
            (G (Real.log (k : ℝ)) - G (Real.log ((k - 1 : ℕ) : ℝ))) +
              (g (Real.log (k : ℝ)) - g (Real.log ((k - 1 : ℕ) : ℝ))) := by
        intro k hk
        rcases Finset.mem_Ioc.mp hk with ⟨hka, hkb⟩
        have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlt_log : Real.log ((k - 1 : ℕ) : ℝ) < Real.log (k : ℝ) :=
          Real.log_lt_log hkm1_pos (by exact_mod_cast (by omega : k - 1 < k))
        have hmem_lo := hlog_mem (k - 1) (by omega) (by omega)
        have hmem_hi := hlog_mem k (by omega) hkb
        have hsub_icc : Set.Icc (Real.log ((k - 1 : ℕ) : ℝ)) (Real.log (k : ℝ)) ⊆
            Set.Icc (Real.log (a : ℝ)) (Real.log (b : ℝ)) :=
          fun x hx => ⟨le_trans hmem_lo.1 hx.1, le_trans hx.2 hmem_hi.2⟩
        have hcontG : ContinuousOn G (Set.Icc (Real.log ((k - 1 : ℕ) : ℝ)) (Real.log (k : ℝ))) :=
          fun x hx => (hG_deriv x (hsub_icc hx)).continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G g hlt_log hcontG
          (fun x hx => hG_deriv x (hsub_icc ⟨le_of_lt hx.1, le_of_lt hx.2⟩))
        rw [eq_div_iff (by linarith : Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) ≠ 0)] at hslope
        have hgc_ge : g (Real.log ((k - 1 : ℕ) : ℝ)) ≤ g c :=
          hg_mono hmem_lo (hsub_icc ⟨le_of_lt hc.1, le_of_lt hc.2⟩) (le_of_lt hc.1)
        have hmvt :
            g (Real.log ((k - 1 : ℕ) : ℝ)) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) ≤
              G (Real.log (k : ℝ)) - G (Real.log ((k - 1 : ℕ) : ℝ)) := by
          rw [← hslope]
          exact mul_le_mul_of_nonneg_right hgc_ge (by linarith)
        have hlog_step1 : Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) ≤ 1 := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hkm1_pos)
          rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt hkm1_pos)] at h1
          have hdiv : (k : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 = 1 / ((k - 1 : ℕ) : ℝ) := by
            have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
            have : ((k - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hkm1_pos
            field_simp; linarith
          have hle1 : 1 / ((k - 1 : ℕ) : ℝ) ≤ 1 :=
            (div_le_one hkm1_pos).mpr (by exact_mod_cast (by omega : 1 ≤ k - 1))
          linarith
        have hdiff_g_nn : 0 ≤ g (Real.log (k : ℝ)) - g (Real.log ((k - 1 : ℕ) : ℝ)) :=
          sub_nonneg.mpr (hg_mono hmem_lo hmem_hi (le_of_lt hlt_log))
        have hshift :
            (g (Real.log (k : ℝ)) - g (Real.log ((k - 1 : ℕ) : ℝ))) *
                (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) ≤
              g (Real.log (k : ℝ)) - g (Real.log ((k - 1 : ℕ) : ℝ)) := by
          nlinarith
        nlinarith
      have htele_ioc : ∀ (F : ℕ → ℝ) (M : ℕ), a < M →
          (∑ k ∈ Finset.Ioc a M, (F k - F (k - 1))) = F M - F a := by
        intro F M
        induction M with
        | zero => intro h; omega
        | succ m ih =>
            intro hm
            rcases eq_or_lt_of_le (show a ≤ m by omega) with rfl | ham
            · have hioc : Finset.Ioc a (a + 1) = {a + 1} := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
              rw [hioc, Finset.sum_singleton, Nat.add_sub_cancel]
            · have hioc : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              rw [hioc, Finset.sum_insert (by simp), ih ham, Nat.add_sub_cancel]; ring
      have hga_nn : 0 ≤ g (Real.log (a : ℝ)) := hg_nn _ ⟨le_rfl, hla_le_lb⟩
      calc (∑ k ∈ Finset.Ioc a b,
              g (Real.log (k : ℝ)) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)))
          ≤ ∑ k ∈ Finset.Ioc a b,
              ((G (Real.log (k : ℝ)) - G (Real.log ((k - 1 : ℕ) : ℝ))) +
                (g (Real.log (k : ℝ)) - g (Real.log ((k - 1 : ℕ) : ℝ)))) :=
            Finset.sum_le_sum hpt
        _ = (G (Real.log (b : ℝ)) - G (Real.log (a : ℝ))) +
              (g (Real.log (b : ℝ)) - g (Real.log (a : ℝ))) := by
            rw [Finset.sum_add_distrib,
              htele_ioc (fun m => G (Real.log (m : ℝ))) b hlt,
              htele_ioc (fun m => g (Real.log (m : ℝ))) b hlt]
        _ ≤ G (Real.log (b : ℝ)) - G (Real.log (a : ℝ)) + g (Real.log (b : ℝ)) := by linarith
    calc (∑ q ∈ (Finset.Ioc a b).filter Nat.Prime,
            (g (Real.log (q : ℝ)) * Real.log (q : ℝ)) / ((q : ℝ) - 1))
        ≤ ∑ q ∈ (Finset.Ioc a b).filter Nat.Prime,
            (1 + 1 / (a : ℝ)) * (g (Real.log (q : ℝ)) * (Real.log (q : ℝ) / (q : ℝ))) :=
          Finset.sum_le_sum hpt_inv
      _ = (1 + 1 / (a : ℝ)) *
            (∑ q ∈ (Finset.Ioc a b).filter Nat.Prime,
              g (Real.log (q : ℝ)) * (Real.log (q : ℝ) / (q : ℝ))) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + 1 / (a : ℝ)) *
            (G (Real.log (b : ℝ)) - G (Real.log (a : ℝ)) + 12 * g (Real.log (b : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hsum_eq]
          linarith [hsmooth_le, hE_sum_le]

/-- **Monotone-Decreasing Riemann–Stieltjes Mertens Summation Lemma (`mertens_stieltjes_decreasing_Ioc_le`)**:
Let `5 ≤ a ≤ b`, and let `g G : ℝ → ℝ` satisfy `0 ≤ g x`, `AntitoneOn g (Set.Icc (ln a) (ln b))`,
and `HasDerivAt G (g x) x` on `Set.Icc (ln a) (ln b)`. Then
`∑_{q ∈ (Ioc a b).filter Prime} (g(ln q) * ln q) / (q - 1) ≤
  (1 + 1 / a) * (G(ln b) - G(ln a) + 11 * g(ln a))`. -/
theorem mertens_stieltjes_decreasing_Ioc_le
    {a b : ℕ} (ha5 : 5 ≤ a) (hab : a ≤ b)
    (g G : ℝ → ℝ)
    (hg_nn : ∀ x ∈ Set.Icc (Real.log (a : ℝ)) (Real.log (b : ℝ)), 0 ≤ g x)
    (hg_anti : AntitoneOn g (Set.Icc (Real.log (a : ℝ)) (Real.log (b : ℝ))))
    (hG_deriv : ∀ x ∈ Set.Icc (Real.log (a : ℝ)) (Real.log (b : ℝ)), HasDerivAt G (g x) x) :
    (∑ q ∈ (Finset.Ioc a b).filter Nat.Prime,
        (g (Real.log (q : ℝ)) * Real.log (q : ℝ)) / ((q : ℝ) - 1)) ≤
      (1 + 1 / (a : ℝ)) *
        (G (Real.log (b : ℝ)) - G (Real.log (a : ℝ)) + 11 * g (Real.log (a : ℝ))) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hla_le_lb : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log ha_pos (by exact_mod_cast hab)
  have hga_nn : 0 ≤ g (Real.log (a : ℝ)) := hg_nn _ ⟨le_rfl, hla_le_lb⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, sub_self, zero_add]
    positivity
  · have hlog_mem : ∀ k : ℕ, a ≤ k → k ≤ b →
        Real.log (k : ℝ) ∈ Set.Icc (Real.log (a : ℝ)) (Real.log (b : ℝ)) := fun k h1 h2 =>
      ⟨Real.log_le_log ha_pos (by exact_mod_cast h1),
       Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast h2)⟩
    have hpt_inv : ∀ q ∈ (Finset.Ioc a b).filter Nat.Prime,
        (g (Real.log (q : ℝ)) * Real.log (q : ℝ)) / ((q : ℝ) - 1) ≤
          (1 + 1 / (a : ℝ)) * (g (Real.log (q : ℝ)) * (Real.log (q : ℝ) / (q : ℝ))) := by
      intro q hq
      have hqa : a < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      have hqb : q ≤ b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
        linarith
      have hinv : (1 : ℝ) / ((q : ℝ) - 1) ≤ (1 + 1 / (a : ℝ)) * (1 / (q : ℝ)) := by
        rw [mul_one_div, div_le_div_iff₀ hqm1_pos hq_pos, one_add_div (ne_of_gt ha_pos),
          div_mul_eq_mul_div, le_div_iff₀ ha_pos]
        have haq : (a : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ q)
        nlinarith
      have hprod_nn : 0 ≤ g (Real.log (q : ℝ)) * Real.log (q : ℝ) :=
        mul_nonneg (hg_nn _ (hlog_mem q (le_of_lt hqa) hqb))
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)))
      calc (g (Real.log (q : ℝ)) * Real.log (q : ℝ)) / ((q : ℝ) - 1)
          = (g (Real.log (q : ℝ)) * Real.log (q : ℝ)) * (1 / ((q : ℝ) - 1)) := div_eq_mul_one_div _ _
        _ ≤ (g (Real.log (q : ℝ)) * Real.log (q : ℝ)) * ((1 + 1 / (a : ℝ)) * (1 / (q : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv hprod_nn
        _ = (1 + 1 / (a : ℝ)) * (g (Real.log (q : ℝ)) * (Real.log (q : ℝ) / (q : ℝ))) := by ring
    let A : ℕ → ℝ := fun k => ∑ q ∈ (Finset.Ioc a k).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ)
    let B : ℕ → ℝ := fun k => if k ≤ a then 0 else Real.log (k : ℝ) - Real.log (a : ℝ) + 11
    have hAa : A a = 0 := by dsimp [A]; rw [Finset.Ioc_self]; simp
    have hBa : B a = 0 := by dsimp [B]; rw [if_pos le_rfl]
    have hlog4_le2 : Real.log (4 : ℝ) ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_lt_d9]
    have hAB : ∀ k ∈ Finset.Ioc a b, A k ≤ B k := by
      intro k hk
      have hak : a < k := (Finset.mem_Ioc.mp hk).1
      dsimp [A, B]; rw [if_neg (not_le.mpr hak)]
      have hsplit_M :
          ((Finset.Icc 2 a).filter Nat.Prime) ∪ ((Finset.Ioc a k).filter Nat.Prime) =
            (Finset.Icc 2 k).filter Nat.Prime := by
        ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        exact ⟨by rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩,
          fun ⟨⟨h1, h2⟩, hp⟩ => if h : q ≤ a then Or.inl ⟨⟨h1, h⟩, hp⟩ else Or.inr ⟨⟨by omega, h2⟩, hp⟩⟩
      have hdisj_M :
          Disjoint ((Finset.Icc 2 a).filter Nat.Prime) ((Finset.Ioc a k).filter Nat.Prime) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        have hqa := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
        have hqa' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
        omega
      have hsum_u := Finset.sum_union hdisj_M (f := fun q : ℕ => Real.log (q : ℝ) / (q : ℝ))
      rw [hsplit_M] at hsum_u
      have hMa := (mertens_first_theorem_twoSided (N := a) (by omega)).1
      have hMk := (mertens_first_theorem_twoSided (N := k) (by omega)).2
      linarith [hsum_u, hMa, hMk, hlog4_le2]
    let gk : ℕ → ℝ := fun k => g (Real.log (k : ℝ))
    have hAdiff :
        (∑ q ∈ (Finset.Ioc a b).filter Nat.Prime,
            g (Real.log (q : ℝ)) * (Real.log (q : ℝ) / (q : ℝ))) =
          ∑ k ∈ Finset.Ioc a b, gk k * (A k - A (k - 1)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hak : a < k := (Finset.mem_Ioc.mp hk).1
      have hioc : Finset.Ioc a k = insert k (Finset.Ioc a (k - 1)) := by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : k ∉ Finset.Ioc a (k - 1) := by simp only [Finset.mem_Ioc]; omega
      have hdk : A k - A (k - 1) = if Nat.Prime k then Real.log (k : ℝ) / (k : ℝ) else 0 := by
        dsimp [A]; rw [hioc, Finset.filter_insert]
        by_cases hpr : Nat.Prime k
        · rw [if_pos hpr, if_pos hpr,
            Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1), add_sub_cancel_right]
        · rw [if_neg hpr, if_neg hpr, sub_self]
      rw [hdk]; dsimp [gk]; split_ifs <;> ring
    have habel := abel_decreasing_comparison_Ioc hlt gk A B
      (hg_nn _ ⟨hla_le_lb, le_rfl⟩)
      (fun k hk1 hk2 => hg_anti (hlog_mem k (by omega) (by omega))
        (hlog_mem (k + 1) (by omega) (by omega))
        (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ k)))
      hAa hBa hAB
    have hB_pt : ∀ k ∈ Finset.Ioc a b,
        gk k * (B k - B (k - 1)) ≤
          (G (Real.log (k : ℝ)) - G (Real.log ((k - 1 : ℕ) : ℝ))) +
            (if k = a + 1 then 11 * g (Real.log (a : ℝ)) else 0) := by
      intro k hk
      rcases Finset.mem_Ioc.mp hk with ⟨hka, hkb⟩
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlt_log : Real.log ((k - 1 : ℕ) : ℝ) < Real.log (k : ℝ) :=
        Real.log_lt_log hkm1_pos (by exact_mod_cast (by omega : k - 1 < k))
      have hmem_lo := hlog_mem (k - 1) (by omega) (by omega)
      have hmem_hi := hlog_mem k (by omega) hkb
      have hsub_icc : Set.Icc (Real.log ((k - 1 : ℕ) : ℝ)) (Real.log (k : ℝ)) ⊆
          Set.Icc (Real.log (a : ℝ)) (Real.log (b : ℝ)) :=
        fun x hx => ⟨le_trans hmem_lo.1 hx.1, le_trans hx.2 hmem_hi.2⟩
      have hcontG : ContinuousOn G (Set.Icc (Real.log ((k - 1 : ℕ) : ℝ)) (Real.log (k : ℝ))) :=
        fun x hx => (hG_deriv x (hsub_icc hx)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G g hlt_log hcontG
        (fun x hx => hG_deriv x (hsub_icc ⟨le_of_lt hx.1, le_of_lt hx.2⟩))
      rw [eq_div_iff (by linarith : Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) ≠ 0)] at hslope
      have hgc_ge : g (Real.log (k : ℝ)) ≤ g c :=
        hg_anti (hsub_icc ⟨le_of_lt hc.1, le_of_lt hc.2⟩) hmem_hi (le_of_lt hc.2)
      have hmvt :
          gk k * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) ≤
            G (Real.log (k : ℝ)) - G (Real.log ((k - 1 : ℕ) : ℝ)) := by
        dsimp [gk]; rw [← hslope]
        exact mul_le_mul_of_nonneg_right hgc_ge (by linarith)
      by_cases hk_eq : k = a + 1
      · subst hk_eq
        rw [if_pos rfl, Nat.add_sub_cancel, hBa, sub_zero]
        dsimp [B] at hmvt ⊢
        rw [if_neg (by omega)]
        have hga1_le : gk (a + 1) ≤ g (Real.log (a : ℝ)) :=
          hg_anti ⟨le_rfl, hla_le_lb⟩ (hlog_mem (a + 1) (by omega) (by omega))
            (Real.log_le_log ha_pos (by exact_mod_cast Nat.le_succ a))
        nlinarith
      · rw [if_neg hk_eq, add_zero]
        have hBk : B k - B (k - 1) = Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
          dsimp [B]; rw [if_neg (by omega), if_neg (by omega)]; ring
        rwa [hBk]
    have htele_G : ∀ M : ℕ, a < M →
        (∑ k ∈ Finset.Ioc a M, (G (Real.log (k : ℝ)) - G (Real.log ((k - 1 : ℕ) : ℝ)))) =
          G (Real.log (M : ℝ)) - G (Real.log (a : ℝ)) := by
      intro M
      induction M with
      | zero => intro h; omega
      | succ m ih =>
          intro hm
          rcases eq_or_lt_of_le (show a ≤ m by omega) with rfl | ham
          · have hioc : Finset.Ioc a (a + 1) = {a + 1} := by
              ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
            rw [hioc, Finset.sum_singleton, Nat.add_sub_cancel]
          · have hioc : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by
              ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            rw [hioc, Finset.sum_insert (by simp), ih ham, Nat.add_sub_cancel]; ring
    have ha1_mem : a + 1 ∈ Finset.Ioc a b := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hsum_ite :
        (∑ k ∈ Finset.Ioc a b, if k = a + 1 then 11 * g (Real.log (a : ℝ)) else 0) =
          11 * g (Real.log (a : ℝ)) := by
      rw [Finset.sum_ite_eq' (Finset.Ioc a b) (a + 1), if_pos ha1_mem]
    calc (∑ q ∈ (Finset.Ioc a b).filter Nat.Prime,
            (g (Real.log (q : ℝ)) * Real.log (q : ℝ)) / ((q : ℝ) - 1))
        ≤ (1 + 1 / (a : ℝ)) * ∑ k ∈ Finset.Ioc a b, gk k * (A k - A (k - 1)) := by
          rw [← hAdiff, Finset.mul_sum]
          exact Finset.sum_le_sum hpt_inv
      _ ≤ (1 + 1 / (a : ℝ)) * ∑ k ∈ Finset.Ioc a b, gk k * (B k - B (k - 1)) :=
          mul_le_mul_of_nonneg_left habel (by positivity)
      _ ≤ (1 + 1 / (a : ℝ)) *
            (G (Real.log (b : ℝ)) - G (Real.log (a : ℝ)) + 11 * g (Real.log (a : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine le_trans (Finset.sum_le_sum hB_pt) ?_
          rw [Finset.sum_add_distrib, htele_G b hlt, hsum_ite]

/-- **Structural Identities for `rosserErrAtDepth`**:
1. Accumulator-division invariance (`1 ≤ acc`, `∀ p ∈ M, 1 ≤ p`):
   `rosserErrAtDepth m b B D acc M = rosserErrAtDepth m b B (D / acc) 1 M`;
2. Parity vanishing: `rosserErrAtDepth (2 * r) false B D acc M = 0` and
   `rosserErrAtDepth (2 * r + 1) true B D acc M = 0`;
3. Nonnegativity (`∀ p ∈ M, 3 ≤ p`): `0 ≤ rosserErrAtDepth m b B D acc M`;
4. Top-cap reduction on descending lists (`M.Pairwise (· > ·)`):
   `rosserPrimeDensity M + rosserErrAtDepth 0 true B D 1 M =
     rosserPrimeDensity (M.filter (fun p => decide (p ^ B ≤ D)))` and for `1 ≤ m`,
   `rosserErrAtDepth m true B D 1 M =
     rosserErrAtDepth m true B D 1 (M.filter (fun p => decide (p ^ B ≤ D)))`;
5. Exact `(m + B)`-power vanishing (`1 ≤ B`): whenever `(∀ p ∈ M, 1 ≤ p)` and
   `(∀ p ∈ M, p ^ (m + B) ≤ D)`, `rosserErrAtDepth m b B D 1 M = 0`. -/
theorem rosserErrAtDepth_structural_laws :
    (∀ (m : ℕ) (b : Bool) (B D acc : ℕ) (M : List ℕ), 1 ≤ acc → (∀ p ∈ M, 1 ≤ p) →
      rosserErrAtDepth m b B D acc M = rosserErrAtDepth m b B (D / acc) 1 M) ∧
    (∀ (r B D : ℕ) (M : List ℕ) (acc : ℕ),
      rosserErrAtDepth (2 * r) false B D acc M = 0 ∧
        rosserErrAtDepth (2 * r + 1) true B D acc M = 0) ∧
    (∀ (m : ℕ) (b : Bool) (B D : ℕ) (M : List ℕ) (acc : ℕ),
      (∀ p ∈ M, 3 ≤ p) → 0 ≤ rosserErrAtDepth m b B D acc M) ∧
    (∀ (B D : ℕ) (M : List ℕ), M.Pairwise (· > ·) →
      rosserPrimeDensity M + rosserErrAtDepth 0 true B D 1 M =
          rosserPrimeDensity (M.filter (fun p => decide (p ^ B ≤ D))) ∧
        (∀ m : ℕ, 1 ≤ m →
          rosserErrAtDepth m true B D 1 M =
            rosserErrAtDepth m true B D 1 (M.filter (fun p => decide (p ^ B ≤ D))))) ∧
    (∀ {B : ℕ}, 1 ≤ B → ∀ (m : ℕ) (b : Bool) (D : ℕ) (M : List ℕ),
      (∀ p ∈ M, 1 ≤ p) → (∀ p ∈ M, p ^ (m + B) ≤ D) →
      rosserErrAtDepth m b B D 1 M = 0) := by
  -- 1. Accumulator-division invariance
  have hdiv_acc : ∀ (M : List ℕ) (m : ℕ) (b : Bool) (B D acc : ℕ),
      1 ≤ acc → (∀ p ∈ M, 1 ≤ p) →
      rosserErrAtDepth m b B D acc M = rosserErrAtDepth m b B (D / acc) 1 M := by
    intro M
    induction M with
    | nil => intros; simp [rosserErrAtDepth]
    | cons q qs ih =>
        intro m b B D acc hacc hM
        have hq1 : 1 ≤ q := hM q List.mem_cons_self
        have hqs1 : ∀ p ∈ qs, 1 ≤ p := fun p hp => hM p (List.mem_cons_of_mem q hp)
        have hcond_iff : (acc * q ^ B ≤ D) ↔ (1 * q ^ B ≤ D / acc) := by
          rw [one_mul, Nat.le_div_iff_mul_le hacc, mul_comm]
        have hdiv_mul : (D / acc) / q = D / (acc * q) := Nat.div_div_eq_div_mul D acc q
        cases b
        · cases m with
          | zero =>
              simp only [rosserErrAtDepth, Bool.false_eq_true, ↓reduceIte]
              exact ih 0 false B D acc hacc hqs1
          | succ m' =>
              simp only [rosserErrAtDepth, Bool.false_eq_true, ↓reduceIte, one_mul]
              rw [ih (m' + 1) false B D acc hacc hqs1,
                ih m' true B D (acc * q) (Nat.mul_pos hacc hq1) hqs1,
                ih m' true B (D / acc) q hq1 hqs1, hdiv_mul]
        · by_cases hc : acc * q ^ B ≤ D
          · have hc' : q ^ B ≤ D / acc := by simpa only [one_mul] using hcond_iff.mp hc
            cases m with
            | zero =>
                simp only [rosserErrAtDepth, ↓reduceIte, one_mul]
                rw [if_pos hc, if_pos hc']
                exact ih 0 true B D acc hacc hqs1
            | succ m' =>
                simp only [rosserErrAtDepth, ↓reduceIte, one_mul]
                rw [if_pos hc, if_pos hc',
                  ih (m' + 1) true B D acc hacc hqs1,
                  ih m' false B D (acc * q) (Nat.mul_pos hacc hq1) hqs1,
                  ih m' false B (D / acc) q hq1 hqs1, hdiv_mul]
          · have hc' : ¬ (q ^ B ≤ D / acc) :=
              fun h => hc (hcond_iff.mpr (by simpa only [one_mul] using h))
            cases m with
            | zero =>
                simp only [rosserErrAtDepth, ↓reduceIte, one_mul]
                rw [if_neg hc, if_neg hc', ih 0 true B D acc hacc hqs1]
            | succ m' =>
                simp only [rosserErrAtDepth, ↓reduceIte, one_mul]
                rw [if_neg hc, if_neg hc']
                exact ih (m' + 1) true B D acc hacc hqs1
  -- 2. Parity vanishing
  have hparity : ∀ (r B D : ℕ) (M : List ℕ) (acc : ℕ),
      rosserErrAtDepth (2 * r) false B D acc M = 0 ∧
        rosserErrAtDepth (2 * r + 1) true B D acc M = 0 := by
    intro r
    induction r with
    | zero =>
        intro B D M
        have hf : ∀ (L0 : List ℕ) (a : ℕ), rosserErrAtDepth 0 false B D a L0 = 0 := by
          intro L0; induction L0 with
          | nil => intro _; simp [rosserErrAtDepth]
          | cons p ps ih => intro a; simp [rosserErrAtDepth, ih a]
        refine fun a => ⟨hf M a, ?_⟩
        revert a
        induction M with
        | nil => intro _; simp [rosserErrAtDepth]
        | cons p ps ih =>
            intro a
            by_cases hc : a * p ^ B ≤ D
            · simp [rosserErrAtDepth, hc, ih a, hf ps (a * p)]
            · simp [rosserErrAtDepth, hc, ih a]
    | succ r ih =>
        intro B D M
        have hf : ∀ (L0 : List ℕ) (a : ℕ), rosserErrAtDepth (2 * (r + 1)) false B D a L0 = 0 := by
          intro L0; induction L0 with
          | nil => intro _; simp [rosserErrAtDepth]
          | cons p ps ihM =>
              intro a
              have h2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
              rw [h2]; simp [rosserErrAtDepth, ← h2, ihM a, (ih B D ps (a * p)).2]
        refine fun a => ⟨hf M a, ?_⟩
        revert a
        induction M with
        | nil => intro _; simp [rosserErrAtDepth]
        | cons p ps ihM =>
            intro a
            have h2 : 2 * (r + 1) + 1 = 2 * (r + 1) + 1 := rfl
            by_cases hc : a * p ^ B ≤ D
            · simp [rosserErrAtDepth, hc, ihM a, hf ps (a * p)]
            · simp [rosserErrAtDepth, hc, ihM a]
  -- 3. Nonnegativity
  have herr_nn : ∀ (m : ℕ) (b : Bool) (B D : ℕ) (M : List ℕ) (acc : ℕ),
      (∀ p ∈ M, 3 ≤ p) → 0 ≤ rosserErrAtDepth m b B D acc M := by
    intro m b B D M
    revert m b
    induction M with
    | nil => intros; simp [rosserErrAtDepth]
    | cons p ps ih =>
        intro m b a hM
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hM p List.mem_cons_self
        have hps3 : ∀ x ∈ ps, 3 ≤ x := fun x hx => hM x (List.mem_cons_of_mem p hx)
        have hθ : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
        cases b
        · cases m with
          | zero => simp [rosserErrAtDepth]; exact ih 0 false a hps3
          | succ m' =>
              simp only [rosserErrAtDepth, Bool.false_eq_true, ↓reduceIte]
              exact add_nonneg (ih (m' + 1) false a hps3) (mul_nonneg hθ (ih m' true (a * p) hps3))
        · by_cases hc : a * p ^ B ≤ D
          · cases m with
            | zero => simp [rosserErrAtDepth, hc]; exact ih 0 true a hps3
            | succ m' =>
                simp only [rosserErrAtDepth, ↓reduceIte, hc]
                exact add_nonneg (ih (m' + 1) true a hps3) (mul_nonneg hθ (ih m' false (a * p) hps3))
          · cases m with
            | zero =>
                simp only [rosserErrAtDepth, ↓reduceIte, hc]
                have hVp : 0 ≤ rosserPrimeDensity ps :=
                  (rosserListMainTerm_deficit_and_excess_identities B D ps
                    (fun x hx => le_trans (by omega) (hps3 x hx))).1
                exact add_nonneg (ih 0 true a hps3) (mul_nonneg hθ hVp)
            | succ m' =>
                simp only [rosserErrAtDepth, ↓reduceIte, hc]
                exact ih (m' + 1) true a hps3
  -- 4. Top-cap filter reduction
  have htopCap : ∀ (B D : ℕ) (M : List ℕ), M.Pairwise (· > ·) →
      rosserPrimeDensity M + rosserErrAtDepth 0 true B D 1 M =
          rosserPrimeDensity (M.filter (fun p => decide (p ^ B ≤ D))) ∧
        (∀ m : ℕ, 1 ≤ m →
          rosserErrAtDepth m true B D 1 M =
            rosserErrAtDepth m true B D 1 (M.filter (fun p => decide (p ^ B ≤ D)))) := by
    intro B D M
    induction M with
    | nil => intro _; simp [rosserPrimeDensity, rosserErrAtDepth]
    | cons q qs ih =>
        intro hpw
        rcases List.pairwise_cons.mp hpw with ⟨hq_gt, hpw_qs⟩
        rcases ih hpw_qs with ⟨ih0, ihm⟩
        by_cases hqB : q ^ B ≤ D
        · have hfilt_all : ∀ L0 : List ℕ, (∀ p ∈ L0, p ≤ q) →
              L0.filter (fun p => decide (p ^ B ≤ D)) = L0 := by
            intro L0; induction L0 with
            | nil => intro _; rfl
            | cons r rs ihr =>
                intro hL0
                have hrB : r ^ B ≤ D := le_trans (Nat.pow_le_pow_left (hL0 r List.mem_cons_self) B) hqB
                simp [hrB, ihr (fun p hp => hL0 p (List.mem_cons_of_mem r hp))]
          have hall_le : ∀ p ∈ q :: qs, p ≤ q := fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hps
            · exact le_rfl
            · exact le_of_lt (hq_gt p hps)
          have herr0_zero : ∀ L0 : List ℕ, (∀ p ∈ L0, p ≤ q) →
              rosserErrAtDepth 0 true B D 1 L0 = 0 := by
            intro L0; induction L0 with
            | nil => intro _; simp [rosserErrAtDepth]
            | cons r rs ihr =>
                intro hL0
                have hrB : r ^ B ≤ D :=
                  le_trans (Nat.pow_le_pow_left (hL0 r List.mem_cons_self) B) hqB
                simp [rosserErrAtDepth, hrB, ihr (fun p hp => hL0 p (List.mem_cons_of_mem r hp))]
          rw [hfilt_all (q :: qs) hall_le]
          exact ⟨by rw [herr0_zero (q :: qs) hall_le, add_zero], fun _ _ => rfl⟩
        · simp only [List.filter_cons, decide_eq_false hqB, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, ?_⟩
          · have h1q : ¬ (1 * q ^ B ≤ D) := by rwa [Nat.one_mul]
            simp only [rosserPrimeDensity, rosserErrAtDepth, ↓reduceIte, h1q]
            have hid :
                (1 - 1 / ((q : ℝ) - 1)) * rosserPrimeDensity qs +
                  (rosserErrAtDepth 0 true B D 1 qs + (1 / ((q : ℝ) - 1)) * rosserPrimeDensity qs) =
                rosserPrimeDensity qs + rosserErrAtDepth 0 true B D 1 qs := by ring
            rw [hid]; exact ih0
          · intro m hm1
            cases m with
            | zero => omega
            | succ m' =>
                have h1q : ¬ (1 * q ^ B ≤ D) := by rwa [Nat.one_mul]
                simp only [rosserErrAtDepth, ↓reduceIte, h1q]
                exact ihm (m' + 1) (by omega)
  -- 5. Exact `(m + B)`-power vanishing
  have hpow_zero : ∀ {B : ℕ}, 1 ≤ B → ∀ (m : ℕ) (b : Bool) (D : ℕ) (M : List ℕ),
      (∀ p ∈ M, 1 ≤ p) → (∀ p ∈ M, p ^ (m + B) ≤ D) →
      rosserErrAtDepth m b B D 1 M = 0 := by
    intro B _hB1 m b D M
    revert m b D
    induction M with
    | nil => intros; simp [rosserErrAtDepth]
    | cons q qs ih =>
        intro m b D hM1 hpow
        have hq1 : 1 ≤ q := hM1 q List.mem_cons_self
        have hqs1 : ∀ p ∈ qs, 1 ≤ p := fun p hp => hM1 p (List.mem_cons_of_mem q hp)
        have hpow_qs : ∀ p ∈ qs, p ^ (m + B) ≤ D :=
          fun p hp => hpow p (List.mem_cons_of_mem q hp)
        have hqB_le : q ^ B ≤ D :=
          le_trans (Nat.pow_le_pow_right hq1 (by omega : B ≤ m + B))
            (hpow q List.mem_cons_self)
        cases m with
        | zero =>
            cases b
            · simp [rosserErrAtDepth, ih 0 false D hqs1 hpow_qs]
            · simp only [rosserErrAtDepth, ↓reduceIte, one_mul]
              rw [if_pos hqB_le, ih 0 true D hqs1 hpow_qs]
        | succ m' =>
            have hpow_div : ∀ p ∈ qs, p ^ (m' + B) ≤ D / q := by
              intro p hp
              rw [Nat.le_div_iff_mul_le hq1]
              rcases le_total p q with hpq | hqp
              · calc p ^ (m' + B) * q
                    ≤ q ^ (m' + B) * q := Nat.mul_le_mul_right q (Nat.pow_le_pow_left hpq _)
                  _ = q ^ (m' + 1 + B) := by rw [← pow_succ, show m' + B + 1 = m' + 1 + B by omega]
                  _ ≤ D := hpow q List.mem_cons_self
              · calc p ^ (m' + B) * q
                    ≤ p ^ (m' + B) * p := Nat.mul_le_mul_left _ hqp
                  _ = p ^ (m' + 1 + B) := by rw [← pow_succ, show m' + B + 1 = m' + 1 + B by omega]
                  _ ≤ D := hpow p (List.mem_cons_of_mem q hp)
            cases b
            · simp only [rosserErrAtDepth, Bool.false_eq_true, ↓reduceIte, one_mul]
              rw [ih (m' + 1) false D hqs1 hpow_qs,
                hdiv_acc qs m' true B D q hq1 hqs1,
                ih m' true (D / q) hqs1 hpow_div, mul_zero, add_zero]
            · simp only [rosserErrAtDepth, ↓reduceIte, one_mul]
              rw [if_pos hqB_le, ih (m' + 1) true D hqs1 hpow_qs,
                hdiv_acc qs m' false B D q hq1 hqs1,
                ih m' false (D / q) hqs1 hpow_div, mul_zero, add_zero]
  exact ⟨fun m b B D acc M h1 h2 => hdiv_acc M m b B D acc h1 h2,
    hparity, herr_nn, htopCap, hpow_zero⟩

/-- Sorted descending prime list on `(w, z]`:
`rosserPrimeList w z = ((Finset.Ioc w z).filter Nat.Prime).sort (· ≥ ·)`. -/
def rosserPrimeList (w z : ℕ) : List ℕ :=
  ((Finset.Ioc w z).filter Nat.Prime).sort (· ≥ ·)

/-- **Exact 1D `Finset.sum` Unrolling of `rosserErrAtDepth` on `rosserPrimeList w z`**:
1. Basic properties: `(rosserPrimeList w z).Nodup`, `(rosserPrimeList w z).Pairwise (· > ·)`,
   `∀ p ∈ rosserPrimeList w z, w < p ∧ p ≤ z ∧ Nat.Prime p`, and for any `u ≤ z`,
   `(rosserPrimeList w z).filter (fun p => decide (p ≤ u)) = rosserPrimeList w u`;
2. `checkNow = false` step (`m' + 1`):
   `rosserErrAtDepth (m' + 1) false B D 1 (rosserPrimeList w z) =
     ∑ q ∈ (Finset.Ioc w z).filter Nat.Prime,
       (1 / (q - 1)) * rosserErrAtDepth m' true B (D / q) 1 (rosserPrimeList w (q - 1))`;
3. `checkNow = true` step (`m' + 1`) when `z ^ B ≤ D`:
   `rosserErrAtDepth (m' + 1) true B D 1 (rosserPrimeList w z) =
     ∑ q ∈ (Finset.Ioc w z).filter Nat.Prime,
       (1 / (q - 1)) * rosserErrAtDepth m' false B (D / q) 1 (rosserPrimeList w (q - 1))`. -/
theorem rosserErrAtDepth_rosserPrimeList_eq_sum (w z B D : ℕ) :
    (rosserPrimeList w z).Nodup ∧
    (rosserPrimeList w z).Pairwise (· > ·) ∧
    (∀ p ∈ rosserPrimeList w z, w < p ∧ p ≤ z ∧ Nat.Prime p) ∧
    (∀ u : ℕ, u ≤ z →
      (rosserPrimeList w z).filter (fun p => decide (p ≤ u)) = rosserPrimeList w u) ∧
    (∀ m' : ℕ,
      rosserErrAtDepth (m' + 1) false B D 1 (rosserPrimeList w z) =
        ∑ q ∈ (Finset.Ioc w z).filter Nat.Prime,
          (1 / ((q : ℝ) - 1)) *
            rosserErrAtDepth m' true B (D / q) 1 (rosserPrimeList w (q - 1))) ∧
    (z ^ B ≤ D → ∀ m' : ℕ,
      rosserErrAtDepth (m' + 1) true B D 1 (rosserPrimeList w z) =
        ∑ q ∈ (Finset.Ioc w z).filter Nat.Prime,
          (1 / ((q : ℝ) - 1)) *
            rosserErrAtDepth m' false B (D / q) 1 (rosserPrimeList w (q - 1))) := by
  have hnd : ∀ a b : ℕ, (rosserPrimeList a b).Nodup :=
    fun a b => ((Finset.Ioc a b).filter Nat.Prime).sort_nodup (· ≥ ·)
  have hstrict : ∀ M : List ℕ, M.Nodup → M.Pairwise (· ≥ ·) → M.Pairwise (· > ·) := by
    intro M; induction M with
    | nil => intros; exact List.Pairwise.nil
    | cons x xs ih =>
        intro hn hg
        rcases List.nodup_cons.mp hn with ⟨hx_not, hn_xs⟩
        rcases List.pairwise_cons.mp hg with ⟨hx_ge, hg_xs⟩
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih hn_xs hg_xs⟩
        exact lt_of_le_of_ne (hx_ge y hy) (Ne.symm fun h => hx_not (h ▸ hy))
  have hpw : ∀ a b : ℕ, (rosserPrimeList a b).Pairwise (· > ·) :=
    fun a b => hstrict _ (hnd a b) (((Finset.Ioc a b).filter Nat.Prime).pairwise_sort (· ≥ ·))
  have hmem : ∀ {a b p : ℕ}, p ∈ rosserPrimeList a b ↔ a < p ∧ p ≤ b ∧ Nat.Prime p := by
    intro a b p
    unfold rosserPrimeList
    rw [Finset.mem_sort (· ≥ ·), Finset.mem_filter, Finset.mem_Ioc, and_assoc]
  -- Two sorted `Nodup` `Pairwise (· > ·)` lists with the same membership are equal!
  have hlist_eq_of_pw : ∀ (L₁ L₂ : List ℕ),
      L₁.Pairwise (· > ·) → L₂.Pairwise (· > ·) → (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂ := by
    intro L₁
    induction L₁ with
    | nil =>
        intro L₂ _ _ hiff
        cases L₂ with
        | nil => rfl
        | cons y ys => exfalso; exact List.not_mem_nil ((hiff y).mpr List.mem_cons_self)
    | cons x xs ih =>
        intro L₂ hpw₁ hpw₂ hiff
        cases L₂ with
        | nil => exfalso; exact List.not_mem_nil ((hiff x).mp List.mem_cons_self)
        | cons y ys =>
            rcases List.pairwise_cons.mp hpw₁ with ⟨hx_gt, hpw_xs⟩
            rcases List.pairwise_cons.mp hpw₂ with ⟨hy_gt, hpw_ys⟩
            have hxy : x = y := by
              have hx_in : x ∈ y :: ys := (hiff x).mp List.mem_cons_self
              have hy_in : y ∈ x :: xs := (hiff y).mpr List.mem_cons_self
              rcases List.mem_cons.mp hx_in with h1 | hx_ys
              · exact h1
              · rcases List.mem_cons.mp hy_in with h2 | hy_xs
                · exact h2.symm
                · exfalso; exact lt_asymm (hy_gt x hx_ys) (hx_gt y hy_xs)
            subst hxy
            congr 1
            refine ih ys hpw_xs hpw_ys fun u => ?_
            have hux : u ∈ xs → u ≠ x := fun hu h => ne_of_lt (hx_gt u hu) h
            have huy : u ∈ ys → u ≠ x := fun hu h => ne_of_lt (hy_gt u hu) h
            constructor
            · intro hu
              rcases List.mem_cons.mp ((hiff u).mp (List.mem_cons_of_mem x hu)) with rfl | h
              · exact absurd rfl (hux hu)
              · exact h
            · intro hu
              rcases List.mem_cons.mp ((hiff u).mpr (List.mem_cons_of_mem x hu)) with rfl | h
              · exact absurd rfl (huy hu)
              · exact h
  have hsub_pw : ∀ {M : List ℕ} (P : ℕ → Bool), M.Pairwise (· > ·) → (M.filter P).Pairwise (· > ·) :=
    fun _ h => h.filter _
  have hfilt_eq : ∀ u : ℕ, u ≤ z →
      (rosserPrimeList w z).filter (fun p => decide (p ≤ u)) = rosserPrimeList w u := by
    intro u huz
    refine hlist_eq_of_pw _ _ (hsub_pw _ (hpw w z)) (hpw w u) fun p => ?_
    rw [List.mem_filter, decide_eq_true_eq, hmem, hmem]
    exact ⟨fun ⟨⟨h1, _, h3⟩, hpu⟩ => ⟨h1, hpu, h3⟩,
      fun ⟨h1, hpu, h3⟩ => ⟨⟨h1, le_trans hpu huz, h3⟩, hpu⟩⟩
  -- Unroll along any list `M` that is `Pairwise (· > ·)` and a suffix of `rosserPrimeList w z`:
  -- Wait: for any `M` with `M.Pairwise (· > ·)` and `(∀ p ∈ M, w < p ∧ Nat.Prime p)` and
  -- `(∀ q :: qs` suffix, `qs = rosserPrimeList w (q - 1))` — even simpler: prove for `rosserPrimeList w b` by induction on `b : ℕ`!
  have hcons_step : ∀ b : ℕ,
      rosserPrimeList w (b + 1) =
        if w < b + 1 ∧ Nat.Prime (b + 1) then (b + 1) :: rosserPrimeList w b
        else rosserPrimeList w b := by
    intro b
    split_ifs with hb
    · refine hlist_eq_of_pw _ _ (hpw w (b + 1)) ?_ fun p => ?_
      · refine List.pairwise_cons.mpr ⟨fun p hp => ?_, hpw w b⟩
        have hpb := (hmem.mp hp).2.1
        omega
      · rw [List.mem_cons, hmem, hmem]
        constructor
        · rintro ⟨h1, h2, h3⟩
          rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, by omega, h3⟩
        · rintro (rfl | ⟨h1, h2, h3⟩)
          · exact ⟨hb.1, le_rfl, hb.2⟩
          · exact ⟨h1, by omega, h3⟩
    · refine hlist_eq_of_pw _ _ (hpw w (b + 1)) (hpw w b) fun p => ?_
      rw [hmem, hmem]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hne : p ≠ b + 1 := fun heq => hb ⟨heq ▸ h1, heq ▸ h3⟩
        exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, by omega, h3⟩
  have hdiv_acc := rosserErrAtDepth_structural_laws.1
  have hunroll : ∀ b : ℕ,
      (∀ m' : ℕ,
        rosserErrAtDepth (m' + 1) false B D 1 (rosserPrimeList w b) =
          ∑ q ∈ (Finset.Ioc w b).filter Nat.Prime,
            (1 / ((q : ℝ) - 1)) *
              rosserErrAtDepth m' true B (D / q) 1 (rosserPrimeList w (q - 1))) ∧
      (b ^ B ≤ D → ∀ m' : ℕ,
        rosserErrAtDepth (m' + 1) true B D 1 (rosserPrimeList w b) =
          ∑ q ∈ (Finset.Ioc w b).filter Nat.Prime,
            (1 / ((q : ℝ) - 1)) *
              rosserErrAtDepth m' false B (D / q) 1 (rosserPrimeList w (q - 1))) := by
    intro b
    induction b with
    | zero =>
        have hnil : rosserPrimeList w 0 = [] := by
          unfold rosserPrimeList
          have hemp : (Finset.Ioc w 0).filter Nat.Prime = ∅ := by
            rw [Finset.Ioc_eq_empty (by omega), Finset.filter_empty]
          rw [hemp]; simp
        have hemp_s : (Finset.Ioc w 0).filter Nat.Prime = ∅ := by
          rw [Finset.Ioc_eq_empty (by omega), Finset.filter_empty]
        rw [hnil, hemp_s]
        exact ⟨fun _ => by simp [rosserErrAtDepth], fun _ _ => by simp [rosserErrAtDepth]⟩
    | succ b ih =>
        rw [hcons_step b]
        have hioc_step :
            (Finset.Ioc w (b + 1)).filter Nat.Prime =
              if w < b + 1 ∧ Nat.Prime (b + 1) then
                insert (b + 1) ((Finset.Ioc w b).filter Nat.Prime)
              else (Finset.Ioc w b).filter Nat.Prime := by
          split_ifs with hb
          · ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert]
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by
                rcases eq_or_lt_of_le h2 with rfl | hlt
                · exact Or.inl rfl
                · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩,
              by rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
                 · exact ⟨⟨hb.1, le_rfl⟩, hb.2⟩
                 · exact ⟨⟨h1, by omega⟩, h3⟩⟩
          · ext p; simp only [Finset.mem_filter, Finset.mem_Ioc]
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ =>
                ⟨⟨h1, by have : p ≠ b + 1 := fun h => hb ⟨h ▸ h1, h ▸ h3⟩; omega⟩, h3⟩,
              fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, by omega⟩, h3⟩⟩
        have hnot_in : b + 1 ∉ (Finset.Ioc w b).filter Nat.Prime := by
          simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
        have hpos_list : ∀ p ∈ rosserPrimeList w b, 1 ≤ p :=
          fun p hp => (hmem.mp hp).2.2.one_le
        rw [hioc_step]
        split_ifs with hb
        · refine ⟨fun m' => ?_, fun hbD m' => ?_⟩
          · simp only [rosserErrAtDepth, Bool.false_eq_true, ↓reduceIte, one_mul,
              Finset.sum_insert hnot_in, Nat.add_sub_cancel]
            rw [ih.1 m', hdiv_acc m' true B D (b + 1) (rosserPrimeList w b) (by omega) hpos_list,
              add_comm]
          · have hb_le : b ^ B ≤ D := le_trans (Nat.pow_le_pow_left (Nat.le_succ b) B) hbD
            simp only [rosserErrAtDepth, ↓reduceIte, one_mul, Finset.sum_insert hnot_in,
              Nat.add_sub_cancel]
            rw [if_pos hbD, ih.2 hb_le m',
              hdiv_acc m' false B D (b + 1) (rosserPrimeList w b) (by omega) hpos_list,
              add_comm]
        · exact ⟨ih.1, fun hbD => ih.2 (le_trans (Nat.pow_le_pow_left (Nat.le_succ b) B) hbD)⟩
  exact ⟨hnd w z, hpw w z, fun p hp => hmem.mp hp, hfilt_eq, (hunroll z).1, (hunroll z).2⟩



def natRootFloor (k D : ℕ) : ℕ :=
  ((Finset.Icc 0 D).filter (fun u => u ^ k ≤ D)).sup id

theorem natRootFloor_spec {k : ℕ} (hk : 1 ≤ k) (D : ℕ) :
    (natRootFloor k D) ^ k ≤ D ∧
    D < (natRootFloor k D + 1) ^ k ∧
    (∀ p : ℕ, p ^ k ≤ D ↔ p ≤ natRootFloor k D) := by
  let S := (Finset.Icc 0 D).filter (fun u => u ^ k ≤ D)
  have h0_mem : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc, le_refl, Nat.zero_le, true_and]
    rw [zero_pow (by omega)]
    exact Nat.zero_le D
  have hmem_of_pow : ∀ p : ℕ, p ^ k ≤ D → p ∈ S := by
    intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, ?_⟩, hp⟩
    rcases eq_or_lt_of_le (Nat.zero_le p) with rfl | hpos
    · exact Nat.zero_le D
    · exact le_trans (by simpa only [pow_one] using Nat.pow_le_pow_right hpos hk) hp
  have hsup_mem : natRootFloor k D ∈ S := by
    obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S id ⟨0, h0_mem⟩
    have heq : natRootFloor k D = m :=
      le_antisymm (Finset.sup_le fun x hx => hmax x hx) (Finset.le_sup (f := id) hmS)
    rwa [heq]
  have hpow_le : (natRootFloor k D) ^ k ≤ D := (Finset.mem_filter.mp hsup_mem).2
  have hlt_succ : D < (natRootFloor k D + 1) ^ k := by
    by_contra hnot
    push_neg at hnot
    have hle := Finset.le_sup (f := id) (hmem_of_pow (natRootFloor k D + 1) hnot)
    dsimp only [id] at hle
    change natRootFloor k D + 1 ≤ natRootFloor k D at hle
    omega
  refine ⟨hpow_le, hlt_succ, fun p => ⟨fun hp => Finset.le_sup (f := id) (hmem_of_pow p hp),
    fun hp => le_trans (Nat.pow_le_pow_left hp k) hpow_le⟩⟩

lemma logRat3_lipschitz_and_identities :
    (∀ {x : ℝ}, 0 ≤ x → x ≤ 1 / 2 → Real.exp x ≤ 1 + 2 * x) ∧
    (∀ {x y : ℝ}, 1 ≤ x → x ≤ y → logRat3 y ≤ logRat3 x + (y - x)) ∧
    (∀ {A B : ℝ}, 0 < A → 0 < B →
      logRat3 (A / B) =
        (A - B) * (A ^ (2 : ℕ) + 10 * A * B + B ^ (2 : ℕ)) / (6 * A * B * (A + B))) ∧
    (∀ {τ : ℝ}, 0 < τ → τ < 1 →
      3 * τ * logRat3 (3 * τ / (1 - τ)) + 1 - 4 * τ =
        (4 * τ - 1) ^ (2 : ℕ) * (5 - 2 * τ) / (6 * (1 - τ) * (2 * τ + 1))) := by
  have hexp : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 / 2 → Real.exp x ≤ 1 + 2 * x := by
    intro x hx0 hx12
    have h1 := Real.add_one_le_exp (-x)
    have hpos : 0 < 1 - x := by linarith
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos x))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    have hquad : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
    have hle : (-x + 1) * Real.exp x ≤ (1 + 2 * x) * (1 - x) := le_trans hmul hquad
    have hrew : (-x + 1) * Real.exp x = Real.exp x * (1 - x) := by ring
    rw [hrew] at hle
    exact le_of_mul_le_mul_right hle hpos
  have hlip : ∀ {x y : ℝ}, 1 ≤ x → x ≤ y → logRat3 y ≤ logRat3 x + (y - x) := by
    intro x y hx1 hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · linarith
    · let d : ℝ → ℝ := fun t =>
        (t ^ (4 : ℕ) + 2 * t ^ (3 : ℕ) + 18 * t ^ (2 : ℕ) + 2 * t + 1) /
          (6 * t ^ (2 : ℕ) * (t + 1) ^ (2 : ℕ))
      have hcont : ContinuousOn logRat3 (Set.Icc x y) :=
        fun t ht => (log_le_logRat3.1 (lt_of_lt_of_le zero_lt_one (le_trans hx1 ht.1))).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope logRat3 d hlt hcont
        (fun t ht => log_le_logRat3.1 (lt_trans (lt_of_lt_of_le zero_lt_one hx1) ht.1))
      have hc1 : 1 ≤ c := le_trans hx1 (le_of_lt hc.1)
      have hdc_le1 : d c ≤ 1 := by
        dsimp [d]
        rw [div_le_one (by positivity)]
        have hdiff : 6 * c ^ (2 : ℕ) * (c + 1) ^ (2 : ℕ) -
            (c ^ (4 : ℕ) + 2 * c ^ (3 : ℕ) + 18 * c ^ (2 : ℕ) + 2 * c + 1) =
            (c - 1) * (5 * (c - 1) ^ (3 : ℕ) + 30 * (c - 1) ^ (2 : ℕ) + 48 * (c - 1) + 24) := by ring
        have hnn : 0 ≤ (c - 1) * (5 * (c - 1) ^ (3 : ℕ) + 30 * (c - 1) ^ (2 : ℕ) + 48 * (c - 1) + 24) := by
          have : 0 ≤ c - 1 := by linarith
          positivity
        linarith
      rw [eq_div_iff (by linarith : y - x ≠ 0)] at hslope
      nlinarith
  have hrat : ∀ {A B : ℝ}, 0 < A → 0 < B →
      logRat3 (A / B) =
        (A - B) * (A ^ (2 : ℕ) + 10 * A * B + B ^ (2 : ℕ)) / (6 * A * B * (A + B)) := by
    intro A B hA hB
    unfold logRat3
    have hA_ne : A ≠ 0 := ne_of_gt hA
    have hB_ne : B ≠ 0 := ne_of_gt hB
    have hAB_ne : A + B ≠ 0 := by linarith
    have h1 : A / B - 1 = (A - B) / B := by rw [sub_eq_iff_eq_add]; field_simp; ring
    have h2 : (A / B) ^ (2 : ℕ) + 10 * (A / B) + 1 = (A ^ (2 : ℕ) + 10 * A * B + B ^ (2 : ℕ)) / B ^ (2 : ℕ) := by
      field_simp
    have h3 : 6 * (A / B) * (A / B + 1) = 6 * A * (A + B) / B ^ (2 : ℕ) := by
      field_simp
    rw [h1, h2, h3]
    field_simp
  have hm1_id : ∀ {τ : ℝ}, 0 < τ → τ < 1 →
      3 * τ * logRat3 (3 * τ / (1 - τ)) + 1 - 4 * τ =
        (4 * τ - 1) ^ (2 : ℕ) * (5 - 2 * τ) / (6 * (1 - τ) * (2 * τ + 1)) := by
    intro τ hτ0 hτ1
    have hA : 0 < 3 * τ := by linarith
    have hB : 0 < 1 - τ := by linarith
    rw [hrat hA hB]
    have h3τ_ne : 3 * τ ≠ 0 := ne_of_gt hA
    have hden_pos : 0 < 6 * (1 - τ) * (2 * τ + 1) := by positivity
    have hden_eq : 6 * (3 * τ) * (1 - τ) * (3 * τ + (1 - τ)) = (3 * τ) * (6 * (1 - τ) * (2 * τ + 1)) := by ring
    rw [hden_eq, eq_div_iff (ne_of_gt hden_pos)]
    have hmul :
        (3 * τ * ((3 * τ - (1 - τ)) * ((3 * τ) ^ (2 : ℕ) + 10 * (3 * τ) * (1 - τ) + (1 - τ) ^ (2 : ℕ)) /
            ((3 * τ) * (6 * (1 - τ) * (2 * τ + 1)))) + 1 - 4 * τ) * (6 * (1 - τ) * (2 * τ + 1)) =
        (3 * τ - (1 - τ)) * ((3 * τ) ^ (2 : ℕ) + 10 * (3 * τ) * (1 - τ) + (1 - τ) ^ (2 : ℕ)) +
          (1 - 4 * τ) * (6 * (1 - τ) * (2 * τ + 1)) := by
      have hne_tot : (3 * τ) * (6 * (1 - τ) * (2 * τ + 1)) ≠ 0 := mul_ne_zero h3τ_ne (ne_of_gt hden_pos)
      have hc : (3 * τ) *
          ((3 * τ - (1 - τ)) * ((3 * τ) ^ (2 : ℕ) + 10 * (3 * τ) * (1 - τ) + (1 - τ) ^ (2 : ℕ)) /
            ((3 * τ) * (6 * (1 - τ) * (2 * τ + 1)))) * (6 * (1 - τ) * (2 * τ + 1)) =
          ((3 * τ - (1 - τ)) * ((3 * τ) ^ (2 : ℕ) + 10 * (3 * τ) * (1 - τ) + (1 - τ) ^ (2 : ℕ)) /
            ((3 * τ) * (6 * (1 - τ) * (2 * τ + 1)))) * ((3 * τ) * (6 * (1 - τ) * (2 * τ + 1))) := by ring
      calc (3 * τ * ((3 * τ - (1 - τ)) * ((3 * τ) ^ (2 : ℕ) + 10 * (3 * τ) * (1 - τ) + (1 - τ) ^ (2 : ℕ)) /
              ((3 * τ) * (6 * (1 - τ) * (2 * τ + 1)))) + 1 - 4 * τ) * (6 * (1 - τ) * (2 * τ + 1))
          = (3 * τ) * ((3 * τ - (1 - τ)) * ((3 * τ) ^ (2 : ℕ) + 10 * (3 * τ) * (1 - τ) + (1 - τ) ^ (2 : ℕ)) /
              ((3 * τ) * (6 * (1 - τ) * (2 * τ + 1)))) * (6 * (1 - τ) * (2 * τ + 1)) +
            (1 - 4 * τ) * (6 * (1 - τ) * (2 * τ + 1)) := by ring
        _ = (3 * τ - (1 - τ)) * ((3 * τ) ^ (2 : ℕ) + 10 * (3 * τ) * (1 - τ) + (1 - τ) ^ (2 : ℕ)) +
            (1 - 4 * τ) * (6 * (1 - τ) * (2 * τ + 1)) := by
            rw [hc, div_mul_cancel₀ _ hne_tot]
    rw [hmul]; ring
  exact ⟨hexp, hlip, hrat, hm1_id⟩

lemma chenB3_poly_m12 (u : ℝ) (hu1 : 1 / 5 ≤ u) (hu2 : u ≤ 1 / 3) :
    ((5 * u - 1) ^ (2 : ℕ) * (5 - 7 * u)) / (6 * (1 - u) * (1 - 2 * u) * (1 + u)) + 1 / 100000 ≤
      u ^ (2 : ℕ) * ((5 * u - 1) ^ (2 : ℕ) * (27 - 34 * (5 * u - 1) + 21 * (5 * u - 1) ^ (2 : ℕ)) + 1 / 2000) := by
  let a : ℝ := 5 * u - 1
  let b : ℝ := 2 / 3 - a
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b, a]; linarith
  have hden : 0 < 6 * (1 - u) * (1 - 2 * u) * (1 + u) := by
    have : 0 < 1 - u := by linarith
    have : 0 < 1 - 2 * u := by linarith
    have : 0 < 1 + u := by linarith
    positivity
  obtain ⟨P, hP_eq⟩ : ∃ P : ℝ, P = (452709 / 200000 : ℝ) * b ^ (7 : ℕ) +
      (3139803 / 100000 : ℝ) * a * b ^ (6 : ℕ) +
      (20901159 / 200000 : ℝ) * a ^ (2 : ℕ) * b ^ (5 : ℕ) +
      (737991 / 5000 : ℝ) * a ^ (3 : ℕ) * b ^ (4 : ℕ) +
      (161919 / 1600 : ℝ) * a ^ (4 : ℕ) * b ^ (3 : ℕ) +
      (1107 / 32 : ℝ) * a ^ (5 : ℕ) * b ^ (2 : ℕ) +
      (1953 / 320 : ℝ) * a ^ (6 : ℕ) * b +
      (9 / 16 : ℝ) * a ^ (7 : ℕ) := ⟨_, rfl⟩
  have hP_nn : 0 ≤ P := by rw [hP_eq]; positivity
  have hid :
      (27 - 34 * a + 21 * a ^ (2 : ℕ)) * (u ^ (2 : ℕ) * (6 * (1 - u) * (1 - 2 * u) * (1 + u))) -
        (5 - 7 * u) = P := by
    rw [hP_eq]; dsimp [a, b]; ring
  have hmain : ((5 * u - 1) ^ (2 : ℕ) * (5 - 7 * u)) / (6 * (1 - u) * (1 - 2 * u) * (1 + u)) ≤
      u ^ (2 : ℕ) * ((5 * u - 1) ^ (2 : ℕ) * (27 - 34 * (5 * u - 1) + 21 * (5 * u - 1) ^ (2 : ℕ))) := by
    rw [div_le_iff₀ hden]
    have ha2 : 0 ≤ a ^ (2 : ℕ) := sq_nonneg a
    have hmul := mul_nonneg ha2 hP_nn
    rw [← hid] at hmul
    dsimp [a] at hmul
    linarith
  have hslack : (1 / 100000 : ℝ) ≤ u ^ (2 : ℕ) * (1 / 2000) := by nlinarith
  linarith

lemma chenB3_poly_e2_env (t : ℝ) (ht1 : 1 / 5 ≤ t) (ht2 : t ≤ 1 / 3) :
    let S := 5 * t - 1
    t * ((1 / 5 : ℝ) * (9 * S ^ (3 : ℕ) - (17 / 2 : ℝ) * S ^ (4 : ℕ) + (21 / 5 : ℝ) * S ^ (5 : ℕ)) +
        (1 / 2000 : ℝ) * (t - 1 / 5)) + 1 / 100000 ≤
      min (104 / 1000) ((362 / 1000 : ℝ) * S ^ (3 : ℕ) + 1 / 20000) := by
  intro S
  let a : ℝ := S
  let b : ℝ := 2 / 3 - a
  have ha : 0 ≤ a := by dsimp [a, S]; linarith
  have hb : 0 ≤ b := by dsimp [b, a, S]; linarith
  have hslack : t * ((1 / 2000 : ℝ) * (t - 1 / 5)) + 1 / 100000 ≤ 1 / 20000 := by nlinarith
  obtain ⟨Pa, hPa_eq⟩ : ∃ Pa : ℝ, Pa = (2187 / 64000 : ℝ) * b ^ (7 : ℕ) +
      (729 / 64000 : ℝ) * a * b ^ (6 : ℕ) +
      (42039 / 64000 : ℝ) * a ^ (2 : ℕ) * b ^ (5 : ℕ) +
      (221373 / 64000 : ℝ) * a ^ (3 : ℕ) * b ^ (4 : ℕ) +
      (403137 / 64000 : ℝ) * a ^ (4 : ℕ) * b ^ (3 : ℕ) +
      (67311 / 12800 : ℝ) * a ^ (5 : ℕ) * b ^ (2 : ℕ) +
      (128061 / 64000 : ℝ) * a ^ (6 : ℕ) * b +
      (16767 / 64000 : ℝ) * a ^ (7 : ℕ) := ⟨_, rfl⟩
  have hPa_nn : 0 ≤ Pa := by rw [hPa_eq]; positivity
  have hida : (362 / 1000 : ℝ) - t * ((1 / 5 : ℝ) * (9 - (17 / 2 : ℝ) * a + (21 / 5 : ℝ) * a ^ (2 : ℕ))) = Pa := by
    rw [hPa_eq]; dsimp [a, b, S]; ring
  have h1 : t * ((1 / 5 : ℝ) * (9 * S ^ (3 : ℕ) - (17 / 2 : ℝ) * S ^ (4 : ℕ) + (21 / 5 : ℝ) * S ^ (5 : ℕ))) ≤
      (362 / 1000 : ℝ) * S ^ (3 : ℕ) := by
    have hm := mul_nonneg (pow_nonneg ha 3) hPa_nn
    rw [← hida] at hm; dsimp [a] at hm; linarith
  obtain ⟨Pb, hPb_eq⟩ : ∃ Pb : ℝ, Pb = (75087 / 64000 : ℝ) * b ^ (6 : ℕ) +
      (225261 / 32000 : ℝ) * a * b ^ (5 : ℕ) +
      (225261 / 12800 : ℝ) * a ^ (2 : ℕ) * b ^ (4 : ℕ) +
      (71199 / 3200 : ℝ) * a ^ (3 : ℕ) * b ^ (3 : ℕ) +
      (178029 / 12800 : ℝ) * a ^ (4 : ℕ) * b ^ (2 : ℕ) +
      (113997 / 32000 : ℝ) * a ^ (5 : ℕ) * b +
      (207 / 64000 : ℝ) * a ^ (6 : ℕ) := ⟨_, rfl⟩
  have hPb_nn : 0 ≤ Pb := by rw [hPb_eq]; positivity
  have hidb : (103 / 1000 : ℝ) - t * ((1 / 5 : ℝ) * (9 * a ^ (3 : ℕ) - (17 / 2 : ℝ) * a ^ (4 : ℕ) + (21 / 5 : ℝ) * a ^ (5 : ℕ))) = Pb := by
    rw [hPb_eq]; dsimp [a, b, S]; ring
  dsimp [a] at hidb
  exact le_min (by linarith) (by linarith)

lemma chenB3_poly_m23 (u : ℝ) (hu1 : 1 / 6 ≤ u) (hu2 : u ≤ 1 / 4) :
    (363 / 1000 : ℝ) * ((6 * u - 1) / (1 - u)) ^ (3 : ℕ) + 1 / 15000 ≤
      u ^ (2 : ℕ) * ((6 * u - 1) ^ (3 : ℕ) * ((242 / 10 : ℝ) - 19 * (6 * u - 1)) + 1 / 400) := by
  let a : ℝ := 6 * u - 1
  let b : ℝ := 1 / 2 - a
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b, a]; linarith
  have h1u : 0 < (1 - u) ^ (3 : ℕ) := pow_pos (by linarith) 3
  obtain ⟨P, hP_eq⟩ : ∃ P : ℝ, P = (50578 / 30375 : ℝ) * b ^ (6 : ℕ) +
      (59552 / 3375 : ℝ) * a * b ^ (5 : ℕ) +
      (25159 / 450 : ℝ) * a ^ (2 : ℕ) * b ^ (4 : ℕ) +
      (17896 / 225 : ℝ) * a ^ (3 : ℕ) * b ^ (3 : ℕ) +
      (11049 / 200 : ℝ) * a ^ (4 : ℕ) * b ^ (2 : ℕ) +
      (2151 / 125 : ℝ) * a ^ (5 : ℕ) * b +
      (6297 / 4000 : ℝ) * a ^ (6 : ℕ) := ⟨_, rfl⟩
  have hP_nn : 0 ≤ P := by rw [hP_eq]; positivity
  have hid : ((242 / 10 : ℝ) - 19 * a) * (u ^ (2 : ℕ) * (1 - u) ^ (3 : ℕ)) - 363 / 1000 = P := by
    rw [hP_eq]; dsimp [a, b]; ring
  have hmain : (363 / 1000 : ℝ) * (a ^ (3 : ℕ) / (1 - u) ^ (3 : ℕ)) ≤
      u ^ (2 : ℕ) * (a ^ (3 : ℕ) * ((242 / 10 : ℝ) - 19 * a)) := by
    rw [mul_div_assoc', div_le_iff₀ h1u]
    have hm := mul_nonneg (pow_nonneg ha 3) hP_nn
    rw [← hid] at hm; linarith
  rw [div_pow]
  dsimp [a] at hmain
  have hslack : (1 / 15000 : ℝ) ≤ u ^ (2 : ℕ) * (1 / 400) := by nlinarith
  linarith

lemma chenB3_poly_m34_a (u : ℝ) (hu1 : 1 / 7 ≤ u) (hu2 : u ≤ 1 / 5) :
    (u / (1 - u)) * ((1 / 6 : ℝ) *
      ((605 / 100 : ℝ) * ((7 * u - 1) / (1 - u)) ^ (4 : ℕ) -
        (38 / 10 : ℝ) * ((7 * u - 1) / (1 - u)) ^ (5 : ℕ))) + 1 / 10000 ≤
      u ^ (2 : ℕ) * (5 * (7 * u - 1) ^ (3 : ℕ) + 1 / 100) := by
  let a : ℝ := 7 * u - 1
  let b : ℝ := 2 / 5 - a
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b, a]; linarith
  have hden : 0 < 6 * (1 - u) ^ (6 : ℕ) := by
    have : 0 < 1 - u := by linarith
    positivity
  obtain ⟨P, hP_eq⟩ : ∃ P : ℝ, P = (8713828125 / 1475789056 : ℝ) * b ^ (11 : ℕ) +
      (106035328125 / 1475789056 : ℝ) * a * b ^ (10 : ℕ) +
      (289469953125 / 737894528 : ℝ) * a ^ (2 : ℕ) * b ^ (9 : ℕ) +
      (1211583571875 / 737894528 : ℝ) * a ^ (3 : ℕ) * b ^ (8 : ℕ) +
      (567406430625 / 105413504 : ℝ) * a ^ (4 : ℕ) * b ^ (7 : ℕ) +
      (368746756975 / 30118144 : ℝ) * a ^ (5 : ℕ) * b ^ (6 : ℕ) +
      (79087643155 / 4302592 : ℝ) * a ^ (6 : ℕ) * b ^ (5 : ℕ) +
      (5533500025 / 307328 : ℝ) * a ^ (7 : ℕ) * b ^ (4 : ℕ) +
      (994347345 / 87808 : ℝ) * a ^ (8 : ℕ) * b ^ (3 : ℕ) +
      (27475265 / 6272 : ℝ) * a ^ (9 : ℕ) * b ^ (2 : ℕ) +
      (241295 / 256 : ℝ) * a ^ (10 : ℕ) * b +
      (11005 / 128 : ℝ) * a ^ (11 : ℕ) := ⟨_, rfl⟩
  have hP_nn : 0 ≤ P := by rw [hP_eq]; positivity
  have hlhs_eq :
      ((u / (1 - u)) * ((1 / 6 : ℝ) *
        ((605 / 100 : ℝ) * (a / (1 - u)) ^ (4 : ℕ) -
          (38 / 10 : ℝ) * (a / (1 - u)) ^ (5 : ℕ))) + 1 / 10000) * (6 * (1 - u) ^ (6 : ℕ)) =
      u * ((605 / 100 : ℝ) * a ^ (4 : ℕ) * (1 - u) - (38 / 10 : ℝ) * a ^ (5 : ℕ)) +
        (6 / 10000 : ℝ) * (1 - u) ^ (6 : ℕ) := by
    have h1 : 1 - u ≠ 0 := by linarith
    rw [div_pow, div_pow]
    field_simp
  have hid :
      u ^ (2 : ℕ) * (5 * a ^ (3 : ℕ) + 1 / 100) * (6 * (1 - u) ^ (6 : ℕ)) -
        (u * ((605 / 100 : ℝ) * a ^ (4 : ℕ) * (1 - u) - (38 / 10 : ℝ) * a ^ (5 : ℕ)) +
          (6 / 10000 : ℝ) * (1 - u) ^ (6 : ℕ)) = P := by
    rw [hP_eq]; dsimp [a, b]; ring
  have hmul_le :
      ((u / (1 - u)) * ((1 / 6 : ℝ) *
        ((605 / 100 : ℝ) * (a / (1 - u)) ^ (4 : ℕ) -
          (38 / 10 : ℝ) * (a / (1 - u)) ^ (5 : ℕ))) + 1 / 10000) * (6 * (1 - u) ^ (6 : ℕ)) ≤
      u ^ (2 : ℕ) * (5 * a ^ (3 : ℕ) + 1 / 100) * (6 * (1 - u) ^ (6 : ℕ)) := by
    rw [hlhs_eq]; linarith
  exact le_of_mul_le_mul_right hmul_le hden

lemma chenB3_poly_m34_b (u : ℝ) (hu1 : 1 / 5 ≤ u) (hu2 : u ≤ 1 / 3) :
    (u / (1 - u)) * (83 / 1920 + (327 / 1000 : ℝ) * logRat3 (3 * u / (1 - 2 * u))) + 1 / 10000 ≤
      u ^ (2 : ℕ) * (33 / 100 + 15 * (u - 1 / 5) - 24 * (u - 1 / 5) ^ (2 : ℕ)) := by
  let a : ℝ := u - 1 / 5
  let b : ℝ := 2 / 15 - a
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b, a]; linarith
  have hA : 0 < 3 * u := by linarith
  have hB : 0 < 1 - 2 * u := by linarith
  have h1u : 0 < 1 - u := by linarith
  rw [logRat3_lipschitz_and_identities.2.2.1 hA hB]
  let D_lr : ℝ := 6 * (3 * u) * (1 - 2 * u) * (3 * u + (1 - 2 * u))
  let N_lr : ℝ := (3 * u - (1 - 2 * u)) * ((3 * u) ^ (2 : ℕ) + 10 * (3 * u) * (1 - 2 * u) + (1 - 2 * u) ^ (2 : ℕ))
  have hD_pos : 0 < (1 - u) * D_lr := mul_pos h1u (by dsimp [D_lr]; positivity)
  have hlhs_eq :
      ((u / (1 - u)) * (83 / 1920 + (327 / 1000 : ℝ) * (N_lr / D_lr)) + 1 / 10000) * ((1 - u) * D_lr) =
      u * ((83 / 1920 : ℝ) * D_lr + (327 / 1000 : ℝ) * N_lr) + (1 / 10000 : ℝ) * (1 - u) * D_lr := by
    have h1 : 1 - u ≠ 0 := ne_of_gt h1u
    have h2 : D_lr ≠ 0 := by dsimp [D_lr]; positivity
    field_simp
  obtain ⟨P, hP_eq⟩ : ∃ P : ℝ, P = (389900547 / 8192 : ℝ) * b ^ (8 : ℕ) +
      (2803351275 / 8192 : ℝ) * a * b ^ (7 : ℕ) +
      (13338790749 / 8192 : ℝ) * a ^ (2 : ℕ) * b ^ (6 : ℕ) +
      (43569299547 / 8192 : ℝ) * a ^ (3 : ℕ) * b ^ (5 : ℕ) +
      (84599536563 / 8192 : ℝ) * a ^ (4 : ℕ) * b ^ (4 : ℕ) +
      (92562460425 / 8192 : ℝ) * a ^ (5 : ℕ) * b ^ (3 : ℕ) +
      (54192432375 / 8192 : ℝ) * a ^ (6 : ℕ) * b ^ (2 : ℕ) +
      (14773640625 / 8192 : ℝ) * a ^ (7 : ℕ) * b +
      (590506875 / 4096 : ℝ) * a ^ (8 : ℕ) := ⟨_, rfl⟩
  have hP_nn : 0 ≤ P := by rw [hP_eq]; positivity
  have hid :
      u ^ (2 : ℕ) * (33 / 100 + 15 * a - 24 * a ^ (2 : ℕ)) * ((1 - u) * D_lr) -
        (u * ((83 / 1920 : ℝ) * D_lr + (327 / 1000 : ℝ) * N_lr) + (1 / 10000 : ℝ) * (1 - u) * D_lr) = P := by
    rw [hP_eq]; dsimp [a, b, D_lr, N_lr]; ring
  refine le_of_mul_le_mul_right ?_ hD_pos
  change ((u / (1 - u)) * (83 / 1920 + (327 / 1000 : ℝ) * (N_lr / D_lr)) + 1 / 10000) * ((1 - u) * D_lr) ≤ _
  rw [hlhs_eq]; dsimp [a] at hid; linarith

lemma chenB3_poly_e4_env :
    (∀ t : ℝ, 1 / 7 ≤ t → t ≤ 1 / 5 →
      t * ((5 / 28 : ℝ) * (7 * t - 1) ^ (4 : ℕ) + (1 / 100 : ℝ) * (t - 1 / 7)) + 1 / 20000 ≤
        (55 / 1000 : ℝ) * (243 * t ^ (5 : ℕ))) ∧
    (∀ t : ℝ, 1 / 5 ≤ t → t ≤ 1 / 3 →
      t * ((9 / 1750 : ℝ) + (33 / 100 : ℝ) * (t - 1 / 5) +
          (15 / 2 : ℝ) * (t - 1 / 5) ^ (2 : ℕ) - 8 * (t - 1 / 5) ^ (3 : ℕ)) + 1 / 20000 ≤
        (55 / 1000 : ℝ) * (243 * t ^ (5 : ℕ))) := by
  refine ⟨?_, ?_⟩
  · intro t ht1 ht2
    let a : ℝ := t - 1 / 7
    let b : ℝ := 2 / 35 - a
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hb : 0 ≤ b := by dsimp [b, a]; linarith
    obtain ⟨P, hP_eq⟩ : ∃ P : ℝ, P = (1252465 / 1024 : ℝ) * b ^ (5 : ℕ) +
      (8798125 / 1024 : ℝ) * a * b ^ (4 : ℕ) +
      (12375685 / 512 : ℝ) * a ^ (2 : ℕ) * b ^ (3 : ℕ) +
      (17422685 / 512 : ℝ) * a ^ (3 : ℕ) * b ^ (2 : ℕ) +
      (23440277 / 1024 : ℝ) * a ^ (4 : ℕ) * b +
      (134381569 / 25600 : ℝ) * a ^ (5 : ℕ) := ⟨_, rfl⟩
    have hP_nn : 0 ≤ P := by rw [hP_eq]; positivity
    have hid : (55 / 1000 : ℝ) * (243 * t ^ (5 : ℕ)) -
        (t * ((5 / 28 : ℝ) * (7 * t - 1) ^ (4 : ℕ) + (1 / 100 : ℝ) * (t - 1 / 7)) + 1 / 20000) = P := by
      rw [hP_eq]; dsimp [a, b]; ring
    linarith
  · intro t ht1 ht2
    let a : ℝ := t - 1 / 5
    let b : ℝ := 2 / 15 - a
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hb : 0 ≤ b := by dsimp [b, a]; linarith
    obtain ⟨P, hP_eq⟩ : ∃ P : ℝ, P = (27540945675 / 114688 : ℝ) * b ^ (9 : ℕ) +
      (288946932075 / 114688 : ℝ) * a * b ^ (8 : ℕ) +
      (300907635075 / 28672 : ℝ) * a ^ (2 : ℕ) * b ^ (7 : ℕ) +
      (94179674025 / 4096 : ℝ) * a ^ (3 : ℕ) * b ^ (6 : ℕ) +
      (236782851075 / 8192 : ℝ) * a ^ (4 : ℕ) * b ^ (5 : ℕ) +
      (171080656875 / 8192 : ℝ) * a ^ (5 : ℕ) * b ^ (4 : ℕ) +
      (32573390625 / 4096 : ℝ) * a ^ (6 : ℕ) * b ^ (3 : ℕ) +
      (34181746875 / 28672 : ℝ) * a ^ (7 : ℕ) * b ^ (2 : ℕ) +
      (3484771875 / 114688 : ℝ) * a ^ (8 : ℕ) * b +
      (3837121875 / 114688 : ℝ) * a ^ (9 : ℕ) := ⟨_, rfl⟩
    have hP_nn : 0 ≤ P := by rw [hP_eq]; positivity
    have hid : (55 / 1000 : ℝ) * (243 * t ^ (5 : ℕ)) -
        (t * ((9 / 1750 : ℝ) + (33 / 100 : ℝ) * (t - 1 / 5) +
          (15 / 2 : ℝ) * (t - 1 / 5) ^ (2 : ℕ) - 8 * (t - 1 / 5) ^ (3 : ℕ)) + 1 / 20000) = P := by
      rw [hP_eq]; dsimp [a, b]; ring
    linarith

lemma chenB3_poly_phi5_steps :
    (∀ u : ℝ, 1 / 9 ≤ u → u ≤ 1 / 8 →
      (24305 / 400 : ℝ) * (u ^ (5 : ℕ) / ((1 - u) * (1 - 2 * u) ^ (4 : ℕ))) + 2 / 1000000 ≤
        u ^ (2 : ℕ) * (221 * u ^ (3 : ℕ))) ∧
    (∀ u : ℝ, 1 / 8 ≤ u → u ≤ 1 / 5 →
      (24305 / 400 : ℝ) * (u ^ (5 : ℕ) / ((1 - u) * (1 - 2 * u) ^ (4 : ℕ))) + 2 / 1000000 ≤
        u ^ (2 : ℕ) * (56 / 128 + 20 * (u - 1 / 8) + 520 * (u - 1 / 8) ^ (2 : ℕ))) ∧
    (∀ u : ℝ, 1 / 5 ≤ u → u ≤ 1 / 3 →
      (u / (1 - u)) * (751 / 1000 + (3001 / 1000 : ℝ) * logRat3 (3 * u / (1 - 2 * u))) + 2 / 1000000 ≤
        u ^ (2 : ℕ) * (49 / 10 + 132 * (u - 1 / 5) - 210 * (u - 1 / 5) ^ (2 : ℕ))) ∧
    (∀ t : ℝ, 1 / 9 ≤ t → t ≤ 1 / 8 →
      t * ((221 / 4 : ℝ) * t ^ (4 : ℕ)) + 1 / 100000 ≤ (648 / 1000 : ℝ) * (243 * t ^ (5 : ℕ))) ∧
    (∀ t : ℝ, 1 / 8 ≤ t → t ≤ 1 / 5 →
      t * ((221 / 16384 : ℝ) + (56 / 128 : ℝ) * (t - 1 / 8) +
          10 * (t - 1 / 8) ^ (2 : ℕ) + (520 / 3 : ℝ) * (t - 1 / 8) ^ (3 : ℕ)) + 1 / 100000 ≤
        (648 / 1000 : ℝ) * (243 * t ^ (5 : ℕ))) ∧
    (∀ t : ℝ, 1 / 5 ≤ t → t ≤ 1 / 3 →
      t * ((71957 / 409600 : ℝ) + (49 / 10 : ℝ) * (t - 1 / 5) +
          66 * (t - 1 / 5) ^ (2 : ℕ) - 70 * (t - 1 / 5) ^ (3 : ℕ)) + 1 / 100000 ≤
        (648 / 1000 : ℝ) * (243 * t ^ (5 : ℕ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu1 hu2
    have hden : (567 / 2048 : ℝ) ≤ (1 - u) * (1 - 2 * u) ^ (4 : ℕ) := by
      have h1 : (7 / 8 : ℝ) ≤ 1 - u := by linarith
      have h2 : (3 / 4 : ℝ) ^ (4 : ℕ) ≤ (1 - 2 * u) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 4
      calc (567 / 2048 : ℝ) = (7 / 8 : ℝ) * (3 / 4 : ℝ) ^ (4 : ℕ) := by norm_num
        _ ≤ (1 - u) * (1 - 2 * u) ^ (4 : ℕ) := mul_le_mul h1 h2 (by positivity) (by linarith)
    have hmain : (24305 / 400 : ℝ) * (u ^ (5 : ℕ) / ((1 - u) * (1 - 2 * u) ^ (4 : ℕ))) ≤ 220 * u ^ (5 : ℕ) := by
      have hq : u ^ (5 : ℕ) / ((1 - u) * (1 - 2 * u) ^ (4 : ℕ)) ≤ u ^ (5 : ℕ) / (567 / 2048 : ℝ) :=
        div_le_div_of_nonneg_left (pow_nonneg (by linarith) 5) (by norm_num) hden
      calc (24305 / 400 : ℝ) * (u ^ (5 : ℕ) / ((1 - u) * (1 - 2 * u) ^ (4 : ℕ)))
          ≤ (24305 / 400 : ℝ) * (u ^ (5 : ℕ) / (567 / 2048 : ℝ)) := mul_le_mul_of_nonneg_left hq (by norm_num)
        _ ≤ 220 * u ^ (5 : ℕ) := by
          have : (24305 / 400 : ℝ) / (567 / 2048 : ℝ) ≤ 220 := by norm_num
          have hu5 : 0 ≤ u ^ (5 : ℕ) := pow_nonneg (by linarith) 5
          nlinarith
    have hslack : (2 / 1000000 : ℝ) ≤ u ^ (5 : ℕ) := by
      have hu5 : (1 / 9 : ℝ) ^ (5 : ℕ) ≤ u ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hu1 5
      linarith [show (2 / 1000000 : ℝ) ≤ (1 / 9 : ℝ) ^ (5 : ℕ) by norm_num]
    have hrew : u ^ (2 : ℕ) * (221 * u ^ (3 : ℕ)) = 220 * u ^ (5 : ℕ) + u ^ (5 : ℕ) := by ring
    linarith
  · intro u hu1 hu2
    let a : ℝ := u - 1 / 8
    let b : ℝ := 3 / 40 - a
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hb : 0 ≤ b := by dsimp [b, a]; linarith
    have hden : 0 < 4 * (1 - u) * (1 - 2 * u) ^ (4 : ℕ) := by
      have : 0 < 1 - u := by linarith
      have : 0 < 1 - 2 * u := by linarith
      positivity
    obtain ⟨P, hP_eq⟩ : ∃ P : ℝ, P = (39519392000 / 19683 : ℝ) * b ^ (9 : ℕ) +
      (650229593600 / 6561 : ℝ) * a * b ^ (8 : ℕ) +
      (7268844325120 / 6561 : ℝ) * a ^ (2 : ℕ) * b ^ (7 : ℕ) +
      (32877030805504 / 6561 : ℝ) * a ^ (3 : ℕ) * b ^ (6 : ℕ) +
      (386188851713024 / 32805 : ℝ) * a ^ (4 : ℕ) * b ^ (5 : ℕ) +
      (2591019539505152 / 164025 : ℝ) * a ^ (5 : ℕ) * b ^ (4 : ℕ) +
      (74836855291904 / 6075 : ℝ) * a ^ (6 : ℕ) * b ^ (3 : ℕ) +
      (867609463488512 / 164025 : ℝ) * a ^ (7 : ℕ) * b ^ (2 : ℕ) +
      (169531207057408 / 164025 : ℝ) * a ^ (8 : ℕ) * b +
      (18915069526016 / 492075 : ℝ) * a ^ (9 : ℕ) := ⟨_, rfl⟩
    have hP_nn : 0 ≤ P := by rw [hP_eq]; positivity
    have hlhs :
        ((24305 / 400 : ℝ) * (u ^ (5 : ℕ) / ((1 - u) * (1 - 2 * u) ^ (4 : ℕ))) + 2 / 1000000) *
          (4 * (1 - u) * (1 - 2 * u) ^ (4 : ℕ)) =
        (24305 / 100 : ℝ) * u ^ (5 : ℕ) + (8 / 1000000 : ℝ) * (1 - u) * (1 - 2 * u) ^ (4 : ℕ) := by
      have h1 : (1 - u) * (1 - 2 * u) ^ (4 : ℕ) ≠ 0 := by
        have : 0 < 1 - u := by linarith
        have : 0 < 1 - 2 * u := by linarith
        positivity
      calc ((24305 / 400 : ℝ) * (u ^ (5 : ℕ) / ((1 - u) * (1 - 2 * u) ^ (4 : ℕ))) + 2 / 1000000) *
              (4 * (1 - u) * (1 - 2 * u) ^ (4 : ℕ))
          = (24305 / 100 : ℝ) * ((u ^ (5 : ℕ) / ((1 - u) * (1 - 2 * u) ^ (4 : ℕ))) *
              ((1 - u) * (1 - 2 * u) ^ (4 : ℕ))) + (8 / 1000000 : ℝ) * (1 - u) * (1 - 2 * u) ^ (4 : ℕ) := by ring
        _ = (24305 / 100 : ℝ) * u ^ (5 : ℕ) + (8 / 1000000 : ℝ) * (1 - u) * (1 - 2 * u) ^ (4 : ℕ) := by
            rw [div_mul_cancel₀ _ h1]
    have hid :
        u ^ (2 : ℕ) * (56 / 128 + 20 * a + 520 * a ^ (2 : ℕ)) * (4 * (1 - u) * (1 - 2 * u) ^ (4 : ℕ)) -
          ((24305 / 100 : ℝ) * u ^ (5 : ℕ) + (8 / 1000000 : ℝ) * (1 - u) * (1 - 2 * u) ^ (4 : ℕ)) = P := by
      rw [hP_eq]; dsimp [a, b]; ring
    refine le_of_mul_le_mul_right ?_ hden
    rw [hlhs]; dsimp [a] at hid; linarith
  · intro u hu1 hu2
    let a : ℝ := u - 1 / 5
    let b : ℝ := 2 / 15 - a
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hb : 0 ≤ b := by dsimp [b, a]; linarith
    have hA : 0 < 3 * u := by linarith
    have hB : 0 < 1 - 2 * u := by linarith
    have h1u : 0 < 1 - u := by linarith
    rw [logRat3_lipschitz_and_identities.2.2.1 hA hB]
    let D_lr : ℝ := 6 * (3 * u) * (1 - 2 * u) * (3 * u + (1 - 2 * u))
    let N_lr : ℝ := (3 * u - (1 - 2 * u)) * ((3 * u) ^ (2 : ℕ) + 10 * (3 * u) * (1 - 2 * u) + (1 - 2 * u) ^ (2 : ℕ))
    have hD_pos : 0 < (1 - u) * D_lr := mul_pos h1u (by dsimp [D_lr]; positivity)
    have hlhs_eq :
        ((u / (1 - u)) * (751 / 1000 + (3001 / 1000 : ℝ) * (N_lr / D_lr)) + 2 / 1000000) * ((1 - u) * D_lr) =
        u * ((751 / 1000 : ℝ) * D_lr + (3001 / 1000 : ℝ) * N_lr) + (2 / 1000000 : ℝ) * (1 - u) * D_lr := by
      have h1 : 1 - u ≠ 0 := ne_of_gt h1u
      have h2 : D_lr ≠ 0 := by dsimp [D_lr]; positivity
      field_simp
    obtain ⟨P, hP_eq⟩ : ∃ P : ℝ, P = (547915671 / 3200 : ℝ) * b ^ (8 : ℕ) +
      (22651373547 / 25600 : ℝ) * a * b ^ (7 : ℕ) +
      (82083286629 / 12800 : ℝ) * a ^ (2 : ℕ) * b ^ (6 : ℕ) +
      (767735422047 / 25600 : ℝ) * a ^ (3 : ℕ) * b ^ (5 : ℕ) +
      (875392137459 / 12800 : ℝ) * a ^ (4 : ℕ) * b ^ (4 : ℕ) +
      (81787478193 / 1024 : ℝ) * a ^ (5 : ℕ) * b ^ (3 : ℕ) +
      (24239967255 / 512 : ℝ) * a ^ (6 : ℕ) * b ^ (2 : ℕ) +
      (12631943925 / 1024 : ℝ) * a ^ (7 : ℕ) * b +
      (386925525 / 512 : ℝ) * a ^ (8 : ℕ) := ⟨_, rfl⟩
    have hP_nn : 0 ≤ P := by rw [hP_eq]; positivity
    have hid :
        u ^ (2 : ℕ) * (49 / 10 + 132 * a - 210 * a ^ (2 : ℕ)) * ((1 - u) * D_lr) -
          (u * ((751 / 1000 : ℝ) * D_lr + (3001 / 1000 : ℝ) * N_lr) + (2 / 1000000 : ℝ) * (1 - u) * D_lr) = P := by
      rw [hP_eq]; dsimp [a, b, D_lr, N_lr]; ring
    refine le_of_mul_le_mul_right ?_ hD_pos
    change ((u / (1 - u)) * (751 / 1000 + (3001 / 1000 : ℝ) * (N_lr / D_lr)) + 2 / 1000000) * ((1 - u) * D_lr) ≤ _
    rw [hlhs_eq]; dsimp [a] at hid; linarith
  · intro t ht1 ht2
    let a : ℝ := t - 1 / 9
    let b : ℝ := 1 / 72 - a
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hb : 0 ≤ b := by dsimp [b, a]; linarith
    obtain ⟨P, hP_eq⟩ : ∃ P : ℝ, P = (10406247424 / 3125 : ℝ) * b ^ (5 : ℕ) +
      (11714586624 / 625 : ℝ) * a * b ^ (4 : ℕ) +
      (26372936448 / 625 : ℝ) * a ^ (2 : ℕ) * b ^ (3 : ℕ) +
      (29684670048 / 625 : ℝ) * a ^ (3 : ℕ) * b ^ (2 : ℕ) +
      (16705185174 / 625 : ℝ) * a ^ (4 : ℕ) * b +
      (75203566371 / 12500 : ℝ) * a ^ (5 : ℕ) := ⟨_, rfl⟩
    have hP_nn : 0 ≤ P := by rw [hP_eq]; positivity
    have hid : (648 / 1000 : ℝ) * (243 * t ^ (5 : ℕ)) - (t * ((221 / 4 : ℝ) * t ^ (4 : ℕ)) + 1 / 100000) = P := by
      rw [hP_eq]; dsimp [a, b]; ring
    linarith
  · intro t ht1 ht2
    let a : ℝ := t - 1 / 8
    let b : ℝ := 3 / 40 - a
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hb : 0 ≤ b := by dsimp [b, a]; linarith
    obtain ⟨P, hP_eq⟩ : ∃ P : ℝ, P = (1273579 / 972 : ℝ) * b ^ (5 : ℕ) +
      (2544605 / 243 : ℝ) * a * b ^ (4 : ℕ) +
      (15587885 / 486 : ℝ) * a ^ (2 : ℕ) * b ^ (3 : ℕ) +
      (10993027 / 243 : ℝ) * a ^ (3 : ℕ) * b ^ (2 : ℕ) +
      (138958747 / 4860 : ℝ) * a ^ (4 : ℕ) * b +
      (195113294 / 30375 : ℝ) * a ^ (5 : ℕ) := ⟨_, rfl⟩
    have hP_nn : 0 ≤ P := by rw [hP_eq]; positivity
    have hid : (648 / 1000 : ℝ) * (243 * t ^ (5 : ℕ)) -
        (t * ((221 / 16384 : ℝ) + (56 / 128 : ℝ) * (t - 1 / 8) +
          10 * (t - 1 / 8) ^ (2 : ℕ) + (520 / 3 : ℝ) * (t - 1 / 8) ^ (3 : ℕ)) + 1 / 100000) = P := by
      rw [hP_eq]; dsimp [a, b]; ring
    linarith
  · intro t ht1 ht2
    let a : ℝ := t - 1 / 5
    let b : ℝ := 2 / 15 - a
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hb : 0 ≤ b := by dsimp [b, a]; linarith
    obtain ⟨P, hP_eq⟩ : ∃ P : ℝ, P = (2160233418263625 / 33554432 : ℝ) * b ^ (11 : ℕ) +
      (25728393472403625 / 33554432 : ℝ) * a * b ^ (10 : ℕ) +
      (124607008778416875 / 33554432 : ℝ) * a ^ (2 : ℕ) * b ^ (9 : ℕ) +
      (323814204667006875 / 33554432 : ℝ) * a ^ (3 : ℕ) * b ^ (8 : ℕ) +
      (244689783971563125 / 16777216 : ℝ) * a ^ (4 : ℕ) * b ^ (7 : ℕ) +
      (210926781157447125 / 16777216 : ℝ) * a ^ (5 : ℕ) * b ^ (6 : ℕ) +
      (86395059081745875 / 16777216 : ℝ) * a ^ (6 : ℕ) * b ^ (5 : ℕ) +
      (3917606157871875 / 16777216 : ℝ) * a ^ (7 : ℕ) * b ^ (4 : ℕ) +
      (9801462556828125 / 33554432 : ℝ) * a ^ (8 : ℕ) * b ^ (3 : ℕ) +
      (39551504586328125 / 33554432 : ℝ) * a ^ (9 : ℕ) * b ^ (2 : ℕ) +
      (25125203688609375 / 33554432 : ℝ) * a ^ (10 : ℕ) * b +
      (5080717192359375 / 33554432 : ℝ) * a ^ (11 : ℕ) := ⟨_, rfl⟩
    have hP_nn : 0 ≤ P := by rw [hP_eq]; positivity
    have hid : (648 / 1000 : ℝ) * (243 * t ^ (5 : ℕ)) -
        (t * ((71957 / 409600 : ℝ) + (49 / 10 : ℝ) * (t - 1 / 5) +
          66 * (t - 1 / 5) ^ (2 : ℕ) - 70 * (t - 1 / 5) ^ (3 : ℕ)) + 1 / 100000) = P := by
      rw [hP_eq]; dsimp [a, b]; ring
    linarith

lemma w0_large_cutoff_estimates {w₀ : ℕ} (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ)) :
    200000001 ≤ w₀ ∧
    5 ≤ w₀ ∧
    (∀ {u : ℕ}, w₀ ≤ u →
      Real.exp (16 / Real.log (u : ℝ)) ≤ 1 + 1 / 5000000 ∧
      1 + 1 / (u : ℝ) ≤ 1 + 1 / 200000000) ∧
    (∀ {q : ℕ}, w₀ < q →
      (1 - 1 / 100000000) * Real.log (q : ℝ) ≤ Real.log ((q - 1 : ℕ) : ℝ) ∧
      Real.log ((q - 1 : ℕ) : ℝ) ≤ Real.log (q : ℝ) ∧
      1 / Real.log ((q - 1 : ℕ) : ℝ) ≤ (1 + 1 / 50000000) * (1 / Real.log (q : ℝ))) := by
  have hw₀_pos : 0 < w₀ := by
    by_contra h; have h0 : w₀ = 0 := by omega
    rw [h0, Nat.cast_zero, Real.log_zero] at hw₀; linarith
  have hw₀_r_pos : (0 : ℝ) < (w₀ : ℝ) := Nat.cast_pos.mpr hw₀_pos
  have hw₀_ge : 200000001 ≤ w₀ := by
    have h1 := Real.log_le_sub_one_of_pos hw₀_r_pos
    have hr : (200000001 : ℝ) ≤ (w₀ : ℝ) := by linarith
    exact_mod_cast hr
  refine ⟨hw₀_ge, by omega, ?_, ?_⟩
  · intro u hu
    have hu_r : (w₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have hlu : (200000000 : ℝ) ≤ Real.log (u : ℝ) :=
      le_trans hw₀ (Real.log_le_log hw₀_r_pos hu_r)
    have hx_nn : 0 ≤ 16 / Real.log (u : ℝ) := by positivity
    have hx_le : 16 / Real.log (u : ℝ) ≤ 16 / 200000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlu
    have hexp := le_trans (Real.exp_le_exp.mpr hx_le)
      (logRat3_lipschitz_and_identities.1 (by norm_num) (by norm_num))
    have h1u : 1 / (u : ℝ) ≤ 1 / 200000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 200000000 ≤ u))
    exact ⟨by linarith, by linarith⟩
  · intro q hq
    have hqm1_ge : w₀ ≤ q - 1 := by omega
    have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlqm1 : (200000000 : ℝ) ≤ Real.log ((q - 1 : ℕ) : ℝ) :=
      le_trans hw₀ (Real.log_le_log hw₀_r_pos (by exact_mod_cast hqm1_ge))
    have hlq : (200000000 : ℝ) ≤ Real.log (q : ℝ) :=
      le_trans hlqm1 (Real.log_le_log hqm1_pos (by exact_mod_cast (by omega : q - 1 ≤ q)))
    have hdiff : Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ) ≤ 1 / 200000000 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hq_pos hqm1_pos)
      rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt hqm1_pos)] at h1
      have hsub : (q : ℝ) / ((q - 1 : ℕ) : ℝ) - 1 = 1 / ((q - 1 : ℕ) : ℝ) := by
        have : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast (by omega : q - 1 + 1 = q)
        have : ((q - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hqm1_pos
        field_simp; linarith
      have hinv : 1 / ((q - 1 : ℕ) : ℝ) ≤ 1 / 200000000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (by exact_mod_cast (by omega : 200000000 ≤ q - 1))
      linarith
    have hlo : (1 - 1 / 100000000) * Real.log (q : ℝ) ≤ Real.log ((q - 1 : ℕ) : ℝ) := by
      nlinarith
    have hhi : Real.log ((q - 1 : ℕ) : ℝ) ≤ Real.log (q : ℝ) :=
      Real.log_le_log hqm1_pos (by exact_mod_cast (by omega : q - 1 ≤ q))
    have hrec : 1 / Real.log ((q - 1 : ℕ) : ℝ) ≤ (1 + 1 / 50000000) * (1 / Real.log (q : ℝ)) := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    exact ⟨hlo, hhi, hrec⟩

lemma rosser_uSpace_stieltjes_peel_step
    {w₀ a b z' D' : ℕ}
    (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ))
    (ha : w₀ ≤ a) (hb : b ≤ z') (hwz : w₀ < z')
    (hLD : (200000000 : ℝ) ≤ Real.log (D' : ℝ))
    {u_lo u_hi M_err : ℝ}
    (hulo_tenth : (1 / 10 : ℝ) ≤ u_lo)
    (hulo_hi : u_lo ≤ u_hi)
    (hMerr_nn : 0 ≤ M_err)
    (ha1_lo : a + 1 ≤ b → u_lo ≤ Real.log ((a + 1 : ℕ) : ℝ) / Real.log (D' : ℝ))
    (hb_hi : a + 1 ≤ b → Real.log (b : ℝ) / Real.log (D' : ℝ) ≤ u_hi)
    (err : ℕ → ℝ) (P Q : ℝ → ℝ)
    (herr_nn : ∀ q ∈ (Finset.Ioc a b).filter Nat.Prime, 0 ≤ err q)
    (herr_peel : a + 1 ≤ b → Nat.Prime (a + 1) →
      err (a + 1) ≤ M_err * rosserPrimeDensity (rosserPrimeList w₀ a))
    (herr_int : ∀ q ∈ (Finset.Ioc (a + 1) b).filter Nat.Prime,
      err q ≤ ((Real.log (q : ℝ) / Real.log (D' : ℝ)) ^ (2 : ℕ) *
        P (Real.log (q : ℝ) / Real.log (D' : ℝ))) *
          rosserPrimeDensity (rosserPrimeList w₀ (q - 1)))
    (hP_nn : ∀ u ∈ Set.Icc u_lo u_hi, 0 ≤ P u)
    (hQ_deriv : ∀ u ∈ Set.Icc u_lo u_hi, HasDerivAt Q (P u) u) :
    let τ : ℝ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
    let V : ℝ := rosserPrimeDensity (rosserPrimeList w₀ z')
    (MonotoneOn P (Set.Icc u_lo u_hi) →
      (∑ q ∈ (Finset.Ioc a b).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * err q) ≤
        τ * ((1 + 1 / 2000000) * (Q u_hi - Q u_lo) + (1 / 5000000) * (P u_hi + M_err)) * V) ∧
    (AntitoneOn P (Set.Icc u_lo u_hi) →
      (∑ q ∈ (Finset.Ioc a b).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * err q) ≤
        τ * ((1 + 1 / 2000000) * (Q u_hi - Q u_lo) + (1 / 5000000) * (P u_lo + M_err)) * V) := by
  intro τ_let V_let
  obtain ⟨τ, hτ_eq⟩ : ∃ τ : ℝ, τ = τ_let := ⟨_, rfl⟩
  obtain ⟨V, hV_eq⟩ : ∃ V : ℝ, V = V_let := ⟨_, rfl⟩
  rw [← hτ_eq, ← hV_eq]
  rcases w0_large_cutoff_estimates hw₀ with ⟨hw₀_ge, hw₀5, hexp_u, hq_log⟩
  have hLD_pos : 0 < Real.log (D' : ℝ) := by linarith
  have hV_pos : 0 < V := by rw [hV_eq]; exact (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (le_of_lt hwz)).2.2
  have hτ_pos : 0 < τ := by rw [hτ_eq]; exact div_pos (lt_of_lt_of_le (by positivity) (le_trans hw₀ (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hwz))))) hLD_pos
  have hQ_mono : ∀ {x y : ℝ}, x ∈ Set.Icc u_lo u_hi → y ∈ Set.Icc u_lo u_hi → x ≤ y → Q x ≤ Q y := by
    intro x y hx hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hsub : Set.Icc x y ⊆ Set.Icc u_lo u_hi := fun t ht => ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩
      have hcont : ContinuousOn Q (Set.Icc x y) :=
        fun t ht => (hQ_deriv t (hsub ht)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Q P hlt hcont
        (fun t ht => hQ_deriv t (hsub ⟨le_of_lt ht.1, le_of_lt ht.2⟩))
      have hPc : 0 ≤ P c := hP_nn c (hsub ⟨le_of_lt hc.1, le_of_lt hc.2⟩)
      rw [eq_div_iff (by linarith : y - x ≠ 0)] at hslope
      nlinarith
  have hQ_diff_nn : 0 ≤ Q u_hi - Q u_lo :=
    sub_nonneg.mpr (hQ_mono ⟨le_rfl, hulo_hi⟩ ⟨hulo_hi, le_rfl⟩ hulo_hi)
  -- Peel `a + 1` from `Finset.Ioc a b`
  by_cases hab1 : a + 1 ≤ b
  · have hpeel_bound :
        (if Nat.Prime (a + 1) then (1 / (((a + 1 : ℕ) : ℝ) - 1)) * err (a + 1) else 0) ≤
          τ * ((1 / 5000000) * M_err) * V := by
      split_ifs with hpr
      · have hsub1 : ((a + 1 : ℕ) : ℝ) - 1 = (a : ℝ) := by push_cast; ring
        rw [hsub1]
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
        have hVa : rosserPrimeDensity (rosserPrimeList w₀ a) ≤ Real.exp (16 / Real.log (a : ℝ)) * (Real.log (z' : ℝ) / Real.log (a : ℝ)) * V := by rw [hV_eq, ← (rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 1).2.2.2.1 a (by omega)]; exact (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (le_of_lt hwz)).1 a (by omega) (by omega)
        have hexpa := (hexp_u ha).1
        have hla_ge : (1 / 11 : ℝ) * Real.log (D' : ℝ) ≤ Real.log (a : ℝ) := by
          have hu1 := ha1_lo hab1
          have h10 : (1 / 10 : ℝ) * Real.log (D' : ℝ) ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
            le_trans ((le_div_iff₀ hLD_pos).mp (le_trans hulo_tenth hu1)) le_rfl
          have hstep : Real.log ((a + 1 : ℕ) : ℝ) ≤ Real.log (a : ℝ) + 1 := by
            have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ)) ha_pos)
            rw [Real.log_div (by positivity) (ne_of_gt ha_pos)] at h1
            have hd : ((a + 1 : ℕ) : ℝ) / (a : ℝ) - 1 = 1 / (a : ℝ) := by
              have : (a : ℝ) ≠ 0 := ne_of_gt ha_pos
              push_cast; field_simp; ring
            have hle1 : 1 / (a : ℝ) ≤ 1 := (div_le_one ha_pos).mpr (by exact_mod_cast (by omega : 1 ≤ a))
            linarith
          have hla_2e8 : (200000000 : ℝ) ≤ Real.log (a : ℝ) :=
            le_trans hw₀ (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast ha))
          linarith
        have hrat_τ : Real.log (z' : ℝ) / Real.log (a : ℝ) ≤ 11 * τ := by
          rw [hτ_eq]; dsimp [τ_let]
          rw [div_le_iff₀ (by linarith : 0 < Real.log (a : ℝ))]
          have : Real.log (z' : ℝ) / Real.log (D' : ℝ) * (11 * Real.log (a : ℝ)) ≥
              Real.log (z' : ℝ) / Real.log (D' : ℝ) * Real.log (D' : ℝ) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (by dsimp [τ_let] at hτ_eq; rw [← hτ_eq]; exact le_of_lt hτ_pos)
          rw [div_mul_cancel₀ _ (ne_of_gt hLD_pos)] at this
          linarith
        have hinv_a : 1 / (a : ℝ) ≤ 1 / 200000000 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 200000000 ≤ a))
        have herr1 := herr_peel hab1 hpr
        calc (1 / (a : ℝ)) * err (a + 1)
            ≤ (1 / 200000000) * (M_err * rosserPrimeDensity (rosserPrimeList w₀ a)) :=
              mul_le_mul hinv_a herr1 (herr_nn (a + 1) (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hab1⟩, hpr⟩)) (by norm_num)
          _ ≤ (1 / 200000000) * (M_err * ((1 + 1 / 5000000) * (11 * τ) * V)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hMerr_nn) (by norm_num)
              refine le_trans hVa ?_
              exact mul_le_mul_of_nonneg_right (mul_le_mul hexpa hrat_τ (by positivity) (by norm_num)) (le_of_lt hV_pos)
          _ ≤ τ * ((1 / 5000000) * M_err) * V := by
              have htmv : 0 ≤ τ * M_err * V := by positivity
              nlinarith only [htmv]
      · positivity
    have hsplit_sum :
        (∑ q ∈ (Finset.Ioc a b).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * err q) =
          (if Nat.Prime (a + 1) then (1 / (((a + 1 : ℕ) : ℝ) - 1)) * err (a + 1) else 0) +
            (∑ q ∈ (Finset.Ioc (a + 1) b).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * err q) := by
      have hioc : Finset.Ioc a b = insert (a + 1) (Finset.Ioc (a + 1) b) := by
        ext q; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : a + 1 ∉ Finset.Ioc (a + 1) b := by simp
      rw [hioc, Finset.filter_insert]
      by_cases hp : Nat.Prime (a + 1)
      · rw [if_pos hp, if_pos hp, Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1)]
      · rw [if_neg hp, if_neg hp, zero_add]
    -- Pointwise bound on `q ∈ (Finset.Ioc (a + 1) b).filter Nat.Prime`
    let g : ℝ → ℝ := fun x => P (x / Real.log (D' : ℝ))
    let G : ℝ → ℝ := fun x => Real.log (D' : ℝ) * Q (x / Real.log (D' : ℝ))
    have hu_a1 : u_lo ≤ Real.log ((a + 1 : ℕ) : ℝ) / Real.log (D' : ℝ) := ha1_lo hab1
    have hu_b : Real.log (b : ℝ) / Real.log (D' : ℝ) ≤ u_hi := hb_hi hab1
    have hu_a1_le_b : Real.log ((a + 1 : ℕ) : ℝ) / Real.log (D' : ℝ) ≤ Real.log (b : ℝ) / Real.log (D' : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hab1)) (le_of_lt hLD_pos)
    have hsub_u : ∀ x ∈ Set.Icc (Real.log ((a + 1 : ℕ) : ℝ)) (Real.log (b : ℝ)),
        x / Real.log (D' : ℝ) ∈ Set.Icc u_lo u_hi := fun x hx =>
      ⟨le_trans hu_a1 (div_le_div_of_nonneg_right hx.1 (le_of_lt hLD_pos)),
       le_trans (div_le_div_of_nonneg_right hx.2 (le_of_lt hLD_pos)) hu_b⟩
    have hpt_int : ∀ q ∈ (Finset.Ioc (a + 1) b).filter Nat.Prime,
        (1 / ((q : ℝ) - 1)) * err q ≤
          ((1 + 1 / 4000000) * (τ / Real.log (D' : ℝ)) * V) *
            ((g (Real.log (q : ℝ)) * Real.log (q : ℝ)) / ((q : ℝ) - 1)) := by
      intro q hq
      have hqa1 : a + 1 < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      have hqb : q ≤ b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
      have hqw0 : w₀ < q := by omega
      have hlq_pos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le (by norm_num)
        (le_trans hw₀ (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hqw0))))
      have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
        have : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 5 ≤ q)
        linarith
      have hVq : rosserPrimeDensity (rosserPrimeList w₀ (q - 1)) ≤ Real.exp (16 / Real.log ((q - 1 : ℕ) : ℝ)) * (Real.log (z' : ℝ) / Real.log ((q - 1 : ℕ) : ℝ)) * V := by rw [hV_eq, ← (rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 1).2.2.2.1 (q - 1) (by omega)]; exact (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (le_of_lt hwz)).1 (q - 1) (by omega) (by omega)
      have hexp_qm1 := (hexp_u (u := q - 1) (by omega)).1
      have hrec_qm1 := (hq_log hqw0).2.2
      have hVq_le : rosserPrimeDensity (rosserPrimeList w₀ (q - 1)) ≤
          (1 + 1 / 4000000) * (Real.log (z' : ℝ) / Real.log (q : ℝ)) * V := by
        refine le_trans hVq ?_
        have h1 : Real.log (z' : ℝ) / Real.log ((q - 1 : ℕ) : ℝ) ≤
            (1 + 1 / 50000000) * (Real.log (z' : ℝ) / Real.log (q : ℝ)) := by
          rw [div_eq_mul_one_div (Real.log (z' : ℝ)), div_eq_mul_one_div (Real.log (z' : ℝ)),
            ← mul_left_comm]
          exact mul_le_mul_of_nonneg_left hrec_qm1 (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z')))
        have h2 : Real.exp (16 / Real.log ((q - 1 : ℕ) : ℝ)) * (Real.log (z' : ℝ) / Real.log ((q - 1 : ℕ) : ℝ)) ≤
            (1 + 1 / 5000000) * ((1 + 1 / 50000000) * (Real.log (z' : ℝ) / Real.log (q : ℝ))) :=
          mul_le_mul hexp_qm1 h1 (by positivity) (by norm_num)
        refine le_trans (mul_le_mul_of_nonneg_right h2 (le_of_lt hV_pos)) ?_
        have hzv : 0 ≤ (Real.log (z' : ℝ) / Real.log (q : ℝ)) * V := by
          have : 0 < Real.log (z' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z'))
          positivity
        nlinarith only [hzv]
      have huq_mem : Real.log (q : ℝ) / Real.log (D' : ℝ) ∈ Set.Icc u_lo u_hi :=
        hsub_u (Real.log (q : ℝ))
          ⟨Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hqa1)),
           Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hqb)⟩
      have hPq_nn : 0 ≤ P (Real.log (q : ℝ) / Real.log (D' : ℝ)) := hP_nn _ huq_mem
      have herr_q := le_trans (herr_int q hq)
        (mul_le_mul_of_nonneg_left hVq_le (mul_nonneg (sq_nonneg _) hPq_nn))
      have hid_alg :
          (1 / ((q : ℝ) - 1)) *
            (((Real.log (q : ℝ) / Real.log (D' : ℝ)) ^ (2 : ℕ) * P (Real.log (q : ℝ) / Real.log (D' : ℝ))) *
              ((1 + 1 / 4000000) * (Real.log (z' : ℝ) / Real.log (q : ℝ)) * V)) =
          ((1 + 1 / 4000000) * (τ / Real.log (D' : ℝ)) * V) *
            ((g (Real.log (q : ℝ)) * Real.log (q : ℝ)) / ((q : ℝ) - 1)) := by
        rw [hτ_eq]; dsimp [τ_let, g]
        have : Real.log (q : ℝ) ≠ 0 := ne_of_gt hlq_pos
        have : Real.log (D' : ℝ) ≠ 0 := ne_of_gt hLD_pos
        have : (q : ℝ) - 1 ≠ 0 := ne_of_gt hqm1_pos
        field_simp
      rw [← hid_alg]
      exact mul_le_mul_of_nonneg_left herr_q (by positivity)
    have hG_der : ∀ x ∈ Set.Icc (Real.log ((a + 1 : ℕ) : ℝ)) (Real.log (b : ℝ)),
        HasDerivAt G (g x) x := by
      intro x hx
      dsimp [G, g]
      have hd1 : HasDerivAt (fun y : ℝ => y / Real.log (D' : ℝ)) (1 / Real.log (D' : ℝ)) x := by
        simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' x).div_const (Real.log (D' : ℝ))
      have hd2 := (hQ_deriv (x / Real.log (D' : ℝ)) (hsub_u x hx)).comp x hd1
      convert hd2.const_mul (Real.log (D' : ℝ)) using 1
      have : Real.log (D' : ℝ) ≠ 0 := ne_of_gt hLD_pos
      field_simp
    have hQ_sub_le : Q (Real.log (b : ℝ) / Real.log (D' : ℝ)) -
        Q (Real.log ((a + 1 : ℕ) : ℝ) / Real.log (D' : ℝ)) ≤ Q u_hi - Q u_lo := by
      have h1 := hQ_mono ⟨le_rfl, hulo_hi⟩ ⟨hu_a1, le_trans hu_a1_le_b hu_b⟩ hu_a1
      have h2 := hQ_mono ⟨le_trans hu_a1 hu_a1_le_b, hu_b⟩ ⟨hulo_hi, le_rfl⟩ hu_b
      linarith
    have ha1_inv : 1 + 1 / ((a + 1 : ℕ) : ℝ) ≤ 1 + 1 / 200000000 := (hexp_u (u := a + 1) (by omega)).2
    refine ⟨fun hP_mono => ?_, fun hP_anti => ?_⟩
    · have hg_mono : MonotoneOn g (Set.Icc (Real.log ((a + 1 : ℕ) : ℝ)) (Real.log (b : ℝ))) :=
        fun x hx y hy hxy => hP_mono (hsub_u x hx) (hsub_u y hy)
          (div_le_div_of_nonneg_right hxy (le_of_lt hLD_pos))
      have hmert := mertens_stieltjes_increasing_Ioc_le (a := a + 1) (b := b) (by omega) hab1 g G
        (fun x hx => hP_nn _ (hsub_u x hx)) hg_mono hG_der
      have hgb_le : g (Real.log (b : ℝ)) ≤ P u_hi :=
        hP_mono ⟨le_trans hu_a1 hu_a1_le_b, hu_b⟩ ⟨hulo_hi, le_rfl⟩ hu_b
      have hPhi_nn : 0 ≤ P u_hi := hP_nn u_hi ⟨hulo_hi, le_rfl⟩
      have hG_diff : G (Real.log (b : ℝ)) - G (Real.log ((a + 1 : ℕ) : ℝ)) ≤
          Real.log (D' : ℝ) * (Q u_hi - Q u_lo) := by
        dsimp [G]; rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hQ_sub_le (le_of_lt hLD_pos)
      have h12 : 12 * g (Real.log (b : ℝ)) ≤ (12 / 200000000) * Real.log (D' : ℝ) * P u_hi := by
        calc 12 * g (Real.log (b : ℝ)) ≤ 12 * P u_hi := mul_le_mul_of_nonneg_left hgb_le (by norm_num)
          _ = (12 / 200000000) * 200000000 * P u_hi := by ring
          _ ≤ (12 / 200000000) * Real.log (D' : ℝ) * P u_hi :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLD (by norm_num)) hPhi_nn
      have hsum_int :
          (∑ q ∈ (Finset.Ioc (a + 1) b).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * err q) ≤
            τ * ((1 + 1 / 2000000) * (Q u_hi - Q u_lo) + (1 / 5000000) * P u_hi) * V := by
        refine le_trans (Finset.sum_le_sum hpt_int) ?_
        rw [← Finset.mul_sum]
        have hmert2 : (∑ q ∈ (Finset.Ioc (a + 1) b).filter Nat.Prime,
            (g (Real.log (q : ℝ)) * Real.log (q : ℝ)) / ((q : ℝ) - 1)) ≤
            (1 + 1 / 200000000) * (Real.log (D' : ℝ) * (Q u_hi - Q u_lo) + (12 / 200000000) * Real.log (D' : ℝ) * P u_hi) := by
          refine le_trans hmert ?_
          have hinner_nn : 0 ≤ G (Real.log (b : ℝ)) - G (Real.log ((a + 1 : ℕ) : ℝ)) + 12 * g (Real.log (b : ℝ)) := by
            have hgb_nn : 0 ≤ g (Real.log (b : ℝ)) := hP_nn _ ⟨le_trans hu_a1 hu_a1_le_b, hu_b⟩
            have hG_nn : 0 ≤ G (Real.log (b : ℝ)) - G (Real.log ((a + 1 : ℕ) : ℝ)) := by
              dsimp [G]; rw [← mul_sub]
              exact mul_nonneg (le_of_lt hLD_pos)
                (sub_nonneg.mpr (hQ_mono ⟨hu_a1, le_trans hu_a1_le_b hu_b⟩ ⟨le_trans hu_a1 hu_a1_le_b, hu_b⟩ hu_a1_le_b))
            linarith
          exact mul_le_mul ha1_inv (add_le_add hG_diff h12) hinner_nn (by norm_num)
        refine le_trans (mul_le_mul_of_nonneg_left hmert2 (by positivity)) ?_
        have hcancel :
            ((1 + 1 / 4000000) * (τ / Real.log (D' : ℝ)) * V) *
              ((1 + 1 / 200000000) * (Real.log (D' : ℝ) * (Q u_hi - Q u_lo) + (12 / 200000000) * Real.log (D' : ℝ) * P u_hi)) =
            τ * ((1 + 1 / 4000000) * (1 + 1 / 200000000) * (Q u_hi - Q u_lo) +
              (1 + 1 / 4000000) * (1 + 1 / 200000000) * (12 / 200000000) * P u_hi) * V := by
          have : Real.log (D' : ℝ) ≠ 0 := ne_of_gt hLD_pos
          field_simp
        rw [hcancel]
        have h1_nn : 0 ≤ τ * (Q u_hi - Q u_lo) * V := by positivity
        have h2_nn : 0 ≤ τ * P u_hi * V := by positivity
        nlinarith only [h1_nn, h2_nn]
      rw [hsplit_sum]
      calc (if Nat.Prime (a + 1) then (1 / (((a + 1 : ℕ) : ℝ) - 1)) * err (a + 1) else 0) +
              (∑ q ∈ (Finset.Ioc (a + 1) b).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * err q)
          ≤ τ * ((1 / 5000000) * M_err) * V +
              τ * ((1 + 1 / 2000000) * (Q u_hi - Q u_lo) + (1 / 5000000) * P u_hi) * V :=
            add_le_add hpeel_bound hsum_int
        _ = τ * ((1 + 1 / 2000000) * (Q u_hi - Q u_lo) + (1 / 5000000) * (P u_hi + M_err)) * V := by ring
    · have hg_anti : AntitoneOn g (Set.Icc (Real.log ((a + 1 : ℕ) : ℝ)) (Real.log (b : ℝ))) :=
        fun x hx y hy hxy => hP_anti (hsub_u x hx) (hsub_u y hy)
          (div_le_div_of_nonneg_right hxy (le_of_lt hLD_pos))
      have hmert := mertens_stieltjes_decreasing_Ioc_le (a := a + 1) (b := b) (by omega) hab1 g G
        (fun x hx => hP_nn _ (hsub_u x hx)) hg_anti hG_der
      have hga_le : g (Real.log ((a + 1 : ℕ) : ℝ)) ≤ P u_lo :=
        hP_anti ⟨le_rfl, hulo_hi⟩ ⟨hu_a1, le_trans hu_a1_le_b hu_b⟩ hu_a1
      have hPlo_nn : 0 ≤ P u_lo := hP_nn u_lo ⟨le_rfl, hulo_hi⟩
      have hG_diff : G (Real.log (b : ℝ)) - G (Real.log ((a + 1 : ℕ) : ℝ)) ≤
          Real.log (D' : ℝ) * (Q u_hi - Q u_lo) := by
        dsimp [G]; rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hQ_sub_le (le_of_lt hLD_pos)
      have h11 : 11 * g (Real.log ((a + 1 : ℕ) : ℝ)) ≤ (11 / 200000000) * Real.log (D' : ℝ) * P u_lo := by
        calc 11 * g (Real.log ((a + 1 : ℕ) : ℝ)) ≤ 11 * P u_lo := mul_le_mul_of_nonneg_left hga_le (by norm_num)
          _ = (11 / 200000000) * 200000000 * P u_lo := by ring
          _ ≤ (11 / 200000000) * Real.log (D' : ℝ) * P u_lo :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLD (by norm_num)) hPlo_nn
      have hsum_int :
          (∑ q ∈ (Finset.Ioc (a + 1) b).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * err q) ≤
            τ * ((1 + 1 / 2000000) * (Q u_hi - Q u_lo) + (1 / 5000000) * P u_lo) * V := by
        refine le_trans (Finset.sum_le_sum hpt_int) ?_
        rw [← Finset.mul_sum]
        have hmert2 : (∑ q ∈ (Finset.Ioc (a + 1) b).filter Nat.Prime,
            (g (Real.log (q : ℝ)) * Real.log (q : ℝ)) / ((q : ℝ) - 1)) ≤
            (1 + 1 / 200000000) * (Real.log (D' : ℝ) * (Q u_hi - Q u_lo) + (11 / 200000000) * Real.log (D' : ℝ) * P u_lo) := by
          refine le_trans hmert ?_
          have hinner_nn : 0 ≤ G (Real.log (b : ℝ)) - G (Real.log ((a + 1 : ℕ) : ℝ)) + 11 * g (Real.log ((a + 1 : ℕ) : ℝ)) := by
            have hga_nn : 0 ≤ g (Real.log ((a + 1 : ℕ) : ℝ)) := hP_nn _ ⟨hu_a1, le_trans hu_a1_le_b hu_b⟩
            have hG_nn : 0 ≤ G (Real.log (b : ℝ)) - G (Real.log ((a + 1 : ℕ) : ℝ)) := by
              dsimp [G]; rw [← mul_sub]
              exact mul_nonneg (le_of_lt hLD_pos)
                (sub_nonneg.mpr (hQ_mono ⟨hu_a1, le_trans hu_a1_le_b hu_b⟩ ⟨le_trans hu_a1 hu_a1_le_b, hu_b⟩ hu_a1_le_b))
            linarith
          exact mul_le_mul ha1_inv (add_le_add hG_diff h11) hinner_nn (by norm_num)
        refine le_trans (mul_le_mul_of_nonneg_left hmert2 (by positivity)) ?_
        have hcancel :
            ((1 + 1 / 4000000) * (τ / Real.log (D' : ℝ)) * V) *
              ((1 + 1 / 200000000) * (Real.log (D' : ℝ) * (Q u_hi - Q u_lo) + (11 / 200000000) * Real.log (D' : ℝ) * P u_lo)) =
            τ * ((1 + 1 / 4000000) * (1 + 1 / 200000000) * (Q u_hi - Q u_lo) +
              (1 + 1 / 4000000) * (1 + 1 / 200000000) * (11 / 200000000) * P u_lo) * V := by
          have : Real.log (D' : ℝ) ≠ 0 := ne_of_gt hLD_pos
          field_simp
        rw [hcancel]
        have h1_nn : 0 ≤ τ * (Q u_hi - Q u_lo) * V := by positivity
        have h2_nn : 0 ≤ τ * P u_lo * V := by positivity
        nlinarith only [h1_nn, h2_nn]
      rw [hsplit_sum]
      calc (if Nat.Prime (a + 1) then (1 / (((a + 1 : ℕ) : ℝ) - 1)) * err (a + 1) else 0) +
              (∑ q ∈ (Finset.Ioc (a + 1) b).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * err q)
          ≤ τ * ((1 / 5000000) * M_err) * V +
              τ * ((1 + 1 / 2000000) * (Q u_hi - Q u_lo) + (1 / 5000000) * P u_lo) * V :=
            add_le_add hpeel_bound hsum_int
        _ = τ * ((1 + 1 / 2000000) * (Q u_hi - Q u_lo) + (1 / 5000000) * (P u_lo + M_err)) * V := by ring
  · have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.filter_empty, Finset.sum_empty]
    have hPhi_nn : 0 ≤ P u_hi := hP_nn u_hi ⟨hulo_hi, le_rfl⟩
    have hPlo_nn : 0 ≤ P u_lo := hP_nn u_lo ⟨le_rfl, hulo_hi⟩
    exact ⟨fun _ => mul_nonneg (mul_nonneg (le_of_lt hτ_pos) (add_nonneg (mul_nonneg (by norm_num) hQ_diff_nn) (mul_nonneg (by norm_num) (add_nonneg hPhi_nn hMerr_nn)))) (le_of_lt hV_pos),
      fun _ => mul_nonneg (mul_nonneg (le_of_lt hτ_pos) (add_nonneg (mul_nonneg (by norm_num) hQ_diff_nn) (mul_nonneg (by norm_num) (add_nonneg hPlo_nn hMerr_nn)))) (le_of_lt hV_pos)⟩


lemma monotoneOn_of_deriv_nonneg_Icc {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) :
    MonotoneOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hsub : Set.Icc x y ⊆ Set.Icc a b := fun t ht => ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩
    have hcont : ContinuousOn f (Set.Icc x y) :=
      fun t ht => (hf t (hsub ht)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont
      (fun t ht => hf t (hsub ⟨le_of_lt ht.1, le_of_lt ht.2⟩))
    have hfc : 0 ≤ f' c := hf' c (hsub ⟨le_of_lt hc.1, le_of_lt hc.2⟩)
    rw [eq_div_iff (by linarith : y - x ≠ 0)] at hslope
    nlinarith only [hslope, hfc, hlt]

lemma antitoneOn_const_div_mul_one_sub {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hb : b ≤ 1 / 2) :
    AntitoneOn (fun u : ℝ => c / (u * (1 - u))) (Set.Icc a b) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x * (1 - x) := mul_pos (lt_of_lt_of_le ha hx.1) (by linarith [hx.2, hb])
  have hxy_prod : x * (1 - x) ≤ y * (1 - y) := by
    have : y * (1 - y) - x * (1 - x) = (y - x) * (1 - x - y) := by ring
    have : 0 ≤ (y - x) * (1 - x - y) := mul_nonneg (by linarith) (by linarith [hx.2, hy.2, hb])
    linarith
  exact div_le_div_of_nonneg_left hc hx_pos hxy_prod

lemma hasDerivAt_const_mul_log_ratio {c u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun x : ℝ => c * (Real.log x - Real.log (1 - x))) (c / (u * (1 - u))) u := by
  have hd1 : HasDerivAt Real.log (1 / u) u := by
    simpa only [one_div] using Real.hasDerivAt_log (ne_of_gt hu0)
  have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 / (1 - u))) u := by
    have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1; ring
    have hlog := Real.hasDerivAt_log (by linarith : 1 - u ≠ 0)
    convert hlog.comp u hlin using 1; ring
  convert (hd1.sub hd2).const_mul c using 1
  have : u ≠ 0 := ne_of_gt hu0
  have : 1 - u ≠ 0 := by linarith
  field_simp; ring

lemma div_log_ratio_shift_le
    {w₀ q D' : ℕ}
    (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ))
    (hqw : w₀ < q) (hq2 : q ^ (2 : ℕ) ≤ D') :
    let u : ℝ := Real.log (q : ℝ) / Real.log (D' : ℝ)
    let w : ℝ := u / (1 - u)
    let τ_q : ℝ := Real.log ((q - 1 : ℕ) : ℝ) / Real.log ((D' / q : ℕ) : ℝ)
    w₀ < D' / q ∧
    2 ≤ D' / q ∧
    (200000000 : ℝ) ≤ Real.log ((D' / q : ℕ) : ℝ) ∧
    (400000000 : ℝ) ≤ Real.log (D' : ℝ) ∧
    0 < u ∧ u ≤ 1 / 2 ∧
    0 ≤ τ_q ∧
    τ_q ≤ (1 + 1 / 100000000) * w ∧
    τ_q ≤ w + 1 / 100000000 := by
  intro u w τ_q
  rcases w0_large_cutoff_estimates hw₀ with ⟨hw₀_ge, _, _, hq_log⟩
  have hq_pos : 0 < q := by omega
  have hq_le_div : q ≤ D' / q := (Nat.le_div_iff_mul_le hq_pos).mpr (by simpa only [sq] using hq2)
  have hw_lt_div : w₀ < D' / q := lt_of_lt_of_le hqw hq_le_div
  have hdiv_ge2 : 2 ≤ D' / q := by omega
  have hlog_q_ge : (200000000 : ℝ) ≤ Real.log (q : ℝ) :=
    le_trans hw₀ (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hqw)))
  have hlog_div_ge : (200000000 : ℝ) ≤ Real.log ((D' / q : ℕ) : ℝ) :=
    le_trans hlog_q_ge (Real.log_le_log (Nat.cast_pos.mpr hq_pos) (by exact_mod_cast hq_le_div))
  have hLD_ge : (400000000 : ℝ) ≤ Real.log (D' : ℝ) := by
    have h1 : ((q ^ (2 : ℕ) : ℕ) : ℝ) ≤ (D' : ℝ) := by exact_mod_cast hq2
    have h2 : 2 * Real.log (q : ℝ) ≤ Real.log (D' : ℝ) := by
      have := Real.log_le_log (by positivity) h1
      rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hu_pos : 0 < u := div_pos (by linarith) (by linarith)
  have hu_le_half : u ≤ 1 / 2 := by
    dsimp [u]
    rw [div_le_iff₀ (by linarith)]
    have h1 : ((q ^ (2 : ℕ) : ℕ) : ℝ) ≤ (D' : ℝ) := by exact_mod_cast hq2
    have h2 := Real.log_le_log (by positivity) h1
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h2
    linarith
  have hτ_nn : 0 ≤ τ_q := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q - 1))) (by linarith)
  have hD_pos : 0 < D' := lt_of_lt_of_le (pow_pos hq_pos 2) hq2
  have hdiv_pos_r : (0 : ℝ) < ((D' / q : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_lt : (D' : ℝ) / (q : ℝ) ≤ ((D' / q + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hq_pos)]
    have hlt_nat : D' ≤ (D' / q + 1) * q := by
      rw [add_one_mul]; exact le_of_lt (Nat.lt_div_mul_add hq_pos)
    exact_mod_cast hlt_nat
  have hlog_quot : Real.log (D' : ℝ) - Real.log (q : ℝ) ≤ Real.log ((D' / q : ℕ) : ℝ) + 1 / 200000000 := by
    have h1 : Real.log (D' : ℝ) - Real.log (q : ℝ) = Real.log ((D' : ℝ) / (q : ℝ)) :=
      (Real.log_div (Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)) (Nat.cast_ne_zero.mpr (ne_of_gt hq_pos))).symm
    have h2 : Real.log ((D' : ℝ) / (q : ℝ)) ≤ Real.log ((D' / q + 1 : ℕ) : ℝ) :=
      Real.log_le_log (div_pos (Nat.cast_pos.mpr hD_pos) (Nat.cast_pos.mpr hq_pos)) hD_lt
    have h3 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((D' / q + 1 : ℕ) : ℝ)) hdiv_pos_r)
    rw [Real.log_div (by positivity) (ne_of_gt hdiv_pos_r)] at h3
    have h4 : ((D' / q + 1 : ℕ) : ℝ) / ((D' / q : ℕ) : ℝ) - 1 = 1 / ((D' / q : ℕ) : ℝ) := by
      have : ((D' / q : ℕ) : ℝ) ≠ 0 := ne_of_gt hdiv_pos_r
      push_cast; field_simp; ring
    have h5 : 1 / ((D' / q : ℕ) : ℝ) ≤ 1 / 200000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 200000000 ≤ D' / q))
    linarith
  have hden_ge : Real.log (D' : ℝ) * (1 - u) ≤ (1 + 1 / 100000000) * Real.log ((D' / q : ℕ) : ℝ) := by
    have heq : Real.log (D' : ℝ) * (1 - u) = Real.log (D' : ℝ) - Real.log (q : ℝ) := by
      dsimp [u]; have : Real.log (D' : ℝ) ≠ 0 := by linarith
      field_simp
    rw [heq]
    linarith
  have hτ_mul : τ_q ≤ (1 + 1 / 100000000) * w := by
    dsimp [τ_q, w]
    have hnum_le : Real.log ((q - 1 : ℕ) : ℝ) ≤ Real.log (D' : ℝ) * u := by
      have heq : Real.log (D' : ℝ) * u = Real.log (q : ℝ) := by
        dsimp [u]; exact mul_div_cancel₀ _ (by linarith)
      rw [heq]; exact (hq_log hqw).2.1
    have h1u_pos : 0 < 1 - u := by linarith
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith : 0 < Real.log ((D' / q : ℕ) : ℝ)) h1u_pos]
    calc Real.log ((q - 1 : ℕ) : ℝ) * (1 - u)
        ≤ (Real.log (D' : ℝ) * u) * (1 - u) := mul_le_mul_of_nonneg_right hnum_le (le_of_lt h1u_pos)
      _ = u * (Real.log (D' : ℝ) * (1 - u)) := by ring
      _ ≤ u * ((1 + 1 / 100000000) * Real.log ((D' / q : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hden_ge (le_of_lt hu_pos)
      _ = (1 + 1 / 100000000) * u * Real.log ((D' / q : ℕ) : ℝ) := by ring
  have hw_le1 : w ≤ 1 := by
    dsimp [w]; rw [div_le_one (by linarith)]; linarith
  have hw_nn : 0 ≤ w := by dsimp [w]; exact div_nonneg (le_of_lt hu_pos) (by linarith)
  exact ⟨hw_lt_div, hdiv_ge2, hlog_div_ge, hLD_ge, hu_pos, hu_le_half, hτ_nn, hτ_mul,
    by nlinarith only [hτ_mul, hw_le1, hw_nn]⟩

/-- Universal prime-sum truncation below `a = max w₀ (natRootFloor k D')` (`k ≥ 2`):
whenever `(q - 1) ^ (k - 1) ≤ D' / q → err q = 0`, the sum over `(Finset.Ioc w₀ z').filter Nat.Prime`
equals the sum over `(Finset.Ioc a z').filter Nat.Prime`, and `a + 1 ≤ b` implies
`1 / (k : ℝ) ≤ Real.log ((a + 1 : ℕ) : ℝ) / Real.log (D' : ℝ)`. -/
lemma rosser_cutoff_unroll {w₀ z' D' k : ℕ} (hk2 : 2 ≤ k) (hD2 : 2 ≤ D') (hz_gt : D' < z' ^ k)
    (hwz : w₀ < z') (err : ℕ → ℝ)
    (hvanish : ∀ q : ℕ, w₀ < q → q ≤ z' → (q - 1) ^ (k - 1) ≤ D' / q → err q = 0) :
    let a := max w₀ (natRootFloor k D')
    a ≤ z' ∧
    (∑ q ∈ (Finset.Ioc w₀ z').filter Nat.Prime, (1 / ((q : ℝ) - 1)) * err q) =
      (∑ q ∈ (Finset.Ioc a z').filter Nat.Prime, (1 / ((q : ℝ) - 1)) * err q) ∧
    (∀ b : ℕ, a + 1 ≤ b → (1 / (k : ℝ)) ≤ Real.log ((a + 1 : ℕ) : ℝ) / Real.log (D' : ℝ)) := by
  intro a
  rcases natRootFloor_spec (by omega : 1 ≤ k) D' with ⟨huk_pow, huk_lt, huk_iff⟩
  have ha_le_z : a ≤ z' := max_le (le_of_lt hwz) (by
    by_contra hnot; push_neg at hnot
    exact not_le_of_gt hz_gt (le_trans (Nat.pow_le_pow_left (le_of_lt hnot) k) huk_pow))
  refine ⟨ha_le_z, ?_, ?_⟩
  · refine (Finset.sum_subset (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_left (le_max_left _ _))) ?_).symm
    intro q hq hnot_a
    rcases Finset.mem_filter.mp hq with ⟨hq_ioc, hq_pr⟩
    rcases Finset.mem_Ioc.mp hq_ioc with ⟨hqw, hqz⟩
    have hqa : q ≤ a := by
      by_contra hgt
      exact hnot_a (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨not_le.mp hgt, hqz⟩, hq_pr⟩)
    have hqk : q ^ k ≤ D' := (huk_iff q).mpr (by
      rcases le_max_iff.mp hqa with hw | hu
      · omega
      · exact hu)
    have hqm1 : (q - 1) ^ (k - 1) ≤ D' / q := by
      rw [Nat.le_div_iff_mul_le hq_pr.pos]
      calc (q - 1) ^ (k - 1) * q ≤ q ^ (k - 1) * q :=
            Nat.mul_le_mul_right q (Nat.pow_le_pow_left (Nat.sub_le q 1) _)
        _ = q ^ k := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
        _ ≤ D' := hqk
    rw [hvanish q hqw hqz hqm1, mul_zero]
  · intro _ _
    have hLD_pos : 0 < Real.log (D' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D'))
    rw [le_div_iff₀ hLD_pos]
    have hlt_k : D' < (a + 1) ^ k :=
      lt_of_lt_of_le huk_lt (Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_right _ _) 1) k)
    have hl := Real.log_lt_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hlt_k : (D' : ℝ) < (((a + 1) ^ k : ℕ) : ℝ))
    rw [Nat.cast_pow, Real.log_pow] at hl
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [one_div_mul_eq_div, div_le_iff₀ hk_pos, mul_comm]
    exact le_of_lt hl

/-- Partition `(Finset.Ioc a z').filter Nat.Prime` at an intermediate log threshold `u_s`:
letting `m_s := max a (min z' (Nat.floor (Real.exp (u_s * Real.log (D' : ℝ)))))`,
`(Finset.Ioc a z').filter Nat.Prime` splits disjointly into `Ioc a m_s` (where `ln m_s / ln D' ≤ max (ln a / ln D') u_s`)
and `Ioc m_s z'` (where `m_s + 1 ≤ z' → u_s ≤ ln(m_s + 1) / ln D'`). -/
lemma rosser_split_interval_at_log {a z' D' : ℕ} (haz : a ≤ z') (hD2 : 2 ≤ D') (u_s : ℝ) (f : ℕ → ℝ) :
    let m_s := max a (min z' (Nat.floor (Real.exp (u_s * Real.log (D' : ℝ)))))
    a ≤ m_s ∧ m_s ≤ z' ∧
    (∑ q ∈ (Finset.Ioc a z').filter Nat.Prime, f q) =
      (∑ q ∈ (Finset.Ioc a m_s).filter Nat.Prime, f q) +
        (∑ q ∈ (Finset.Ioc m_s z').filter Nat.Prime, f q) ∧
    (a + 1 ≤ m_s → Real.log (m_s : ℝ) / Real.log (D' : ℝ) ≤ u_s) ∧
    (m_s + 1 ≤ z' → u_s ≤ Real.log ((m_s + 1 : ℕ) : ℝ) / Real.log (D' : ℝ)) := by
  intro m_s
  have hLD_pos : 0 < Real.log (D' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D'))
  have ham : a ≤ m_s := le_max_left _ _
  have hmz : m_s ≤ z' := max_le haz (min_le_left _ _)
  have hunion : ((Finset.Ioc a m_s).filter Nat.Prime) ∪ ((Finset.Ioc m_s z').filter Nat.Prime) =
      (Finset.Ioc a z').filter Nat.Prime := by
    ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨by rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩,
      fun ⟨⟨h1, h2⟩, hp⟩ => if h : q ≤ m_s then Or.inl ⟨⟨h1, h⟩, hp⟩ else Or.inr ⟨⟨by omega, h2⟩, hp⟩⟩
  have hdisj : Disjoint ((Finset.Ioc a m_s).filter Nat.Prime) ((Finset.Ioc m_s z').filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  refine ⟨ham, hmz, by rw [← Finset.sum_union hdisj, hunion], ?_, ?_⟩
  · intro hgt
    have hms_eq : m_s = min z' (Nat.floor (Real.exp (u_s * Real.log (D' : ℝ)))) := by
      dsimp [m_s]
      exact max_eq_right (by
        by_contra hnot; push_neg at hnot
        have : m_s = a := max_eq_left (le_of_lt hnot)
        omega)
    have hle_fl : m_s ≤ Nat.floor (Real.exp (u_s * Real.log (D' : ℝ))) := by
      rw [hms_eq]; exact min_le_right _ _
    have hle_exp : (m_s : ℝ) ≤ Real.exp (u_s * Real.log (D' : ℝ)) :=
      le_trans (by exact_mod_cast hle_fl) (Nat.floor_le (le_of_lt (Real.exp_pos _)))
    rw [div_le_iff₀ hLD_pos]
    have hl := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hle_exp
    rwa [Real.log_exp] at hl
  · intro hlt
    have hms_lt_z : m_s < z' := by omega
    have hfl_le : Nat.floor (Real.exp (u_s * Real.log (D' : ℝ))) ≤ m_s := by
      have hmin : min z' (Nat.floor (Real.exp (u_s * Real.log (D' : ℝ)))) =
          Nat.floor (Real.exp (u_s * Real.log (D' : ℝ))) := by
        by_contra hnot
        have hz_le : z' ≤ Nat.floor (Real.exp (u_s * Real.log (D' : ℝ))) := le_of_not_ge fun h => hnot (min_eq_right h)
        have : z' ≤ m_s := le_trans (le_min le_rfl hz_le) (le_max_right _ _)
        omega
      rw [← hmin]; exact le_max_right _ _
    have hexp_lt : Real.exp (u_s * Real.log (D' : ℝ)) < ((m_s + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast Nat.add_le_add_right hfl_le 1)
    rw [le_div_iff₀ hLD_pos]
    have hl := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rw [Real.log_exp] at hl
    exact le_of_lt hl

def chenB3E1Factor (τ : ℝ) : ℝ :=
  if τ ≤ 1 / 4 then 0
  else (4 * τ - 1) ^ (2 : ℕ) * (5 - 2 * τ) / (6 * (1 - τ) * (2 * τ + 1)) + 1 / 200000

def chenB3E2Factor (τ : ℝ) : ℝ :=
  let t : ℝ := min τ (1 / 3)
  (if τ ≤ 1 / 5 then 0
   else min (104 / 1000) ((362 / 1000) * (5 * t - 1) ^ (3 : ℕ) + 1 / 20000)) *
    max 1 ((3000001 / 1000000) * τ)

def chenB3E3Factor (τ : ℝ) : ℝ :=
  if τ ≤ 1 / 6 then 0
  else if τ ≤ 1 / 4 then
    τ * ((1 / 6 : ℝ) * ((605 / 100 : ℝ) * (6 * τ - 1) ^ (4 : ℕ) - (38 / 10 : ℝ) * (6 * τ - 1) ^ (5 : ℕ))) + 1 / 12000
  else
    τ * (83 / 1920 + (327 / 1000 : ℝ) * logRat3 (3 * τ / (1 - τ))) + 1 / 12000

def chenB3Phi5 (τ : ℝ) : ℝ :=
  243 * (min τ (1 / 3)) ^ (5 : ℕ) * max 1 ((3000001 / 1000000 : ℝ) * τ)

lemma chenB3E1Factor_shift_le_poly {u τ_q : ℝ} (hu1 : 1 / 5 ≤ u) (hu2 : u ≤ 1 / 3)
    (hτq : τ_q ≤ u / (1 - u) + 1 / 100000000) :
    chenB3E1Factor τ_q ≤
      u ^ (2 : ℕ) * ((5 * u - 1) ^ (2 : ℕ) * (27 - 34 * (5 * u - 1) + 21 * (5 * u - 1) ^ (2 : ℕ)) + 1 / 2000) := by
  let w : ℝ := u / (1 - u)
  have h1u_pos : 0 < 1 - u := by linarith
  have hw_lo : 1 / 4 ≤ w := by dsimp [w]; rw [le_div_iff₀ h1u_pos]; linarith
  have hw_hi : w ≤ 1 / 2 := by dsimp [w]; rw [div_le_iff₀ h1u_pos]; linarith
  let f₁ : ℝ → ℝ := fun x => (4 * x - 1) ^ (2 : ℕ) * (5 - 2 * x) / (6 * (1 - x) * (2 * x + 1))
  let f₁' : ℝ → ℝ := fun x =>
    (4 * x - 1) * (2 * (21 - 12 * x) * (1 - x) * (2 * x + 1) + (4 * x - 1) ^ (2 : ℕ) * (5 - 2 * x)) /
      (6 * (1 - x) ^ (2 : ℕ) * (2 * x + 1) ^ (2 : ℕ))
  have hf₁_der : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 5), HasDerivAt f₁ (f₁' x) x := by
    intro x hx
    dsimp [f₁, f₁']
    have hden_ne : 6 * (1 - x) * (2 * x + 1) ≠ 0 := by
      have : 0 < 1 - x := by linarith [hx.2]
      have : 0 < 2 * x + 1 := by linarith [hx.1]
      positivity
    have hn1 : HasDerivAt (fun y : ℝ => (4 * y - 1) ^ (2 : ℕ)) (8 * (4 * x - 1)) x := by
      have hlin : HasDerivAt (fun y : ℝ => 4 * y - 1) 4 x := by
        convert ((hasDerivAt_id' x).const_mul 4).sub_const 1 using 1; ring
      convert hlin.pow 2 using 1; ring
    have hn2 : HasDerivAt (fun y : ℝ => 5 - 2 * y) (-2) x := by
      have hlin : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        convert (hasDerivAt_id' x).const_mul 2 using 1; ring
      convert (hasDerivAt_const x (5 : ℝ)).sub hlin using 1; ring
    have hd1 : HasDerivAt (fun y : ℝ => 6 * (1 - y)) (-6) x := by
      have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x) using 1; ring
      convert hlin.const_mul 6 using 1; ring
    have hd2 : HasDerivAt (fun y : ℝ => 2 * y + 1) 2 x := by
      have hlin : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        convert (hasDerivAt_id' x).const_mul 2 using 1; ring
      convert hlin.add_const 1 using 1
    convert (hn1.mul hn2).div (hd1.mul hd2) hden_ne using 1
    dsimp only [Pi.mul_apply, Pi.pow_apply]
    have : 1 - x ≠ 0 := by linarith [hx.2]
    have : 2 * x + 1 ≠ 0 := by linarith [hx.1]
    field_simp; ring
  have hf₁'_bounds : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 5), 0 ≤ f₁' x ∧ f₁' x ≤ 50 := by
    intro x hx
    dsimp [f₁']
    have h1 : 0 ≤ 4 * x - 1 := by linarith [hx.1]
    have h2 : 0 < 21 - 12 * x := by linarith [hx.2]
    have h3 : 0 < 1 - x := by linarith [hx.2]
    have h4 : 0 < 2 * x + 1 := by linarith [hx.1]
    have h5 : 0 < 5 - 2 * x := by linarith [hx.2]
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have h1x_ge : (2 / 5 : ℝ) ≤ 1 - x := by linarith [hx.2]
    have h2x_ge : (3 / 2 : ℝ) ≤ 2 * x + 1 := by linarith [hx.1]
    have hden_ge : 6 * (2 / 5 : ℝ) ^ (2 : ℕ) * (3 / 2 : ℝ) ^ (2 : ℕ) * 50 ≤
        6 * (1 - x) ^ (2 : ℕ) * (2 * x + 1) ^ (2 : ℕ) * 50 := by
      have hp1 : (2 / 5 : ℝ) ^ (2 : ℕ) ≤ (1 - x) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) h1x_ge 2
      have hp2 : (3 / 2 : ℝ) ^ (2 : ℕ) ≤ (2 * x + 1) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) h2x_ge 2
      nlinarith
    have hnum_le : (4 * x - 1) * (2 * (21 - 12 * x) * (1 - x) * (2 * x + 1) + (4 * x - 1) ^ (2 : ℕ) * (5 - 2 * x)) ≤
        (7 / 5 : ℝ) * (2 * 18 * (3 / 4) * (11 / 5) + (7 / 5) ^ (2 : ℕ) * (9 / 2)) := by
      have h4x_hi : 4 * x - 1 ≤ 7 / 5 := by linarith [hx.2]
      have h4x2_hi : (4 * x - 1) ^ (2 : ℕ) ≤ (7 / 5) ^ (2 : ℕ) := pow_le_pow_left₀ h1 h4x_hi 2
      have h21_hi : 21 - 12 * x ≤ 18 := by linarith [hx.1]
      have h1x_hi : 1 - x ≤ 3 / 4 := by linarith [hx.1]
      have h2x_hi : 2 * x + 1 ≤ 11 / 5 := by linarith [hx.2]
      have h5x_hi : 5 - 2 * x ≤ 9 / 2 := by linarith [hx.1]
      have hb1 : 2 * (21 - 12 * x) * (1 - x) * (2 * x + 1) ≤ 2 * 18 * (3 / 4) * (11 / 5) := by
        have ha1 : 2 * (21 - 12 * x) ≤ 2 * 18 := by linarith
        have ha2 : 2 * (21 - 12 * x) * (1 - x) ≤ (2 * 18) * (3 / 4) :=
          mul_le_mul ha1 h1x_hi (le_of_lt h3) (by norm_num)
        exact mul_le_mul ha2 h2x_hi (le_of_lt h4) (by norm_num)
      have hb2 : (4 * x - 1) ^ (2 : ℕ) * (5 - 2 * x) ≤ (7 / 5) ^ (2 : ℕ) * (9 / 2) :=
        mul_le_mul h4x2_hi h5x_hi (le_of_lt h5) (by norm_num)
      exact mul_le_mul h4x_hi (add_le_add hb1 hb2) (by positivity) (by norm_num)
    norm_num at hden_ge hnum_le
    linarith only [hden_ge, hnum_le]
  have hf₁_w_eq : f₁ w = (5 * u - 1) ^ (2 : ℕ) * (5 - 7 * u) / (6 * (1 - u) * (1 - 2 * u) * (1 + u)) := by
    dsimp [f₁, w]
    have : 1 - u ≠ 0 := ne_of_gt h1u_pos
    have hsub : 1 - u / (1 - u) = (1 - 2 * u) / (1 - u) := by field_simp; ring
    have hadd : 2 * (u / (1 - u)) + 1 = (1 + u) / (1 - u) := by field_simp; ring
    rw [hsub, hadd]
    have : 1 - 2 * u ≠ 0 := by linarith
    have : 1 + u ≠ 0 := by linarith
    field_simp; ring
  unfold chenB3E1Factor
  split_ifs with hle
  · have : 0 ≤ (5 * u - 1) ^ (2 : ℕ) * (27 - 34 * (5 * u - 1) + 21 * (5 * u - 1) ^ (2 : ℕ)) + 1 / 2000 := by
      have : 0 < 27 - 34 * (5 * u - 1) + 21 * (5 * u - 1) ^ (2 : ℕ) := by
        nlinarith only [sq_nonneg (21 * (5 * u - 1) - 17)]
      positivity
    positivity
  · push_neg at hle
    have hf₁_mono := monotoneOn_of_deriv_nonneg_Icc hf₁_der (fun x hx => (hf₁'_bounds x hx).1)
    have hτq_mem : τ_q ∈ Set.Icc (1 / 4 : ℝ) (3 / 5) := ⟨le_of_lt hle, by linarith⟩
    have hw_shift_mem : w + 1 / 100000000 ∈ Set.Icc (1 / 4 : ℝ) (3 / 5) := ⟨by linarith, by linarith⟩
    have hle1 : f₁ τ_q ≤ f₁ (w + 1 / 100000000) := hf₁_mono hτq_mem hw_shift_mem hτq
    have hlt_ws : w < w + 1 / 100000000 := by linarith
    have hsub_ws : Set.Icc w (w + 1 / 100000000) ⊆ Set.Icc (1 / 4 : ℝ) (3 / 5) :=
      fun t ht => ⟨le_trans hw_lo ht.1, le_trans ht.2 (by linarith)⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f₁ f₁' hlt_ws
      (fun t ht => (hf₁_der t (hsub_ws ht)).continuousAt.continuousWithinAt)
      (fun t ht => hf₁_der t (hsub_ws ⟨le_of_lt ht.1, le_of_lt ht.2⟩))
    have hfc50 : f₁' c ≤ 50 := (hf₁'_bounds c (hsub_ws ⟨le_of_lt hc.1, le_of_lt hc.2⟩)).2
    rw [add_sub_cancel_left, eq_div_iff (by norm_num : (1 / 100000000 : ℝ) ≠ 0)] at hslope
    have hle2 : f₁ (w + 1 / 100000000) ≤ f₁ w + 1 / 2000000 := by nlinarith only [hslope, hfc50]
    have hpoly := chenB3_poly_m12 u hu1 hu2
    rw [← hf₁_w_eq] at hpoly
    change f₁ τ_q + 1 / 200000 ≤ _
    linarith only [hle1, hle2, hpoly]

private lemma rosserErrAtDepth_B3_m0_and_topCap
    {w₀ : ℕ} (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ)) :
    (∀ (z' D' : ℕ), 2 ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      (z' ^ (3 : ℕ) ≤ D' → rosserErrAtDepth 0 true 3 D' 1 L = 0) ∧
      rosserPrimeDensity L + rosserErrAtDepth 0 true 3 D' 1 L ≤
        max 1 ((3000001 / 1000000 : ℝ) * τ) * rosserPrimeDensity L ∧
      (D' < z' ^ (3 : ℕ) → w₀ < z' →
        rosserErrAtDepth 0 true 3 D' 1 L ≤ ((3000001 / 1000000 : ℝ) * τ - 1) * rosserPrimeDensity L)) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ (z' D' : ℕ), 2 ≤ D' →
      let z_cap := min z' (natRootFloor 3 D')
      rosserErrAtDepth m true 3 D' 1 (rosserPrimeList w₀ z') =
        rosserErrAtDepth m true 3 D' 1 (rosserPrimeList w₀ z_cap) ∧
      z_cap ^ (3 : ℕ) ≤ D' ∧
      rosserPrimeDensity (rosserPrimeList w₀ z_cap) ≤
        max 1 ((3000001 / 1000000 : ℝ) * (Real.log (z' : ℝ) / Real.log (D' : ℝ))) *
          rosserPrimeDensity (rosserPrimeList w₀ z')) := by
  rcases w0_large_cutoff_estimates hw₀ with ⟨hw₀_ge, hw₀5, hexp_u, _⟩
  have hnil_of_le : ∀ {z' : ℕ}, z' ≤ w₀ → rosserPrimeList w₀ z' = [] := by
    intro z' hz'; unfold rosserPrimeList; rw [Finset.Ioc_eq_empty (by omega), Finset.filter_empty]; simp
  have hpow_vanish : ∀ (m : ℕ) (b : Bool) (z' D' : ℕ), z' ^ (m + 3) ≤ D' →
      rosserErrAtDepth m b 3 D' 1 (rosserPrimeList w₀ z') = 0 := by
    intro m b z' D' hpow
    refine rosserErrAtDepth_structural_laws.2.2.2.2 (by omega : 1 ≤ 3) m b D' _ ?_ ?_
    · exact fun p hp => (rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.1 p hp |>.2.2.one_le
    · exact fun p hp => le_trans (Nat.pow_le_pow_left
        ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.1 p hp).2.1 _) hpow
  -- Part 1: m = 0 (true)
  have hm0 : ∀ (z' D' : ℕ), 2 ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      (z' ^ (3 : ℕ) ≤ D' → rosserErrAtDepth 0 true 3 D' 1 L = 0) ∧
      rosserPrimeDensity L + rosserErrAtDepth 0 true 3 D' 1 L ≤
        max 1 ((3000001 / 1000000 : ℝ) * τ) * rosserPrimeDensity L ∧
      (D' < z' ^ (3 : ℕ) → w₀ < z' →
        rosserErrAtDepth 0 true 3 D' 1 L ≤ ((3000001 / 1000000 : ℝ) * τ - 1) * rosserPrimeDensity L) := by
    intro z' D' hD2
    have hLD_pos : 0 < Real.log (D' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D'))
    by_cases hwz : z' ≤ w₀
    · rw [hnil_of_le hwz]
      refine ⟨fun _ => by simp [rosserErrAtDepth], ?_, fun _ hlt => by omega⟩
      simp only [rosserPrimeDensity, rosserErrAtDepth, add_zero, mul_one]
      exact le_max_left 1 _
    · push_neg at hwz
      obtain ⟨V, hV_eq⟩ : ∃ V : ℝ, V = rosserPrimeDensity (rosserPrimeList w₀ z') := ⟨_, rfl⟩
      have hV_pos : 0 < V := by
        rw [hV_eq]; exact (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (le_of_lt hwz)).2.2
      by_cases hz3 : z' ^ (3 : ℕ) ≤ D'
      · refine ⟨fun _ => hpow_vanish 0 true z' D' hz3, ?_, fun hlt _ => by omega⟩
        rw [hpow_vanish 0 true z' D' hz3, add_zero, ← hV_eq]
        calc V = 1 * V := (one_mul V).symm
          _ ≤ max 1 ((3000001 / 1000000 : ℝ) * (Real.log (z' : ℝ) / Real.log (D' : ℝ))) * V :=
              mul_le_mul_of_nonneg_right (le_max_left 1 _) (le_of_lt hV_pos)
      · push_neg at hz3
        have htop := (rosserErrAtDepth_structural_laws.2.2.2.1 3 D' (rosserPrimeList w₀ z')
          (rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.1).1
        rcases natRootFloor_spec (by omega : 1 ≤ 3) D' with ⟨hu3_pow, hu3_lt, hu3_iff⟩
        let u₃ := natRootFloor 3 D'
        have hu3_lt_z : u₃ < z' := by
          by_contra hnot; push_neg at hnot
          exact not_le_of_gt hz3 (le_trans (Nat.pow_le_pow_left hnot 3) hu3_pow)
        have hfilt_u3 :
            (rosserPrimeList w₀ z').filter (fun p => decide (p ^ 3 ≤ D')) = rosserPrimeList w₀ u₃ := by
          have h1 : (fun p : ℕ => decide (p ^ 3 ≤ D')) = (fun p : ℕ => decide (p ≤ u₃)) := by
            funext p; simp only [decide_eq_decide]; exact hu3_iff p
          rw [h1]
          exact (rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.2.1 u₃ (le_of_lt hu3_lt_z)
        rw [hfilt_u3] at htop
        have hmain_3 :
            rosserPrimeDensity (rosserPrimeList w₀ u₃) ≤
              (3000001 / 1000000 : ℝ) * (Real.log (z' : ℝ) / Real.log (D' : ℝ)) * V := by
          by_cases hu3_w : u₃ < w₀
          · rw [hnil_of_le (le_of_lt hu3_w)]
            simp only [rosserPrimeDensity]
            have hVw := (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (le_of_lt hwz)).1 w₀ le_rfl (le_of_lt hwz)
            have hfw : (rosserPrimeList w₀ z').filter (fun p => decide (p ≤ w₀)) = [] := by
              rw [(rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.2.1 w₀ (le_of_lt hwz), hnil_of_le le_rfl]
            change rosserPrimeDensity ((rosserPrimeList w₀ z').filter (fun p => decide (p ≤ w₀))) ≤
              Real.exp (16 / Real.log (w₀ : ℝ)) * (Real.log (z' : ℝ) / Real.log (w₀ : ℝ)) *
                rosserPrimeDensity (rosserPrimeList w₀ z') at hVw
            rw [hfw, ← hV_eq] at hVw
            simp only [rosserPrimeDensity] at hVw
            have hD_lt_w3 : (D' : ℝ) < ((w₀ ^ (3 : ℕ) : ℕ) : ℝ) := by
              have : u₃ + 1 ≤ w₀ := by omega
              exact_mod_cast lt_of_lt_of_le hu3_lt (Nat.pow_le_pow_left this 3)
            have hLD_lt : Real.log (D' : ℝ) < 3 * Real.log (w₀ : ℝ) := by
              have h := Real.log_lt_log (Nat.cast_pos.mpr (by omega)) hD_lt_w3
              rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
            have hrat : Real.log (z' : ℝ) / Real.log (w₀ : ℝ) ≤ 3 * (Real.log (z' : ℝ) / Real.log (D' : ℝ)) := by
              rw [div_le_iff₀ (by linarith : 0 < Real.log (w₀ : ℝ))]
              have h1 : (Real.log (z' : ℝ) / Real.log (D' : ℝ)) * Real.log (D' : ℝ) = Real.log (z' : ℝ) :=
                div_mul_cancel₀ _ (ne_of_gt hLD_pos)
              have hlz_nn : 0 ≤ Real.log (z' : ℝ) / Real.log (D' : ℝ) :=
                div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z'))) (le_of_lt hLD_pos)
              nlinarith only [h1, hLD_lt, hlz_nn]
            have hexp_w := (hexp_u (le_refl w₀)).1
            refine le_trans hVw ?_
            have hm := mul_le_mul hexp_w hrat (by positivity) (by norm_num)
            refine le_trans (mul_le_mul_of_nonneg_right hm (le_of_lt hV_pos)) ?_
            have hv_nn : 0 ≤ (Real.log (z' : ℝ) / Real.log (D' : ℝ)) * V :=
              mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z'))) (le_of_lt hLD_pos)) (le_of_lt hV_pos)
            nlinarith only [hv_nn]
          · push_neg at hu3_w
            have hVu := (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (le_of_lt hwz)).1 u₃ hu3_w (le_of_lt hu3_lt_z)
            change rosserPrimeDensity ((rosserPrimeList w₀ z').filter (fun p => decide (p ≤ u₃))) ≤
              Real.exp (16 / Real.log (u₃ : ℝ)) * (Real.log (z' : ℝ) / Real.log (u₃ : ℝ)) *
                rosserPrimeDensity (rosserPrimeList w₀ z') at hVu
            rw [(rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.2.1 u₃ (le_of_lt hu3_lt_z), ← hV_eq] at hVu
            have hlu3_ge : (200000000 : ℝ) ≤ Real.log (u₃ : ℝ) :=
              le_trans hw₀ (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hu3_w))
            have hLD_le : Real.log (D' : ℝ) ≤ 3 * (1 + 1 / 200000000) * Real.log (u₃ : ℝ) := by
              have h1 : Real.log (D' : ℝ) ≤ Real.log (((u₃ + 1) ^ (3 : ℕ) : ℕ) : ℝ) :=
                Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hu3_lt))
              rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1
              have hu3_pos : (0 : ℝ) < (u₃ : ℝ) := Nat.cast_pos.mpr (by omega)
              have hstep := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((u₃ + 1 : ℕ) : ℝ)) hu3_pos)
              rw [Real.log_div (by positivity) (ne_of_gt hu3_pos)] at hstep
              have hd : ((u₃ + 1 : ℕ) : ℝ) / (u₃ : ℝ) - 1 = 1 / (u₃ : ℝ) := by
                have : (u₃ : ℝ) ≠ 0 := ne_of_gt hu3_pos
                push_cast; field_simp; ring
              have hinv : 1 / (u₃ : ℝ) ≤ 1 / 200000000 :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 200000000 ≤ u₃))
              nlinarith only [h1, hstep, hd, hinv, hlu3_ge]
            have hrat : Real.log (z' : ℝ) / Real.log (u₃ : ℝ) ≤
                3 * (1 + 1 / 200000000) * (Real.log (z' : ℝ) / Real.log (D' : ℝ)) := by
              rw [div_le_iff₀ (by linarith : 0 < Real.log (u₃ : ℝ))]
              have h1 : (Real.log (z' : ℝ) / Real.log (D' : ℝ)) * Real.log (D' : ℝ) = Real.log (z' : ℝ) :=
                div_mul_cancel₀ _ (ne_of_gt hLD_pos)
              have hlz_nn : 0 ≤ Real.log (z' : ℝ) / Real.log (D' : ℝ) :=
                div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z'))) (le_of_lt hLD_pos)
              nlinarith only [h1, hLD_le, hlz_nn]
            have hexp_u3 := (hexp_u hu3_w).1
            refine le_trans hVu ?_
            have hm := mul_le_mul hexp_u3 hrat (by positivity) (by norm_num)
            refine le_trans (mul_le_mul_of_nonneg_right hm (le_of_lt hV_pos)) ?_
            have hv_nn : 0 ≤ (Real.log (z' : ℝ) / Real.log (D' : ℝ)) * V :=
              mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z'))) (le_of_lt hLD_pos)) (le_of_lt hV_pos)
            nlinarith only [hv_nn]
        dsimp only
        rw [← hV_eq] at htop ⊢
        refine ⟨fun h => absurd h (not_le_of_gt hz3), ?_, fun _ _ => ?_⟩
        · rw [htop]
          exact le_trans hmain_3 (mul_le_mul_of_nonneg_right (le_max_right 1 _) (le_of_lt hV_pos))
        · linarith only [htop, hmain_3]
  -- Part 1b: Reusable top-cap reduction for all `m ≥ 1` (`true`)
  have htop_red : ∀ (m : ℕ), 1 ≤ m → ∀ (z' D' : ℕ), 2 ≤ D' →
      let z_cap := min z' (natRootFloor 3 D')
      rosserErrAtDepth m true 3 D' 1 (rosserPrimeList w₀ z') =
        rosserErrAtDepth m true 3 D' 1 (rosserPrimeList w₀ z_cap) ∧
      z_cap ^ (3 : ℕ) ≤ D' ∧
      rosserPrimeDensity (rosserPrimeList w₀ z_cap) ≤
        max 1 ((3000001 / 1000000 : ℝ) * (Real.log (z' : ℝ) / Real.log (D' : ℝ))) *
          rosserPrimeDensity (rosserPrimeList w₀ z') := by
    intro m hm1 z' D' hD2
    rcases natRootFloor_spec (by omega : 1 ≤ 3) D' with ⟨hu3_pow, _, hu3_iff⟩
    have hfilt : (rosserPrimeList w₀ z').filter (fun p => decide (p ^ 3 ≤ D')) =
        rosserPrimeList w₀ (min z' (natRootFloor 3 D')) := by
      have h1 : (fun p : ℕ => decide (p ^ 3 ≤ D')) = (fun p : ℕ => decide (p ≤ natRootFloor 3 D')) := by
        funext p; simp only [decide_eq_decide]; exact hu3_iff p
      rw [h1]
      by_cases hle : z' ≤ natRootFloor 3 D'
      · rw [min_eq_left hle]
        have hall : ∀ p ∈ rosserPrimeList w₀ z', decide (p ≤ natRootFloor 3 D') = true := fun p hp =>
          decide_eq_true (le_trans ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.1 p hp).2.1 hle)
        exact List.filter_eq_self.mpr hall
      · rw [min_eq_right (le_of_not_ge hle)]
        exact (rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.2.1 _ (le_of_not_ge hle)
    rcases rosserErrAtDepth_structural_laws.2.2.2.1 3 D' (rosserPrimeList w₀ z')
      (rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.1 with ⟨ht0, htm⟩
    rw [hfilt] at ht0 htm
    exact ⟨htm m hm1, le_trans (Nat.pow_le_pow_left (min_le_right _ _) 3) hu3_pow,
      by rw [← ht0]; exact (hm0 z' D' hD2).2.1⟩
  exact ⟨hm0, htop_red⟩

private lemma rosserErrAtDepth_B3_m1_only
    {w₀ : ℕ} (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ)) :
    ∀ (z' D' : ℕ), 2 ≤ D' → z' ^ (2 : ℕ) ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      (z' ^ (4 : ℕ) ≤ D' → rosserErrAtDepth 1 false 3 D' 1 L = 0) ∧
      rosserErrAtDepth 1 false 3 D' 1 L ≤ chenB3E1Factor τ * rosserPrimeDensity L := by
  rcases w0_large_cutoff_estimates hw₀ with ⟨hw₀_ge, hw₀5, _, _⟩
  have hm0 := (rosserErrAtDepth_B3_m0_and_topCap hw₀).1
  have hnil_of_le : ∀ {z' : ℕ}, z' ≤ w₀ → rosserPrimeList w₀ z' = [] := by
    intro z' hz'; unfold rosserPrimeList; rw [Finset.Ioc_eq_empty (by omega), Finset.filter_empty]; simp
  have hV_nn_all : ∀ z' : ℕ, 0 ≤ rosserPrimeDensity (rosserPrimeList w₀ z') := by
    intro z'; by_cases h : z' ≤ w₀
    · rw [hnil_of_le h]; simp [rosserPrimeDensity]
    · exact le_of_lt (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (by omega)).2.2
  have hpow_vanish : ∀ (m : ℕ) (b : Bool) (z' D' : ℕ), z' ^ (m + 3) ≤ D' →
      rosserErrAtDepth m b 3 D' 1 (rosserPrimeList w₀ z') = 0 := by
    intro m b z' D' hpow
    refine rosserErrAtDepth_structural_laws.2.2.2.2 (by omega : 1 ≤ 3) m b D' _ ?_ ?_
    · exact fun p hp => (rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.1 p hp |>.2.2.one_le
    · exact fun p hp => le_trans (Nat.pow_le_pow_left
        ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.1 p hp).2.1 _) hpow
  have hm1 : ∀ (z' D' : ℕ), 2 ≤ D' → z' ^ (2 : ℕ) ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      (z' ^ (4 : ℕ) ≤ D' → rosserErrAtDepth 1 false 3 D' 1 L = 0) ∧
      rosserErrAtDepth 1 false 3 D' 1 L ≤ chenB3E1Factor τ * rosserPrimeDensity L := by
    intro z' D' hD2 hz2
    have hLD_pos : 0 < Real.log (D' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D'))
    have he1_nn : ∀ x : ℝ, x ≤ 1 / 2 → 0 ≤ chenB3E1Factor x := by
      intro x hx; unfold chenB3E1Factor
      split_ifs with hle
      · exact le_rfl
      · push_neg at hle
        have : 0 < 1 - x := by linarith
        have : 0 < 2 * x + 1 := by linarith
        have : 0 < 5 - 2 * x := by linarith
        positivity
    have hτ_le_half : Real.log (z' : ℝ) / Real.log (D' : ℝ) ≤ 1 / 2 := by
      rcases eq_or_lt_of_le (Nat.zero_le z') with rfl | hz_pos
      · simp
      · rw [div_le_iff₀ hLD_pos]
        have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hz2 : ((z' ^ (2 : ℕ) : ℕ) : ℝ) ≤ (D' : ℝ))
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1; linarith
    by_cases hwz : z' ≤ w₀
    · rw [hnil_of_le hwz]
      exact ⟨fun _ => by simp [rosserErrAtDepth],
        by simp only [rosserErrAtDepth, rosserPrimeDensity, mul_one]; exact he1_nn _ hτ_le_half⟩
    · push_neg at hwz
      by_cases hz4 : z' ^ (4 : ℕ) ≤ D'
      · exact ⟨fun _ => hpow_vanish 1 false z' D' hz4,
          by rw [hpow_vanish 1 false z' D' hz4]; exact mul_nonneg (he1_nn _ hτ_le_half) (hV_nn_all z')⟩
      · push_neg at hz4
        obtain ⟨V, hV_eq⟩ : ∃ V : ℝ, V = rosserPrimeDensity (rosserPrimeList w₀ z') := ⟨_, rfl⟩
        have hV_pos : 0 < V := by rw [hV_eq]; exact (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (le_of_lt hwz)).2.2
        obtain ⟨τ, hτ_eq⟩ : ∃ τ : ℝ, τ = Real.log (z' : ℝ) / Real.log (D' : ℝ) := ⟨_, rfl⟩
        have hτ_gt_q : (1 / 4 : ℝ) < τ := by
          rw [hτ_eq, lt_div_iff₀ hLD_pos]
          have h1 := Real.log_lt_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hz4 : (D' : ℝ) < ((z' ^ (4 : ℕ) : ℕ) : ℝ))
          rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1; linarith
        have hτ_half : τ ≤ 1 / 2 := by rwa [← hτ_eq] at hτ_le_half
        let err₁ : ℕ → ℝ := fun q => rosserErrAtDepth 0 true 3 (D' / q) 1 (rosserPrimeList w₀ (q - 1))
        rcases rosser_cutoff_unroll (k := 4) (by omega) hD2 hz4 hwz err₁
          (fun q hqw hqz hqm1 => (hm0 (q - 1) (D' / q)
            (div_log_ratio_shift_le hw₀ hqw (le_trans (Nat.pow_le_pow_left hqz 2) hz2)).2.1).1 hqm1)
          with ⟨ha_le_z, hsum_cut, ha1_lo⟩
        let a := max w₀ (natRootFloor 4 D')
        let c₁ : ℝ := 3000002 / 1000000
        let P₁ : ℝ → ℝ := fun u => c₁ / (u * (1 - u)) - 1 / u ^ (2 : ℕ)
        let Q₁' : ℝ → ℝ := fun u => c₁ * (Real.log u - Real.log (1 - u)) + 1 / u
        have hLD_ge : (200000000 : ℝ) ≤ Real.log (D' : ℝ) :=
          le_trans (by norm_num) (div_log_ratio_shift_le hw₀ hwz hz2).2.2.2.1
        have herr₁_nn : ∀ q ∈ (Finset.Ioc a z').filter Nat.Prime, 0 ≤ err₁ q := fun q _ =>
          rosserErrAtDepth_structural_laws.2.2.1 0 true 3 (D' / q) _ 1 fun p hp =>
            le_trans (by omega : 3 ≤ w₀) (le_of_lt ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ (q - 1) 3 (D' / q)).2.2.1 p hp).1)
        have hP₁_nn : ∀ u ∈ Set.Icc (1 / 4 : ℝ) τ, 0 ≤ P₁ u := by
          intro u hu; dsimp [P₁, c₁]
          have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
          have h1u_pos : 0 < 1 - u := by linarith [hu.2, hτ_half]
          rw [sub_nonneg, div_le_div_iff₀ (pow_pos hu_pos 2) (mul_pos hu_pos h1u_pos)]
          nlinarith only [hu.1, hu.2, hτ_half]
        have herr₁_pt : ∀ q : ℕ, w₀ < q → q ≤ z' →
            err₁ q ≤ 3 * rosserPrimeDensity (rosserPrimeList w₀ (q - 1)) ∧
            ((1 / 4 : ℝ) ≤ Real.log (q : ℝ) / Real.log (D' : ℝ) →
              err₁ q ≤ ((Real.log (q : ℝ) / Real.log (D' : ℝ)) ^ (2 : ℕ) *
                P₁ (Real.log (q : ℝ) / Real.log (D' : ℝ))) *
                rosserPrimeDensity (rosserPrimeList w₀ (q - 1))) := by
          intro q hqw hqz
          have hq2 : q ^ (2 : ℕ) ≤ D' := le_trans (Nat.pow_le_pow_left hqz 2) hz2
          rcases div_log_ratio_shift_le hw₀ hqw hq2 with
            ⟨_, hdiv2, _, _, hu_pos, hu_half, _, hτq_mul, _⟩
          have hVq_nn := hV_nn_all (q - 1)
          have hu_le_τ : Real.log (q : ℝ) / Real.log (D' : ℝ) ≤ τ := by
            rw [hτ_eq]
            exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hqz)) (le_of_lt hLD_pos)
          by_cases hqm1_w : q - 1 ≤ w₀
          · have h0 : err₁ q = 0 := by dsimp [err₁]; rw [hnil_of_le hqm1_w]; simp [rosserErrAtDepth]
            rw [h0]
            exact ⟨mul_nonneg (by norm_num) hVq_nn, fun huq =>
              mul_nonneg (mul_nonneg (sq_nonneg _) (hP₁_nn _ ⟨huq, hu_le_τ⟩)) hVq_nn⟩
          · push_neg at hqm1_w
            by_cases hqm1_3 : (q - 1) ^ (3 : ℕ) ≤ D' / q
            · have h0 : err₁ q = 0 := (hm0 (q - 1) (D' / q) hdiv2).1 hqm1_3
              rw [h0]
              exact ⟨mul_nonneg (by norm_num) hVq_nn, fun huq =>
                mul_nonneg (mul_nonneg (sq_nonneg _) (hP₁_nn _ ⟨huq, hu_le_τ⟩)) hVq_nn⟩
            · push_neg at hqm1_3
              have h0_hi := (hm0 (q - 1) (D' / q) hdiv2).2.2 hqm1_3 hqm1_w
              let u := Real.log (q : ℝ) / Real.log (D' : ℝ)
              have hu1_pos : 0 < 1 - u := by dsimp [u]; linarith [hu_half]
              have hw_le1 : u / (1 - u) ≤ 1 := (div_le_one hu1_pos).mpr (by dsimp [u]; linarith [hu_half])
              have hcoef1 : (3000001 / 1000000 : ℝ) * (Real.log ((q - 1 : ℕ) : ℝ) / Real.log ((D' / q : ℕ) : ℝ)) - 1 ≤ 3 := by
                have := le_trans hτq_mul (mul_le_mul_of_nonneg_left hw_le1 (by norm_num))
                linarith only [this]
              have hcoef2 : (3000001 / 1000000 : ℝ) * (Real.log ((q - 1 : ℕ) : ℝ) / Real.log ((D' / q : ℕ) : ℝ)) - 1 ≤
                  u ^ (2 : ℕ) * P₁ u := by
                have h1 : (3000001 / 1000000 : ℝ) * (Real.log ((q - 1 : ℕ) : ℝ) / Real.log ((D' / q : ℕ) : ℝ)) ≤
                    c₁ * (u / (1 - u)) := by
                  dsimp [c₁]
                  have hw_nn : 0 ≤ u / (1 - u) := div_nonneg (le_of_lt hu_pos) (le_of_lt hu1_pos)
                  nlinarith only [hτq_mul, hw_nn]
                have hid : c₁ * (u / (1 - u)) - 1 = u ^ (2 : ℕ) * P₁ u := by
                  dsimp [P₁]
                  have : u ≠ 0 := ne_of_gt hu_pos
                  have : 1 - u ≠ 0 := ne_of_gt hu1_pos
                  field_simp
                linarith only [h1, hid]
              exact ⟨le_trans h0_hi (mul_le_mul_of_nonneg_right hcoef1 hVq_nn),
                fun _ => le_trans h0_hi (mul_le_mul_of_nonneg_right hcoef2 hVq_nn)⟩
        have hQ₁_der : ∀ u ∈ Set.Icc (1 / 4 : ℝ) τ, HasDerivAt Q₁' (P₁ u) u := by
          intro u hu
          have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
          have hu1 : u < 1 := by linarith [hu.2, hτ_half]
          have hd_log := hasDerivAt_const_mul_log_ratio (c := c₁) hu0 hu1
          have hd_inv : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / u ^ (2 : ℕ))) u := by
            simpa only [one_div] using hasDerivAt_inv (ne_of_gt hu0)
          simpa only [P₁, sub_eq_add_neg] using hd_log.add hd_inv
        have hP₁_mono : MonotoneOn P₁ (Set.Icc (1 / 4 : ℝ) τ) := by
          let P₁' : ℝ → ℝ := fun u => (2 * (1 - u) ^ (2 : ℕ) - c₁ * u * (1 - 2 * u)) / (u ^ (3 : ℕ) * (1 - u) ^ (2 : ℕ))
          refine monotoneOn_of_deriv_nonneg_Icc (f' := P₁') (fun u hu => ?_) (fun u hu => ?_)
          · have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
            have hu1 : 0 < 1 - u := by linarith [hu.2, hτ_half]
            have hd_prod : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * u) u := by
              have h1 := hasDerivAt_id' u
              have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
                convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1; ring
              convert h1.mul h2 using 1; ring
            have hd_a := (hasDerivAt_const u c₁).div hd_prod (ne_of_gt (mul_pos hu0 hu1))
            have hd_b := (hasDerivAt_const u (1 : ℝ)).div ((hasDerivAt_id' u).pow 2) (ne_of_gt (pow_pos hu0 2))
            convert hd_a.sub hd_b using 1
            dsimp [P₁']
            have : u ≠ 0 := ne_of_gt hu0
            have : 1 - u ≠ 0 := ne_of_gt hu1
            field_simp; ring
          · dsimp [P₁', c₁]
            have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
            have hu1 : 0 < 1 - u := by linarith [hu.2, hτ_half]
            refine div_nonneg ?_ (by positivity)
            nlinarith only [hu.1, hu.2, hτ_half]
        have hpeel := (rosser_uSpace_stieltjes_peel_step hw₀ (le_max_left _ _) (le_refl z') hwz hLD_ge
          (u_lo := 1 / 4) (u_hi := τ) (M_err := 3) (by norm_num) (le_of_lt hτ_gt_q) (by norm_num)
          (ha1_lo z') (fun _ => by rw [hτ_eq]) err₁ P₁ Q₁' herr₁_nn
          (fun hab1 _ => by
            have := (herr₁_pt (a + 1) (lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self a)) hab1).1
            simpa only [Nat.add_sub_cancel] using this)
          (fun q hq => (herr₁_pt q (lt_trans (lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self a))
            (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2).2
            (le_trans (ha1_lo z' (le_trans (le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1)
              (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2))
              (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega))
                (by exact_mod_cast (le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1))) (le_of_lt hLD_pos))))
          hP₁_nn hQ₁_der).1 hP₁_mono
        rw [← hτ_eq, ← hV_eq] at hpeel
        have hQ_eval : Q₁' τ - Q₁' (1 / 4) ≤ c₁ * logRat3 (3 * τ / (1 - τ)) + 1 / τ - 4 := by
          dsimp [Q₁']
          have hlog_eq : Real.log τ - Real.log (1 - τ) - (Real.log (1 / 4 : ℝ) - Real.log (1 - 1 / 4 : ℝ)) =
              Real.log (3 * τ / (1 - τ)) := by
            have h1 : (1 - 1 / 4 : ℝ) = 3 / 4 := by norm_num
            have hd1 : τ / (1 - τ) ≠ 0 := ne_of_gt (div_pos (by linarith) (by linarith))
            have hd2 : ((1 / 4 : ℝ) / (3 / 4 : ℝ)) ≠ 0 := by norm_num
            rw [h1, ← Real.log_div (by linarith) (by linarith), ← Real.log_div (by norm_num) (by norm_num),
              ← Real.log_div hd1 hd2]
            congr 1; field_simp
          have hlr := log_le_logRat3.2.1 (show (1 : ℝ) ≤ 3 * τ / (1 - τ) by
            rw [one_le_div (by linarith)]; linarith)
          have h1 : (1 : ℝ) / (1 / 4 : ℝ) = 4 := by norm_num
          have hm : c₁ * (Real.log τ - Real.log (1 - τ) - (Real.log (1 / 4 : ℝ) - Real.log (1 - 1 / 4 : ℝ))) ≤
              c₁ * logRat3 (3 * τ / (1 - τ)) := by
            rw [hlog_eq]; exact mul_le_mul_of_nonneg_left hlr (by dsimp [c₁]; norm_num)
          linarith only [hm, h1]
        have hlr3 : logRat3 (3 * τ / (1 - τ)) ≤ 6 / 5 := by
          have hle3 : 3 * τ / (1 - τ) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
          refine le_trans (log_le_logRat3.2.2.1 (div_pos (by linarith) (by linarith)) hle3) ?_
          unfold logRat3; norm_num
        have hlr_nn : 0 ≤ logRat3 (3 * τ / (1 - τ)) :=
          le_trans (Real.log_nonneg (by rw [one_le_div (by linarith)]; linarith))
            (log_le_logRat3.2.1 (by rw [one_le_div (by linarith)]; linarith))
        have hPτ_le : P₁ τ ≤ 13 := by
          dsimp [P₁, c₁]
          have hprod : (3 / 16 : ℝ) ≤ τ * (1 - τ) := by nlinarith only [hτ_gt_q, hτ_half]
          have h1 : (3000002 / 1000000 : ℝ) / (τ * (1 - τ)) ≤ (3000002 / 1000000 : ℝ) / (3 / 16 : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hprod
          have h2 : (1 / 2 : ℝ) ^ (2 : ℕ) ≥ τ ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith) hτ_half 2
          have h3 : 4 ≤ 1 / τ ^ (2 : ℕ) := by
            rw [le_div_iff₀ (pow_pos (by linarith) 2)]; nlinarith only [h2]
          norm_num at h1
          linarith only [h1, h3]
        have hPτ_nn : 0 ≤ P₁ τ := hP₁_nn τ ⟨le_of_lt hτ_gt_q, le_rfl⟩
        have hQ_diff_nn : 0 ≤ Q₁' τ - Q₁' (1 / 4) := by
          have hm := monotoneOn_of_deriv_nonneg_Icc hQ₁_der (fun u hu => hP₁_nn u hu)
          exact sub_nonneg.mpr (hm ⟨le_rfl, le_of_lt hτ_gt_q⟩ ⟨le_of_lt hτ_gt_q, le_rfl⟩ (le_of_lt hτ_gt_q))
        have hτ_mul_eval :
            τ * ((1 + 1 / 2000000) * (Q₁' τ - Q₁' (1 / 4)) + (1 / 5000000) * (P₁ τ + 3)) ≤
              chenB3E1Factor τ := by
          unfold chenB3E1Factor
          rw [if_neg (not_le.mpr hτ_gt_q), ← logRat3_lipschitz_and_identities.2.2.2 (by linarith) (by linarith)]
          have hmul_τ : τ * (c₁ * logRat3 (3 * τ / (1 - τ)) + 1 / τ - 4) =
              c₁ * τ * logRat3 (3 * τ / (1 - τ)) + 1 - 4 * τ := by
            have : τ ≠ 0 := by linarith
            field_simp
          have h1 := mul_le_mul_of_nonneg_left hQ_eval (show (0 : ℝ) ≤ τ * (1 + 1 / 2000000) by linarith)
          have hrew : τ * (1 + 1 / 2000000) * (Q₁' τ - Q₁' (1 / 4)) =
              τ * ((1 + 1 / 2000000) * (Q₁' τ - Q₁' (1 / 4))) := by ring
          have hrew2 : τ * (1 + 1 / 2000000) * (c₁ * logRat3 (3 * τ / (1 - τ)) + 1 / τ - 4) =
              (1 + 1 / 2000000) * (c₁ * τ * logRat3 (3 * τ / (1 - τ)) + 1 - 4 * τ) := by
            calc τ * (1 + 1 / 2000000) * (c₁ * logRat3 (3 * τ / (1 - τ)) + 1 / τ - 4)
                = (1 + 1 / 2000000) * (τ * (c₁ * logRat3 (3 * τ / (1 - τ)) + 1 / τ - 4)) := by ring
              _ = (1 + 1 / 2000000) * (c₁ * τ * logRat3 (3 * τ / (1 - τ)) + 1 - 4 * τ) := by rw [hmul_τ]
          rw [hrew, hrew2] at h1
          dsimp [c₁] at h1
          obtain ⟨L_τ, hLτ⟩ : ∃ L_τ : ℝ, L_τ = logRat3 (3 * τ / (1 - τ)) := ⟨_, rfl⟩
          rw [← hLτ] at h1 hlr3 hlr_nn ⊢
          nlinarith only [h1, hlr3, hlr_nn, hPτ_le, hPτ_nn, hτ_gt_q, hτ_half]
        refine ⟨fun h => absurd h (not_le_of_gt hz4), ?_⟩
        rw [(rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.2.2.1 0, hsum_cut, ← hτ_eq, ← hV_eq]
        exact le_trans hpeel (mul_le_mul_of_nonneg_right hτ_mul_eval (le_of_lt hV_pos))
  exact hm1

private lemma rosserErrAtDepth_B3_m2_only
    {w₀ : ℕ} (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ)) :
    ∀ (z' D' : ℕ), 2 ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      (z' ^ (5 : ℕ) ≤ D' → rosserErrAtDepth 2 true 3 D' 1 L = 0) ∧
      rosserErrAtDepth 2 true 3 D' 1 L ≤ chenB3E2Factor τ * rosserPrimeDensity L := by
  rcases w0_large_cutoff_estimates hw₀ with ⟨hw₀_ge, hw₀5, _, _⟩
  have htop_red := (rosserErrAtDepth_B3_m0_and_topCap hw₀).2
  have hm1 := rosserErrAtDepth_B3_m1_only hw₀
  have hnil_of_le : ∀ {z' : ℕ}, z' ≤ w₀ → rosserPrimeList w₀ z' = [] := by
    intro z' hz'; unfold rosserPrimeList; rw [Finset.Ioc_eq_empty (by omega), Finset.filter_empty]; simp
  have hV_nn_all : ∀ z' : ℕ, 0 ≤ rosserPrimeDensity (rosserPrimeList w₀ z') := by
    intro z'; by_cases h : z' ≤ w₀
    · rw [hnil_of_le h]; simp [rosserPrimeDensity]
    · exact le_of_lt (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (by omega)).2.2
  have hpow_vanish : ∀ (m : ℕ) (b : Bool) (z' D' : ℕ), z' ^ (m + 3) ≤ D' →
      rosserErrAtDepth m b 3 D' 1 (rosserPrimeList w₀ z') = 0 := by
    intro m b z' D' hpow
    refine rosserErrAtDepth_structural_laws.2.2.2.2 (by omega : 1 ≤ 3) m b D' _ ?_ ?_
    · exact fun p hp => (rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.1 p hp |>.2.2.one_le
    · exact fun p hp => le_trans (Nat.pow_le_pow_left
        ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.1 p hp).2.1 _) hpow
  -- Part 3: m = 2 (true)
  have hm2 : ∀ (z' D' : ℕ), 2 ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      (z' ^ (5 : ℕ) ≤ D' → rosserErrAtDepth 2 true 3 D' 1 L = 0) ∧
      rosserErrAtDepth 2 true 3 D' 1 L ≤ chenB3E2Factor τ * rosserPrimeDensity L := by
    -- First prove on top-capped `z_c` satisfying `z_c ^ 3 ≤ D'`!
    have hm2_cap : ∀ (z_c D' : ℕ), 2 ≤ D' → z_c ^ (3 : ℕ) ≤ D' →
        let t_c := Real.log (z_c : ℝ) / Real.log (D' : ℝ)
        rosserErrAtDepth 2 true 3 D' 1 (rosserPrimeList w₀ z_c) ≤
          (if t_c ≤ 1 / 5 then 0
           else min (104 / 1000) ((362 / 1000) * (5 * t_c - 1) ^ (3 : ℕ) + 1 / 20000)) *
            rosserPrimeDensity (rosserPrimeList w₀ z_c) := by
      intro z_c D' hD2 hzc3
      have hLD_pos : 0 < Real.log (D' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D'))
      have htc_le_third : Real.log (z_c : ℝ) / Real.log (D' : ℝ) ≤ 1 / 3 := by
        rcases eq_or_lt_of_le (Nat.zero_le z_c) with rfl | hpos
        · simp
        · rw [div_le_iff₀ hLD_pos]
          have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hzc3 : ((z_c ^ (3 : ℕ) : ℕ) : ℝ) ≤ (D' : ℝ))
          rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1; linarith
      have hfac_nn : ∀ x : ℝ, 0 ≤ (if x ≤ 1 / 5 then (0 : ℝ) else min (104 / 1000) ((362 / 1000) * (5 * x - 1) ^ (3 : ℕ) + 1 / 20000)) := by
        intro x; split_ifs with h
        · exact le_rfl
        · have : 0 ≤ 5 * x - 1 := by linarith
          positivity
      by_cases hwz : z_c ≤ w₀
      · rw [hnil_of_le hwz]; simp only [rosserErrAtDepth, rosserPrimeDensity, mul_one]; exact hfac_nn _
      · push_neg at hwz
        by_cases hz5 : z_c ^ (5 : ℕ) ≤ D'
        · rw [hpow_vanish 2 true z_c D' hz5]; exact mul_nonneg (hfac_nn _) (hV_nn_all z_c)
        · push_neg at hz5
          obtain ⟨V_c, hVc_eq⟩ : ∃ V_c : ℝ, V_c = rosserPrimeDensity (rosserPrimeList w₀ z_c) := ⟨_, rfl⟩
          have hVc_pos : 0 < V_c := by rw [hVc_eq]; exact (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (le_of_lt hwz)).2.2
          obtain ⟨t_c, htc_eq⟩ : ∃ t_c : ℝ, t_c = Real.log (z_c : ℝ) / Real.log (D' : ℝ) := ⟨_, rfl⟩
          have htc_gt : (1 / 5 : ℝ) < t_c := by
            rw [htc_eq, lt_div_iff₀ hLD_pos]
            have h1 := Real.log_lt_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hz5 : (D' : ℝ) < ((z_c ^ (5 : ℕ) : ℕ) : ℝ))
            rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1; linarith
          have htc_third : t_c ≤ 1 / 3 := by rwa [← htc_eq] at htc_le_third
          have hzc2 : z_c ^ (2 : ℕ) ≤ D' :=
            le_trans (Nat.pow_le_pow_right (by omega : 1 ≤ z_c) (by omega : 2 ≤ 3)) hzc3
          let err₂ : ℕ → ℝ := fun q => rosserErrAtDepth 1 false 3 (D' / q) 1 (rosserPrimeList w₀ (q - 1))
          rcases rosser_cutoff_unroll (k := 5) (by omega) hD2 hz5 hwz err₂
            (fun q hqw hqz hqm1 => by
              have hq2 := le_trans (Nat.pow_le_pow_left hqz 2) hzc2
              have hdiv2 := (div_log_ratio_shift_le hw₀ hqw hq2).2.1
              have hqm1_2 : (q - 1) ^ (2 : ℕ) ≤ D' / q := by
                rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
                calc (q - 1) ^ (2 : ℕ) * q ≤ q ^ (2 : ℕ) * q :=
                      Nat.mul_le_mul_right q (Nat.pow_le_pow_left (Nat.sub_le q 1) 2)
                  _ = q ^ (3 : ℕ) := by ring
                  _ ≤ D' := le_trans (Nat.pow_le_pow_left hqz 3) hzc3
              exact (hm1 (q - 1) (D' / q) hdiv2 hqm1_2).1 hqm1)
            with ⟨ha_le_z, hsum_cut, ha1_lo⟩
          let a := max w₀ (natRootFloor 5 D')
          let P₂ : ℝ → ℝ := fun u => (5 * u - 1) ^ (2 : ℕ) * (27 - 34 * (5 * u - 1) + 21 * (5 * u - 1) ^ (2 : ℕ)) + 1 / 2000
          let Q₂ : ℝ → ℝ := fun u =>
            (1 / 5 : ℝ) * (9 * (5 * u - 1) ^ (3 : ℕ) - (17 / 2 : ℝ) * (5 * u - 1) ^ (4 : ℕ) + (21 / 5 : ℝ) * (5 * u - 1) ^ (5 : ℕ)) +
              (1 / 2000 : ℝ) * (u - 1 / 5)
          have hLD_ge : (200000000 : ℝ) ≤ Real.log (D' : ℝ) :=
            le_trans (by norm_num) (div_log_ratio_shift_le hw₀ hwz hzc2).2.2.2.1
          have herr₂_nn : ∀ q ∈ (Finset.Ioc a z_c).filter Nat.Prime, 0 ≤ err₂ q := fun q _ =>
            rosserErrAtDepth_structural_laws.2.2.1 1 false 3 (D' / q) _ 1 fun p hp =>
              le_trans (by omega : 3 ≤ w₀) (le_of_lt ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ (q - 1) 3 (D' / q)).2.2.1 p hp).1)
          have hP₂_nn : ∀ u ∈ Set.Icc (1 / 5 : ℝ) t_c, 0 ≤ P₂ u := by
            intro u _; dsimp [P₂]
            have : 0 < 27 - 34 * (5 * u - 1) + 21 * (5 * u - 1) ^ (2 : ℕ) := by
              nlinarith only [sq_nonneg (21 * (5 * u - 1) - 17)]
            positivity
          have herr₂_pt : ∀ q : ℕ, w₀ < q → q ≤ z_c →
              err₂ q ≤ 3 * rosserPrimeDensity (rosserPrimeList w₀ (q - 1)) ∧
              ((1 / 5 : ℝ) ≤ Real.log (q : ℝ) / Real.log (D' : ℝ) →
                err₂ q ≤ ((Real.log (q : ℝ) / Real.log (D' : ℝ)) ^ (2 : ℕ) *
                  P₂ (Real.log (q : ℝ) / Real.log (D' : ℝ))) *
                  rosserPrimeDensity (rosserPrimeList w₀ (q - 1))) := by
            intro q hqw hqz
            have hq3 : q ^ (3 : ℕ) ≤ D' := le_trans (Nat.pow_le_pow_left hqz 3) hzc3
            have hq2 : q ^ (2 : ℕ) ≤ D' := le_trans (Nat.pow_le_pow_left hqz 2) hzc2
            rcases div_log_ratio_shift_le hw₀ hqw hq2 with ⟨_, hdiv2, _, _, _, _, _, _, hτq_add⟩
            have hqm1_2 : (q - 1) ^ (2 : ℕ) ≤ D' / q := by
              rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
              calc (q - 1) ^ (2 : ℕ) * q ≤ q ^ (2 : ℕ) * q :=
                    Nat.mul_le_mul_right q (Nat.pow_le_pow_left (Nat.sub_le q 1) 2)
                _ = q ^ (3 : ℕ) := by ring
                _ ≤ D' := hq3
            have h1_hi := (hm1 (q - 1) (D' / q) hdiv2 hqm1_2).2
            have hu_le_tc : Real.log (q : ℝ) / Real.log (D' : ℝ) ≤ t_c := by
              rw [htc_eq]
              exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hqz)) (le_of_lt hLD_pos)
            have hu_third : Real.log (q : ℝ) / Real.log (D' : ℝ) ≤ 1 / 3 := le_trans hu_le_tc htc_third
            have he1_le3 : chenB3E1Factor (Real.log ((q - 1 : ℕ) : ℝ) / Real.log ((D' / q : ℕ) : ℝ)) ≤ 3 := by
              have hτq_le : Real.log ((q - 1 : ℕ) : ℝ) / Real.log ((D' / q : ℕ) : ℝ) ≤ 3 / 5 := by
                have hw_half : (Real.log (q : ℝ) / Real.log (D' : ℝ)) / (1 - Real.log (q : ℝ) / Real.log (D' : ℝ)) ≤ 1 / 2 := by
                  rw [div_le_iff₀ (by linarith)]; linarith
                linarith only [hτq_add, hw_half]
              unfold chenB3E1Factor
              split_ifs with hle
              · norm_num
              · push_neg at hle
                have hden : (6 * (2 / 5 : ℝ) * (3 / 2 : ℝ)) ≤
                    6 * (1 - Real.log ((q - 1 : ℕ) : ℝ) / Real.log ((D' / q : ℕ) : ℝ)) *
                      (2 * (Real.log ((q - 1 : ℕ) : ℝ) / Real.log ((D' / q : ℕ) : ℝ)) + 1) := by
                  nlinarith only [hle, hτq_le]
                have hnum : (4 * (Real.log ((q - 1 : ℕ) : ℝ) / Real.log ((D' / q : ℕ) : ℝ)) - 1) ^ (2 : ℕ) *
                    (5 - 2 * (Real.log ((q - 1 : ℕ) : ℝ) / Real.log ((D' / q : ℕ) : ℝ))) ≤ (7 / 5 : ℝ) ^ (2 : ℕ) * (9 / 2) := by
                  have h1 : (4 * (Real.log ((q - 1 : ℕ) : ℝ) / Real.log ((D' / q : ℕ) : ℝ)) - 1) ^ (2 : ℕ) ≤ (7 / 5 : ℝ) ^ (2 : ℕ) :=
                    pow_le_pow_left₀ (by linarith) (by linarith) 2
                  nlinarith only [h1, hle, hτq_le]
                have hq_div := div_le_div₀ (by norm_num) hnum (by norm_num) hden
                norm_num at hq_div
                linarith only [hq_div]
            exact ⟨le_trans h1_hi (mul_le_mul_of_nonneg_right he1_le3 (hV_nn_all (q - 1))),
              fun hu1 => le_trans h1_hi (mul_le_mul_of_nonneg_right
                (chenB3E1Factor_shift_le_poly hu1 hu_third hτq_add) (hV_nn_all (q - 1)))⟩
          have hQ₂_der : ∀ u ∈ Set.Icc (1 / 5 : ℝ) t_c, HasDerivAt Q₂ (P₂ u) u := by
            intro u _
            dsimp [Q₂, P₂]
            have hs : HasDerivAt (fun x : ℝ => 5 * x - 1) 5 u := by
              convert ((hasDerivAt_id' u).const_mul 5).sub_const 1 using 1; ring
            have hp3 := (hs.pow 3).const_mul (9 : ℝ)
            have hp4 := (hs.pow 4).const_mul (17 / 2 : ℝ)
            have hp5 := (hs.pow 5).const_mul (21 / 5 : ℝ)
            have hlin : HasDerivAt (fun x : ℝ => (1 / 2000 : ℝ) * (x - 1 / 5)) (1 / 2000) u := by
              convert ((hasDerivAt_id' u).sub_const (1 / 5 : ℝ)).const_mul (1 / 2000 : ℝ) using 1; ring
            convert (((hp3.sub hp4).add hp5).const_mul (1 / 5 : ℝ)).add hlin using 1; ring
          have hP₂_mono : MonotoneOn P₂ (Set.Icc (1 / 5 : ℝ) t_c) := by
            let P₂' : ℝ → ℝ := fun u => 5 * (5 * u - 1) * (54 - 102 * (5 * u - 1) + 84 * (5 * u - 1) ^ (2 : ℕ))
            refine monotoneOn_of_deriv_nonneg_Icc (f' := P₂') (fun u _ => ?_) (fun u hu => ?_)
            · have hs : HasDerivAt (fun x : ℝ => 5 * x - 1) 5 u := by
                convert ((hasDerivAt_id' u).const_mul 5).sub_const 1 using 1; ring
              have h1 := (hs.pow 2).const_mul (27 : ℝ)
              have h2 := (hs.pow 3).const_mul (34 : ℝ)
              have h3 := (hs.pow 4).const_mul (21 : ℝ)
              have hexp : P₂ = fun x => 27 * (5 * x - 1) ^ (2 : ℕ) - 34 * (5 * x - 1) ^ (3 : ℕ) +
                  21 * (5 * x - 1) ^ (4 : ℕ) + 1 / 2000 := by ext x; dsimp [P₂]; ring
              rw [hexp]; dsimp only [P₂']
              convert (((h1.sub h2).add h3).add_const (1 / 2000 : ℝ)) using 1; ring
            · dsimp [P₂']
              have : 0 ≤ 5 * u - 1 := by linarith [hu.1]
              have : 0 < 54 - 102 * (5 * u - 1) + 84 * (5 * u - 1) ^ (2 : ℕ) := by
                nlinarith only [sq_nonneg (84 * (5 * u - 1) - 51)]
              positivity
          have hpeel := (rosser_uSpace_stieltjes_peel_step hw₀ (le_max_left _ _) (le_refl z_c) hwz hLD_ge
            (u_lo := 1 / 5) (u_hi := t_c) (M_err := 3) (by norm_num) (le_of_lt htc_gt) (by norm_num)
            (ha1_lo z_c) (fun _ => by rw [htc_eq]) err₂ P₂ Q₂ herr₂_nn
            (fun hab1 _ => by
              have := (herr₂_pt (a + 1) (lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self a)) hab1).1
              simpa only [Nat.add_sub_cancel] using this)
            (fun q hq => (herr₂_pt q (lt_trans (lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self a))
              (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2).2
              (le_trans (ha1_lo z_c (le_trans (le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1)
                (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2))
                (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega))
                  (by exact_mod_cast (le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1))) (le_of_lt hLD_pos))))
            hP₂_nn hQ₂_der).1 hP₂_mono
          rw [← htc_eq, ← hVc_eq] at hpeel
          have hQ₂_0 : Q₂ (1 / 5) = 0 := by dsimp [Q₂]; norm_num
          rw [hQ₂_0, sub_zero] at hpeel
          have hS : 0 ≤ 5 * t_c - 1 ∧ 5 * t_c - 1 ≤ 2 / 3 := ⟨by linarith, by linarith⟩
          have hS2 : (5 * t_c - 1) ^ (2 : ℕ) ≤ 4 / 9 := by nlinarith only [hS.1, hS.2]
          have hP₂_le : P₂ t_c ≤ 13 := by
            dsimp [P₂]
            have hS2_nn : 0 ≤ (5 * t_c - 1) ^ (2 : ℕ) := sq_nonneg _
            nlinarith only [hS.1, hS.2, hS2, hS2_nn]
          have hQ₂_le : Q₂ t_c ≤ 1 := by
            dsimp [Q₂]
            have hS3 : (5 * t_c - 1) ^ (3 : ℕ) ≤ 1 := pow_le_one₀ hS.1 (by linarith)
            have hS4 : 0 ≤ (5 * t_c - 1) ^ (4 : ℕ) := pow_nonneg hS.1 4
            have hS5 : (5 * t_c - 1) ^ (5 : ℕ) ≤ 1 := pow_le_one₀ hS.1 (by linarith)
            nlinarith only [hS3, hS4, hS5, htc_gt, htc_third]
          have hQ₂_nn : 0 ≤ Q₂ t_c := by
            rw [← hQ₂_0]
            exact (monotoneOn_of_deriv_nonneg_Icc hQ₂_der (fun u hu => hP₂_nn u hu))
              ⟨le_rfl, le_of_lt htc_gt⟩ ⟨le_of_lt htc_gt, le_rfl⟩ (le_of_lt htc_gt)
          have henv := chenB3_poly_e2_env t_c (le_of_lt htc_gt) htc_third
          have hcomb :
              t_c * ((1 + 1 / 2000000) * Q₂ t_c + (1 / 5000000) * (P₂ t_c + 3)) ≤
                if t_c ≤ 1 / 5 then 0
                else min (104 / 1000) ((362 / 1000) * (5 * t_c - 1) ^ (3 : ℕ) + 1 / 20000) := by
            rw [if_neg (not_le.mpr htc_gt)]
            have h1 : t_c * ((1 + 1 / 2000000) * Q₂ t_c + (1 / 5000000) * (P₂ t_c + 3)) ≤
                t_c * Q₂ t_c + 1 / 100000 := by
              have : 0 ≤ P₂ t_c := hP₂_nn t_c ⟨le_of_lt htc_gt, le_rfl⟩
              nlinarith only [hP₂_le, this, hQ₂_le, hQ₂_nn, htc_gt, htc_third]
            exact le_trans h1 henv
          rw [(rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z_c 3 D').2.2.2.2.2 hzc3 1, hsum_cut, ← htc_eq, ← hVc_eq]
          exact le_trans hpeel (mul_le_mul_of_nonneg_right hcomb (le_of_lt hVc_pos))
    -- Lift from `z_cap = min z' (natRootFloor 3 D')` to arbitrary `z'`!
    intro z' D' hD2
    refine ⟨hpow_vanish 2 true z' D', ?_⟩
    rcases htop_red 2 (by omega) z' D' hD2 with ⟨heq_cap, hcap3, hVcap_le⟩
    let z_cap := min z' (natRootFloor 3 D')
    have hcap_bound := hm2_cap z_cap D' hD2 hcap3
    dsimp only at hcap_bound
    have hLD_pos : 0 < Real.log (D' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D'))
    let t_c := Real.log (z_cap : ℝ) / Real.log (D' : ℝ)
    let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
    have htc_le_t : t_c ≤ min τ (1 / 3) := by
      refine le_min ?_ ?_
      · rcases eq_or_lt_of_le (Nat.zero_le z_cap) with h0 | hpos
        · dsimp [t_c, τ]; rw [← h0]; simp
          by_cases hz0 : z' = 0
          · subst hz0; simp
          · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z'))) (le_of_lt hLD_pos)
        · exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hpos)
            (by exact_mod_cast min_le_left z' (natRootFloor 3 D'))) (le_of_lt hLD_pos)
      · rcases eq_or_lt_of_le (Nat.zero_le z_cap) with h0 | hpos
        · dsimp [t_c]; rw [← h0]; simp
        · rw [div_le_iff₀ hLD_pos]
          have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hcap3 : ((z_cap ^ (3 : ℕ) : ℕ) : ℝ) ≤ (D' : ℝ))
          rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1; linarith
    have hf2_mono :
        (if t_c ≤ 1 / 5 then 0
         else min (104 / 1000) ((362 / 1000) * (5 * t_c - 1) ^ (3 : ℕ) + 1 / 20000)) ≤
        (if τ ≤ 1 / 5 then 0
         else min (104 / 1000) ((362 / 1000) * (5 * min τ (1 / 3) - 1) ^ (3 : ℕ) + 1 / 20000)) := by
      have htc_le_τ : t_c ≤ τ := le_trans htc_le_t (min_le_left _ _)
      split_ifs with h1 h2 h2
      · exact le_rfl
      · have : 0 ≤ 5 * min τ (1 / 3) - 1 := by
          have : (1 / 5 : ℝ) ≤ min τ (1 / 3) := le_min (le_of_not_ge h2) (by norm_num)
          linarith
        positivity
      · exfalso; exact h1 (le_trans htc_le_τ h2)
      · refine min_le_min le_rfl (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 362 / 1000)) le_rfl)
        have := le_of_not_ge h1
        exact pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hf2_nn : 0 ≤ (if τ ≤ 1 / 5 then (0 : ℝ)
        else min (104 / 1000) ((362 / 1000) * (5 * min τ (1 / 3) - 1) ^ (3 : ℕ) + 1 / 20000)) := by
      split_ifs with h
      · exact le_rfl
      · have : (1 / 5 : ℝ) ≤ min τ (1 / 3) := le_min (le_of_not_ge h) (by norm_num)
        have : 0 ≤ 5 * min τ (1 / 3) - 1 := by linarith
        positivity
    rw [heq_cap]
    calc rosserErrAtDepth 2 true 3 D' 1 (rosserPrimeList w₀ z_cap)
        ≤ (if t_c ≤ 1 / 5 then 0
           else min (104 / 1000) ((362 / 1000) * (5 * t_c - 1) ^ (3 : ℕ) + 1 / 20000)) *
            rosserPrimeDensity (rosserPrimeList w₀ z_cap) := hcap_bound
      _ ≤ (if τ ≤ 1 / 5 then 0
           else min (104 / 1000) ((362 / 1000) * (5 * min τ (1 / 3) - 1) ^ (3 : ℕ) + 1 / 20000)) *
            (max 1 ((3000001 / 1000000 : ℝ) * τ) * rosserPrimeDensity (rosserPrimeList w₀ z')) :=
          mul_le_mul hf2_mono hVcap_le (hV_nn_all z_cap) hf2_nn
      _ = chenB3E2Factor τ * rosserPrimeDensity (rosserPrimeList w₀ z') := by
          unfold chenB3E2Factor; ring
  exact hm2

theorem rosserErrAtDepth_B3_m0_m1_m2
    {w₀ : ℕ} (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ)) :
    (∀ (z' D' : ℕ), 2 ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      (z' ^ (3 : ℕ) ≤ D' → rosserErrAtDepth 0 true 3 D' 1 L = 0) ∧
      rosserPrimeDensity L + rosserErrAtDepth 0 true 3 D' 1 L ≤
        max 1 ((3000001 / 1000000 : ℝ) * τ) * rosserPrimeDensity L ∧
      (D' < z' ^ (3 : ℕ) → w₀ < z' →
        rosserErrAtDepth 0 true 3 D' 1 L ≤ ((3000001 / 1000000 : ℝ) * τ - 1) * rosserPrimeDensity L)) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ (z' D' : ℕ), 2 ≤ D' →
      let z_cap := min z' (natRootFloor 3 D')
      rosserErrAtDepth m true 3 D' 1 (rosserPrimeList w₀ z') =
        rosserErrAtDepth m true 3 D' 1 (rosserPrimeList w₀ z_cap) ∧
      z_cap ^ (3 : ℕ) ≤ D' ∧
      rosserPrimeDensity (rosserPrimeList w₀ z_cap) ≤
        max 1 ((3000001 / 1000000 : ℝ) * (Real.log (z' : ℝ) / Real.log (D' : ℝ))) *
          rosserPrimeDensity (rosserPrimeList w₀ z')) ∧
    (∀ (z' D' : ℕ), 2 ≤ D' → z' ^ (2 : ℕ) ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      (z' ^ (4 : ℕ) ≤ D' → rosserErrAtDepth 1 false 3 D' 1 L = 0) ∧
      rosserErrAtDepth 1 false 3 D' 1 L ≤ chenB3E1Factor τ * rosserPrimeDensity L) ∧
    (∀ (z' D' : ℕ), 2 ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      (z' ^ (5 : ℕ) ≤ D' → rosserErrAtDepth 2 true 3 D' 1 L = 0) ∧
      rosserErrAtDepth 2 true 3 D' 1 L ≤ chenB3E2Factor τ * rosserPrimeDensity L) :=
  ⟨(rosserErrAtDepth_B3_m0_and_topCap hw₀).1, (rosserErrAtDepth_B3_m0_and_topCap hw₀).2,
    rosserErrAtDepth_B3_m1_only hw₀, rosserErrAtDepth_B3_m2_only hw₀⟩


def chenB3Psi5 (τ : ℝ) : ℝ :=
  if τ ≤ 1 / 4 then (24305 / 400 : ℝ) * (τ ^ (5 : ℕ) / (1 - τ) ^ (4 : ℕ))
  else τ * ((24305 / 32400 + 1 / 200000 : ℝ) + (3001 / 1000 : ℝ) * logRat3 (3 * τ / (1 - τ)))


lemma rosser_uSpace_zero_stieltjes_step
    {w₀ b z' D' : ℕ}
    (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ))
    (hb : b ≤ z') (hwz : w₀ < z') (hD2 : 2 ≤ D')
    {u_hi : ℝ}
    (huhi_nn : 0 ≤ u_hi)
    (hb_hi : w₀ + 1 ≤ b → Real.log (b : ℝ) / Real.log (D' : ℝ) ≤ u_hi)
    (err : ℕ → ℝ) (P Q : ℝ → ℝ)
    (herr_w1 : err (w₀ + 1) = 0)
    (herr_int : ∀ q ∈ (Finset.Ioc (w₀ + 1) b).filter Nat.Prime,
      err q ≤ ((Real.log (q : ℝ) / Real.log (D' : ℝ)) ^ (2 : ℕ) *
        P (Real.log (q : ℝ) / Real.log (D' : ℝ))) *
          rosserPrimeDensity (rosserPrimeList w₀ (q - 1)))
    (hP_nn : ∀ u ∈ Set.Icc 0 u_hi, 0 ≤ P u)
    (hP_mono : MonotoneOn P (Set.Icc 0 u_hi))
    (hQ_0 : Q 0 = 0)
    (hQ_deriv : ∀ u ∈ Set.Icc 0 u_hi, HasDerivAt Q (P u) u) :
    let τ : ℝ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
    let V : ℝ := rosserPrimeDensity (rosserPrimeList w₀ z')
    (∑ q ∈ (Finset.Ioc w₀ b).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * err q) ≤
      τ * ((1 + 1 / 2000000) * Q u_hi + (1 / 10000000) * u_hi * P u_hi) * V := by
  intro τ_let V_let
  obtain ⟨τ, hτ_eq⟩ : ∃ τ : ℝ, τ = τ_let := ⟨_, rfl⟩
  obtain ⟨V, hV_eq⟩ : ∃ V : ℝ, V = V_let := ⟨_, rfl⟩
  rw [← hτ_eq, ← hV_eq]
  rcases w0_large_cutoff_estimates hw₀ with ⟨hw₀_ge, hw₀5, hexp_u, hq_log⟩
  have hLD_pos : 0 < Real.log (D' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D'))
  have hV_pos : 0 < V := by
    rw [hV_eq]; exact (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (le_of_lt hwz)).2.2
  have hτ_pos : 0 < τ := by
    rw [hτ_eq]; exact div_pos (lt_of_lt_of_le (by norm_num)
      (le_trans hw₀ (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hwz))))) hLD_pos
  have hQ_mono := monotoneOn_of_deriv_nonneg_Icc hQ_deriv hP_nn
  have hQu_nn : 0 ≤ Q u_hi := by
    rw [← hQ_0]; exact hQ_mono ⟨le_rfl, huhi_nn⟩ ⟨huhi_nn, le_rfl⟩ huhi_nn
  have hPhi_nn : 0 ≤ P u_hi := hP_nn u_hi ⟨huhi_nn, le_rfl⟩
  by_cases hb2 : b ≤ w₀ + 1
  · have hzero : (∑ q ∈ (Finset.Ioc w₀ b).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * err q) = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hq_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
      have hq_eq : q = w₀ + 1 := by omega
      rw [hq_eq, herr_w1, mul_zero]
    rw [hzero]
    positivity
  · push_neg at hb2
    have hw1_b : w₀ + 1 ≤ b := by omega
    have hsplit : (∑ q ∈ (Finset.Ioc w₀ b).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * err q) =
        ∑ q ∈ (Finset.Ioc (w₀ + 1) b).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * err q := by
      refine (Finset.sum_subset (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_left (Nat.le_succ w₀))) ?_).symm
      intro q hq hnot
      rcases Finset.mem_filter.mp hq with ⟨hq_ioc, hq_pr⟩
      rcases Finset.mem_Ioc.mp hq_ioc with ⟨h1, h2⟩
      have hq_eq : q = w₀ + 1 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, h2⟩, hq_pr⟩)
      rw [hq_eq, herr_w1, mul_zero]
    rw [hsplit]
    let g : ℝ → ℝ := fun x => P (x / Real.log (D' : ℝ))
    let G : ℝ → ℝ := fun x => Real.log (D' : ℝ) * Q (x / Real.log (D' : ℝ))
    have hu_b : Real.log (b : ℝ) / Real.log (D' : ℝ) ≤ u_hi := hb_hi hw1_b
    have hu_a1_nn : 0 ≤ Real.log ((w₀ + 1 : ℕ) : ℝ) / Real.log (D' : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ w₀ + 1))) (le_of_lt hLD_pos)
    have hu_a1_le_b : Real.log ((w₀ + 1 : ℕ) : ℝ) / Real.log (D' : ℝ) ≤ Real.log (b : ℝ) / Real.log (D' : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hw1_b)) (le_of_lt hLD_pos)
    have hsub_u : ∀ x ∈ Set.Icc (Real.log ((w₀ + 1 : ℕ) : ℝ)) (Real.log (b : ℝ)),
        x / Real.log (D' : ℝ) ∈ Set.Icc 0 u_hi := fun x hx =>
      ⟨le_trans hu_a1_nn (div_le_div_of_nonneg_right hx.1 (le_of_lt hLD_pos)),
        le_trans (div_le_div_of_nonneg_right hx.2 (le_of_lt hLD_pos)) hu_b⟩
    have hG_der : ∀ x ∈ Set.Icc (Real.log ((w₀ + 1 : ℕ) : ℝ)) (Real.log (b : ℝ)), HasDerivAt G (g x) x := by
      intro x hx; dsimp [G, g]
      have hlin : HasDerivAt (fun y : ℝ => y / Real.log (D' : ℝ)) (1 / Real.log (D' : ℝ)) x := by
        simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' x).mul_const (Real.log (D' : ℝ))⁻¹
      convert ((hQ_deriv _ (hsub_u x hx)).comp x hlin).const_mul (Real.log (D' : ℝ)) using 1
      have : Real.log (D' : ℝ) ≠ 0 := ne_of_gt hLD_pos
      field_simp
    have hpt : ∀ q ∈ (Finset.Ioc (w₀ + 1) b).filter Nat.Prime,
        (1 / ((q : ℝ) - 1)) * err q ≤
          ((1 + 1 / 4000000) * (τ / Real.log (D' : ℝ)) * V) *
            ((g (Real.log (q : ℝ)) * Real.log (q : ℝ)) / ((q : ℝ) - 1)) := by
      intro q hq
      rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1 with ⟨hq1, hqb⟩
      have hqw : w₀ < q := by omega
      have hqm1_w : w₀ ≤ q - 1 := by omega
      have hqm1_z : q - 1 ≤ z' := by omega
      have hVq_raw := (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (le_of_lt hwz)).1 (q - 1) hqm1_w hqm1_z
      change rosserPrimeDensity ((rosserPrimeList w₀ z').filter (fun p => decide (p ≤ q - 1))) ≤
        Real.exp (16 / Real.log ((q - 1 : ℕ) : ℝ)) * (Real.log (z' : ℝ) / Real.log ((q - 1 : ℕ) : ℝ)) *
          rosserPrimeDensity (rosserPrimeList w₀ z') at hVq_raw
      dsimp only [V_let] at hV_eq
      rw [(rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.2.1 (q - 1) hqm1_z, ← hV_eq] at hVq_raw
      have hexpq := (hexp_u hqm1_w).1
      have hrecq := (hq_log hqw).2.2
      have hlq_pos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le (by norm_num)
        (le_trans hw₀ (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hqw))))
      have hlz_pos : 0 < Real.log (z' : ℝ) := lt_of_lt_of_le hlq_pos
        (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_trans hqb hb)))
      have hVq2 : rosserPrimeDensity (rosserPrimeList w₀ (q - 1)) ≤
          (1 + 1 / 4000000) * (Real.log (z' : ℝ) / Real.log (q : ℝ)) * V := by
        refine le_trans hVq_raw ?_
        have h1 : Real.log (z' : ℝ) / Real.log ((q - 1 : ℕ) : ℝ) ≤
            (1 + 1 / 50000000) * (Real.log (z' : ℝ) / Real.log (q : ℝ)) := by
          rw [div_eq_mul_one_div (Real.log (z' : ℝ)), div_eq_mul_one_div (Real.log (z' : ℝ))]
          calc Real.log (z' : ℝ) * (1 / Real.log ((q - 1 : ℕ) : ℝ))
              ≤ Real.log (z' : ℝ) * ((1 + 1 / 50000000) * (1 / Real.log (q : ℝ))) :=
                mul_le_mul_of_nonneg_left hrecq (le_of_lt hlz_pos)
            _ = (1 + 1 / 50000000) * (Real.log (z' : ℝ) * (1 / Real.log (q : ℝ))) := by ring
        have hm := mul_le_mul hexpq h1 (by positivity) (by norm_num)
        refine le_trans (mul_le_mul_of_nonneg_right hm (le_of_lt hV_pos)) ?_
        have hv_nn : 0 ≤ (Real.log (z' : ℝ) / Real.log (q : ℝ)) * V := by positivity
        nlinarith only [hv_nn]
      have hPq_nn : 0 ≤ P (Real.log (q : ℝ) / Real.log (D' : ℝ)) :=
        hP_nn _ (hsub_u (Real.log (q : ℝ)) ⟨Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hq1)),
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hqb)⟩)
      have hqm1_r_pos : (0 : ℝ) < (q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
        linarith
      calc (1 / ((q : ℝ) - 1)) * err q
          ≤ (1 / ((q : ℝ) - 1)) * (((Real.log (q : ℝ) / Real.log (D' : ℝ)) ^ (2 : ℕ) *
              P (Real.log (q : ℝ) / Real.log (D' : ℝ))) * rosserPrimeDensity (rosserPrimeList w₀ (q - 1))) :=
            mul_le_mul_of_nonneg_left (herr_int q hq) (by positivity)
        _ ≤ (1 / ((q : ℝ) - 1)) * (((Real.log (q : ℝ) / Real.log (D' : ℝ)) ^ (2 : ℕ) *
              P (Real.log (q : ℝ) / Real.log (D' : ℝ))) * ((1 + 1 / 4000000) * (Real.log (z' : ℝ) / Real.log (q : ℝ)) * V)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVq2 (by positivity)) (by positivity)
        _ = ((1 + 1 / 4000000) * (τ / Real.log (D' : ℝ)) * V) *
              ((g (Real.log (q : ℝ)) * Real.log (q : ℝ)) / ((q : ℝ) - 1)) := by
            rw [hτ_eq]; dsimp [τ_let, g]
            have : Real.log (q : ℝ) ≠ 0 := ne_of_gt hlq_pos
            have : Real.log (D' : ℝ) ≠ 0 := ne_of_gt hLD_pos
            have : (q : ℝ) - 1 ≠ 0 := ne_of_gt hqm1_r_pos
            field_simp
    have hg_mono : MonotoneOn g (Set.Icc (Real.log ((w₀ + 1 : ℕ) : ℝ)) (Real.log (b : ℝ))) :=
      fun x hx y hy hxy => hP_mono (hsub_u x hx) (hsub_u y hy) (div_le_div_of_nonneg_right hxy (le_of_lt hLD_pos))
    have hmert := mertens_stieltjes_increasing_Ioc_le (a := w₀ + 1) (b := b) (by omega) hw1_b g G
      (fun x hx => hP_nn _ (hsub_u x hx)) hg_mono hG_der
    have ha1_inv : 1 + 1 / ((w₀ + 1 : ℕ) : ℝ) ≤ 1 + 1 / 200000000 := (hexp_u (Nat.le_succ w₀)).2
    have hQa1_nn : 0 ≤ Q (Real.log ((w₀ + 1 : ℕ) : ℝ) / Real.log (D' : ℝ)) := by
      rw [← hQ_0]; exact hQ_mono ⟨le_rfl, huhi_nn⟩ ⟨hu_a1_nn, le_trans hu_a1_le_b hu_b⟩ hu_a1_nn
    have hQb_le : Q (Real.log (b : ℝ) / Real.log (D' : ℝ)) ≤ Q u_hi :=
      hQ_mono ⟨le_trans hu_a1_nn hu_a1_le_b, hu_b⟩ ⟨huhi_nn, le_rfl⟩ hu_b
    have hG_diff : G (Real.log (b : ℝ)) - G (Real.log ((w₀ + 1 : ℕ) : ℝ)) ≤ Real.log (D' : ℝ) * Q u_hi := by
      dsimp [G]; rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (by linarith only [hQa1_nn, hQb_le]) (le_of_lt hLD_pos)
    have hgb_le : g (Real.log (b : ℝ)) ≤ P u_hi :=
      hP_mono ⟨le_trans hu_a1_nn hu_a1_le_b, hu_b⟩ ⟨huhi_nn, le_rfl⟩ hu_b
    have hlb_2e8 : (200000000 : ℝ) ≤ u_hi * Real.log (D' : ℝ) := by
      have h1 : (200000000 : ℝ) ≤ Real.log (b : ℝ) :=
        le_trans hw₀ (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : w₀ ≤ b)))
      have h2 : Real.log (b : ℝ) ≤ u_hi * Real.log (D' : ℝ) := (div_le_iff₀ hLD_pos).mp hu_b
      linarith only [h1, h2]
    have h12 : 12 * g (Real.log (b : ℝ)) ≤ (12 / 200000000) * Real.log (D' : ℝ) * (u_hi * P u_hi) := by
      calc 12 * g (Real.log (b : ℝ)) ≤ 12 * P u_hi := mul_le_mul_of_nonneg_left hgb_le (by norm_num)
        _ = (12 / 200000000) * 200000000 * P u_hi := by ring
        _ ≤ (12 / 200000000) * (u_hi * Real.log (D' : ℝ)) * P u_hi :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlb_2e8 (by norm_num)) hPhi_nn
        _ = (12 / 200000000) * Real.log (D' : ℝ) * (u_hi * P u_hi) := by ring
    refine le_trans (Finset.sum_le_sum hpt) ?_
    rw [← Finset.mul_sum]
    have hmert2 : (∑ q ∈ (Finset.Ioc (w₀ + 1) b).filter Nat.Prime,
        (g (Real.log (q : ℝ)) * Real.log (q : ℝ)) / ((q : ℝ) - 1)) ≤
        (1 + 1 / 200000000) * (Real.log (D' : ℝ) * Q u_hi + (12 / 200000000) * Real.log (D' : ℝ) * (u_hi * P u_hi)) := by
      refine le_trans hmert ?_
      have hinner_nn : 0 ≤ G (Real.log (b : ℝ)) - G (Real.log ((w₀ + 1 : ℕ) : ℝ)) + 12 * g (Real.log (b : ℝ)) := by
        have hgb_nn : 0 ≤ g (Real.log (b : ℝ)) := hP_nn _ ⟨le_trans hu_a1_nn hu_a1_le_b, hu_b⟩
        have hG_nn : 0 ≤ G (Real.log (b : ℝ)) - G (Real.log ((w₀ + 1 : ℕ) : ℝ)) := by
          dsimp [G]; rw [← mul_sub]
          exact mul_nonneg (le_of_lt hLD_pos)
            (sub_nonneg.mpr (hQ_mono ⟨hu_a1_nn, le_trans hu_a1_le_b hu_b⟩ ⟨le_trans hu_a1_nn hu_a1_le_b, hu_b⟩ hu_a1_le_b))
        linarith only [hgb_nn, hG_nn]
      exact mul_le_mul ha1_inv (add_le_add hG_diff h12) hinner_nn (by norm_num)
    refine le_trans (mul_le_mul_of_nonneg_left hmert2 (by positivity)) ?_
    have hcancel :
        ((1 + 1 / 4000000) * (τ / Real.log (D' : ℝ)) * V) *
          ((1 + 1 / 200000000) * (Real.log (D' : ℝ) * Q u_hi + (12 / 200000000) * Real.log (D' : ℝ) * (u_hi * P u_hi))) =
        τ * ((1 + 1 / 4000000) * (1 + 1 / 200000000) * Q u_hi +
          (1 + 1 / 4000000) * (1 + 1 / 200000000) * (12 / 200000000) * u_hi * P u_hi) * V := by
      have : Real.log (D' : ℝ) ≠ 0 := ne_of_gt hLD_pos
      field_simp
    rw [hcancel]
    have h1_nn : 0 ≤ τ * Q u_hi * V := by positivity
    have h2_nn : 0 ≤ τ * (u_hi * P u_hi) * V := by positivity
    nlinarith only [h1_nn, h2_nn]

-- =========================================================================
-- SHIFT HELPERS FOR m = 2 → 3, m = 3 → 4, Φ₅ → Ψ₅, Ψ₅ → Φ₅
-- =========================================================================

lemma chenB3E2Factor_shift_le :
    (∀ τ_q : ℝ, τ_q ≤ 1 + 1 / 100000000 → chenB3E2Factor τ_q ≤ 1) ∧
    (∀ {u τ_q : ℝ}, 1 / 6 ≤ u → u ≤ 1 / 4 →
      τ_q ≤ (1 + 1 / 100000000) * (u / (1 - u)) →
      τ_q ≤ u / (1 - u) + 1 / 100000000 →
      chenB3E2Factor τ_q ≤
        u ^ (2 : ℕ) * ((6 * u - 1) ^ (3 : ℕ) * ((242 / 10 : ℝ) - 19 * (6 * u - 1)) + 1 / 400)) ∧
    (∀ {u τ_q : ℝ}, 1 / 4 ≤ u → u ≤ 1 / 2 →
      τ_q ≤ (1 + 1 / 100000000) * (u / (1 - u)) →
      chenB3E2Factor τ_q ≤ u ^ (2 : ℕ) * ((313 / 1000 : ℝ) / (u * (1 - u)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro τ_q hτ
    unfold chenB3E2Factor
    have hmax : max (1 : ℝ) ((3000001 / 1000000) * τ_q) ≤ 3000002 / 1000000 :=
      max_le (by norm_num) (by linarith)
    have hmax_nn : (0 : ℝ) ≤ max 1 ((3000001 / 1000000) * τ_q) := le_trans (by norm_num) (le_max_left 1 _)
    split_ifs with hle
    · simp
    · calc min (104 / 1000 : ℝ) ((362 / 1000) * (5 * min τ_q (1 / 3) - 1) ^ (3 : ℕ) + 1 / 20000) *
              max 1 ((3000001 / 1000000) * τ_q)
          ≤ (104 / 1000 : ℝ) * (3000002 / 1000000) :=
            mul_le_mul (min_le_left _ _) hmax hmax_nn (by norm_num)
        _ ≤ 1 := by norm_num
  · intro u τ_q hu1 hu2 hτ_mul hτ_add
    have h1u : 0 < 1 - u := by linarith
    have hw_third : u / (1 - u) ≤ 1 / 3 := by rw [div_le_iff₀ h1u]; linarith
    have hmax : max (1 : ℝ) ((3000001 / 1000000) * τ_q) ≤ 1 + 1 / 1000000 := by
      refine max_le (by norm_num) ?_
      have := le_trans hτ_mul (mul_le_mul_of_nonneg_left hw_third (by norm_num))
      linarith only [this]
    have hmax_nn : (0 : ℝ) ≤ max 1 ((3000001 / 1000000) * τ_q) := le_trans (by norm_num) (le_max_left 1 _)
    unfold chenB3E2Factor
    split_ifs with hle
    · simp only [zero_mul]
      have : 0 ≤ 6 * u - 1 := by linarith
      have : 0 < (242 / 10 : ℝ) - 19 * (6 * u - 1) := by linarith
      positivity
    · push_neg at hle
      let B : ℝ := (6 * u - 1) / (1 - u)
      have hB_nn : 0 ≤ B := div_nonneg (by linarith) (le_of_lt h1u)
      have hB_le1 : B ≤ 1 := by dsimp [B]; rw [div_le_one h1u]; linarith
      let A : ℝ := 5 * min τ_q (1 / 3) - 1
      have hA_nn : 0 ≤ A := by
        have : (1 / 5 : ℝ) ≤ min τ_q (1 / 3) := le_min (le_of_lt hle) (by norm_num)
        dsimp [A]; linarith
      have hA_le_B : A ≤ B + 1 / 20000000 := by
        have h1 : A ≤ 5 * (u / (1 - u) + 1 / 100000000) - 1 := by
          have : min τ_q (1 / 3) ≤ τ_q := min_le_left _ _
          dsimp [A]; linarith
        have hid : 5 * (u / (1 - u)) - 1 = B := by
          dsimp [B]; have : 1 - u ≠ 0 := ne_of_gt h1u
          field_simp; ring
        linarith only [h1, hid]
      have hA3 : A ^ (3 : ℕ) ≤ B ^ (3 : ℕ) + 7 / 20000000 := by
        have hp : A ^ (3 : ℕ) ≤ (B + 1 / 20000000) ^ (3 : ℕ) := pow_le_pow_left₀ hA_nn hA_le_B 3
        have hB2 : B ^ (2 : ℕ) ≤ 1 := by nlinarith only [hB_nn, hB_le1]
        nlinarith only [hp, hB_nn, hB_le1, hB2]
      have hB3_nn : 0 ≤ B ^ (3 : ℕ) := pow_nonneg hB_nn 3
      have hB3_le1 : B ^ (3 : ℕ) ≤ 1 := by
        calc B ^ (3 : ℕ) ≤ (1 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hB_nn hB_le1 3
          _ = 1 := one_pow 3
      have hstep : min (104 / 1000 : ℝ) ((362 / 1000) * A ^ (3 : ℕ) + 1 / 20000) *
          max 1 ((3000001 / 1000000) * τ_q) ≤ (363 / 1000 : ℝ) * B ^ (3 : ℕ) + 1 / 15000 := by
        have h1 : min (104 / 1000 : ℝ) ((362 / 1000) * A ^ (3 : ℕ) + 1 / 20000) ≤
            (362 / 1000) * (B ^ (3 : ℕ) + 7 / 20000000) + 1 / 20000 :=
          le_trans (min_le_right _ _) (by linarith only [hA3])
        have hm := mul_le_mul h1 hmax hmax_nn (by positivity)
        linarith only [hm, hB3_nn, hB3_le1]
      exact le_trans hstep (chenB3_poly_m23 u hu1 hu2)
  · intro u τ_q hu1 hu2 hτ_mul
    have h1u : 0 < 1 - u := by linarith
    have hw_ge : (1 / 3 : ℝ) ≤ u / (1 - u) := by rw [le_div_iff₀ h1u]; linarith
    have hmax : max (1 : ℝ) ((3000001 / 1000000) * τ_q) ≤ (3000002 / 1000000) * (u / (1 - u)) := by
      refine max_le (by linarith only [hw_ge]) ?_
      have hw_nn : 0 ≤ u / (1 - u) := by linarith only [hw_ge]
      nlinarith only [hτ_mul, hw_nn]
    have hmax_nn : (0 : ℝ) ≤ max 1 ((3000001 / 1000000) * τ_q) := le_trans (by norm_num) (le_max_left 1 _)
    have hid : u ^ (2 : ℕ) * ((313 / 1000 : ℝ) / (u * (1 - u))) = (313 / 1000 : ℝ) * (u / (1 - u)) := by
      have : u ≠ 0 := by linarith
      have : 1 - u ≠ 0 := ne_of_gt h1u
      field_simp
    rw [hid]
    unfold chenB3E2Factor
    split_ifs with hle
    · simp only [zero_mul]; linarith only [hw_ge]
    · calc min (104 / 1000 : ℝ) ((362 / 1000) * (5 * min τ_q (1 / 3) - 1) ^ (3 : ℕ) + 1 / 20000) *
              max 1 ((3000001 / 1000000) * τ_q)
          ≤ (104 / 1000 : ℝ) * ((3000002 / 1000000) * (u / (1 - u))) :=
            mul_le_mul (min_le_left _ _) hmax hmax_nn (by norm_num)
        _ ≤ (313 / 1000 : ℝ) * (u / (1 - u)) := by linarith only [hw_ge]

private lemma chenB3E3_poly_mono_and_lip :
    MonotoneOn (fun s : ℝ => (1 / 6 : ℝ) * ((605 / 100 : ℝ) * s ^ (4 : ℕ) - (38 / 10 : ℝ) * s ^ (5 : ℕ)))
      (Set.Icc (0 : ℝ) (1 / 2)) ∧
    (∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → s₁ ≤ 1 / 2 → 0 ≤ s₂ → s₂ ≤ 1 / 2 → s₁ ≤ s₂ + 1 / 10000000 →
      (1 / 6 : ℝ) * ((605 / 100 : ℝ) * s₁ ^ (4 : ℕ) - (38 / 10 : ℝ) * s₁ ^ (5 : ℕ)) ≤
      (1 / 6 : ℝ) * ((605 / 100 : ℝ) * s₂ ^ (4 : ℕ) - (38 / 10 : ℝ) * s₂ ^ (5 : ℕ)) + 1 / 1000000) := by
  have hpoly_mono : MonotoneOn (fun s : ℝ => (1 / 6 : ℝ) * ((605 / 100 : ℝ) * s ^ (4 : ℕ) - (38 / 10 : ℝ) * s ^ (5 : ℕ)))
      (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg_Icc
      (f' := fun s => (1 / 6 : ℝ) * ((242 / 10 : ℝ) * s ^ (3 : ℕ) - 19 * s ^ (4 : ℕ))) (fun s _ => ?_) (fun s hs => ?_)
    · have h1 := ((hasDerivAt_id' s).pow 4).const_mul (605 / 100 : ℝ)
      have h2 := ((hasDerivAt_id' s).pow 5).const_mul (38 / 10 : ℝ)
      convert (h1.sub h2).const_mul (1 / 6 : ℝ) using 1; ring
    · dsimp only
      have h1 : 0 ≤ s ^ (3 : ℕ) := pow_nonneg hs.1 3
      have h2 : 0 ≤ (242 / 10 : ℝ) - 19 * s := by linarith [hs.2]
      have hrew : (1 / 6 : ℝ) * ((242 / 10 : ℝ) * s ^ (3 : ℕ) - 19 * s ^ (4 : ℕ)) =
          (1 / 6 : ℝ) * s ^ (3 : ℕ) * ((242 / 10 : ℝ) - 19 * s) := by ring
      rw [hrew]; positivity
  refine ⟨hpoly_mono, ?_⟩
  intro s₁ s₂ hs1_0 hs1_h hs2_0 hs2_h hle
  by_cases hcmp : s₁ ≤ s₂
  · have := hpoly_mono ⟨hs1_0, hs1_h⟩ ⟨hs2_0, hs2_h⟩ hcmp
    linarith
  · push_neg at hcmp
    let g : ℝ → ℝ := fun s => (1 / 6 : ℝ) * ((605 / 100 : ℝ) * s ^ (4 : ℕ) - (38 / 10 : ℝ) * s ^ (5 : ℕ))
    let g' : ℝ → ℝ := fun s => (1 / 6 : ℝ) * ((242 / 10 : ℝ) * s ^ (3 : ℕ) - 19 * s ^ (4 : ℕ))
    have hg_der : ∀ s, HasDerivAt g (g' s) s := fun s => by
      dsimp [g, g']
      have h1 := ((hasDerivAt_id' s).pow 4).const_mul (605 / 100 : ℝ)
      have h2 := ((hasDerivAt_id' s).pow 5).const_mul (38 / 10 : ℝ)
      convert (h1.sub h2).const_mul (1 / 6 : ℝ) using 1; ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hcmp
      (fun s _ => (hg_der s).continuousAt.continuousWithinAt) (fun s _ => hg_der s)
    have hc_bounds : 0 ≤ c ∧ c ≤ 1 / 2 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hgc_le : g' c ≤ 1 := by
      dsimp [g']
      have hc3 : c ^ (3 : ℕ) ≤ 1 / 8 := by
        calc c ^ (3 : ℕ) ≤ (1 / 2 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hc_bounds.1 hc_bounds.2 3
          _ = 1 / 8 := by norm_num
      have hc4 : 0 ≤ c ^ (4 : ℕ) := pow_nonneg hc_bounds.1 4
      linarith only [hc3, hc4]
    rw [eq_div_iff (by linarith : s₁ - s₂ ≠ 0)] at hslope
    have : g s₁ - g s₂ ≤ 1 * (s₁ - s₂) := by nlinarith only [hslope, hgc_le, hcmp]
    dsimp [g] at this
    linarith only [this, hle]

private lemma chenB3E3Factor_shift_le_part_b
    {u τ_q : ℝ} (hu1 : 1 / 5 ≤ u) (hu2 : u ≤ 1 / 3) (_hτ0 : 0 ≤ τ_q) (hτ_add : τ_q ≤ u / (1 - u) + 1 / 100000000) :
    chenB3E3Factor τ_q ≤ u ^ (2 : ℕ) * (33 / 100 + 15 * (u - 1 / 5) - 24 * (u - 1 / 5) ^ (2 : ℕ)) := by
  have hpoly_mono := chenB3E3_poly_mono_and_lip.1
  have h1u : 0 < 1 - u := by linarith
  let w : ℝ := u / (1 - u)
  have hw_lo : 1 / 4 ≤ w := by dsimp [w]; rw [le_div_iff₀ h1u]; linarith
  have hw_hi : w ≤ 1 / 2 := by dsimp [w]; rw [div_le_iff₀ h1u]; linarith
  have h3w_eq : 3 * w / (1 - w) = 3 * u / (1 - 2 * u) := by
    dsimp [w]; have : 1 - u ≠ 0 := ne_of_gt h1u
    have hsub : 1 - u / (1 - u) = (1 - 2 * u) / (1 - u) := by field_simp; ring
    rw [hsub]; have : 1 - 2 * u ≠ 0 := by linarith
    field_simp
  have h3w_ge1 : 1 ≤ 3 * u / (1 - 2 * u) := by rw [one_le_div (by linarith)]; linarith
  have hlrw_nn : 0 ≤ logRat3 (3 * u / (1 - 2 * u)) :=
    le_trans (Real.log_nonneg h3w_ge1) (log_le_logRat3.2.1 h3w_ge1)
  have hlrw_le : logRat3 (3 * u / (1 - 2 * u)) ≤ 6 / 5 := by
    have hle3 : 3 * u / (1 - 2 * u) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    refine le_trans (log_le_logRat3.2.2.1 (div_pos (by linarith) (by linarith)) hle3) ?_
    unfold logRat3; norm_num
  have hm34b := chenB3_poly_m34_b u hu1 hu2
  change w * _ + _ ≤ _ at hm34b
  unfold chenB3E3Factor
  split_ifs with h1 h2
  · have : 0 < 33 / 100 + 15 * (u - 1 / 5) - 24 * (u - 1 / 5) ^ (2 : ℕ) := by
      nlinarith only [hu1, hu2]
    positivity
  · push_neg at h1
    have hval_half : (1 / 6 : ℝ) * ((605 / 100 : ℝ) * (1 / 2 : ℝ) ^ (4 : ℕ) - (38 / 10 : ℝ) * (1 / 2 : ℝ) ^ (5 : ℕ)) = 83 / 1920 := by norm_num
    have hpoly_le : (1 / 6 : ℝ) * ((605 / 100 : ℝ) * (6 * τ_q - 1) ^ (4 : ℕ) - (38 / 10 : ℝ) * (6 * τ_q - 1) ^ (5 : ℕ)) ≤
        83 / 1920 := by
      have hm := hpoly_mono ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (show 6 * τ_q - 1 ≤ 1 / 2 by linarith)
      dsimp only at hm; rwa [hval_half] at hm
    obtain ⟨Gq, hGq⟩ : ∃ Gq : ℝ, Gq = (1 / 6 : ℝ) * ((605 / 100 : ℝ) * (6 * τ_q - 1) ^ (4 : ℕ) - (38 / 10 : ℝ) * (6 * τ_q - 1) ^ (5 : ℕ)) := ⟨_, rfl⟩
    obtain ⟨Lw, hLw⟩ : ∃ Lw : ℝ, Lw = logRat3 (3 * u / (1 - 2 * u)) := ⟨_, rfl⟩
    rw [← hGq] at hpoly_le ⊢
    rw [← hLw] at hlrw_nn hm34b
    have hGq_nn : 0 ≤ Gq := by
      rw [hGq]
      have hm := hpoly_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (show 0 ≤ 6 * τ_q - 1 by linarith)
      have h0 : (1 / 6 : ℝ) * ((605 / 100 : ℝ) * (0 : ℝ) ^ (4 : ℕ) - (38 / 10 : ℝ) * (0 : ℝ) ^ (5 : ℕ)) = 0 := by norm_num
      dsimp only at hm; rwa [h0] at hm
    have hmul : τ_q * Gq + 1 / 12000 ≤ w * (83 / 1920 + (327 / 1000 : ℝ) * Lw) + 1 / 10000 := by
      nlinarith only [hpoly_le, hGq_nn, hlrw_nn, h1, h2, hw_lo]
    exact le_trans hmul hm34b
  · push_neg at h2
    have hlr_shift : logRat3 (3 * τ_q / (1 - τ_q)) ≤ logRat3 (3 * u / (1 - 2 * u)) + 1 / 1000000 := by
      by_cases hcmp : τ_q ≤ w
      · have hle_arg : 3 * τ_q / (1 - τ_q) ≤ 3 * u / (1 - 2 * u) := by
          rw [← h3w_eq, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith only [hcmp]
        have hm := log_le_logRat3.2.2.1 (div_pos (by linarith) (by linarith)) hle_arg
        linarith only [hm]
      · push_neg at hcmp
        have harg_ge : 3 * u / (1 - 2 * u) ≤ 3 * τ_q / (1 - τ_q) := by
          rw [← h3w_eq, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith only [hcmp]
        have harg_diff : 3 * τ_q / (1 - τ_q) - 3 * u / (1 - 2 * u) ≤ 1 / 1000000 := by
          rw [← h3w_eq]
          have h1t : (2 / 5 : ℝ) ≤ 1 - τ_q := by linarith
          have h1w : (1 / 2 : ℝ) ≤ 1 - w := by linarith
          have hden : (1 / 5 : ℝ) ≤ (1 - τ_q) * (1 - w) := by nlinarith only [h1t, h1w]
          have hsub : 3 * τ_q / (1 - τ_q) - 3 * w / (1 - w) = 3 * (τ_q - w) / ((1 - τ_q) * (1 - w)) := by
            have : 1 - τ_q ≠ 0 := by linarith
            have : 1 - w ≠ 0 := by linarith
            field_simp; ring
          rw [hsub, div_le_iff₀ (by linarith)]; nlinarith only [hτ_add, hden]
        have hlip := logRat3_lipschitz_and_identities.2.1 h3w_ge1 harg_ge
        linarith only [hlip, harg_diff]
    have hlr_τ_nn : 0 ≤ logRat3 (3 * τ_q / (1 - τ_q)) := by
      have hg : 1 ≤ 3 * τ_q / (1 - τ_q) := by rw [one_le_div (by linarith)]; linarith
      exact le_trans (Real.log_nonneg hg) (log_le_logRat3.2.1 hg)
    obtain ⟨Lq, hLq⟩ : ∃ Lq : ℝ, Lq = logRat3 (3 * τ_q / (1 - τ_q)) := ⟨_, rfl⟩
    obtain ⟨Lw, hLw⟩ : ∃ Lw : ℝ, Lw = logRat3 (3 * u / (1 - 2 * u)) := ⟨_, rfl⟩
    rw [← hLq] at hlr_shift hlr_τ_nn ⊢
    rw [← hLw] at hlr_shift hlrw_nn hlrw_le hm34b
    have hmul : τ_q * (83 / 1920 + (327 / 1000 : ℝ) * Lq) + 1 / 12000 ≤
        w * (83 / 1920 + (327 / 1000 : ℝ) * Lw) + 1 / 10000 := by
      nlinarith only [hlr_shift, hlr_τ_nn, hlrw_nn, hlrw_le, hτ_add, hw_lo, hw_hi, h2]
    exact le_trans hmul hm34b

lemma chenB3E3Factor_shift_le :
    (∀ τ_q : ℝ, 0 ≤ τ_q → τ_q ≤ 3 / 5 → chenB3E3Factor τ_q ≤ 1) ∧
    (∀ {u τ_q : ℝ}, 1 / 7 ≤ u → u ≤ 1 / 5 → 0 ≤ τ_q → τ_q ≤ u / (1 - u) + 1 / 100000000 →
      chenB3E3Factor τ_q ≤ u ^ (2 : ℕ) * (5 * (7 * u - 1) ^ (3 : ℕ) + 1 / 100)) ∧
    (∀ {u τ_q : ℝ}, 1 / 5 ≤ u → u ≤ 1 / 3 → 0 ≤ τ_q → τ_q ≤ u / (1 - u) + 1 / 100000000 →
      chenB3E3Factor τ_q ≤ u ^ (2 : ℕ) * (33 / 100 + 15 * (u - 1 / 5) - 24 * (u - 1 / 5) ^ (2 : ℕ))) := by
  rcases chenB3E3_poly_mono_and_lip with ⟨hpoly_mono, hpoly_lip⟩
  refine ⟨?_, ?_, fun hu1 hu2 hτ0 hτ_add => chenB3E3Factor_shift_le_part_b hu1 hu2 hτ0 hτ_add⟩
  · intro τ_q h0 hhi
    unfold chenB3E3Factor
    split_ifs with h1 h2
    · norm_num
    · push_neg at h1
      have hm := hpoly_mono ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (show 6 * τ_q - 1 ≤ 1 / 2 by linarith)
      have hval_half : (1 / 6 : ℝ) * ((605 / 100 : ℝ) * (1 / 2 : ℝ) ^ (4 : ℕ) - (38 / 10 : ℝ) * (1 / 2 : ℝ) ^ (5 : ℕ)) = 83 / 1920 := by norm_num
      dsimp only at hm; rw [hval_half] at hm
      obtain ⟨Gq, hGq⟩ : ∃ Gq : ℝ, Gq = (1 / 6 : ℝ) * ((605 / 100 : ℝ) * (6 * τ_q - 1) ^ (4 : ℕ) - (38 / 10 : ℝ) * (6 * τ_q - 1) ^ (5 : ℕ)) := ⟨_, rfl⟩
      rw [← hGq] at hm ⊢
      nlinarith only [hm, h1, h2]
    · push_neg at h2
      have hlr : logRat3 (3 * τ_q / (1 - τ_q)) ≤ 2 := by
        have hle5 : 3 * τ_q / (1 - τ_q) ≤ 9 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        have hpos_arg : 0 < 3 * τ_q / (1 - τ_q) := div_pos (by linarith) (by linarith)
        refine le_trans (log_le_logRat3.2.2.1 hpos_arg hle5) ?_
        unfold logRat3; norm_num
      have hlr_nn : 0 ≤ logRat3 (3 * τ_q / (1 - τ_q)) :=
        le_trans (Real.log_nonneg (by rw [one_le_div (by linarith)]; linarith))
          (log_le_logRat3.2.1 (by rw [one_le_div (by linarith)]; linarith))
      nlinarith only [hlr, hlr_nn, h2, hhi]
  · intro u τ_q hu1 hu2 hτ0 hτ_add
    have h1u : 0 < 1 - u := by linarith
    let w : ℝ := u / (1 - u)
    have hw_lo : 1 / 6 ≤ w := by dsimp [w]; rw [le_div_iff₀ h1u]; linarith
    have hw_hi : w ≤ 1 / 4 := by dsimp [w]; rw [div_le_iff₀ h1u]; linarith
    have hSw_eq : 6 * w - 1 = (7 * u - 1) / (1 - u) := by
      dsimp [w]; have : 1 - u ≠ 0 := ne_of_gt h1u
      field_simp; ring
    have hval_zero : (1 / 6 : ℝ) * ((605 / 100 : ℝ) * (0 : ℝ) ^ (4 : ℕ) - (38 / 10 : ℝ) * (0 : ℝ) ^ (5 : ℕ)) = 0 := by norm_num
    have hval_half : (1 / 6 : ℝ) * ((605 / 100 : ℝ) * (1 / 2 : ℝ) ^ (4 : ℕ) - (38 / 10 : ℝ) * (1 / 2 : ℝ) ^ (5 : ℕ)) = 83 / 1920 := by norm_num
    have hpoly_nn : 0 ≤ (1 / 6 : ℝ) * ((605 / 100 : ℝ) * (6 * w - 1) ^ (4 : ℕ) - (38 / 10 : ℝ) * (6 * w - 1) ^ (5 : ℕ)) := by
      have hm := hpoly_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (show 0 ≤ 6 * w - 1 by linarith)
      dsimp only at hm; rwa [hval_zero] at hm
    have hm34 := chenB3_poly_m34_a u hu1 hu2
    rw [← hSw_eq] at hm34
    change w * _ + _ ≤ _ at hm34
    unfold chenB3E3Factor
    split_ifs with h1 h2
    · have : 0 ≤ 7 * u - 1 := by linarith
      positivity
    · push_neg at h1
      have hlip := hpoly_lip (s₁ := 6 * τ_q - 1) (s₂ := 6 * w - 1) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)
      have hpoly_le1 : (1 / 6 : ℝ) * ((605 / 100 : ℝ) * (6 * τ_q - 1) ^ (4 : ℕ) - (38 / 10 : ℝ) * (6 * τ_q - 1) ^ (5 : ℕ)) ≤
          83 / 1920 := by
        have hm := hpoly_mono ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (show 6 * τ_q - 1 ≤ 1 / 2 by linarith)
        dsimp only at hm; rwa [hval_half] at hm
      obtain ⟨Gq, hGq⟩ : ∃ Gq : ℝ, Gq = (1 / 6 : ℝ) * ((605 / 100 : ℝ) * (6 * τ_q - 1) ^ (4 : ℕ) - (38 / 10 : ℝ) * (6 * τ_q - 1) ^ (5 : ℕ)) := ⟨_, rfl⟩
      obtain ⟨Gw, hGw⟩ : ∃ Gw : ℝ, Gw = (1 / 6 : ℝ) * ((605 / 100 : ℝ) * (6 * w - 1) ^ (4 : ℕ) - (38 / 10 : ℝ) * (6 * w - 1) ^ (5 : ℕ)) := ⟨_, rfl⟩
      rw [← hGq] at hlip hpoly_le1 ⊢
      rw [← hGw] at hlip hpoly_nn hm34
      have hmul : τ_q * Gq + 1 / 12000 ≤ w * Gw + 1 / 10000 := by
        nlinarith only [hlip, hpoly_le1, hpoly_nn, hτ_add, hw_lo, hw_hi, h1, h2]
      exact le_trans hmul hm34
    · push_neg at h2
      have h3τ : 3 * τ_q / (1 - τ_q) ≤ 1 + 1 / 1000000 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have h3τ_ge1 : 1 ≤ 3 * τ_q / (1 - τ_q) := by rw [one_le_div (by linarith)]; linarith
      have hlr_small : logRat3 (3 * τ_q / (1 - τ_q)) ≤ 1 / 1000000 := by
        have h1 := logRat3_lipschitz_and_identities.2.1 le_rfl h3τ_ge1
        have h0 : logRat3 1 = 0 := by unfold logRat3; norm_num
        rw [h0, zero_add] at h1
        linarith only [h1, h3τ]
      have hlip_half := hpoly_lip (s₁ := 1 / 2) (s₂ := 6 * w - 1) (by norm_num) (by norm_num)
        (by linarith) (by linarith) (by linarith)
      rw [hval_half] at hlip_half
      obtain ⟨Gw, hGw⟩ : ∃ Gw : ℝ, Gw = (1 / 6 : ℝ) * ((605 / 100 : ℝ) * (6 * w - 1) ^ (4 : ℕ) - (38 / 10 : ℝ) * (6 * w - 1) ^ (5 : ℕ)) := ⟨_, rfl⟩
      rw [← hGw] at hlip_half hpoly_nn hm34
      obtain ⟨L_q, hLq⟩ : ∃ L_q : ℝ, L_q = logRat3 (3 * τ_q / (1 - τ_q)) := ⟨_, rfl⟩
      have hlr_nn : 0 ≤ L_q := by
        rw [hLq]; exact le_trans (Real.log_nonneg h3τ_ge1) (log_le_logRat3.2.1 h3τ_ge1)
      rw [← hLq] at hlr_small ⊢
      have hτ_hi : τ_q ≤ 1 / 4 + 1 / 100000000 := by linarith only [hτ_add, hw_hi]
      have hmul : τ_q * (83 / 1920 + (327 / 1000 : ℝ) * L_q) + 1 / 12000 ≤ w * Gw + 1 / 10000 := by
        nlinarith only [hlip_half, hlr_small, hlr_nn, hpoly_nn, hτ_add, hw_lo, hw_hi, h2, hτ_hi]
      exact le_trans hmul hm34

-- =========================================================================
-- THEOREM: m = 3 (false) AND m = 4 (true)
-- =========================================================================

private lemma chenB3E3_stieltjes_comb
    {τ u_hia : ℝ} {P₃a Q₃a : ℝ → ℝ}
    (hτ_q : 1 / 4 ≤ τ) (hτ_half : τ ≤ 1 / 2)
    (hQ₃a_le : Q₃a u_hia ≤ 83 / 1920 + 1 / 4800)
    (hP₃a_le3 : P₃a u_hia ≤ 3) :
    let Q₃b : ℝ → ℝ := fun u => (313 / 1000 : ℝ) * (Real.log u - Real.log (1 - u))
    τ * ((1 + 1 / 2000000) * Q₃a u_hia + (1 / 5000000) * (P₃a u_hia + 1)) +
      τ * ((1 + 1 / 2000000) * (Q₃b τ - Q₃b (1 / 4)) + (1 / 5000000) * (5008 / 3000 + 1)) ≤
    chenB3E3Factor τ := by
  intro Q₃b
  have hQb_eval : Q₃b τ - Q₃b (1 / 4) ≤ (313 / 1000 : ℝ) * logRat3 (3 * τ / (1 - τ)) := by
    dsimp [Q₃b]
    have hlog_eq : Real.log τ - Real.log (1 - τ) - (Real.log (1 / 4 : ℝ) - Real.log (1 - 1 / 4 : ℝ)) =
        Real.log (3 * τ / (1 - τ)) := by
      have h1 : (1 - 1 / 4 : ℝ) = 3 / 4 := by norm_num
      have hd1 : τ / (1 - τ) ≠ 0 := ne_of_gt (div_pos (by linarith) (by linarith))
      have hd2 : ((1 / 4 : ℝ) / (3 / 4 : ℝ)) ≠ 0 := by norm_num
      rw [h1, ← Real.log_div (by linarith) (by linarith), ← Real.log_div (by norm_num) (by norm_num),
        ← Real.log_div hd1 hd2]
      congr 1; field_simp
    have hlr := log_le_logRat3.2.1 (show (1 : ℝ) ≤ 3 * τ / (1 - τ) by rw [one_le_div (by linarith)]; linarith)
    have : (313 / 1000 : ℝ) * (Real.log τ - Real.log (1 - τ) - (Real.log (1 / 4 : ℝ) - Real.log (1 - 1 / 4 : ℝ))) ≤
        (313 / 1000 : ℝ) * logRat3 (3 * τ / (1 - τ)) := by
      rw [hlog_eq]; exact mul_le_mul_of_nonneg_left hlr (by norm_num)
    linarith only [this]
  have hQb_nn : 0 ≤ Q₃b τ - Q₃b (1 / 4) := by
    have hder : ∀ u ∈ Set.Icc (1 / 4 : ℝ) τ, HasDerivAt Q₃b ((313 / 1000 : ℝ) / (u * (1 - u))) u :=
      fun u hu => hasDerivAt_const_mul_log_ratio (by linarith [hu.1]) (by linarith [hu.2, hτ_half])
    have hnn : ∀ u ∈ Set.Icc (1 / 4 : ℝ) τ, 0 ≤ (313 / 1000 : ℝ) / (u * (1 - u)) :=
      fun u hu => div_nonneg (by norm_num) (mul_nonneg (by linarith [hu.1]) (by linarith [hu.2, hτ_half]))
    exact sub_nonneg.mpr ((monotoneOn_of_deriv_nonneg_Icc hder hnn) ⟨le_rfl, hτ_q⟩ ⟨hτ_q, le_rfl⟩ hτ_q)
  have h3τ_ge1 : (1 : ℝ) ≤ 3 * τ / (1 - τ) := by rw [one_le_div (by linarith)]; linarith
  have h3τ_le3 : 3 * τ / (1 - τ) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨L_τ, hLτ⟩ : ∃ L_τ : ℝ, L_τ = logRat3 (3 * τ / (1 - τ)) := ⟨_, rfl⟩
  have hlr_nn : 0 ≤ L_τ := by
    rw [hLτ]; exact le_trans (Real.log_nonneg h3τ_ge1) (log_le_logRat3.2.1 h3τ_ge1)
  have hlr_hi : L_τ ≤ 6 / 5 := by
    rw [hLτ]
    refine le_trans (log_le_logRat3.2.2.1 (lt_of_lt_of_le zero_lt_one h3τ_ge1) h3τ_le3) ?_
    unfold logRat3; norm_num
  have he3_eq : chenB3E3Factor τ = τ * (83 / 1920 + (327 / 1000 : ℝ) * L_τ) + 1 / 12000 := by
    rw [hLτ]; unfold chenB3E3Factor
    rw [if_neg (by linarith : ¬ τ ≤ 1 / 6)]
    split_ifs with hle4
    · have heq4 : τ = 1 / 4 := le_antisymm hle4 hτ_q
      rw [heq4]; unfold logRat3; norm_num
    · rfl
  rw [← hLτ] at hQb_eval
  rw [he3_eq]
  have h1 : τ * ((1 + 1 / 2000000) * Q₃a u_hia + (1 / 5000000) * (P₃a u_hia + 1)) ≤
      τ * (83 / 1920 + 1 / 4500) := by
    nlinarith only [hQ₃a_le, hP₃a_le3, hτ_q, hτ_half]
  have h2 : τ * ((1 + 1 / 2000000) * (Q₃b τ - Q₃b (1 / 4)) + (1 / 5000000) * (5008 / 3000 + 1)) ≤
      (314 / 1000 : ℝ) * τ * L_τ + 1 / 500000 := by
    have hm := mul_le_mul_of_nonneg_left hQb_eval (show 0 ≤ τ * (1 + 1 / 2000000) by linarith)
    nlinarith only [hm, hQb_nn, hlr_nn, hlr_hi, hτ_q, hτ_half]
  by_cases hτ3 : τ ≤ 3 / 10
  · nlinarith only [h1, h2, hlr_nn, hτ_q, hτ3]
  · push_neg at hτ3
    have hlr_ge : (1 / 4 : ℝ) ≤ L_τ := by
      rw [hLτ]
      have h97 : (9 / 7 : ℝ) ≤ 3 * τ / (1 - τ) := by rw [le_div_iff₀ (by linarith)]; linarith
      refine le_trans ?_ (log_le_logRat3.2.2.1 (by norm_num) h97)
      unfold logRat3; norm_num
    nlinarith only [h1, h2, hlr_ge, hτ3, hτ_half]

set_option maxHeartbeats 400000 in
private lemma rosserErrAtDepth_B3_m3_only
    {w₀ : ℕ} (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ)) :
    ∀ (z' D' : ℕ), 2 ≤ D' → z' ^ (2 : ℕ) ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      (z' ^ (6 : ℕ) ≤ D' → rosserErrAtDepth 3 false 3 D' 1 L = 0) ∧
      rosserErrAtDepth 3 false 3 D' 1 L ≤ chenB3E3Factor τ * rosserPrimeDensity L := by
  rcases w0_large_cutoff_estimates hw₀ with ⟨hw₀_ge, hw₀5, _, _⟩
  have hm2 := (rosserErrAtDepth_B3_m0_m1_m2 hw₀).2.2.2
  have hnil_of_le : ∀ {z' : ℕ}, z' ≤ w₀ → rosserPrimeList w₀ z' = [] := by
    intro z' hz'; unfold rosserPrimeList; rw [Finset.Ioc_eq_empty (by omega), Finset.filter_empty]; simp
  have hV_nn_all : ∀ z' : ℕ, 0 ≤ rosserPrimeDensity (rosserPrimeList w₀ z') := by
    intro z'; by_cases h : z' ≤ w₀
    · rw [hnil_of_le h]; simp [rosserPrimeDensity]
    · exact le_of_lt (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (by omega)).2.2
  have hpow_vanish : ∀ (m : ℕ) (b : Bool) (z' D' : ℕ), z' ^ (m + 3) ≤ D' →
      rosserErrAtDepth m b 3 D' 1 (rosserPrimeList w₀ z') = 0 := by
    intro m b z' D' hpow
    refine rosserErrAtDepth_structural_laws.2.2.2.2 (by omega : 1 ≤ 3) m b D' _ ?_ ?_
    · exact fun p hp => (rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.1 p hp |>.2.2.one_le
    · exact fun p hp => le_trans (Nat.pow_le_pow_left
        ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.1 p hp).2.1 _) hpow
  have hm3 : ∀ (z' D' : ℕ), 2 ≤ D' → z' ^ (2 : ℕ) ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      (z' ^ (6 : ℕ) ≤ D' → rosserErrAtDepth 3 false 3 D' 1 L = 0) ∧
      rosserErrAtDepth 3 false 3 D' 1 L ≤ chenB3E3Factor τ * rosserPrimeDensity L := by
    intro z' D' hD2 hz2
    have hLD_pos : 0 < Real.log (D' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D'))
    have hτ_le_half : Real.log (z' : ℝ) / Real.log (D' : ℝ) ≤ 1 / 2 := by
      rcases eq_or_lt_of_le (Nat.zero_le z') with rfl | hpos
      · simp
      · rw [div_le_iff₀ hLD_pos]
        have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hz2 : ((z' ^ (2 : ℕ) : ℕ) : ℝ) ≤ (D' : ℝ))
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1; linarith
    have he3_nn : ∀ x : ℝ, x ≤ 1 / 2 → 0 ≤ chenB3E3Factor x := by
      intro x hx; unfold chenB3E3Factor
      split_ifs with h1 h2
      · exact le_rfl
      · push_neg at h1
        have hs : 0 ≤ 6 * x - 1 ∧ 6 * x - 1 ≤ 1 / 2 := ⟨by linarith, by linarith⟩
        have hrew : (605 / 100 : ℝ) * (6 * x - 1) ^ (4 : ℕ) - (38 / 10 : ℝ) * (6 * x - 1) ^ (5 : ℕ) =
            (6 * x - 1) ^ (4 : ℕ) * (605 / 100 - (38 / 10) * (6 * x - 1)) := by ring
        rw [hrew]
        have : 0 ≤ 605 / 100 - (38 / 10) * (6 * x - 1) := by linarith [hs.2]
        have : 0 < x := by linarith
        positivity
      · push_neg at h2
        have hg : 1 ≤ 3 * x / (1 - x) := by rw [one_le_div (by linarith)]; linarith
        have : 0 ≤ logRat3 (3 * x / (1 - x)) := le_trans (Real.log_nonneg hg) (log_le_logRat3.2.1 hg)
        have : 0 < x := by linarith
        positivity
    by_cases hwz : z' ≤ w₀
    · rw [hnil_of_le hwz]
      exact ⟨fun _ => by simp [rosserErrAtDepth],
        by simp only [rosserErrAtDepth, rosserPrimeDensity, mul_one]; exact he3_nn _ hτ_le_half⟩
    · push_neg at hwz
      by_cases hz6 : z' ^ (6 : ℕ) ≤ D'
      · exact ⟨fun _ => hpow_vanish 3 false z' D' hz6,
          by rw [hpow_vanish 3 false z' D' hz6]; exact mul_nonneg (he3_nn _ hτ_le_half) (hV_nn_all z')⟩
      · push_neg at hz6
        obtain ⟨V, hV_eq⟩ : ∃ V : ℝ, V = rosserPrimeDensity (rosserPrimeList w₀ z') := ⟨_, rfl⟩
        have hV_pos : 0 < V := by rw [hV_eq]; exact (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (le_of_lt hwz)).2.2
        obtain ⟨τ, hτ_eq⟩ : ∃ τ : ℝ, τ = Real.log (z' : ℝ) / Real.log (D' : ℝ) := ⟨_, rfl⟩
        have hτ_gt : (1 / 6 : ℝ) < τ := by
          rw [hτ_eq, lt_div_iff₀ hLD_pos]
          have h1 := Real.log_lt_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hz6 : (D' : ℝ) < ((z' ^ (6 : ℕ) : ℕ) : ℝ))
          rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1; linarith
        have hτ_half : τ ≤ 1 / 2 := by rwa [← hτ_eq] at hτ_le_half
        have hLD_ge : (200000000 : ℝ) ≤ Real.log (D' : ℝ) :=
          le_trans (by norm_num) (div_log_ratio_shift_le hw₀ hwz hz2).2.2.2.1
        let err₃ : ℕ → ℝ := fun q => rosserErrAtDepth 2 true 3 (D' / q) 1 (rosserPrimeList w₀ (q - 1))
        rcases rosser_cutoff_unroll (k := 6) (by omega) hD2 hz6 hwz err₃
          (fun q hqw hqz hqm1 => (hm2 (q - 1) (D' / q)
            (div_log_ratio_shift_le hw₀ hqw (le_trans (Nat.pow_le_pow_left hqz 2) hz2)).2.1).1 hqm1)
          with ⟨ha_le_z, hsum_cut, ha1_lo⟩
        let a := max w₀ (natRootFloor 6 D')
        rcases rosser_split_interval_at_log ha_le_z hD2 (1 / 4 : ℝ) (fun q => (1 / ((q : ℝ) - 1)) * err₃ q)
          with ⟨ham, hmz, hsum_split, hms_hi, hms1_lo⟩
        let m_s := max a (min z' (Nat.floor (Real.exp ((1 / 4 : ℝ) * Real.log (D' : ℝ)))))
        let P₃a : ℝ → ℝ := fun u => (6 * u - 1) ^ (3 : ℕ) * ((242 / 10 : ℝ) - 19 * (6 * u - 1)) + 1 / 400
        let Q₃a : ℝ → ℝ := fun u =>
          (1 / 6 : ℝ) * ((605 / 100 : ℝ) * (6 * u - 1) ^ (4 : ℕ) - (38 / 10 : ℝ) * (6 * u - 1) ^ (5 : ℕ)) +
            (1 / 400 : ℝ) * (u - 1 / 6)
        have herr₃_nn : ∀ {x y : ℕ}, ∀ q ∈ (Finset.Ioc x y).filter Nat.Prime, 0 ≤ err₃ q := fun q _ =>
          rosserErrAtDepth_structural_laws.2.2.1 2 true 3 (D' / q) _ 1 fun p hp =>
            le_trans (by omega : 3 ≤ w₀) (le_of_lt ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ (q - 1) 3 0).2.2.1 p hp).1)
        have herr₃_cap : ∀ q : ℕ, w₀ < q → q ≤ z' → err₃ q ≤ 1 * rosserPrimeDensity (rosserPrimeList w₀ (q - 1)) := by
          intro q hqw hqz
          have hq2 := le_trans (Nat.pow_le_pow_left hqz 2) hz2
          rcases div_log_ratio_shift_le hw₀ hqw hq2 with ⟨_, hdiv2, _, _, hu_pos, hu_h, _, _, hτq_add⟩
          have hw_le1 : (Real.log (q : ℝ) / Real.log (D' : ℝ)) / (1 - Real.log (q : ℝ) / Real.log (D' : ℝ)) ≤ 1 :=
            (div_le_one (by linarith)).mpr (by linarith)
          exact le_trans (hm2 (q - 1) (D' / q) hdiv2).2
            (mul_le_mul_of_nonneg_right (chenB3E2Factor_shift_le.1 _ (by linarith only [hτq_add, hw_le1])) (hV_nn_all _))
        have hP₃a_nn : ∀ u ∈ Set.Icc (1 / 6 : ℝ) (1 / 4), 0 ≤ P₃a u := by
          intro u hu; dsimp [P₃a]
          have : 0 ≤ 6 * u - 1 := by linarith [hu.1]
          have : 0 < (242 / 10 : ℝ) - 19 * (6 * u - 1) := by linarith [hu.2]
          positivity
        have hQ₃a_der : ∀ u ∈ Set.Icc (1 / 6 : ℝ) (1 / 4), HasDerivAt Q₃a (P₃a u) u := by
          intro u _; dsimp [Q₃a, P₃a]
          have hs : HasDerivAt (fun x : ℝ => 6 * x - 1) 6 u := by
            convert ((hasDerivAt_id' u).const_mul 6).sub_const 1 using 1; ring
          have h1 := (hs.pow 4).const_mul (605 / 100 : ℝ)
          have h2 := (hs.pow 5).const_mul (38 / 10 : ℝ)
          have hlin : HasDerivAt (fun x : ℝ => (1 / 400 : ℝ) * (x - 1 / 6)) (1 / 400) u := by
            convert ((hasDerivAt_id' u).sub_const (1 / 6 : ℝ)).const_mul (1 / 400 : ℝ) using 1; ring
          convert ((h1.sub h2).const_mul (1 / 6 : ℝ)).add hlin using 1; ring
        have hP₃a_mono : MonotoneOn P₃a (Set.Icc (1 / 6 : ℝ) (1 / 4)) := by
          let P₃a' : ℝ → ℝ := fun u => 6 * (6 * u - 1) ^ (2 : ℕ) * ((726 / 10 : ℝ) - 76 * (6 * u - 1))
          refine monotoneOn_of_deriv_nonneg_Icc (f' := P₃a') (fun u _ => ?_) (fun u hu => ?_)
          · have hs : HasDerivAt (fun x : ℝ => 6 * x - 1) 6 u := by
              convert ((hasDerivAt_id' u).const_mul 6).sub_const 1 using 1; ring
            have h1 := (hs.pow 3).const_mul (242 / 10 : ℝ)
            have h2 := (hs.pow 4).const_mul (19 : ℝ)
            have hexp : P₃a = fun x => (242 / 10 : ℝ) * (6 * x - 1) ^ (3 : ℕ) - 19 * (6 * x - 1) ^ (4 : ℕ) + 1 / 400 := by
              ext x; dsimp [P₃a]; ring
            rw [hexp]; dsimp only [P₃a']
            convert ((h1.sub h2).add_const (1 / 400 : ℝ)) using 1; ring
          · dsimp [P₃a']
            have : 0 < (726 / 10 : ℝ) - 76 * (6 * u - 1) := by linarith [hu.2]
            positivity
        let u_hia := min τ (1 / 4)
        have huhia_lo : (1 / 6 : ℝ) ≤ u_hia := le_min (le_of_lt hτ_gt) (by norm_num)
        have huhia_hi : u_hia ≤ 1 / 4 := min_le_right _ _
        have hsub_a : Set.Icc (1 / 6 : ℝ) u_hia ⊆ Set.Icc (1 / 6 : ℝ) (1 / 4) :=
          fun x hx => ⟨hx.1, le_trans hx.2 huhia_hi⟩
        have hpeel_a := (rosser_uSpace_stieltjes_peel_step hw₀ (le_max_left _ _) hmz hwz hLD_ge
          (u_lo := 1 / 6) (u_hi := u_hia) (M_err := 1) (by norm_num) huhia_lo (by norm_num)
          (ha1_lo m_s)
          (fun hab1 => le_min (by
            rw [hτ_eq]
            exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hmz)) (le_of_lt hLD_pos))
            (hms_hi hab1))
          err₃ P₃a Q₃a herr₃_nn
          (fun hab1 _ => by
            have := herr₃_cap (a + 1) (lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self a)) (le_trans hab1 hmz)
            simpa only [Nat.add_sub_cancel] using this)
          (fun q hq => by
            rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1 with ⟨hq1, hq2⟩
            have hqw : w₀ < q := lt_trans (lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self a)) hq1
            have hqz : q ≤ z' := le_trans hq2 hmz
            rcases div_log_ratio_shift_le hw₀ hqw (le_trans (Nat.pow_le_pow_left hqz 2) hz2) with
              ⟨_, hdiv2, _, _, _, _, _, hτq_mul, hτq_add⟩
            have hu_lo : (1 / 6 : ℝ) ≤ Real.log (q : ℝ) / Real.log (D' : ℝ) :=
              le_trans (ha1_lo m_s (le_trans (le_of_lt hq1) hq2))
                (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hq1))) (le_of_lt hLD_pos))
            have hu_hi : Real.log (q : ℝ) / Real.log (D' : ℝ) ≤ 1 / 4 :=
              le_trans (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hq2)) (le_of_lt hLD_pos))
                (hms_hi (le_trans (le_of_lt hq1) hq2))
            exact le_trans (hm2 (q - 1) (D' / q) hdiv2).2
              (mul_le_mul_of_nonneg_right (chenB3E2Factor_shift_le.2.1 hu_lo hu_hi hτq_mul hτq_add) (hV_nn_all _)))
          (fun u hu => hP₃a_nn u (hsub_a hu))
          (fun u hu => hQ₃a_der u (hsub_a hu))).1 (hP₃a_mono.mono hsub_a)
        rw [← hτ_eq, ← hV_eq] at hpeel_a
        have hQ₃a_0 : Q₃a (1 / 6) = 0 := by dsimp [Q₃a]; norm_num
        rw [hQ₃a_0, sub_zero] at hpeel_a
        have hP₃a_le3 : P₃a u_hia ≤ 3 := by
          have := hP₃a_mono (hsub_a ⟨huhia_lo, le_rfl⟩) ⟨by norm_num, le_rfl⟩ huhia_hi
          have hval : P₃a (1 / 4) ≤ 3 := by dsimp [P₃a]; norm_num
          linarith only [this, hval]
        have hQ₃a_le : Q₃a u_hia ≤ 83 / 1920 + 1 / 4800 := by
          have hm := monotoneOn_of_deriv_nonneg_Icc hQ₃a_der hP₃a_nn
          have := hm (hsub_a ⟨huhia_lo, le_rfl⟩) ⟨by norm_num, le_rfl⟩ huhia_hi
          have hval : Q₃a (1 / 4) = 83 / 1920 + 1 / 4800 := by dsimp [Q₃a]; norm_num
          linarith only [this, hval]
        have hQ₃a_nn : 0 ≤ Q₃a u_hia := by
          rw [← hQ₃a_0]
          exact (monotoneOn_of_deriv_nonneg_Icc hQ₃a_der hP₃a_nn) ⟨le_rfl, by norm_num⟩ (hsub_a ⟨huhia_lo, le_rfl⟩) huhia_lo
        refine ⟨fun h => absurd h (not_le_of_gt hz6), ?_⟩
        rw [(rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.2.2.1 2, hsum_cut, hsum_split, ← hτ_eq, ← hV_eq]
        by_cases hτ_q : τ < 1 / 4
        · have hms_eq_z : m_s = z' := by
            by_contra hne
            have hlt : m_s + 1 ≤ z' := by omega
            have hu1 := hms1_lo hlt
            have hle : Real.log ((m_s + 1 : ℕ) : ℝ) / Real.log (D' : ℝ) ≤ τ := by
              rw [hτ_eq]
              exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hlt)) (le_of_lt hLD_pos)
            linarith only [hu1, hle, hτ_q]
          dsimp only [m_s, a] at hms_eq_z
          rw [hms_eq_z] at hpeel_a ⊢
          rw [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, add_zero]
          have huhia_eq : u_hia = τ := min_eq_left (le_of_lt hτ_q)
          rw [huhia_eq] at hpeel_a hP₃a_le3 hQ₃a_le hQ₃a_nn
          have hcomb : τ * ((1 + 1 / 2000000) * Q₃a τ + (1 / 5000000) * (P₃a τ + 1)) ≤ chenB3E3Factor τ := by
            unfold chenB3E3Factor
            rw [if_neg (not_le.mpr hτ_gt), if_pos (le_of_lt hτ_q)]
            have hP_nn : 0 ≤ P₃a τ := hP₃a_nn τ ⟨le_of_lt hτ_gt, le_of_lt hτ_q⟩
            have hQ_exp : τ * Q₃a τ =
                τ * ((1 / 6 : ℝ) * ((605 / 100 : ℝ) * (6 * τ - 1) ^ (4 : ℕ) - (38 / 10 : ℝ) * (6 * τ - 1) ^ (5 : ℕ))) +
                  τ * (1 / 400 : ℝ) * (τ - 1 / 6) := by
              dsimp [Q₃a]; ring
            have hrem : τ * (1 / 400 : ℝ) * (τ - 1 / 6) ≤ (1 / 4 : ℝ) * (1 / 400) * (1 / 4 - 1 / 6) := by
              nlinarith only [hτ_gt, hτ_q]
            nlinarith only [hQ_exp, hrem, hQ₃a_le, hQ₃a_nn, hP₃a_le3, hP_nn, hτ_gt, hτ_q]
          exact le_trans hpeel_a (mul_le_mul_of_nonneg_right hcomb (le_of_lt hV_pos))
        · push_neg at hτ_q
          let P₃b : ℝ → ℝ := fun u => (313 / 1000 : ℝ) / (u * (1 - u))
          let Q₃b : ℝ → ℝ := fun u => (313 / 1000 : ℝ) * (Real.log u - Real.log (1 - u))
          have hP₃b_nn : ∀ u ∈ Set.Icc (1 / 4 : ℝ) τ, 0 ≤ P₃b u := fun u hu => by
            dsimp [P₃b]; have hu0 : 0 < u := by linarith [hu.1]
            have hu1 : 0 < 1 - u := by linarith [hu.2, hτ_half]
            positivity
          have hQ₃b_der : ∀ u ∈ Set.Icc (1 / 4 : ℝ) τ, HasDerivAt Q₃b (P₃b u) u := fun u hu =>
            hasDerivAt_const_mul_log_ratio (by linarith [hu.1]) (by linarith [hu.2, hτ_half])
          have hP₃b_anti : AntitoneOn P₃b (Set.Icc (1 / 4 : ℝ) τ) :=
            (antitoneOn_const_div_mul_one_sub (c := 313 / 1000) (a := 1 / 4) (b := 1 / 2)
              (by norm_num) (by norm_num) le_rfl).mono (fun x hx => ⟨hx.1, le_trans hx.2 hτ_half⟩)
          have hpeel_b := (rosser_uSpace_stieltjes_peel_step hw₀ (le_trans (le_max_left _ _) ham) (le_refl z') hwz hLD_ge
            (u_lo := 1 / 4) (u_hi := τ) (M_err := 1) (by norm_num) hτ_q (by norm_num)
            hms1_lo (fun _ => by rw [hτ_eq]) err₃ P₃b Q₃b herr₃_nn
            (fun hab1 _ => by
              have := herr₃_cap (m_s + 1) (lt_of_le_of_lt (le_trans (le_max_left _ _) ham) (Nat.lt_succ_self m_s)) hab1
              simpa only [Nat.add_sub_cancel] using this)
            (fun q hq => by
              rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1 with ⟨hq1, hq2⟩
              have hqw : w₀ < q := lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) ham) (Nat.lt_succ_self m_s)) hq1
              rcases div_log_ratio_shift_le hw₀ hqw (le_trans (Nat.pow_le_pow_left hq2 2) hz2) with
                ⟨_, hdiv2, _, _, _, hu_half, _, hτq_mul, _⟩
              have hu_lo : (1 / 4 : ℝ) ≤ Real.log (q : ℝ) / Real.log (D' : ℝ) :=
                le_trans (hms1_lo (le_trans (le_of_lt hq1) hq2))
                  (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hq1))) (le_of_lt hLD_pos))
              exact le_trans (hm2 (q - 1) (D' / q) hdiv2).2
                (mul_le_mul_of_nonneg_right (chenB3E2Factor_shift_le.2.2 hu_lo hu_half hτq_mul) (hV_nn_all _)))
            hP₃b_nn hQ₃b_der).2 hP₃b_anti
          rw [← hτ_eq, ← hV_eq] at hpeel_b
          have hPb_val : P₃b (1 / 4) = 5008 / 3000 := by dsimp [P₃b]; norm_num
          have hcomb :
              τ * ((1 + 1 / 2000000) * Q₃a u_hia + (1 / 5000000) * (P₃a u_hia + 1)) +
              τ * ((1 + 1 / 2000000) * (Q₃b τ - Q₃b (1 / 4)) + (1 / 5000000) * (P₃b (1 / 4) + 1)) ≤
                chenB3E3Factor τ := by
            rw [hPb_val]
            exact chenB3E3_stieltjes_comb hτ_q hτ_half hQ₃a_le hP₃a_le3
          calc (∑ q ∈ (Finset.Ioc a m_s).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * err₃ q) +
                (∑ q ∈ (Finset.Ioc m_s z').filter Nat.Prime, (1 / ((q : ℝ) - 1)) * err₃ q)
              ≤ (τ * ((1 + 1 / 2000000) * Q₃a u_hia + (1 / 5000000) * (P₃a u_hia + 1)) +
                  τ * ((1 + 1 / 2000000) * (Q₃b τ - Q₃b (1 / 4)) + (1 / 5000000) * (P₃b (1 / 4) + 1))) * V := by
                have := add_le_add hpeel_a hpeel_b; linarith only [this]
            _ ≤ chenB3E3Factor τ * V := mul_le_mul_of_nonneg_right hcomb (le_of_lt hV_pos)
  exact hm3

private lemma rosserErrAtDepth_B3_m4_only
    {w₀ : ℕ} (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ)) :
    ∀ (z' D' : ℕ), 2 ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      (z' ^ (7 : ℕ) ≤ D' → rosserErrAtDepth 4 true 3 D' 1 L = 0) ∧
      rosserErrAtDepth 4 true 3 D' 1 L ≤ (55 / 1000 : ℝ) * chenB3Phi5 τ * rosserPrimeDensity L := by
  rcases w0_large_cutoff_estimates hw₀ with ⟨hw₀_ge, hw₀5, _, _⟩
  have htop_red := (rosserErrAtDepth_B3_m0_m1_m2 hw₀).2.1
  have hm3 := rosserErrAtDepth_B3_m3_only hw₀
  have hnil_of_le : ∀ {z' : ℕ}, z' ≤ w₀ → rosserPrimeList w₀ z' = [] := by
    intro z' hz'; unfold rosserPrimeList; rw [Finset.Ioc_eq_empty (by omega), Finset.filter_empty]; simp
  have hV_nn_all : ∀ z' : ℕ, 0 ≤ rosserPrimeDensity (rosserPrimeList w₀ z') := by
    intro z'; by_cases h : z' ≤ w₀
    · rw [hnil_of_le h]; simp [rosserPrimeDensity]
    · exact le_of_lt (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (by omega)).2.2
  have hpow_vanish : ∀ (m : ℕ) (b : Bool) (z' D' : ℕ), z' ^ (m + 3) ≤ D' →
      rosserErrAtDepth m b 3 D' 1 (rosserPrimeList w₀ z') = 0 := by
    intro m b z' D' hpow
    refine rosserErrAtDepth_structural_laws.2.2.2.2 (by omega : 1 ≤ 3) m b D' _ ?_ ?_
    · exact fun p hp => (rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.1 p hp |>.2.2.one_le
    · exact fun p hp => le_trans (Nat.pow_le_pow_left
        ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.1 p hp).2.1 _) hpow
  -- Part 2: m = 4 (true)
  have hm4 : ∀ (z' D' : ℕ), 2 ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      (z' ^ (7 : ℕ) ≤ D' → rosserErrAtDepth 4 true 3 D' 1 L = 0) ∧
      rosserErrAtDepth 4 true 3 D' 1 L ≤ (55 / 1000 : ℝ) * chenB3Phi5 τ * rosserPrimeDensity L := by
    have hm4_cap : ∀ (z_c D' : ℕ), 2 ≤ D' → z_c ^ (3 : ℕ) ≤ D' →
        let t_c := Real.log (z_c : ℝ) / Real.log (D' : ℝ)
        rosserErrAtDepth 4 true 3 D' 1 (rosserPrimeList w₀ z_c) ≤
          (55 / 1000 : ℝ) * (243 * t_c ^ (5 : ℕ)) * rosserPrimeDensity (rosserPrimeList w₀ z_c) := by
      intro z_c D' hD2 hzc3
      have hLD_pos : 0 < Real.log (D' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D'))
      have htc_nn : 0 ≤ Real.log (z_c : ℝ) / Real.log (D' : ℝ) := by
        by_cases hz0 : z_c = 0
        · subst hz0; simp
        · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z_c))) (le_of_lt hLD_pos)
      have htc_third : Real.log (z_c : ℝ) / Real.log (D' : ℝ) ≤ 1 / 3 := by
        rcases eq_or_lt_of_le (Nat.zero_le z_c) with rfl | hpos
        · simp
        · rw [div_le_iff₀ hLD_pos]
          have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hzc3 : ((z_c ^ (3 : ℕ) : ℕ) : ℝ) ≤ (D' : ℝ))
          rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1; linarith
      by_cases hwz : z_c ≤ w₀
      · rw [hnil_of_le hwz]; simp only [rosserErrAtDepth, rosserPrimeDensity, mul_one]; positivity
      · push_neg at hwz
        by_cases hz7 : z_c ^ (7 : ℕ) ≤ D'
        · rw [hpow_vanish 4 true z_c D' hz7]; have := hV_nn_all z_c; positivity
        · push_neg at hz7
          obtain ⟨V_c, hVc_eq⟩ : ∃ V_c : ℝ, V_c = rosserPrimeDensity (rosserPrimeList w₀ z_c) := ⟨_, rfl⟩
          have hVc_pos : 0 < V_c := by rw [hVc_eq]; exact (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (le_of_lt hwz)).2.2
          obtain ⟨t_c, htc_eq⟩ : ∃ t_c : ℝ, t_c = Real.log (z_c : ℝ) / Real.log (D' : ℝ) := ⟨_, rfl⟩
          have htc_gt : (1 / 7 : ℝ) < t_c := by
            rw [htc_eq, lt_div_iff₀ hLD_pos]
            have h1 := Real.log_lt_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hz7 : (D' : ℝ) < ((z_c ^ (7 : ℕ) : ℕ) : ℝ))
            rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1; linarith
          have htc_hi : t_c ≤ 1 / 3 := by rwa [← htc_eq] at htc_third
          have hzc2 : z_c ^ (2 : ℕ) ≤ D' :=
            le_trans (Nat.pow_le_pow_right (by omega : 1 ≤ z_c) (by omega : 2 ≤ 3)) hzc3
          have hLD_ge : (200000000 : ℝ) ≤ Real.log (D' : ℝ) :=
            le_trans (by norm_num) (div_log_ratio_shift_le hw₀ hwz hzc2).2.2.2.1
          let err₄ : ℕ → ℝ := fun q => rosserErrAtDepth 3 false 3 (D' / q) 1 (rosserPrimeList w₀ (q - 1))
          have hqm1_sq : ∀ {q : ℕ}, 0 < q → q ≤ z_c → (q - 1) ^ (2 : ℕ) ≤ D' / q := fun {q} hqp hqz => by
            rw [Nat.le_div_iff_mul_le hqp]
            calc (q - 1) ^ (2 : ℕ) * q ≤ q ^ (2 : ℕ) * q := Nat.mul_le_mul_right q (Nat.pow_le_pow_left (Nat.sub_le q 1) 2)
              _ = q ^ (3 : ℕ) := by ring
              _ ≤ D' := le_trans (Nat.pow_le_pow_left hqz 3) hzc3
          rcases rosser_cutoff_unroll (k := 7) (by omega) hD2 hz7 hwz err₄
            (fun q hqw hqz hqm1 => (hm3 (q - 1) (D' / q)
              (div_log_ratio_shift_le hw₀ hqw (le_trans (Nat.pow_le_pow_left hqz 2) hzc2)).2.1
              (hqm1_sq (by omega) hqz)).1 hqm1)
            with ⟨ha_le_z, hsum_cut, ha1_lo⟩
          let a := max w₀ (natRootFloor 7 D')
          rcases rosser_split_interval_at_log ha_le_z hD2 (1 / 5 : ℝ) (fun q => (1 / ((q : ℝ) - 1)) * err₄ q)
            with ⟨ham, hmz, hsum_split, hms_hi, hms1_lo⟩
          let m_s := max a (min z_c (Nat.floor (Real.exp ((1 / 5 : ℝ) * Real.log (D' : ℝ)))))
          let P₄a : ℝ → ℝ := fun u => 5 * (7 * u - 1) ^ (3 : ℕ) + 1 / 100
          let Q₄a : ℝ → ℝ := fun u => (5 / 28 : ℝ) * (7 * u - 1) ^ (4 : ℕ) + (1 / 100 : ℝ) * (u - 1 / 7)
          have herr₄_nn : ∀ {x y : ℕ}, ∀ q ∈ (Finset.Ioc x y).filter Nat.Prime, 0 ≤ err₄ q := fun q _ =>
            rosserErrAtDepth_structural_laws.2.2.1 3 false 3 (D' / q) _ 1 fun p hp =>
              le_trans (by omega : 3 ≤ w₀) (le_of_lt ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ (q - 1) 3 0).2.2.1 p hp).1)
          have herr₄_cap : ∀ q : ℕ, w₀ < q → q ≤ z_c → err₄ q ≤ 1 * rosserPrimeDensity (rosserPrimeList w₀ (q - 1)) := by
            intro q hqw hqz
            have hq2 := le_trans (Nat.pow_le_pow_left hqz 2) hzc2
            rcases div_log_ratio_shift_le hw₀ hqw hq2 with ⟨_, hdiv2, _, _, _, _, hτq_nn, _, hτq_add⟩
            have hu_third : Real.log (q : ℝ) / Real.log (D' : ℝ) ≤ 1 / 3 :=
              le_trans (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hqz)) (le_of_lt hLD_pos)) htc_third
            have hw_half : (Real.log (q : ℝ) / Real.log (D' : ℝ)) / (1 - Real.log (q : ℝ) / Real.log (D' : ℝ)) ≤ 1 / 2 := by
              rw [div_le_iff₀ (by linarith)]; linarith
            exact le_trans (hm3 (q - 1) (D' / q) hdiv2 (hqm1_sq (by omega) hqz)).2
              (mul_le_mul_of_nonneg_right (chenB3E3Factor_shift_le.1 _ hτq_nn (by linarith only [hτq_add, hw_half])) (hV_nn_all _))
          have hP₄a_nn : ∀ u ∈ Set.Icc (1 / 7 : ℝ) (1 / 5), 0 ≤ P₄a u := fun u hu => by
            dsimp [P₄a]
            exact add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith [hu.1]) 3)) (by norm_num)
          have hQ₄a_der : ∀ u ∈ Set.Icc (1 / 7 : ℝ) (1 / 5), HasDerivAt Q₄a (P₄a u) u := fun u _ => by
            dsimp [Q₄a, P₄a]
            have hs : HasDerivAt (fun x : ℝ => 7 * x - 1) 7 u := by
              convert ((hasDerivAt_id' u).const_mul 7).sub_const 1 using 1; ring
            have hlin : HasDerivAt (fun x : ℝ => (1 / 100 : ℝ) * (x - 1 / 7)) (1 / 100) u := by
              convert ((hasDerivAt_id' u).sub_const (1 / 7 : ℝ)).const_mul (1 / 100 : ℝ) using 1; ring
            convert ((hs.pow 4).const_mul (5 / 28 : ℝ)).add hlin using 1; ring
          have hP₄a_mono : MonotoneOn P₄a (Set.Icc (1 / 7 : ℝ) (1 / 5)) := fun x hx y _ hxy => by
            dsimp [P₄a]
            have hp : (7 * x - 1) ^ (3 : ℕ) ≤ (7 * y - 1) ^ (3 : ℕ) :=
              pow_le_pow_left₀ (by linarith [hx.1]) (by linarith) 3
            linarith only [hp]
          let u_hia := min t_c (1 / 5)
          have huhia_lo : (1 / 7 : ℝ) ≤ u_hia := le_min (le_of_lt htc_gt) (by norm_num)
          have huhia_hi : u_hia ≤ 1 / 5 := min_le_right _ _
          have hsub_a : Set.Icc (1 / 7 : ℝ) u_hia ⊆ Set.Icc (1 / 7 : ℝ) (1 / 5) :=
            fun x hx => ⟨hx.1, le_trans hx.2 huhia_hi⟩
          have hpeel_a := (rosser_uSpace_stieltjes_peel_step hw₀ (le_max_left _ _) hmz hwz hLD_ge
            (u_lo := 1 / 7) (u_hi := u_hia) (M_err := 1) (by norm_num) huhia_lo (by norm_num)
            (ha1_lo m_s)
            (fun hab1 => le_min (by
              rw [htc_eq]
              exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hmz)) (le_of_lt hLD_pos))
              (hms_hi hab1))
            err₄ P₄a Q₄a herr₄_nn
            (fun hab1 _ => by
              have := herr₄_cap (a + 1) (lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self a)) (le_trans hab1 hmz)
              simpa only [Nat.add_sub_cancel] using this)
            (fun q hq => by
              rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1 with ⟨hq1, hq2⟩
              have hqw : w₀ < q := lt_trans (lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self a)) hq1
              have hqz : q ≤ z_c := le_trans hq2 hmz
              rcases div_log_ratio_shift_le hw₀ hqw (le_trans (Nat.pow_le_pow_left hqz 2) hzc2) with
                ⟨_, hdiv2, _, _, _, _, hτq_nn, _, hτq_add⟩
              have hu_lo : (1 / 7 : ℝ) ≤ Real.log (q : ℝ) / Real.log (D' : ℝ) :=
                le_trans (ha1_lo m_s (le_trans (le_of_lt hq1) hq2))
                  (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hq1))) (le_of_lt hLD_pos))
              have hu_hi : Real.log (q : ℝ) / Real.log (D' : ℝ) ≤ 1 / 5 :=
                le_trans (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hq2)) (le_of_lt hLD_pos))
                  (hms_hi (le_trans (le_of_lt hq1) hq2))
              exact le_trans (hm3 (q - 1) (D' / q) hdiv2 (hqm1_sq (by omega) hqz)).2
                (mul_le_mul_of_nonneg_right (chenB3E3Factor_shift_le.2.1 hu_lo hu_hi hτq_nn hτq_add) (hV_nn_all _)))
            (fun u hu => hP₄a_nn u (hsub_a hu))
            (fun u hu => hQ₄a_der u (hsub_a hu))).1 (hP₄a_mono.mono hsub_a)
          rw [← htc_eq, ← hVc_eq] at hpeel_a
          have hQ₄a_0 : Q₄a (1 / 7) = 0 := by dsimp [Q₄a]; norm_num
          rw [hQ₄a_0, sub_zero] at hpeel_a
          have hP₄a_le1 : P₄a u_hia ≤ 1 := by
            have := hP₄a_mono (hsub_a ⟨huhia_lo, le_rfl⟩) ⟨by norm_num, le_rfl⟩ huhia_hi
            have hval : P₄a (1 / 5) ≤ 1 := by dsimp [P₄a]; norm_num
            linarith only [this, hval]
          have hP₄a_uhia_nn : 0 ≤ P₄a u_hia := hP₄a_nn u_hia (hsub_a ⟨huhia_lo, le_rfl⟩)
          have hQ₄a_le : Q₄a u_hia ≤ 9 / 1750 := by
            have hm := monotoneOn_of_deriv_nonneg_Icc hQ₄a_der hP₄a_nn
            have := hm (hsub_a ⟨huhia_lo, le_rfl⟩) ⟨by norm_num, le_rfl⟩ huhia_hi
            have hval : Q₄a (1 / 5) = 9 / 1750 := by dsimp [Q₄a]; norm_num
            linarith only [this, hval]
          have hQ₄a_nn : 0 ≤ Q₄a u_hia := by
            rw [← hQ₄a_0]
            exact (monotoneOn_of_deriv_nonneg_Icc hQ₄a_der hP₄a_nn) ⟨le_rfl, by norm_num⟩ (hsub_a ⟨huhia_lo, le_rfl⟩) huhia_lo
          rw [(rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z_c 3 D').2.2.2.2.2 hzc3 3, hsum_cut, hsum_split, ← htc_eq, ← hVc_eq]
          -- Note: when `t_c ≤ 1 / 5`, what if `m_s + 1 = z_c` (`z_c = exp(1/5 * ln D')` exactly)?
          -- Let's check: if `m_s < z_c`, then `m_s + 1 ≤ z_c`, so `1/5 ≤ ln(m_s+1)/ln D' ≤ ln z_c / ln D' = t_c`!
          -- If `t_c < 1 / 5`, then `m_s = z_c` STRICTLY! So split on `t_c < 1 / 5` vs `1 / 5 ≤ t_c`!
          by_cases htc_fifth : t_c < 1 / 5
          · have hms_eq : m_s = z_c := by
              by_contra hne
              have hlt : m_s + 1 ≤ z_c := by omega
              have h1 := hms1_lo hlt
              have h2 : Real.log ((m_s + 1 : ℕ) : ℝ) / Real.log (D' : ℝ) ≤ t_c := by
                rw [htc_eq]
                exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hlt)) (le_of_lt hLD_pos)
              linarith only [h1, h2, htc_fifth]
            dsimp only [m_s, a] at hms_eq
            rw [hms_eq] at hpeel_a ⊢
            rw [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, add_zero]
            have huhia_eq : u_hia = t_c := min_eq_left (le_of_lt htc_fifth)
            rw [huhia_eq] at hpeel_a hP₄a_le1 hP₄a_uhia_nn hQ₄a_le hQ₄a_nn
            have henv := chenB3_poly_e4_env.1 t_c (le_of_lt htc_gt) (le_of_lt htc_fifth)
            have hcomb : t_c * ((1 + 1 / 2000000) * Q₄a t_c + (1 / 5000000) * (P₄a t_c + 1)) ≤
                (55 / 1000 : ℝ) * (243 * t_c ^ (5 : ℕ)) := by
              have h1 : t_c * ((1 + 1 / 2000000) * Q₄a t_c + (1 / 5000000) * (P₄a t_c + 1)) ≤
                  t_c * Q₄a t_c + 1 / 20000 := by
                nlinarith only [hQ₄a_le, hQ₄a_nn, hP₄a_le1, hP₄a_uhia_nn, htc_gt, htc_fifth]
              exact le_trans h1 henv
            exact le_trans hpeel_a (mul_le_mul_of_nonneg_right hcomb (le_of_lt hVc_pos))
          · push_neg at htc_fifth
            let P₄b : ℝ → ℝ := fun u => 33 / 100 + 15 * (u - 1 / 5) - 24 * (u - 1 / 5) ^ (2 : ℕ)
            let Q₄b : ℝ → ℝ := fun u =>
              9 / 1750 + (33 / 100 : ℝ) * (u - 1 / 5) + (15 / 2 : ℝ) * (u - 1 / 5) ^ (2 : ℕ) - 8 * (u - 1 / 5) ^ (3 : ℕ)
            have hP₄b_nn : ∀ u ∈ Set.Icc (1 / 5 : ℝ) (1 / 3), 0 ≤ P₄b u := fun u hu => by
              dsimp [P₄b]; nlinarith only [hu.1, hu.2]
            have hQ₄b_der : ∀ u ∈ Set.Icc (1 / 5 : ℝ) (1 / 3), HasDerivAt Q₄b (P₄b u) u := fun u _ => by
              dsimp [Q₄b, P₄b]
              have hs : HasDerivAt (fun x : ℝ => x - 1 / 5) 1 u := by
                convert (hasDerivAt_id' u).sub_const (1 / 5 : ℝ) using 1
              have h1 := hs.const_mul (33 / 100 : ℝ)
              have h2 := (hs.pow 2).const_mul (15 / 2 : ℝ)
              have h3 := (hs.pow 3).const_mul (8 : ℝ)
              convert (((hasDerivAt_const u (9 / 1750 : ℝ)).add h1).add h2).sub h3 using 1; ring
            have hP₄b_mono : MonotoneOn P₄b (Set.Icc (1 / 5 : ℝ) (1 / 3)) := by
              refine monotoneOn_of_deriv_nonneg_Icc (f' := fun u => 15 - 48 * (u - 1 / 5)) (fun u _ => ?_) (fun u hu => ?_)
              · dsimp [P₄b]
                have hs : HasDerivAt (fun x : ℝ => x - 1 / 5) 1 u := by
                  convert (hasDerivAt_id' u).sub_const (1 / 5 : ℝ) using 1
                convert ((hasDerivAt_const u (33 / 100 : ℝ)).add (hs.const_mul 15)).sub ((hs.pow 2).const_mul 24) using 1; ring
              · linarith [hu.2]
            have hsub_b : Set.Icc (1 / 5 : ℝ) t_c ⊆ Set.Icc (1 / 5 : ℝ) (1 / 3) :=
              fun x hx => ⟨hx.1, le_trans hx.2 htc_hi⟩
            have hpeel_b := (rosser_uSpace_stieltjes_peel_step hw₀ (le_trans (le_max_left _ _) ham) (le_refl z_c) hwz hLD_ge
              (u_lo := 1 / 5) (u_hi := t_c) (M_err := 1) (by norm_num) htc_fifth (by norm_num)
              hms1_lo (fun _ => by rw [htc_eq]) err₄ P₄b Q₄b herr₄_nn
              (fun hab1 _ => by
                have := herr₄_cap (m_s + 1) (lt_of_le_of_lt (le_trans (le_max_left _ _) ham) (Nat.lt_succ_self m_s)) hab1
                simpa only [Nat.add_sub_cancel] using this)
              (fun q hq => by
                rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1 with ⟨hq1, hq2⟩
                have hqw : w₀ < q := lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) ham) (Nat.lt_succ_self m_s)) hq1
                rcases div_log_ratio_shift_le hw₀ hqw (le_trans (Nat.pow_le_pow_left hq2 2) hzc2) with
                  ⟨_, hdiv2, _, _, _, _, hτq_nn, _, hτq_add⟩
                have hu_lo : (1 / 5 : ℝ) ≤ Real.log (q : ℝ) / Real.log (D' : ℝ) :=
                  le_trans (hms1_lo (le_trans (le_of_lt hq1) hq2))
                    (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hq1))) (le_of_lt hLD_pos))
                have hu_hi : Real.log (q : ℝ) / Real.log (D' : ℝ) ≤ 1 / 3 :=
                  le_trans (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hq2)) (le_of_lt hLD_pos)) htc_third
                exact le_trans (hm3 (q - 1) (D' / q) hdiv2 (hqm1_sq (by omega) hq2)).2
                  (mul_le_mul_of_nonneg_right (chenB3E3Factor_shift_le.2.2 hu_lo hu_hi hτq_nn hτq_add) (hV_nn_all _)))
              (fun u hu => hP₄b_nn u (hsub_b hu))
              (fun u hu => hQ₄b_der u (hsub_b hu))).1 (hP₄b_mono.mono hsub_b)
            rw [← htc_eq, ← hVc_eq] at hpeel_b
            have hQb_0 : Q₄b (1 / 5) = 9 / 1750 := by dsimp [Q₄b]; norm_num
            rw [hQb_0] at hpeel_b
            have hPb_le3 : P₄b t_c ≤ 3 := by dsimp [P₄b]; nlinarith only [htc_fifth, htc_hi]
            have hPb_nn : 0 ≤ P₄b t_c := hP₄b_nn t_c ⟨htc_fifth, htc_hi⟩
            have hQb_le1 : Q₄b t_c ≤ 1 := by
              have hm := monotoneOn_of_deriv_nonneg_Icc hQ₄b_der hP₄b_nn
              have := hm ⟨htc_fifth, htc_hi⟩ ⟨by norm_num, le_rfl⟩ htc_hi
              have hval : Q₄b (1 / 3) ≤ 1 := by dsimp [Q₄b]; norm_num
              linarith only [this, hval]
            have hQb_ge : 9 / 1750 ≤ Q₄b t_c := by
              rw [← hQb_0]
              exact (monotoneOn_of_deriv_nonneg_Icc hQ₄b_der hP₄b_nn) ⟨le_rfl, by norm_num⟩ ⟨htc_fifth, htc_hi⟩ htc_fifth
            have henv := chenB3_poly_e4_env.2 t_c htc_fifth htc_hi
            have hcomb :
                t_c * ((1 + 1 / 2000000) * Q₄a u_hia + (1 / 5000000) * (P₄a u_hia + 1)) +
                t_c * ((1 + 1 / 2000000) * (Q₄b t_c - 9 / 1750) + (1 / 5000000) * (P₄b t_c + 1)) ≤
                  (55 / 1000 : ℝ) * (243 * t_c ^ (5 : ℕ)) := by
              have h1 :
                  t_c * ((1 + 1 / 2000000) * Q₄a u_hia + (1 / 5000000) * (P₄a u_hia + 1)) +
                  t_c * ((1 + 1 / 2000000) * (Q₄b t_c - 9 / 1750) + (1 / 5000000) * (P₄b t_c + 1)) ≤
                  t_c * Q₄b t_c + 1 / 20000 := by
                nlinarith only [hQ₄a_le, hQ₄a_nn, hP₄a_le1, hP₄a_uhia_nn, hQb_le1, hQb_ge, hPb_le3, hPb_nn, htc_fifth, htc_hi]
              exact le_trans h1 henv
            calc (∑ q ∈ (Finset.Ioc a m_s).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * err₄ q) +
                  (∑ q ∈ (Finset.Ioc m_s z_c).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * err₄ q)
                ≤ (t_c * ((1 + 1 / 2000000) * Q₄a u_hia + (1 / 5000000) * (P₄a u_hia + 1)) +
                    t_c * ((1 + 1 / 2000000) * (Q₄b t_c - 9 / 1750) + (1 / 5000000) * (P₄b t_c + 1))) * V_c := by
                  have := add_le_add hpeel_a hpeel_b; linarith only [this]
              _ ≤ (55 / 1000 : ℝ) * (243 * t_c ^ (5 : ℕ)) * V_c := mul_le_mul_of_nonneg_right hcomb (le_of_lt hVc_pos)
    -- Lift from `z_cap = min z' (natRootFloor 3 D')` to arbitrary `z'`!
    intro z' D' hD2
    refine ⟨hpow_vanish 4 true z' D', ?_⟩
    rcases htop_red 4 (by omega) z' D' hD2 with ⟨heq_cap, hcap3, hVcap_le⟩
    let z_cap := min z' (natRootFloor 3 D')
    have hcap_bound := hm4_cap z_cap D' hD2 hcap3
    dsimp only at hcap_bound
    have hLD_pos : 0 < Real.log (D' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D'))
    let t_c := Real.log (z_cap : ℝ) / Real.log (D' : ℝ)
    let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
    have htc_nn : 0 ≤ t_c := by
      dsimp [t_c]; by_cases h0 : z_cap = 0
      · rw [h0]; simp
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z_cap))) (le_of_lt hLD_pos)
    have htc_le_t : t_c ≤ min τ (1 / 3) := by
      refine le_min ?_ ?_
      · rcases eq_or_lt_of_le (Nat.zero_le z_cap) with h0 | hpos
        · dsimp [t_c, τ]; rw [← h0]; simp
          by_cases hz0 : z' = 0
          · subst hz0; simp
          · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z'))) (le_of_lt hLD_pos)
        · exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hpos)
            (by exact_mod_cast min_le_left z' (natRootFloor 3 D'))) (le_of_lt hLD_pos)
      · rcases eq_or_lt_of_le (Nat.zero_le z_cap) with h0 | hpos
        · dsimp [t_c]; rw [← h0]; simp
        · rw [div_le_iff₀ hLD_pos]
          have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hcap3 : ((z_cap ^ (3 : ℕ) : ℕ) : ℝ) ≤ (D' : ℝ))
          rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1; linarith
    have ht_pow : (55 / 1000 : ℝ) * (243 * t_c ^ (5 : ℕ)) ≤ (55 / 1000 : ℝ) * (243 * (min τ (1 / 3)) ^ (5 : ℕ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htc_nn htc_le_t 5) (by norm_num)) (by norm_num)
    have hmin_nn : 0 ≤ (55 / 1000 : ℝ) * (243 * (min τ (1 / 3)) ^ (5 : ℕ)) := by
      have : 0 ≤ min τ (1 / 3) := le_trans htc_nn htc_le_t
      positivity
    rw [heq_cap]
    calc rosserErrAtDepth 4 true 3 D' 1 (rosserPrimeList w₀ z_cap)
        ≤ (55 / 1000 : ℝ) * (243 * t_c ^ (5 : ℕ)) * rosserPrimeDensity (rosserPrimeList w₀ z_cap) := hcap_bound
      _ ≤ (55 / 1000 : ℝ) * (243 * (min τ (1 / 3)) ^ (5 : ℕ)) *
            (max 1 ((3000001 / 1000000 : ℝ) * τ) * rosserPrimeDensity (rosserPrimeList w₀ z')) :=
          mul_le_mul ht_pow hVcap_le (hV_nn_all z_cap) hmin_nn
      _ = (55 / 1000 : ℝ) * chenB3Phi5 τ * rosserPrimeDensity (rosserPrimeList w₀ z') := by
          unfold chenB3Phi5; ring
  exact hm4

theorem rosserErrAtDepth_B3_m3_m4
    {w₀ : ℕ} (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ)) :
    (∀ (z' D' : ℕ), 2 ≤ D' → z' ^ (2 : ℕ) ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      (z' ^ (6 : ℕ) ≤ D' → rosserErrAtDepth 3 false 3 D' 1 L = 0) ∧
      rosserErrAtDepth 3 false 3 D' 1 L ≤ chenB3E3Factor τ * rosserPrimeDensity L) ∧
    (∀ (z' D' : ℕ), 2 ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      (z' ^ (7 : ℕ) ≤ D' → rosserErrAtDepth 4 true 3 D' 1 L = 0) ∧
      rosserErrAtDepth 4 true 3 D' 1 L ≤ (55 / 1000 : ℝ) * chenB3Phi5 τ * rosserPrimeDensity L) :=
  ⟨rosserErrAtDepth_B3_m3_only hw₀, rosserErrAtDepth_B3_m4_only hw₀⟩


lemma chenB3Phi5_to_Psi5_shift_le :
    (∀ τ_q : ℝ, 0 ≤ τ_q → τ_q ≤ 1 + 1 / 100000000 → chenB3Phi5 τ_q ≤ 4) ∧
    (∀ {u τ_q : ℝ}, 0 < u → u ≤ 1 / 4 → 0 ≤ τ_q → τ_q ≤ (1 + 1 / 100000000) * (u / (1 - u)) →
      chenB3Phi5 τ_q ≤ u ^ (2 : ℕ) * ((24301 / 100 : ℝ) * u ^ (3 : ℕ) / (1 - u) ^ (5 : ℕ))) ∧
    (∀ {u τ_q : ℝ}, 1 / 4 ≤ u → u ≤ 1 / 2 → 0 ≤ τ_q → τ_q ≤ (1 + 1 / 100000000) * (u / (1 - u)) →
      chenB3Phi5 τ_q ≤ u ^ (2 : ℕ) * ((30001 / 10000 : ℝ) / (u * (1 - u)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro τ_q h0 hhi
    unfold chenB3Phi5
    have hm1 : 243 * (min τ_q (1 / 3)) ^ (5 : ℕ) ≤ 1 := by
      have : (min τ_q (1 / 3)) ^ (5 : ℕ) ≤ (1 / 3 : ℝ) ^ (5 : ℕ) :=
        pow_le_pow_left₀ (le_min h0 (by norm_num)) (min_le_right _ _) 5
      linarith
    have hm2 : max (1 : ℝ) ((3000001 / 1000000) * τ_q) ≤ 4 := max_le (by norm_num) (by linarith)
    have hm2_nn : (0 : ℝ) ≤ max 1 ((3000001 / 1000000) * τ_q) := le_trans (by norm_num) (le_max_left 1 _)
    calc 243 * (min τ_q (1 / 3)) ^ (5 : ℕ) * max 1 ((3000001 / 1000000) * τ_q)
        ≤ 1 * 4 := mul_le_mul hm1 hm2 hm2_nn (by norm_num)
      _ = 4 := one_mul 4
  · intro u τ_q hu0 hu4 hτ0 hτ_mul
    unfold chenB3Phi5
    have h1u : 0 < 1 - u := by linarith
    have hw_third : u / (1 - u) ≤ 1 / 3 := by rw [div_le_iff₀ h1u]; linarith
    have hmax : max (1 : ℝ) ((3000001 / 1000000) * τ_q) ≤ 1 + 1 / 1000000 := by
      refine max_le (by norm_num) ?_
      have := le_trans hτ_mul (mul_le_mul_of_nonneg_left hw_third (by norm_num))
      linarith only [this]
    have hmax_nn : (0 : ℝ) ≤ max 1 ((3000001 / 1000000) * τ_q) := le_trans (by norm_num) (le_max_left 1 _)
    have hpow : (min τ_q (1 / 3)) ^ (5 : ℕ) ≤ ((1 + 1 / 100000000) * (u / (1 - u))) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (le_min hτ0 (by norm_num)) (le_trans (min_le_left _ _) hτ_mul) 5
    have hw5_nn : 0 ≤ (u / (1 - u)) ^ (5 : ℕ) := pow_nonneg (div_nonneg (le_of_lt hu0) (le_of_lt h1u)) 5
    have hid : (u / (1 - u)) ^ (5 : ℕ) = u ^ (2 : ℕ) * (u ^ (3 : ℕ) / (1 - u) ^ (5 : ℕ)) := by
      rw [div_pow]; ring
    calc 243 * (min τ_q (1 / 3)) ^ (5 : ℕ) * max 1 ((3000001 / 1000000) * τ_q)
        ≤ (243 * ((1 + 1 / 100000000) * (u / (1 - u))) ^ (5 : ℕ)) * (1 + 1 / 1000000) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hmax hmax_nn (by positivity)
      _ = (243 * (1 + 1 / 100000000 : ℝ) ^ (5 : ℕ) * (1 + 1 / 1000000)) * (u / (1 - u)) ^ (5 : ℕ) := by ring
      _ ≤ (24301 / 100 : ℝ) * (u / (1 - u)) ^ (5 : ℕ) :=
          mul_le_mul_of_nonneg_right (by norm_num) hw5_nn
      _ = u ^ (2 : ℕ) * ((24301 / 100 : ℝ) * u ^ (3 : ℕ) / (1 - u) ^ (5 : ℕ)) := by rw [hid]; ring
  · intro u τ_q hu1 hu2 hτ0 hτ_mul
    unfold chenB3Phi5
    have h1u : 0 < 1 - u := by linarith
    have hw_ge : (1 / 3 : ℝ) ≤ u / (1 - u) := by rw [le_div_iff₀ h1u]; linarith
    have hm1 : 243 * (min τ_q (1 / 3)) ^ (5 : ℕ) ≤ 1 := by
      have : (min τ_q (1 / 3)) ^ (5 : ℕ) ≤ (1 / 3 : ℝ) ^ (5 : ℕ) :=
        pow_le_pow_left₀ (le_min hτ0 (by norm_num)) (min_le_right _ _) 5
      linarith
    have hm2 : max (1 : ℝ) ((3000001 / 1000000) * τ_q) ≤ (30001 / 10000) * (u / (1 - u)) := by
      refine max_le (by linarith only [hw_ge]) ?_
      have hw_nn : 0 ≤ u / (1 - u) := by linarith only [hw_ge]
      nlinarith only [hτ_mul, hw_nn]
    have hm2_nn : (0 : ℝ) ≤ max 1 ((3000001 / 1000000) * τ_q) := le_trans (by norm_num) (le_max_left 1 _)
    have hid : u ^ (2 : ℕ) * ((30001 / 10000 : ℝ) / (u * (1 - u))) = (30001 / 10000 : ℝ) * (u / (1 - u)) := by
      have : u ≠ 0 := by linarith
      have : 1 - u ≠ 0 := ne_of_gt h1u
      field_simp
    rw [hid]
    calc 243 * (min τ_q (1 / 3)) ^ (5 : ℕ) * max 1 ((3000001 / 1000000) * τ_q)
        ≤ 1 * ((30001 / 10000 : ℝ) * (u / (1 - u))) := mul_le_mul hm1 hm2 hm2_nn (by norm_num)
      _ = (30001 / 10000 : ℝ) * (u / (1 - u)) := one_mul _

private lemma chenB3Psi5_to_Phi5_part4
    {u τ_q : ℝ} (hu1 : 1 / 5 ≤ u) (hu2 : u ≤ 1 / 3) (hτ0 : 0 ≤ τ_q) (hτ_add : τ_q ≤ u / (1 - u) + 1 / 100000000) :
    chenB3Psi5 τ_q ≤ u ^ (2 : ℕ) * (49 / 10 + 132 * (u - 1 / 5) - 210 * (u - 1 / 5) ^ (2 : ℕ)) := by
  have h1u : 0 < 1 - u := by linarith
  let w : ℝ := u / (1 - u)
  have hw_lo : 1 / 4 ≤ w := by dsimp [w]; rw [le_div_iff₀ h1u]; linarith
  have hw_hi : w ≤ 1 / 2 := by dsimp [w]; rw [div_le_iff₀ h1u]; linarith
  have h3w_eq : 3 * w / (1 - w) = 3 * u / (1 - 2 * u) := by
    dsimp [w]; have : 1 - u ≠ 0 := ne_of_gt h1u
    have hsub : 1 - u / (1 - u) = (1 - 2 * u) / (1 - u) := by field_simp; ring
    rw [hsub]; have : 1 - 2 * u ≠ 0 := by linarith
    field_simp
  have h3w_ge1 : 1 ≤ 3 * u / (1 - 2 * u) := by rw [one_le_div (by linarith)]; linarith
  have hlrw_nn : 0 ≤ logRat3 (3 * u / (1 - 2 * u)) :=
    le_trans (Real.log_nonneg h3w_ge1) (log_le_logRat3.2.1 h3w_ge1)
  have hlrw_le : logRat3 (3 * u / (1 - 2 * u)) ≤ 6 / 5 := by
    have hle3 : 3 * u / (1 - 2 * u) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    refine le_trans (log_le_logRat3.2.2.1 (lt_of_lt_of_le zero_lt_one h3w_ge1) hle3) ?_
    unfold logRat3; norm_num
  have hpoly := chenB3_poly_phi5_steps.2.2.1 u hu1 hu2
  change w * _ + _ ≤ _ at hpoly
  unfold chenB3Psi5
  split_ifs with hle
  · have hp5 : τ_q ^ (5 : ℕ) ≤ (1 / 4 : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ hτ0 hle 5
    have hp4 : (3 / 4 : ℝ) ^ (4 : ℕ) ≤ (1 - τ_q) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have hd := div_le_div₀ (by norm_num) hp5 (by norm_num) hp4
    have hd_val : (1 / 4 : ℝ) ^ (5 : ℕ) / (3 / 4 : ℝ) ^ (4 : ℕ) = 1 / 324 := by norm_num
    rw [hd_val] at hd
    obtain ⟨Rq, hRq⟩ : ∃ Rq : ℝ, Rq = τ_q ^ (5 : ℕ) / (1 - τ_q) ^ (4 : ℕ) := ⟨_, rfl⟩
    obtain ⟨Lw, hLw⟩ : ∃ Lw : ℝ, Lw = logRat3 (3 * u / (1 - 2 * u)) := ⟨_, rfl⟩
    rw [← hRq] at hd ⊢; rw [← hLw] at hlrw_nn hpoly
    have hstep : (24305 / 400 : ℝ) * Rq ≤ w * (751 / 1000 + (3001 / 1000 : ℝ) * Lw) + 2 / 1000000 := by
      nlinarith only [hd, hw_lo, hlrw_nn]
    exact le_trans hstep hpoly
  · push_neg at hle
    have hlr_shift : logRat3 (3 * τ_q / (1 - τ_q)) ≤ logRat3 (3 * u / (1 - 2 * u)) + 2 / 10000000 := by
      by_cases hcmp : τ_q ≤ w
      · have hle_arg : 3 * τ_q / (1 - τ_q) ≤ 3 * u / (1 - 2 * u) := by
          rw [← h3w_eq, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith only [hcmp]
        have hm := log_le_logRat3.2.2.1 (div_pos (by linarith) (by linarith)) hle_arg
        linarith only [hm]
      · push_neg at hcmp
        have harg_ge : 3 * u / (1 - 2 * u) ≤ 3 * τ_q / (1 - τ_q) := by
          rw [← h3w_eq, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith only [hcmp]
        have harg_diff : 3 * τ_q / (1 - τ_q) - 3 * u / (1 - 2 * u) ≤ 2 / 10000000 := by
          rw [← h3w_eq]
          have h1t : (2 / 5 : ℝ) ≤ 1 - τ_q := by linarith
          have h1w : (1 / 2 : ℝ) ≤ 1 - w := by linarith
          have hden : (1 / 5 : ℝ) ≤ (1 - τ_q) * (1 - w) := by nlinarith only [h1t, h1w]
          have hsub : 3 * τ_q / (1 - τ_q) - 3 * w / (1 - w) = 3 * (τ_q - w) / ((1 - τ_q) * (1 - w)) := by
            have : 1 - τ_q ≠ 0 := by linarith
            have : 1 - w ≠ 0 := by linarith
            field_simp; ring
          rw [hsub, div_le_iff₀ (by linarith)]; nlinarith only [hτ_add, hden]
        have hlip := logRat3_lipschitz_and_identities.2.1 h3w_ge1 harg_ge
        linarith only [hlip, harg_diff]
    have hlr_τ_nn : 0 ≤ logRat3 (3 * τ_q / (1 - τ_q)) := by
      have hg : 1 ≤ 3 * τ_q / (1 - τ_q) := by rw [one_le_div (by linarith)]; linarith
      exact le_trans (Real.log_nonneg hg) (log_le_logRat3.2.1 hg)
    obtain ⟨Lq, hLq⟩ : ∃ Lq : ℝ, Lq = logRat3 (3 * τ_q / (1 - τ_q)) := ⟨_, rfl⟩
    obtain ⟨Lw, hLw⟩ : ∃ Lw : ℝ, Lw = logRat3 (3 * u / (1 - 2 * u)) := ⟨_, rfl⟩
    rw [← hLq] at hlr_shift hlr_τ_nn ⊢; rw [← hLw] at hlr_shift hlrw_nn hlrw_le hpoly
    have hstep : τ_q * ((24305 / 32400 + 1 / 200000 : ℝ) + (3001 / 1000 : ℝ) * Lq) ≤
        w * (751 / 1000 + (3001 / 1000 : ℝ) * Lw) + 2 / 1000000 := by
      nlinarith only [hlr_shift, hlr_τ_nn, hlrw_nn, hlrw_le, hτ_add, hw_lo, hw_hi, hle]
    exact le_trans hstep hpoly

lemma chenB3Psi5_to_Phi5_shift_le :
    (∀ τ_q : ℝ, 0 ≤ τ_q → τ_q ≤ 3 / 5 → chenB3Psi5 τ_q ≤ 5) ∧
    (∀ {u τ_q : ℝ}, 0 < u → u ≤ 1 / 8 → 0 ≤ τ_q → τ_q ≤ (1 + 1 / 100000000) * (u / (1 - u)) →
      chenB3Psi5 τ_q ≤ u ^ (2 : ℕ) * (221 * u ^ (3 : ℕ))) ∧
    (∀ {u τ_q : ℝ}, 1 / 8 ≤ u → u ≤ 1 / 5 → 0 ≤ τ_q → τ_q ≤ (1 + 1 / 100000000) * (u / (1 - u)) →
      chenB3Psi5 τ_q ≤ u ^ (2 : ℕ) * (56 / 128 + 20 * (u - 1 / 8) + 520 * (u - 1 / 8) ^ (2 : ℕ))) ∧
    (∀ {u τ_q : ℝ}, 1 / 5 ≤ u → u ≤ 1 / 3 → 0 ≤ τ_q → τ_q ≤ u / (1 - u) + 1 / 100000000 →
      chenB3Psi5 τ_q ≤ u ^ (2 : ℕ) * (49 / 10 + 132 * (u - 1 / 5) - 210 * (u - 1 / 5) ^ (2 : ℕ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ_q h0 hhi
    unfold chenB3Psi5
    split_ifs with hle
    · have hp5 : τ_q ^ (5 : ℕ) ≤ (1 / 4 : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ h0 hle 5
      have hp4 : (3 / 4 : ℝ) ^ (4 : ℕ) ≤ (1 - τ_q) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      have hd := div_le_div₀ (by norm_num) hp5 (by norm_num) hp4
      norm_num at hd; linarith only [hd]
    · push_neg at hle
      have hlr : logRat3 (3 * τ_q / (1 - τ_q)) ≤ 2 := by
        have hle5 : 3 * τ_q / (1 - τ_q) ≤ 9 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        refine le_trans (log_le_logRat3.2.2.1 (div_pos (by linarith) (by linarith)) hle5) ?_
        unfold logRat3; norm_num
      have hlr_nn : 0 ≤ logRat3 (3 * τ_q / (1 - τ_q)) := by
        have hg : 1 ≤ 3 * τ_q / (1 - τ_q) := by rw [one_le_div (by linarith)]; linarith
        exact le_trans (Real.log_nonneg hg) (log_le_logRat3.2.1 hg)
      obtain ⟨Lq, hLq⟩ : ∃ Lq : ℝ, Lq = logRat3 (3 * τ_q / (1 - τ_q)) := ⟨_, rfl⟩
      rw [← hLq] at hlr hlr_nn ⊢
      nlinarith only [hlr, hlr_nn, hle, hhi]
  · intro u τ_q hu0 hu8 hτ0 hτ_mul
    have h1u : (7 / 8 : ℝ) ≤ 1 - u := by linarith
    have hw_le : u / (1 - u) ≤ (8 / 7 : ℝ) * u := by
      rw [div_le_iff₀ (by linarith)]; nlinarith only [hu0, h1u]
    have hτ_le_u : τ_q ≤ (800000008 / 700000000 : ℝ) * u := by
      have := le_trans hτ_mul (mul_le_mul_of_nonneg_left hw_le (by norm_num))
      linarith only [this]
    have hτ_lt4 : τ_q ≤ 1 / 4 := by linarith only [hτ_le_u, hu8]
    have h1τ : (599999999 / 700000000 : ℝ) ≤ 1 - τ_q := by linarith only [hτ_le_u, hu8]
    unfold chenB3Psi5
    rw [if_pos hτ_lt4]
    have hp5 : τ_q ^ (5 : ℕ) ≤ ((800000008 / 700000000 : ℝ) * u) ^ (5 : ℕ) :=
      pow_le_pow_left₀ hτ0 hτ_le_u 5
    have hp4 : (599999999 / 700000000 : ℝ) ^ (4 : ℕ) ≤ (1 - τ_q) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) h1τ 4
    have hd := div_le_div₀ (pow_nonneg (by positivity) 5) hp5 (by norm_num) hp4
    have hu5_nn : 0 ≤ u ^ (5 : ℕ) := pow_nonneg (le_of_lt hu0) 5
    calc (24305 / 400 : ℝ) * (τ_q ^ (5 : ℕ) / (1 - τ_q) ^ (4 : ℕ))
        ≤ (24305 / 400 : ℝ) * (((800000008 / 700000000 : ℝ) * u) ^ (5 : ℕ) / (599999999 / 700000000 : ℝ) ^ (4 : ℕ)) :=
          mul_le_mul_of_nonneg_left hd (by norm_num)
      _ = ((24305 / 400 : ℝ) * (800000008 / 700000000 : ℝ) ^ (5 : ℕ) / (599999999 / 700000000 : ℝ) ^ (4 : ℕ)) * u ^ (5 : ℕ) := by ring
      _ ≤ 221 * u ^ (5 : ℕ) := mul_le_mul_of_nonneg_right (by norm_num) hu5_nn
      _ = u ^ (2 : ℕ) * (221 * u ^ (3 : ℕ)) := by ring
  · intro u τ_q hu1 hu2 hτ0 hτ_mul
    have h1u : 0 < 1 - u := by linarith
    let w : ℝ := u / (1 - u)
    have hw_lo : 1 / 7 ≤ w := by dsimp [w]; rw [le_div_iff₀ h1u]; linarith
    have hw_hi : w ≤ 1 / 4 := by dsimp [w]; rw [div_le_iff₀ h1u]; linarith
    have hw_id : w ^ (5 : ℕ) / (1 - w) ^ (4 : ℕ) = u ^ (5 : ℕ) / ((1 - u) * (1 - 2 * u) ^ (4 : ℕ)) := by
      dsimp [w]
      have : 1 - u ≠ 0 := ne_of_gt h1u
      have hsub : 1 - u / (1 - u) = (1 - 2 * u) / (1 - u) := by field_simp; ring
      rw [hsub, div_pow, div_pow]
      have : 1 - 2 * u ≠ 0 := by linarith
      field_simp
    have hpoly := chenB3_poly_phi5_steps.2.1 u hu1 hu2
    rw [← hw_id] at hpoly
    unfold chenB3Psi5
    split_ifs with hle
    · have hp5 : τ_q ^ (5 : ℕ) ≤ ((1 + 1 / 100000000) * w) ^ (5 : ℕ) :=
        pow_le_pow_left₀ hτ0 hτ_mul 5
      have h1w : (1 - 1 / 10000000) * (1 - w) ≤ 1 - τ_q := by nlinarith only [hτ_mul, hw_lo, hw_hi]
      have hp4 : ((1 - 1 / 10000000) * (1 - w)) ^ (4 : ℕ) ≤ (1 - τ_q) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (by nlinarith only [hw_hi]) h1w 4
      have h1w4_pos : 0 < (1 - w) ^ (4 : ℕ) := pow_pos (by linarith) 4
      have hd := div_le_div₀ (pow_nonneg (by positivity) 5) hp5 (by rw [mul_pow]; exact mul_pos (by norm_num) h1w4_pos) hp4
      have hrat_bound : w ^ (5 : ℕ) / (1 - w) ^ (4 : ℕ) ≤ 1 / 256 := by
        have a1 : w ^ (5 : ℕ) ≤ (1 / 4 : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ (by linarith) hw_hi 5
        have a2 : (3 / 4 : ℝ) ^ (4 : ℕ) ≤ (1 - w) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith) 4
        have := div_le_div₀ (by norm_num) a1 (by norm_num) a2
        norm_num at this; linarith only [this]
      have hrat_nn : 0 ≤ w ^ (5 : ℕ) / (1 - w) ^ (4 : ℕ) := div_nonneg (pow_nonneg (by linarith) 5) (le_of_lt h1w4_pos)
      have hrew : ((1 + 1 / 100000000) * w) ^ (5 : ℕ) / ((1 - 1 / 10000000) * (1 - w)) ^ (4 : ℕ) =
          ((1 + 1 / 100000000 : ℝ) ^ (5 : ℕ) / (1 - 1 / 10000000 : ℝ) ^ (4 : ℕ)) * (w ^ (5 : ℕ) / (1 - w) ^ (4 : ℕ)) := by
        rw [mul_pow, mul_pow, mul_div_mul_comm]
      rw [hrew] at hd
      have hstep : (24305 / 400 : ℝ) * (τ_q ^ (5 : ℕ) / (1 - τ_q) ^ (4 : ℕ)) ≤
          (24305 / 400 : ℝ) * (w ^ (5 : ℕ) / (1 - w) ^ (4 : ℕ)) + 2 / 1000000 := by
        have hc : (1 + 1 / 100000000 : ℝ) ^ (5 : ℕ) / (1 - 1 / 10000000 : ℝ) ^ (4 : ℕ) ≤ 1 + 1 / 1000000 := by norm_num
        have hm := le_trans hd (mul_le_mul_of_nonneg_right hc hrat_nn)
        obtain ⟨Rq, hRq⟩ : ∃ Rq : ℝ, Rq = τ_q ^ (5 : ℕ) / (1 - τ_q) ^ (4 : ℕ) := ⟨_, rfl⟩
        obtain ⟨Rw, hRw⟩ : ∃ Rw : ℝ, Rw = w ^ (5 : ℕ) / (1 - w) ^ (4 : ℕ) := ⟨_, rfl⟩
        rw [← hRq] at hm ⊢; rw [← hRw] at hm hrat_bound hrat_nn ⊢
        nlinarith only [hm, hrat_bound, hrat_nn]
      exact le_trans hstep hpoly
    · push_neg at hle
      have hτ_hi : τ_q ≤ 1 / 4 + 1 / 100000000 := by nlinarith only [hτ_mul, hw_hi]
      have hw_near : 1 / 4 - 1 / 100000000 ≤ w := by nlinarith only [hτ_mul, hle, hw_hi]
      have h3τ_ge1 : 1 ≤ 3 * τ_q / (1 - τ_q) := by rw [one_le_div (by linarith)]; linarith
      have h3τ_hi : 3 * τ_q / (1 - τ_q) ≤ 1 + 1 / 10000000 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hlr_small : logRat3 (3 * τ_q / (1 - τ_q)) ≤ 1 / 10000000 := by
        have h1 := logRat3_lipschitz_and_identities.2.1 le_rfl h3τ_ge1
        have h0 : logRat3 1 = 0 := by unfold logRat3; norm_num
        rw [h0, zero_add] at h1
        linarith only [h1, h3τ_hi]
      have hlr_nn : 0 ≤ logRat3 (3 * τ_q / (1 - τ_q)) :=
        le_trans (Real.log_nonneg h3τ_ge1) (log_le_logRat3.2.1 h3τ_ge1)
      have hw_rat_ge : (1 / 4 : ℝ) * (24305 / 32400) - 1 / 10000000 ≤
          (24305 / 400 : ℝ) * (w ^ (5 : ℕ) / (1 - w) ^ (4 : ℕ)) := by
        have a1 : (1 / 4 - 1 / 100000000 : ℝ) ^ (5 : ℕ) ≤ w ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) hw_near 5
        have a2 : (1 - w) ^ (4 : ℕ) ≤ (3 / 4 + 1 / 100000000 : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ (by linarith) (by linarith) 4
        have hd := div_le_div₀ (pow_nonneg (by linarith) 5) a1 (pow_pos (by linarith) 4) a2
        have hc : (1 / 4 : ℝ) * (24305 / 32400) - 1 / 10000000 ≤
            (24305 / 400 : ℝ) * ((1 / 4 - 1 / 100000000 : ℝ) ^ (5 : ℕ) / (3 / 4 + 1 / 100000000 : ℝ) ^ (4 : ℕ)) := by norm_num
        linarith [mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 24305 / 400)]
      obtain ⟨Lq, hLq⟩ : ∃ Lq : ℝ, Lq = logRat3 (3 * τ_q / (1 - τ_q)) := ⟨_, rfl⟩
      obtain ⟨Rw, hRw⟩ : ∃ Rw : ℝ, Rw = (24305 / 400 : ℝ) * (w ^ (5 : ℕ) / (1 - w) ^ (4 : ℕ)) := ⟨_, rfl⟩
      rw [← hLq] at hlr_small hlr_nn ⊢; rw [← hRw] at hw_rat_ge hpoly
      have hstep : τ_q * ((24305 / 32400 + 1 / 200000 : ℝ) + (3001 / 1000 : ℝ) * Lq) ≤ Rw + 2 / 1000000 := by
        nlinarith only [hlr_small, hlr_nn, hw_rat_ge, hle, hτ_hi]
      exact le_trans hstep hpoly
  · exact fun hu1 hu2 hτ0 hτ_add => chenB3Psi5_to_Phi5_part4 hu1 hu2 hτ0 hτ_add

-- =========================================================================
-- SIMULTANEOUS GEOMETRIC CONTRACTION FOR ALL k ≥ 0 (m = 2*(2+k), 2*(2+k)+1)
-- =========================================================================

private lemma chenB3_stepA_QA1_props :
    let P_A1 : ℝ → ℝ := fun u => (24301 / 100 : ℝ) * u ^ (3 : ℕ) / (1 - u) ^ (5 : ℕ)
    let Q_A1 : ℝ → ℝ := fun u => (24301 / 400 : ℝ) * (u / (1 - u)) ^ (4 : ℕ)
    (∀ u ∈ Set.Icc (0 : ℝ) (1 / 4), 0 ≤ P_A1 u) ∧
    MonotoneOn P_A1 (Set.Icc (0 : ℝ) (1 / 4)) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) (1 / 4), HasDerivAt Q_A1 (P_A1 u) u) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) (1 / 4),
      (1 + 1 / 2000000) * Q_A1 u + (1 / 10000000) * u * P_A1 u ≤
        (24305 / 400 : ℝ) * (u / (1 - u)) ^ (4 : ℕ)) := by
  intro P_A1 Q_A1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu; dsimp [P_A1]
    exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu.1 3)) (pow_nonneg (by linarith [hu.2]) 5)
  · intro x hx y hy hxy; dsimp [P_A1]
    have hx3 : x ^ (3 : ℕ) ≤ y ^ (3 : ℕ) := pow_le_pow_left₀ hx.1 hxy 3
    have hy5 : (1 - y) ^ (5 : ℕ) ≤ (1 - x) ^ (5 : ℕ) := pow_le_pow_left₀ (by linarith [hy.2]) (by linarith) 5
    exact div_le_div₀ (mul_nonneg (by norm_num) (pow_nonneg hy.1 3))
      (mul_le_mul_of_nonneg_left hx3 (by norm_num))
      (pow_pos (by linarith [hy.2]) 5) hy5
  · intro u hu; dsimp [Q_A1, P_A1]
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1; ring
    have hdiv : HasDerivAt (fun x : ℝ => x / (1 - x)) ((1 * (1 - u) - u * (-1)) / (1 - u) ^ (2 : ℕ)) u :=
      (hasDerivAt_id' u).div hsub h1u
    convert (hdiv.pow 4).const_mul (24301 / 400 : ℝ) using 1
    dsimp only [Pi.pow_apply]
    rw [div_pow]
    field_simp; ring
  · intro u hu; dsimp [Q_A1, P_A1]
    have h1u : (3 / 4 : ℝ) ≤ 1 - u := by linarith [hu.2]
    have hu_p : u * ((24301 / 100 : ℝ) * u ^ (3 : ℕ) / (1 - u) ^ (5 : ℕ)) ≤
        325 * (u / (1 - u)) ^ (4 : ℕ) := by
      rw [div_pow]
      have hrew : u * ((24301 / 100 : ℝ) * u ^ (3 : ℕ) / (1 - u) ^ (5 : ℕ)) =
          ((24301 / 100 : ℝ) / (1 - u)) * (u ^ (4 : ℕ) / (1 - u) ^ (4 : ℕ)) := by
        have : 1 - u ≠ 0 := by linarith [hu.2]
        field_simp
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (pow_nonneg hu.1 4) (pow_nonneg (by linarith [hu.2]) 4))
      have h1 : (24301 / 100 : ℝ) / (1 - u) ≤ (24301 / 100 : ℝ) / (3 / 4 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1u
      linarith only [h1]
    have hrat_nn : 0 ≤ (u / (1 - u)) ^ (4 : ℕ) := pow_nonneg (div_nonneg hu.1 (by linarith [hu.2])) 4
    nlinarith only [hu_p, hrat_nn]

private lemma rosserErrAtDepth_B3_step_A
    {w₀ : ℕ} (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ)) :
    ∀ (m : ℕ) (C : ℝ), 0 < C →
      (∀ (z' D' : ℕ), 2 ≤ D' →
        rosserErrAtDepth m true 3 D' 1 (rosserPrimeList w₀ z') ≤
          C * chenB3Phi5 (Real.log (z' : ℝ) / Real.log (D' : ℝ)) *
            rosserPrimeDensity (rosserPrimeList w₀ z')) →
      ∀ (z' D' : ℕ), 2 ≤ D' → z' ^ (2 : ℕ) ≤ D' →
        rosserErrAtDepth (m + 1) false 3 D' 1 (rosserPrimeList w₀ z') ≤
          C * chenB3Psi5 (Real.log (z' : ℝ) / Real.log (D' : ℝ)) *
            rosserPrimeDensity (rosserPrimeList w₀ z') := by
  rcases w0_large_cutoff_estimates hw₀ with ⟨hw₀_ge, hw₀5, _, _⟩
  have hnil_of_le : ∀ {z' : ℕ}, z' ≤ w₀ → rosserPrimeList w₀ z' = [] := by
    intro z' hz'; unfold rosserPrimeList; rw [Finset.Ioc_eq_empty (by omega), Finset.filter_empty]; simp
  have hV_nn_all : ∀ z' : ℕ, 0 ≤ rosserPrimeDensity (rosserPrimeList w₀ z') := by
    intro z'; by_cases h : z' ≤ w₀
    · rw [hnil_of_le h]; simp [rosserPrimeDensity]
    · exact le_of_lt (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (by omega)).2.2
  have hstep_A : ∀ (m : ℕ) (C : ℝ), 0 < C →
      (∀ (z' D' : ℕ), 2 ≤ D' →
        rosserErrAtDepth m true 3 D' 1 (rosserPrimeList w₀ z') ≤
          C * chenB3Phi5 (Real.log (z' : ℝ) / Real.log (D' : ℝ)) *
            rosserPrimeDensity (rosserPrimeList w₀ z')) →
      ∀ (z' D' : ℕ), 2 ≤ D' → z' ^ (2 : ℕ) ≤ D' →
        rosserErrAtDepth (m + 1) false 3 D' 1 (rosserPrimeList w₀ z') ≤
          C * chenB3Psi5 (Real.log (z' : ℝ) / Real.log (D' : ℝ)) *
            rosserPrimeDensity (rosserPrimeList w₀ z') := by
    intro m C hC_pos ih z' D' hD2 hz2
    have hLD_pos : 0 < Real.log (D' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D'))
    have hτ_nn : 0 ≤ Real.log (z' : ℝ) / Real.log (D' : ℝ) := by
      by_cases h0 : z' = 0
      · subst h0; simp
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z'))) (le_of_lt hLD_pos)
    have hτ_le_half : Real.log (z' : ℝ) / Real.log (D' : ℝ) ≤ 1 / 2 := by
      rcases eq_or_lt_of_le (Nat.zero_le z') with rfl | hpos
      · simp
      · rw [div_le_iff₀ hLD_pos]
        have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hz2 : ((z' ^ (2 : ℕ) : ℕ) : ℝ) ≤ (D' : ℝ))
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1; linarith
    have hpsi_nn : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → 0 ≤ chenB3Psi5 x := fun x hx0 hxh => by
      unfold chenB3Psi5; split_ifs with hle
      · have : 0 < 1 - x := by linarith
        positivity
      · push_neg at hle
        have hg : 1 ≤ 3 * x / (1 - x) := by rw [one_le_div (by linarith)]; linarith
        have : 0 ≤ logRat3 (3 * x / (1 - x)) := le_trans (Real.log_nonneg hg) (log_le_logRat3.2.1 hg)
        positivity
    by_cases hwz : z' ≤ w₀
    · rw [hnil_of_le hwz]; simp only [rosserErrAtDepth, rosserPrimeDensity, mul_one]
      exact mul_nonneg (le_of_lt hC_pos) (hpsi_nn _ hτ_nn hτ_le_half)
    · push_neg at hwz
      obtain ⟨V, hV_eq⟩ : ∃ V : ℝ, V = rosserPrimeDensity (rosserPrimeList w₀ z') := ⟨_, rfl⟩
      have hV_pos : 0 < V := by rw [hV_eq]; exact (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (le_of_lt hwz)).2.2
      obtain ⟨τ, hτ_eq⟩ : ∃ τ : ℝ, τ = Real.log (z' : ℝ) / Real.log (D' : ℝ) := ⟨_, rfl⟩
      have hτ_pos : 0 < τ := by
        rw [hτ_eq]; exact div_pos (lt_of_lt_of_le (by norm_num)
          (le_trans hw₀ (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hwz))))) hLD_pos
      have hτ_half : τ ≤ 1 / 2 := by rwa [← hτ_eq] at hτ_le_half
      -- Normalize `err` by `1 / C`!
      let errA : ℕ → ℝ := fun q => (1 / C) * rosserErrAtDepth m true 3 (D' / q) 1 (rosserPrimeList w₀ (q - 1))
      have herrA_w1 : errA (w₀ + 1) = 0 := by
        dsimp [errA]; rw [hnil_of_le le_rfl]; simp [rosserErrAtDepth]
      have herrA_nn : ∀ {x y : ℕ}, ∀ q ∈ (Finset.Ioc x y).filter Nat.Prime, 0 ≤ errA q := fun q _ =>
        mul_nonneg (by positivity) (rosserErrAtDepth_structural_laws.2.2.1 m true 3 (D' / q) _ 1 fun p hp =>
          le_trans (by omega : 3 ≤ w₀) (le_of_lt ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ (q - 1) 3 0).2.2.1 p hp).1))
      have herrA_ih : ∀ q : ℕ, w₀ < q → q ≤ z' →
          errA q ≤ chenB3Phi5 (Real.log ((q - 1 : ℕ) : ℝ) / Real.log ((D' / q : ℕ) : ℝ)) *
            rosserPrimeDensity (rosserPrimeList w₀ (q - 1)) := by
        intro q hqw hqz
        have hdiv2 := (div_log_ratio_shift_le hw₀ hqw (le_trans (Nat.pow_le_pow_left hqz 2) hz2)).2.1
        dsimp [errA]
        calc (1 / C) * rosserErrAtDepth m true 3 (D' / q) 1 (rosserPrimeList w₀ (q - 1))
            ≤ (1 / C) * (C * chenB3Phi5 (Real.log ((q - 1 : ℕ) : ℝ) / Real.log ((D' / q : ℕ) : ℝ)) *
                rosserPrimeDensity (rosserPrimeList w₀ (q - 1))) :=
              mul_le_mul_of_nonneg_left (ih (q - 1) (D' / q) hdiv2) (by positivity)
          _ = chenB3Phi5 (Real.log ((q - 1 : ℕ) : ℝ) / Real.log ((D' / q : ℕ) : ℝ)) *
                rosserPrimeDensity (rosserPrimeList w₀ (q - 1)) := by
              have : C ≠ 0 := ne_of_gt hC_pos
              field_simp
      rcases rosser_split_interval_at_log (le_of_lt hwz) hD2 (1 / 4 : ℝ) (fun q => (1 / ((q : ℝ) - 1)) * errA q)
        with ⟨hwm, hmz, hsum_split, hms_hi, hms1_lo⟩
      let m_s := max w₀ (min z' (Nat.floor (Real.exp ((1 / 4 : ℝ) * Real.log (D' : ℝ)))))
      let P_A1 : ℝ → ℝ := fun u => (24301 / 100 : ℝ) * u ^ (3 : ℕ) / (1 - u) ^ (5 : ℕ)
      let Q_A1 : ℝ → ℝ := fun u => (24301 / 400 : ℝ) * (u / (1 - u)) ^ (4 : ℕ)
      rcases chenB3_stepA_QA1_props with ⟨hPA1_nn, hPA1_mono, hQA1_der, hQA1_clean⟩
      let u_hia := min τ (1 / 4)
      have huhia_nn : 0 ≤ u_hia := le_min (le_of_lt hτ_pos) (by norm_num)
      have huhia_hi : u_hia ≤ 1 / 4 := min_le_right _ _
      have hsub_a : Set.Icc 0 u_hia ⊆ Set.Icc (0 : ℝ) (1 / 4) := fun x hx => ⟨hx.1, le_trans hx.2 huhia_hi⟩
      have hzero_a := rosser_uSpace_zero_stieltjes_step hw₀ hmz hwz hD2 huhia_nn
        (fun hw1m => le_min (by
          rw [hτ_eq]
          exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hmz)) (le_of_lt hLD_pos))
          (hms_hi hw1m))
        errA P_A1 Q_A1 herrA_w1
        (fun q hq => by
          rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1 with ⟨hq1, hq2⟩
          have hqw : w₀ < q := by omega
          have hqz : q ≤ z' := le_trans hq2 hmz
          rcases div_log_ratio_shift_le hw₀ hqw (le_trans (Nat.pow_le_pow_left hqz 2) hz2) with
            ⟨_, _, _, _, hu_pos, _, hτq_nn, hτq_mul, _⟩
          have hu_hi : Real.log (q : ℝ) / Real.log (D' : ℝ) ≤ 1 / 4 :=
            le_trans (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hq2)) (le_of_lt hLD_pos))
              (hms_hi (by omega))
          exact le_trans (herrA_ih q hqw hqz)
            (mul_le_mul_of_nonneg_right (chenB3Phi5_to_Psi5_shift_le.2.1 hu_pos hu_hi hτq_nn hτq_mul) (hV_nn_all _)))
        (fun u hu => hPA1_nn u (hsub_a hu)) (hPA1_mono.mono hsub_a)
        (by dsimp [Q_A1]; norm_num) (fun u hu => hQA1_der u (hsub_a hu))
      dsimp only at hzero_a
      rw [← hτ_eq, ← hV_eq] at hzero_a
      have hzero_a_clean := hQA1_clean u_hia ⟨huhia_nn, huhia_hi⟩
      -- Connect `rosserErrAtDepth (m + 1) false` to `C * ∑ errA`
      have hfactor_C : rosserErrAtDepth (m + 1) false 3 D' 1 (rosserPrimeList w₀ z') =
          C * ∑ q ∈ (Finset.Ioc w₀ z').filter Nat.Prime, (1 / ((q : ℝ) - 1)) * errA q := by
        rw [(rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 D').2.2.2.2.1 m, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        dsimp [errA]; have : C ≠ 0 := ne_of_gt hC_pos; field_simp
      rw [hfactor_C, hsum_split, ← hτ_eq, ← hV_eq]
      suffices hnorm :
          (∑ q ∈ (Finset.Ioc w₀ m_s).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * errA q) +
          (∑ q ∈ (Finset.Ioc m_s z').filter Nat.Prime, (1 / ((q : ℝ) - 1)) * errA q) ≤ chenB3Psi5 τ * V by
        calc C * ((∑ q ∈ (Finset.Ioc w₀ m_s).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * errA q) +
                (∑ q ∈ (Finset.Ioc m_s z').filter Nat.Prime, (1 / ((q : ℝ) - 1)) * errA q))
            ≤ C * (chenB3Psi5 τ * V) := mul_le_mul_of_nonneg_left hnorm (le_of_lt hC_pos)
          _ = C * chenB3Psi5 τ * V := by ring
      by_cases hτ_q : τ ≤ 1 / 4
      · have hms_eq : m_s = z' := by
          dsimp [m_s]
          have hz_le_fl : z' ≤ Nat.floor (Real.exp ((1 / 4 : ℝ) * Real.log (D' : ℝ))) := by
            refine Nat.le_floor ?_
            have h1 : Real.log (z' : ℝ) ≤ (1 / 4 : ℝ) * Real.log (D' : ℝ) := by
              rw [hτ_eq, div_le_iff₀ hLD_pos] at hτ_q; exact hτ_q
            calc (z' : ℝ) = Real.exp (Real.log (z' : ℝ)) := (Real.exp_log (Nat.cast_pos.mpr (by omega))).symm
              _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log (D' : ℝ)) := Real.exp_le_exp.mpr h1
          rw [min_eq_left hz_le_fl, max_eq_right (le_of_lt hwz)]
        rw [hms_eq, Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, add_zero]
        dsimp only [m_s] at hms_eq
        rw [hms_eq] at hzero_a
        have huhia_eq : u_hia = τ := min_eq_left hτ_q
        rw [huhia_eq] at hzero_a hzero_a_clean
        refine le_trans hzero_a (mul_le_mul_of_nonneg_right ?_ (le_of_lt hV_pos))
        unfold chenB3Psi5; rw [if_pos hτ_q]
        calc τ * ((1 + 1 / 2000000) * Q_A1 τ + (1 / 10000000) * τ * P_A1 τ)
            ≤ τ * ((24305 / 400 : ℝ) * (τ / (1 - τ)) ^ (4 : ℕ)) := mul_le_mul_of_nonneg_left hzero_a_clean (le_of_lt hτ_pos)
          _ = (24305 / 400 : ℝ) * (τ ^ (5 : ℕ) / (1 - τ) ^ (4 : ℕ)) := by rw [div_pow]; ring
      · push_neg at hτ_q
        have hLD_ge : (200000000 : ℝ) ≤ Real.log (D' : ℝ) :=
          le_trans (by norm_num) (div_log_ratio_shift_le hw₀ hwz hz2).2.2.2.1
        let P_A2 : ℝ → ℝ := fun u => (30001 / 10000 : ℝ) / (u * (1 - u))
        let Q_A2 : ℝ → ℝ := fun u => (30001 / 10000 : ℝ) * (Real.log u - Real.log (1 - u))
        have hPA2_nn : ∀ u ∈ Set.Icc (1 / 4 : ℝ) τ, 0 ≤ P_A2 u := fun u hu => by
          dsimp [P_A2]
          exact div_nonneg (by norm_num) (mul_nonneg (by linarith [hu.1]) (by linarith [hu.2, hτ_half]))
        have hQA2_der : ∀ u ∈ Set.Icc (1 / 4 : ℝ) τ, HasDerivAt Q_A2 (P_A2 u) u := fun u hu =>
          hasDerivAt_const_mul_log_ratio (by linarith [hu.1]) (by linarith [hu.2, hτ_half])
        have hPA2_anti : AntitoneOn P_A2 (Set.Icc (1 / 4 : ℝ) τ) :=
          (antitoneOn_const_div_mul_one_sub (c := 30001 / 10000) (a := 1 / 4) (b := 1 / 2)
            (by norm_num) (by norm_num) le_rfl).mono (fun x hx => ⟨hx.1, le_trans hx.2 hτ_half⟩)
        have hpeel_b := (rosser_uSpace_stieltjes_peel_step hw₀ hwm (le_refl z') hwz hLD_ge
          (u_lo := 1 / 4) (u_hi := τ) (M_err := 4) (by norm_num) (le_of_lt hτ_q) (by norm_num)
          hms1_lo (fun _ => by rw [hτ_eq]) errA P_A2 Q_A2 herrA_nn
          (fun hab1 _ => by
            have hqw : w₀ < m_s + 1 := lt_of_le_of_lt hwm (Nat.lt_succ_self m_s)
            rcases div_log_ratio_shift_le hw₀ hqw (le_trans (Nat.pow_le_pow_left hab1 2) hz2) with
              ⟨_, _, _, _, _, hu_h, hτq_nn, _, hτq_add⟩
            have hw_le1 : (Real.log ((m_s + 1 : ℕ) : ℝ) / Real.log (D' : ℝ)) /
                (1 - Real.log ((m_s + 1 : ℕ) : ℝ) / Real.log (D' : ℝ)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            have := le_trans (herrA_ih (m_s + 1) hqw hab1)
              (mul_le_mul_of_nonneg_right (chenB3Phi5_to_Psi5_shift_le.1 _ hτq_nn (by linarith only [hτq_add, hw_le1])) (hV_nn_all _))
            simpa only [Nat.add_sub_cancel] using this)
          (fun q hq => by
            rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1 with ⟨hq1, hq2⟩
            have hqw : w₀ < q := lt_trans (lt_of_le_of_lt hwm (Nat.lt_succ_self m_s)) hq1
            rcases div_log_ratio_shift_le hw₀ hqw (le_trans (Nat.pow_le_pow_left hq2 2) hz2) with
              ⟨_, _, _, _, _, hu_h, hτq_nn, hτq_mul, _⟩
            have hu_lo : (1 / 4 : ℝ) ≤ Real.log (q : ℝ) / Real.log (D' : ℝ) :=
              le_trans (hms1_lo (le_trans (le_of_lt hq1) hq2))
                (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hq1))) (le_of_lt hLD_pos))
            exact le_trans (herrA_ih q hqw hq2)
              (mul_le_mul_of_nonneg_right (chenB3Phi5_to_Psi5_shift_le.2.2 hu_lo hu_h hτq_nn hτq_mul) (hV_nn_all _)))
          hPA2_nn hQA2_der).2 hPA2_anti
        rw [← hτ_eq, ← hV_eq] at hpeel_b
        have huhia_eq : u_hia = 1 / 4 := min_eq_right (le_of_lt hτ_q)
        rw [huhia_eq] at hzero_a hzero_a_clean
        have hzero_a_val : τ * ((1 + 1 / 2000000) * Q_A1 (1 / 4) + (1 / 10000000) * (1 / 4) * P_A1 (1 / 4)) ≤
            τ * (24305 / 32400) := by
          have h1 := mul_le_mul_of_nonneg_left hzero_a_clean (le_of_lt hτ_pos)
          have h2 : (24305 / 400 : ℝ) * ((1 / 4 : ℝ) / (1 - 1 / 4)) ^ (4 : ℕ) = 24305 / 32400 := by norm_num
          rw [h2] at h1; exact h1
        have hQA2_eval : Q_A2 τ - Q_A2 (1 / 4) ≤ (30001 / 10000 : ℝ) * logRat3 (3 * τ / (1 - τ)) := by
          dsimp [Q_A2]
          have hlog_eq : Real.log τ - Real.log (1 - τ) - (Real.log (1 / 4 : ℝ) - Real.log (1 - 1 / 4 : ℝ)) =
              Real.log (3 * τ / (1 - τ)) := by
            have h1 : (1 - 1 / 4 : ℝ) = 3 / 4 := by norm_num
            have hd1 : τ / (1 - τ) ≠ 0 := ne_of_gt (div_pos (by linarith) (by linarith))
            have hd2 : ((1 / 4 : ℝ) / (3 / 4 : ℝ)) ≠ 0 := by norm_num
            rw [h1, ← Real.log_div (by linarith) (by linarith), ← Real.log_div (by norm_num) (by norm_num),
              ← Real.log_div hd1 hd2]
            congr 1; field_simp
          have hlr := log_le_logRat3.2.1 (show (1 : ℝ) ≤ 3 * τ / (1 - τ) by rw [one_le_div (by linarith)]; linarith)
          have : (30001 / 10000 : ℝ) * (Real.log τ - Real.log (1 - τ) - (Real.log (1 / 4 : ℝ) - Real.log (1 - 1 / 4 : ℝ))) ≤
              (30001 / 10000 : ℝ) * logRat3 (3 * τ / (1 - τ)) := by
            rw [hlog_eq]; exact mul_le_mul_of_nonneg_left hlr (by norm_num)
          linarith only [this]
        have hPA2_val : P_A2 (1 / 4) = 480016 / 30000 := by dsimp [P_A2]; norm_num
        obtain ⟨L_τ, hLτ⟩ : ∃ L_τ : ℝ, L_τ = logRat3 (3 * τ / (1 - τ)) := ⟨_, rfl⟩
        have hlr_nn : 0 ≤ L_τ := by
          rw [hLτ]; exact le_trans (Real.log_nonneg (by rw [one_le_div (by linarith)]; linarith))
            (log_le_logRat3.2.1 (by rw [one_le_div (by linarith)]; linarith))
        rw [← hLτ] at hQA2_eval
        have hpsi_eq_or : τ * (24305 / 32400) +
            τ * ((1 + 1 / 2000000) * (Q_A2 τ - Q_A2 (1 / 4)) + (1 / 5000000) * (P_A2 (1 / 4) + 4)) ≤
              chenB3Psi5 τ := by
          unfold chenB3Psi5
          rw [if_neg (not_le.mpr hτ_q), ← hLτ, hPA2_val]
          have hm := mul_le_mul_of_nonneg_left hQA2_eval (show 0 ≤ τ * (1 + 1 / 2000000) by linarith)
          nlinarith only [hm, hlr_nn, hτ_q, hτ_half]
        calc (∑ q ∈ (Finset.Ioc w₀ m_s).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * errA q) +
              (∑ q ∈ (Finset.Ioc m_s z').filter Nat.Prime, (1 / ((q : ℝ) - 1)) * errA q)
            ≤ (τ * (24305 / 32400) +
                τ * ((1 + 1 / 2000000) * (Q_A2 τ - Q_A2 (1 / 4)) + (1 / 5000000) * (P_A2 (1 / 4) + 4))) * V := by
              have h1 := le_trans hzero_a (mul_le_mul_of_nonneg_right hzero_a_val (le_of_lt hV_pos))
              have := add_le_add h1 hpeel_b; linarith only [this]
          _ ≤ chenB3Psi5 τ * V := mul_le_mul_of_nonneg_right hpsi_eq_or (le_of_lt hV_pos)
  exact hstep_A

private lemma rosserErrAtDepth_B3_step_B
    {w₀ : ℕ} (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ)) :
    ∀ (m' : ℕ) (C : ℝ), 0 < C →
      (∀ (z' D' : ℕ), 2 ≤ D' → z' ^ (2 : ℕ) ≤ D' →
        rosserErrAtDepth m' false 3 D' 1 (rosserPrimeList w₀ z') ≤
          C * chenB3Psi5 (Real.log (z' : ℝ) / Real.log (D' : ℝ)) *
            rosserPrimeDensity (rosserPrimeList w₀ z')) →
      ∀ (z' D' : ℕ), 2 ≤ D' →
        rosserErrAtDepth (m' + 1) true 3 D' 1 (rosserPrimeList w₀ z') ≤
          ((648 / 1000 : ℝ) * C) * chenB3Phi5 (Real.log (z' : ℝ) / Real.log (D' : ℝ)) *
            rosserPrimeDensity (rosserPrimeList w₀ z') := by
  rcases w0_large_cutoff_estimates hw₀ with ⟨hw₀_ge, hw₀5, _, _⟩
  rcases rosserErrAtDepth_B3_m0_m1_m2 hw₀ with ⟨_, htop_red, _, _⟩
  have hnil_of_le : ∀ {z' : ℕ}, z' ≤ w₀ → rosserPrimeList w₀ z' = [] := by
    intro z' hz'; unfold rosserPrimeList; rw [Finset.Ioc_eq_empty (by omega), Finset.filter_empty]; simp
  have hV_nn_all : ∀ z' : ℕ, 0 ≤ rosserPrimeDensity (rosserPrimeList w₀ z') := by
    intro z'; by_cases h : z' ≤ w₀
    · rw [hnil_of_le h]; simp [rosserPrimeDensity]
    · exact le_of_lt (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (by omega)).2.2
  have hstep_B : ∀ (m' : ℕ) (C : ℝ), 0 < C →
      (∀ (z' D' : ℕ), 2 ≤ D' → z' ^ (2 : ℕ) ≤ D' →
        rosserErrAtDepth m' false 3 D' 1 (rosserPrimeList w₀ z') ≤
          C * chenB3Psi5 (Real.log (z' : ℝ) / Real.log (D' : ℝ)) *
            rosserPrimeDensity (rosserPrimeList w₀ z')) →
      ∀ (z' D' : ℕ), 2 ≤ D' →
        rosserErrAtDepth (m' + 1) true 3 D' 1 (rosserPrimeList w₀ z') ≤
          ((648 / 1000 : ℝ) * C) * chenB3Phi5 (Real.log (z' : ℝ) / Real.log (D' : ℝ)) *
            rosserPrimeDensity (rosserPrimeList w₀ z') := by
    intro m' C hC_pos ih
    -- First prove on top-capped `z_c` satisfying `z_c ^ 3 ≤ D'`
    have hB_cap : ∀ (z_c D' : ℕ), 2 ≤ D' → z_c ^ (3 : ℕ) ≤ D' →
        let t_c := Real.log (z_c : ℝ) / Real.log (D' : ℝ)
        rosserErrAtDepth (m' + 1) true 3 D' 1 (rosserPrimeList w₀ z_c) ≤
          ((648 / 1000 : ℝ) * C) * (243 * t_c ^ (5 : ℕ)) * rosserPrimeDensity (rosserPrimeList w₀ z_c) := by
      intro z_c D' hD2 hzc3
      have hLD_pos : 0 < Real.log (D' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D'))
      have htc_nn : 0 ≤ Real.log (z_c : ℝ) / Real.log (D' : ℝ) := by
        by_cases h0 : z_c = 0
        · subst h0; simp
        · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z_c))) (le_of_lt hLD_pos)
      have htc_third : Real.log (z_c : ℝ) / Real.log (D' : ℝ) ≤ 1 / 3 := by
        rcases eq_or_lt_of_le (Nat.zero_le z_c) with rfl | hpos
        · simp
        · rw [div_le_iff₀ hLD_pos]
          have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hzc3 : ((z_c ^ (3 : ℕ) : ℕ) : ℝ) ≤ (D' : ℝ))
          rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1; linarith
      by_cases hwz : z_c ≤ w₀
      · rw [hnil_of_le hwz]; simp only [rosserErrAtDepth, rosserPrimeDensity, mul_one]; positivity
      · push_neg at hwz
        obtain ⟨V_c, hVc_eq⟩ : ∃ V_c : ℝ, V_c = rosserPrimeDensity (rosserPrimeList w₀ z_c) := ⟨_, rfl⟩
        have hVc_pos : 0 < V_c := by rw [hVc_eq]; exact (rosserPrimeDensity_filter_le_ratio_and_pos hw₀5 (le_of_lt hwz)).2.2
        obtain ⟨t_c, htc_eq⟩ : ∃ t_c : ℝ, t_c = Real.log (z_c : ℝ) / Real.log (D' : ℝ) := ⟨_, rfl⟩
        have htc_pos : 0 < t_c := by
          rw [htc_eq]; exact div_pos (lt_of_lt_of_le (by norm_num)
            (le_trans hw₀ (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hwz))))) hLD_pos
        have htc_hi : t_c ≤ 1 / 3 := by rwa [← htc_eq] at htc_third
        have hzc2 : z_c ^ (2 : ℕ) ≤ D' :=
          le_trans (Nat.pow_le_pow_right (by omega : 1 ≤ z_c) (by omega : 2 ≤ 3)) hzc3
        have hLD_ge : (200000000 : ℝ) ≤ Real.log (D' : ℝ) :=
          le_trans (by norm_num) (div_log_ratio_shift_le hw₀ hwz hzc2).2.2.2.1
        have hqm1_sq : ∀ {q : ℕ}, 0 < q → q ≤ z_c → (q - 1) ^ (2 : ℕ) ≤ D' / q := fun {q} hqp hqz => by
          rw [Nat.le_div_iff_mul_le hqp]
          calc (q - 1) ^ (2 : ℕ) * q ≤ q ^ (2 : ℕ) * q := Nat.mul_le_mul_right q (Nat.pow_le_pow_left (Nat.sub_le q 1) 2)
            _ = q ^ (3 : ℕ) := by ring
            _ ≤ D' := le_trans (Nat.pow_le_pow_left hqz 3) hzc3
        let errB : ℕ → ℝ := fun q => (1 / C) * rosserErrAtDepth m' false 3 (D' / q) 1 (rosserPrimeList w₀ (q - 1))
        have herrB_w1 : errB (w₀ + 1) = 0 := by
          dsimp [errB]; rw [hnil_of_le le_rfl]; simp [rosserErrAtDepth]
        have herrB_nn : ∀ {x y : ℕ}, ∀ q ∈ (Finset.Ioc x y).filter Nat.Prime, 0 ≤ errB q := fun q _ =>
          mul_nonneg (by positivity) (rosserErrAtDepth_structural_laws.2.2.1 m' false 3 (D' / q) _ 1 fun p hp =>
            le_trans (by omega : 3 ≤ w₀) (le_of_lt ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ (q - 1) 3 0).2.2.1 p hp).1))
        have herrB_ih : ∀ q : ℕ, w₀ < q → q ≤ z_c →
            errB q ≤ chenB3Psi5 (Real.log ((q - 1 : ℕ) : ℝ) / Real.log ((D' / q : ℕ) : ℝ)) *
              rosserPrimeDensity (rosserPrimeList w₀ (q - 1)) := by
          intro q hqw hqz
          have hdiv2 := (div_log_ratio_shift_le hw₀ hqw (le_trans (Nat.pow_le_pow_left hqz 2) hzc2)).2.1
          dsimp [errB]
          calc (1 / C) * rosserErrAtDepth m' false 3 (D' / q) 1 (rosserPrimeList w₀ (q - 1))
              ≤ (1 / C) * (C * chenB3Psi5 (Real.log ((q - 1 : ℕ) : ℝ) / Real.log ((D' / q : ℕ) : ℝ)) *
                  rosserPrimeDensity (rosserPrimeList w₀ (q - 1))) :=
                mul_le_mul_of_nonneg_left (ih (q - 1) (D' / q) hdiv2 (hqm1_sq (by omega) hqz)) (by positivity)
            _ = chenB3Psi5 (Real.log ((q - 1 : ℕ) : ℝ) / Real.log ((D' / q : ℕ) : ℝ)) *
                  rosserPrimeDensity (rosserPrimeList w₀ (q - 1)) := by
                have : C ≠ 0 := ne_of_gt hC_pos; field_simp
        have herrB_cap : ∀ q : ℕ, w₀ < q → q ≤ z_c → errB q ≤ 5 * rosserPrimeDensity (rosserPrimeList w₀ (q - 1)) := by
          intro q hqw hqz
          rcases div_log_ratio_shift_le hw₀ hqw (le_trans (Nat.pow_le_pow_left hqz 2) hzc2) with
            ⟨_, _, _, _, _, _, hτq_nn, _, hτq_add⟩
          have hu_third : Real.log (q : ℝ) / Real.log (D' : ℝ) ≤ 1 / 3 :=
            le_trans (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hqz)) (le_of_lt hLD_pos)) htc_third
          have hw_half : (Real.log (q : ℝ) / Real.log (D' : ℝ)) / (1 - Real.log (q : ℝ) / Real.log (D' : ℝ)) ≤ 1 / 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          exact le_trans (herrB_ih q hqw hqz)
            (mul_le_mul_of_nonneg_right (chenB3Psi5_to_Phi5_shift_le.1 _ hτq_nn (by linarith only [hτq_add, hw_half])) (hV_nn_all _))
        -- Split `(w₀, z_c]` at `1 / 8` and then `(m₁, z_c]` at `1 / 5`
        rcases rosser_split_interval_at_log (le_of_lt hwz) hD2 (1 / 8 : ℝ) (fun q => (1 / ((q : ℝ) - 1)) * errB q)
          with ⟨hwm1, hm1z, hsplit1, hm1_hi, hm1_lo⟩
        let m₁ := max w₀ (min z_c (Nat.floor (Real.exp ((1 / 8 : ℝ) * Real.log (D' : ℝ)))))
        let P_B1 : ℝ → ℝ := fun u => 221 * u ^ (3 : ℕ)
        let Q_B1 : ℝ → ℝ := fun u => (221 / 4 : ℝ) * u ^ (4 : ℕ)
        have hPB1_nn : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 8), 0 ≤ P_B1 u := fun u hu =>
          mul_nonneg (by norm_num) (pow_nonneg hu.1 3)
        have hPB1_mono : MonotoneOn P_B1 (Set.Icc (0 : ℝ) (1 / 8)) := fun x hx y _ hxy =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy 3) (by norm_num)
        have hQB1_der : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 8), HasDerivAt Q_B1 (P_B1 u) u := fun u _ => by
          dsimp [Q_B1, P_B1]
          convert ((hasDerivAt_id' u).pow 4).const_mul (221 / 4 : ℝ) using 1; ring
        let u_hi1 := min t_c (1 / 8)
        have huhi1_nn : 0 ≤ u_hi1 := le_min (le_of_lt htc_pos) (by norm_num)
        have huhi1_hi : u_hi1 ≤ 1 / 8 := min_le_right _ _
        have hsub1 : Set.Icc 0 u_hi1 ⊆ Set.Icc (0 : ℝ) (1 / 8) := fun x hx => ⟨hx.1, le_trans hx.2 huhi1_hi⟩
        have hzero_1 := rosser_uSpace_zero_stieltjes_step hw₀ hm1z hwz hD2 huhi1_nn
          (fun hw1m => le_min (by
            rw [htc_eq]
            exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hm1z)) (le_of_lt hLD_pos))
            (hm1_hi hw1m))
          errB P_B1 Q_B1 herrB_w1
          (fun q hq => by
            rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1 with ⟨hq1, hq2⟩
            have hqw : w₀ < q := by omega
            have hqz : q ≤ z_c := le_trans hq2 hm1z
            rcases div_log_ratio_shift_le hw₀ hqw (le_trans (Nat.pow_le_pow_left hqz 2) hzc2) with
              ⟨_, _, _, _, hu_pos, _, hτq_nn, hτq_mul, _⟩
            have hu_hi : Real.log (q : ℝ) / Real.log (D' : ℝ) ≤ 1 / 8 :=
              le_trans (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hq2)) (le_of_lt hLD_pos))
                (hm1_hi (by omega))
            exact le_trans (herrB_ih q hqw hqz)
              (mul_le_mul_of_nonneg_right (chenB3Psi5_to_Phi5_shift_le.2.1 hu_pos hu_hi hτq_nn hτq_mul) (hV_nn_all _)))
          (fun u hu => hPB1_nn u (hsub1 hu)) (hPB1_mono.mono hsub1)
          (by dsimp [Q_B1]; norm_num) (fun u hu => hQB1_der u (hsub1 hu))
        dsimp only at hzero_1
        rw [← htc_eq, ← hVc_eq] at hzero_1
        have hfactor_C : rosserErrAtDepth (m' + 1) true 3 D' 1 (rosserPrimeList w₀ z_c) =
            C * ∑ q ∈ (Finset.Ioc w₀ z_c).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * errB q := by
          rw [(rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z_c 3 D').2.2.2.2.2 hzc3 m', Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          dsimp [errB]; have : C ≠ 0 := ne_of_gt hC_pos; field_simp
        rw [hfactor_C, hsplit1, ← htc_eq, ← hVc_eq]
        suffices hnorm :
            (∑ q ∈ (Finset.Ioc w₀ m₁).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * errB q) +
            (∑ q ∈ (Finset.Ioc m₁ z_c).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * errB q) ≤
              (648 / 1000 : ℝ) * (243 * t_c ^ (5 : ℕ)) * V_c by
          calc C * ((∑ q ∈ (Finset.Ioc w₀ m₁).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * errB q) +
                  (∑ q ∈ (Finset.Ioc m₁ z_c).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * errB q))
              ≤ C * ((648 / 1000 : ℝ) * (243 * t_c ^ (5 : ℕ)) * V_c) := mul_le_mul_of_nonneg_left hnorm (le_of_lt hC_pos)
            _ = ((648 / 1000 : ℝ) * C) * (243 * t_c ^ (5 : ℕ)) * V_c := by ring
        by_cases htc8 : t_c ≤ 1 / 8
        · have hm1_eq : m₁ = z_c := by
            dsimp [m₁]
            have hz_fl : z_c ≤ Nat.floor (Real.exp ((1 / 8 : ℝ) * Real.log (D' : ℝ))) := by
              refine Nat.le_floor ?_
              have h1 : Real.log (z_c : ℝ) ≤ (1 / 8 : ℝ) * Real.log (D' : ℝ) := by
                rw [htc_eq, div_le_iff₀ hLD_pos] at htc8; exact htc8
              calc (z_c : ℝ) = Real.exp (Real.log (z_c : ℝ)) := (Real.exp_log (Nat.cast_pos.mpr (by omega))).symm
                _ ≤ Real.exp ((1 / 8 : ℝ) * Real.log (D' : ℝ)) := Real.exp_le_exp.mpr h1
            rw [min_eq_left hz_fl, max_eq_right (le_of_lt hwz)]
          rw [hm1_eq, Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, add_zero]
          dsimp only [m₁] at hm1_eq
          rw [hm1_eq] at hzero_1
          have huhi1_eq : u_hi1 = t_c := min_eq_left htc8
          rw [huhi1_eq] at hzero_1
          refine le_trans hzero_1 (mul_le_mul_of_nonneg_right ?_ (le_of_lt hVc_pos))
          dsimp [Q_B1, P_B1]
          have htc5_nn : 0 ≤ t_c ^ (5 : ℕ) := pow_nonneg (le_of_lt htc_pos) 5
          have hrew : t_c * ((1 + 1 / 2000000) * ((221 / 4 : ℝ) * t_c ^ (4 : ℕ)) + (1 / 10000000) * t_c * (221 * t_c ^ (3 : ℕ))) =
              ((1 + 1 / 2000000) * (221 / 4 : ℝ) + (1 / 10000000) * 221) * t_c ^ (5 : ℕ) := by ring
          rw [hrew]
          nlinarith only [htc5_nn]
        · push_neg at htc8
          have huhi1_eq : u_hi1 = 1 / 8 := min_eq_right (le_of_lt htc8)
          rw [huhi1_eq] at hzero_1
          have hzero_1_val : t_c * ((1 + 1 / 2000000) * Q_B1 (1 / 8) + (1 / 10000000) * (1 / 8) * P_B1 (1 / 8)) ≤
              t_c * (221 / 16384 + 1 / 10000000) := by
            dsimp [Q_B1, P_B1]; nlinarith only [htc_pos]
          -- Split `(m₁, z_c]` at `1 / 5`
          rcases rosser_split_interval_at_log hm1z hD2 (1 / 5 : ℝ) (fun q => (1 / ((q : ℝ) - 1)) * errB q)
            with ⟨hm1m2, hm2z, hsplit2, hm2_hi, hm2_lo⟩
          let m₂ := max m₁ (min z_c (Nat.floor (Real.exp ((1 / 5 : ℝ) * Real.log (D' : ℝ)))))
          let P_B2 : ℝ → ℝ := fun u => 56 / 128 + 20 * (u - 1 / 8) + 520 * (u - 1 / 8) ^ (2 : ℕ)
          let Q_B2 : ℝ → ℝ := fun u =>
            221 / 16384 + (56 / 128 : ℝ) * (u - 1 / 8) + 10 * (u - 1 / 8) ^ (2 : ℕ) + (520 / 3 : ℝ) * (u - 1 / 8) ^ (3 : ℕ)
          have hPB2_nn : ∀ u ∈ Set.Icc (1 / 8 : ℝ) (1 / 5), 0 ≤ P_B2 u := fun u hu => by
            dsimp [P_B2]
            exact add_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (by linarith [hu.1])))
              (mul_nonneg (by norm_num) (sq_nonneg _))
          have hQB2_der : ∀ u ∈ Set.Icc (1 / 8 : ℝ) (1 / 5), HasDerivAt Q_B2 (P_B2 u) u := fun u _ => by
            dsimp [Q_B2, P_B2]
            have hs : HasDerivAt (fun x : ℝ => x - 1 / 8) 1 u := by
              convert (hasDerivAt_id' u).sub_const (1 / 8 : ℝ) using 1
            convert (((hasDerivAt_const u (221 / 16384 : ℝ)).add (hs.const_mul (56 / 128 : ℝ))).add
              ((hs.pow 2).const_mul 10)).add ((hs.pow 3).const_mul (520 / 3 : ℝ)) using 1; ring
          have hPB2_mono : MonotoneOn P_B2 (Set.Icc (1 / 8 : ℝ) (1 / 5)) := fun x hx y _ hxy => by
            dsimp [P_B2]
            have hp : (x - 1 / 8) ^ (2 : ℕ) ≤ (y - 1 / 8) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith [hx.1]) (by linarith) 2
            linarith only [hxy, hp]
          let u_hi2 := min t_c (1 / 5)
          have huhi2_lo : (1 / 8 : ℝ) ≤ u_hi2 := le_min (le_of_lt htc8) (by norm_num)
          have huhi2_hi : u_hi2 ≤ 1 / 5 := min_le_right _ _
          have hsub2 : Set.Icc (1 / 8 : ℝ) u_hi2 ⊆ Set.Icc (1 / 8 : ℝ) (1 / 5) := fun x hx => ⟨hx.1, le_trans hx.2 huhi2_hi⟩
          have hpeel_2 := (rosser_uSpace_stieltjes_peel_step hw₀ hwm1 hm2z hwz hLD_ge
            (u_lo := 1 / 8) (u_hi := u_hi2) (M_err := 5) (by norm_num) huhi2_lo (by norm_num)
            (fun hab1 => hm1_lo (le_trans hab1 hm2z))
            (fun hab1 => le_min (by
              rw [htc_eq]
              exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hm2z)) (le_of_lt hLD_pos))
              (hm2_hi hab1))
            errB P_B2 Q_B2 herrB_nn
            (fun hab1 _ => by
              have := herrB_cap (m₁ + 1) (lt_of_le_of_lt hwm1 (Nat.lt_succ_self m₁)) (le_trans hab1 hm2z)
              simpa only [Nat.add_sub_cancel] using this)
            (fun q hq => by
              rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1 with ⟨hq1, hq2⟩
              have hqw : w₀ < q := lt_trans (lt_of_le_of_lt hwm1 (Nat.lt_succ_self m₁)) hq1
              have hqz : q ≤ z_c := le_trans hq2 hm2z
              rcases div_log_ratio_shift_le hw₀ hqw (le_trans (Nat.pow_le_pow_left hqz 2) hzc2) with
                ⟨_, _, _, _, _, _, hτq_nn, hτq_mul, _⟩
              have hu_lo : (1 / 8 : ℝ) ≤ Real.log (q : ℝ) / Real.log (D' : ℝ) :=
                le_trans (hm1_lo (le_trans (le_trans (le_of_lt hq1) hq2) hm2z))
                  (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hq1))) (le_of_lt hLD_pos))
              have hu_hi : Real.log (q : ℝ) / Real.log (D' : ℝ) ≤ 1 / 5 :=
                le_trans (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hq2)) (le_of_lt hLD_pos))
                  (hm2_hi (le_trans (le_of_lt hq1) hq2))
              exact le_trans (herrB_ih q hqw hqz)
                (mul_le_mul_of_nonneg_right (chenB3Psi5_to_Phi5_shift_le.2.2.1 hu_lo hu_hi hτq_nn hτq_mul) (hV_nn_all _)))
            (fun u hu => hPB2_nn u (hsub2 hu)) (fun u hu => hQB2_der u (hsub2 hu))).1 (hPB2_mono.mono hsub2)
          rw [← htc_eq, ← hVc_eq] at hpeel_2
          have hQB2_0 : Q_B2 (1 / 8) = 221 / 16384 := by dsimp [Q_B2]; norm_num
          rw [hQB2_0] at hpeel_2
          have hPB2_le5 : P_B2 u_hi2 ≤ 5 := by
            have := hPB2_mono (hsub2 ⟨huhi2_lo, le_rfl⟩) ⟨by norm_num, le_rfl⟩ huhi2_hi
            have hval : P_B2 (1 / 5) ≤ 5 := by dsimp [P_B2]; norm_num
            linarith only [this, hval]
          have hPB2_nn_u : 0 ≤ P_B2 u_hi2 := hPB2_nn u_hi2 (hsub2 ⟨huhi2_lo, le_rfl⟩)
          have hQB2_le : Q_B2 u_hi2 ≤ 71957 / 409600 := by
            have hm := monotoneOn_of_deriv_nonneg_Icc hQB2_der hPB2_nn
            have := hm (hsub2 ⟨huhi2_lo, le_rfl⟩) ⟨by norm_num, le_rfl⟩ huhi2_hi
            have hval : Q_B2 (1 / 5) = 71957 / 409600 := by dsimp [Q_B2]; norm_num
            linarith only [this, hval]
          have hQB2_ge : 221 / 16384 ≤ Q_B2 u_hi2 := by
            rw [← hQB2_0]
            exact (monotoneOn_of_deriv_nonneg_Icc hQB2_der hPB2_nn) ⟨le_rfl, by norm_num⟩ (hsub2 ⟨huhi2_lo, le_rfl⟩) huhi2_lo
          rw [hsplit2]
          by_cases htc5 : t_c ≤ 1 / 5
          · have hm2_eq : m₂ = z_c := by
              dsimp [m₂]
              have hz_fl : z_c ≤ Nat.floor (Real.exp ((1 / 5 : ℝ) * Real.log (D' : ℝ))) := by
                refine Nat.le_floor ?_
                have h1 : Real.log (z_c : ℝ) ≤ (1 / 5 : ℝ) * Real.log (D' : ℝ) := by
                  rw [htc_eq, div_le_iff₀ hLD_pos] at htc5; exact htc5
                calc (z_c : ℝ) = Real.exp (Real.log (z_c : ℝ)) := (Real.exp_log (Nat.cast_pos.mpr (by omega))).symm
                  _ ≤ Real.exp ((1 / 5 : ℝ) * Real.log (D' : ℝ)) := Real.exp_le_exp.mpr h1
              rw [min_eq_left hz_fl, max_eq_right hm1z]
            dsimp only [m₂, m₁] at hm2_eq
            rw [hm2_eq] at hpeel_2 ⊢
            rw [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, add_zero]
            have huhi2_eq : u_hi2 = t_c := min_eq_left htc5
            rw [huhi2_eq] at hpeel_2 hPB2_le5 hPB2_nn_u hQB2_le hQB2_ge
            have henv := chenB3_poly_phi5_steps.2.2.2.2.1 t_c (le_of_lt htc8) htc5
            have hcomb :
                t_c * (221 / 16384 + 1 / 10000000) +
                t_c * ((1 + 1 / 2000000) * (Q_B2 t_c - 221 / 16384) + (1 / 5000000) * (P_B2 t_c + 5)) ≤
                  (648 / 1000 : ℝ) * (243 * t_c ^ (5 : ℕ)) := by
              have h1 :
                  t_c * (221 / 16384 + 1 / 10000000) +
                  t_c * ((1 + 1 / 2000000) * (Q_B2 t_c - 221 / 16384) + (1 / 5000000) * (P_B2 t_c + 5)) ≤
                  t_c * Q_B2 t_c + 1 / 100000 := by
                nlinarith only [hQB2_le, hQB2_ge, hPB2_le5, hPB2_nn_u, htc8, htc5]
              exact le_trans h1 henv
            calc (∑ q ∈ (Finset.Ioc w₀ m₁).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * errB q) +
                  (∑ q ∈ (Finset.Ioc m₁ z_c).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * errB q)
                ≤ (t_c * (221 / 16384 + 1 / 10000000) +
                    t_c * ((1 + 1 / 2000000) * (Q_B2 t_c - 221 / 16384) + (1 / 5000000) * (P_B2 t_c + 5))) * V_c := by
                  have h1 := le_trans hzero_1 (mul_le_mul_of_nonneg_right hzero_1_val (le_of_lt hVc_pos))
                  have := add_le_add h1 hpeel_2; linarith only [this]
              _ ≤ (648 / 1000 : ℝ) * (243 * t_c ^ (5 : ℕ)) * V_c := mul_le_mul_of_nonneg_right hcomb (le_of_lt hVc_pos)
          · push_neg at htc5
            let P_B3 : ℝ → ℝ := fun u => 49 / 10 + 132 * (u - 1 / 5) - 210 * (u - 1 / 5) ^ (2 : ℕ)
            let Q_B3 : ℝ → ℝ := fun u =>
              71957 / 409600 + (49 / 10 : ℝ) * (u - 1 / 5) + 66 * (u - 1 / 5) ^ (2 : ℕ) - 70 * (u - 1 / 5) ^ (3 : ℕ)
            have hPB3_nn : ∀ u ∈ Set.Icc (1 / 5 : ℝ) (1 / 3), 0 ≤ P_B3 u := fun u hu => by
              dsimp [P_B3]; nlinarith only [hu.1, hu.2]
            have hQB3_der : ∀ u ∈ Set.Icc (1 / 5 : ℝ) (1 / 3), HasDerivAt Q_B3 (P_B3 u) u := fun u _ => by
              dsimp [Q_B3, P_B3]
              have hs : HasDerivAt (fun x : ℝ => x - 1 / 5) 1 u := by
                convert (hasDerivAt_id' u).sub_const (1 / 5 : ℝ) using 1
              convert (((hasDerivAt_const u (71957 / 409600 : ℝ)).add (hs.const_mul (49 / 10 : ℝ))).add
                ((hs.pow 2).const_mul 66)).sub ((hs.pow 3).const_mul 70) using 1; ring
            have hPB3_mono : MonotoneOn P_B3 (Set.Icc (1 / 5 : ℝ) (1 / 3)) := by
              refine monotoneOn_of_deriv_nonneg_Icc (f' := fun u => 132 - 420 * (u - 1 / 5)) (fun u _ => ?_) (fun u hu => ?_)
              · dsimp [P_B3]
                have hs : HasDerivAt (fun x : ℝ => x - 1 / 5) 1 u := by
                  convert (hasDerivAt_id' u).sub_const (1 / 5 : ℝ) using 1
                convert ((hasDerivAt_const u (49 / 10 : ℝ)).add (hs.const_mul 132)).sub ((hs.pow 2).const_mul 210) using 1; ring
              · linarith [hu.2]
            have hsub3 : Set.Icc (1 / 5 : ℝ) t_c ⊆ Set.Icc (1 / 5 : ℝ) (1 / 3) := fun x hx => ⟨hx.1, le_trans hx.2 htc_hi⟩
            have hwm2 : w₀ ≤ m₂ := le_trans hwm1 hm1m2
            have hpeel_3 := (rosser_uSpace_stieltjes_peel_step hw₀ hwm2 (le_refl z_c) hwz hLD_ge
              (u_lo := 1 / 5) (u_hi := t_c) (M_err := 5) (by norm_num) (le_of_lt htc5) (by norm_num)
              hm2_lo (fun _ => by rw [htc_eq]) errB P_B3 Q_B3 herrB_nn
              (fun hab1 _ => by
                have := herrB_cap (m₂ + 1) (lt_of_le_of_lt hwm2 (Nat.lt_succ_self m₂)) hab1
                simpa only [Nat.add_sub_cancel] using this)
              (fun q hq => by
                rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1 with ⟨hq1, hq2⟩
                have hqw : w₀ < q := lt_trans (lt_of_le_of_lt hwm2 (Nat.lt_succ_self m₂)) hq1
                rcases div_log_ratio_shift_le hw₀ hqw (le_trans (Nat.pow_le_pow_left hq2 2) hzc2) with
                  ⟨_, _, _, _, _, _, hτq_nn, _, hτq_add⟩
                have hu_lo : (1 / 5 : ℝ) ≤ Real.log (q : ℝ) / Real.log (D' : ℝ) :=
                  le_trans (hm2_lo (le_trans (le_of_lt hq1) hq2))
                    (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hq1))) (le_of_lt hLD_pos))
                have hu_hi : Real.log (q : ℝ) / Real.log (D' : ℝ) ≤ 1 / 3 :=
                  le_trans (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hq2)) (le_of_lt hLD_pos)) htc_third
                exact le_trans (herrB_ih q hqw hq2)
                  (mul_le_mul_of_nonneg_right (chenB3Psi5_to_Phi5_shift_le.2.2.2 hu_lo hu_hi hτq_nn hτq_add) (hV_nn_all _)))
              (fun u hu => hPB3_nn u (hsub3 hu)) (fun u hu => hQB3_der u (hsub3 hu))).1 (hPB3_mono.mono hsub3)
            rw [← htc_eq, ← hVc_eq] at hpeel_3
            have hQB3_0 : Q_B3 (1 / 5) = 71957 / 409600 := by dsimp [Q_B3]; norm_num
            rw [hQB3_0] at hpeel_3
            have huhi2_eq : u_hi2 = 1 / 5 := min_eq_right (le_of_lt htc5)
            rw [huhi2_eq] at hpeel_2 hPB2_le5 hPB2_nn_u hQB2_le hQB2_ge
            have hQB2_exact : Q_B2 (1 / 5) = 71957 / 409600 := by dsimp [Q_B2]; norm_num
            rw [hQB2_exact] at hpeel_2
            have hPB3_le20 : P_B3 t_c ≤ 20 := by dsimp [P_B3]; nlinarith only [htc5, htc_hi]
            have hPB3_nn_u : 0 ≤ P_B3 t_c := hPB3_nn t_c ⟨le_of_lt htc5, htc_hi⟩
            have hQB3_le2 : Q_B3 t_c ≤ 2 := by
              have hm := monotoneOn_of_deriv_nonneg_Icc hQB3_der hPB3_nn
              have := hm ⟨le_of_lt htc5, htc_hi⟩ ⟨by norm_num, le_rfl⟩ htc_hi
              have hval : Q_B3 (1 / 3) ≤ 2 := by dsimp [Q_B3]; norm_num
              linarith only [this, hval]
            have hQB3_ge : 71957 / 409600 ≤ Q_B3 t_c := by
              rw [← hQB3_0]
              exact (monotoneOn_of_deriv_nonneg_Icc hQB3_der hPB3_nn) ⟨le_rfl, by norm_num⟩ ⟨le_of_lt htc5, htc_hi⟩ (le_of_lt htc5)
            have henv := chenB3_poly_phi5_steps.2.2.2.2.2 t_c (le_of_lt htc5) htc_hi
            have hcomb :
                t_c * (221 / 16384 + 1 / 10000000) +
                t_c * ((1 + 1 / 2000000) * (71957 / 409600 - 221 / 16384) + (1 / 5000000) * (P_B2 (1 / 5) + 5)) +
                t_c * ((1 + 1 / 2000000) * (Q_B3 t_c - 71957 / 409600) + (1 / 5000000) * (P_B3 t_c + 5)) ≤
                  (648 / 1000 : ℝ) * (243 * t_c ^ (5 : ℕ)) := by
              have h1 :
                  t_c * (221 / 16384 + 1 / 10000000) +
                  t_c * ((1 + 1 / 2000000) * (71957 / 409600 - 221 / 16384) + (1 / 5000000) * (P_B2 (1 / 5) + 5)) +
                  t_c * ((1 + 1 / 2000000) * (Q_B3 t_c - 71957 / 409600) + (1 / 5000000) * (P_B3 t_c + 5)) ≤
                  t_c * Q_B3 t_c + 1 / 100000 := by
                nlinarith only [hPB2_le5, hPB2_nn_u, hQB3_le2, hQB3_ge, hPB3_le20, hPB3_nn_u, htc5, htc_hi]
              exact le_trans h1 henv
            calc (∑ q ∈ (Finset.Ioc w₀ m₁).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * errB q) +
                  ((∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * errB q) +
                    (∑ q ∈ (Finset.Ioc m₂ z_c).filter Nat.Prime, (1 / ((q : ℝ) - 1)) * errB q))
                ≤ (t_c * (221 / 16384 + 1 / 10000000) +
                    t_c * ((1 + 1 / 2000000) * (71957 / 409600 - 221 / 16384) + (1 / 5000000) * (P_B2 (1 / 5) + 5)) +
                    t_c * ((1 + 1 / 2000000) * (Q_B3 t_c - 71957 / 409600) + (1 / 5000000) * (P_B3 t_c + 5))) * V_c := by
                  have h1 := le_trans hzero_1 (mul_le_mul_of_nonneg_right hzero_1_val (le_of_lt hVc_pos))
                  have := add_le_add h1 (add_le_add hpeel_2 hpeel_3); linarith only [this]
              _ ≤ (648 / 1000 : ℝ) * (243 * t_c ^ (5 : ℕ)) * V_c := mul_le_mul_of_nonneg_right hcomb (le_of_lt hVc_pos)
    -- Lift from `z_cap = min z' (natRootFloor 3 D')` to arbitrary `z'`!
    intro z' D' hD2
    rcases htop_red (m' + 1) (by omega) z' D' hD2 with ⟨heq_cap, hcap3, hVcap_le⟩
    let z_cap := min z' (natRootFloor 3 D')
    have hcap_bound := hB_cap z_cap D' hD2 hcap3
    dsimp only at hcap_bound
    have hLD_pos : 0 < Real.log (D' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D'))
    let t_c := Real.log (z_cap : ℝ) / Real.log (D' : ℝ)
    let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
    have htc_nn : 0 ≤ t_c := by
      dsimp [t_c]; by_cases h0 : z_cap = 0
      · rw [h0]; simp
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z_cap))) (le_of_lt hLD_pos)
    have htc_le_t : t_c ≤ min τ (1 / 3) := by
      refine le_min ?_ ?_
      · rcases eq_or_lt_of_le (Nat.zero_le z_cap) with h0 | hpos
        · dsimp [t_c, τ]; rw [← h0]; simp
          by_cases hz0 : z' = 0
          · subst hz0; simp
          · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z'))) (le_of_lt hLD_pos)
        · exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hpos)
            (by exact_mod_cast min_le_left z' (natRootFloor 3 D'))) (le_of_lt hLD_pos)
      · rcases eq_or_lt_of_le (Nat.zero_le z_cap) with h0 | hpos
        · dsimp [t_c]; rw [← h0]; simp
        · rw [div_le_iff₀ hLD_pos]
          have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hcap3 : ((z_cap ^ (3 : ℕ) : ℕ) : ℝ) ≤ (D' : ℝ))
          rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1; linarith
    have ht_pow : ((648 / 1000 : ℝ) * C) * (243 * t_c ^ (5 : ℕ)) ≤ ((648 / 1000 : ℝ) * C) * (243 * (min τ (1 / 3)) ^ (5 : ℕ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htc_nn htc_le_t 5) (by norm_num)) (by positivity)
    have hmin_nn : 0 ≤ ((648 / 1000 : ℝ) * C) * (243 * (min τ (1 / 3)) ^ (5 : ℕ)) := by
      have : 0 ≤ min τ (1 / 3) := le_trans htc_nn htc_le_t
      positivity
    rw [heq_cap]
    calc rosserErrAtDepth (m' + 1) true 3 D' 1 (rosserPrimeList w₀ z_cap)
        ≤ ((648 / 1000 : ℝ) * C) * (243 * t_c ^ (5 : ℕ)) * rosserPrimeDensity (rosserPrimeList w₀ z_cap) := hcap_bound
      _ ≤ ((648 / 1000 : ℝ) * C) * (243 * (min τ (1 / 3)) ^ (5 : ℕ)) *
            (max 1 ((3000001 / 1000000 : ℝ) * τ) * rosserPrimeDensity (rosserPrimeList w₀ z')) :=
          mul_le_mul ht_pow hVcap_le (hV_nn_all z_cap) hmin_nn
      _ = ((648 / 1000 : ℝ) * C) * chenB3Phi5 τ * rosserPrimeDensity (rosserPrimeList w₀ z') := by
          unfold chenB3Phi5; ring
  exact hstep_B

theorem rosserErrAtDepth_B3_Phi5_ge2
    {w₀ : ℕ} (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ)) :
    ∀ k : ℕ,
      (∀ (z' D' : ℕ), 2 ≤ D' →
        let L := rosserPrimeList w₀ z'
        let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
        rosserErrAtDepth (2 * (2 + k)) true 3 D' 1 L ≤
          (55 / 1000 : ℝ) * (648 / 1000 : ℝ) ^ k * chenB3Phi5 τ * rosserPrimeDensity L) ∧
      (∀ (z' D' : ℕ), 2 ≤ D' → z' ^ (2 : ℕ) ≤ D' →
        let L := rosserPrimeList w₀ z'
        let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
        rosserErrAtDepth (2 * (2 + k) + 1) false 3 D' 1 L ≤
          (55 / 1000 : ℝ) * (648 / 1000 : ℝ) ^ k * chenB3Psi5 τ * rosserPrimeDensity L) := by
  have hm4_base := (rosserErrAtDepth_B3_m3_m4 hw₀).2
  have hstep_A := rosserErrAtDepth_B3_step_A hw₀
  have hstep_B := rosserErrAtDepth_B3_step_B hw₀
  -- Now induct on `k : ℕ`!
  intro k
  induction k with
  | zero =>
      have hev : ∀ (z' D' : ℕ), 2 ≤ D' →
          rosserErrAtDepth 4 true 3 D' 1 (rosserPrimeList w₀ z') ≤
            (55 / 1000 : ℝ) * (648 / 1000 : ℝ) ^ (0 : ℕ) * chenB3Phi5 (Real.log (z' : ℝ) / Real.log (D' : ℝ)) *
              rosserPrimeDensity (rosserPrimeList w₀ z') := by
        intro z' D' hD2
        simpa only [pow_zero, mul_one] using (hm4_base z' D' hD2).2
      refine ⟨hev, fun z' D' hD2 hz2 => ?_⟩
      simpa only [pow_zero, mul_one] using hstep_A 4 (55 / 1000) (by norm_num)
        (fun a b h => (hm4_base a b h).2) z' D' hD2 hz2
  | succ k ih =>
      have hCk_pos : 0 < (55 / 1000 : ℝ) * (648 / 1000 : ℝ) ^ k := by positivity
      have hev : ∀ (z' D' : ℕ), 2 ≤ D' →
          rosserErrAtDepth (2 * (2 + (k + 1))) true 3 D' 1 (rosserPrimeList w₀ z') ≤
            (55 / 1000 : ℝ) * (648 / 1000 : ℝ) ^ (k + 1) * chenB3Phi5 (Real.log (z' : ℝ) / Real.log (D' : ℝ)) *
              rosserPrimeDensity (rosserPrimeList w₀ z') := by
        intro z' D' hD2
        have h1 := hstep_B (2 * (2 + k) + 1) ((55 / 1000 : ℝ) * (648 / 1000 : ℝ) ^ k) hCk_pos ih.2 z' D' hD2
        have hm_eq : 2 * (2 + (k + 1)) = (2 * (2 + k) + 1) + 1 := by omega
        have hc_eq : (55 / 1000 : ℝ) * (648 / 1000 : ℝ) ^ (k + 1) =
            (648 / 1000 : ℝ) * ((55 / 1000 : ℝ) * (648 / 1000 : ℝ) ^ k) := by rw [pow_succ]; ring
        rw [hm_eq, hc_eq]
        exact h1
      have hCk1_pos : 0 < (55 / 1000 : ℝ) * (648 / 1000 : ℝ) ^ (k + 1) := by positivity
      exact ⟨hev, hstep_A (2 * (2 + (k + 1))) _ hCk1_pos hev⟩


def fvCertT2 : List ℕ := [102066, 102155, 102249, 102348, 102455, 102568, 102688, 102816, 102953, 103099, 103255, 103421, 103598, 103788, 103990, 104206, 104438, 104685, 104949, 105232, 105534, 105857, 106203, 106574, 106970, 107395, 107849, 108336, 108858, 109416, 110015, 110657, 111344, 112082, 112872, 113721, 114631, 115607, 116656, 117781, 118990, 120289, 121684, 123185, 124798, 126208, 127648, 129121, 130629, 132172, 133752, 135371, 137029, 138728, 140470, 142256, 144089, 145969, 147898, 149880, 151915, 154007, 156156, 158367, 160641, 162981, 165391, 167873, 170430, 173067, 175786, 178592, 181490, 184483, 187576, 190775, 194084, 197511, 201061, 204740]
def lrCertT2 : List ℕ := [33273, 32203, 31199, 30256, 29368, 28531, 27740, 26992, 26284, 25611, 24972, 24365, 23786, 23234, 22707, 22203, 21722, 21260, 20818, 20394, 19987, 19596, 19220, 18858, 18510, 18174, 17850, 17537, 17235, 16944, 16662, 16389, 16125, 15870, 15622, 15382, 15150, 14924, 14705, 14492, 14286, 14085, 13889, 13700, 13515, 13335, 13160, 12989, 12823, 12661, 12503, 12349, 12198, 12052, 11909, 11769, 11632, 11499, 11368, 11241, 11116, 10994, 10875, 10758, 10644, 10532, 10422, 10315, 10210, 10107, 10006, 9907, 9810, 9715, 9622, 9531, 9441, 9353, 9266, 9181]

def lrNumNat (A B : ℕ) : ℕ := (A - B) * (A * A + 10 * A * B + B * B)
def lrDenNat (A B : ℕ) : ℕ := 6 * A * B * (A + B)

def checkPanelT2Nat (j : ℕ) : Bool :=
  let A_lo := 719920 + j * 24341 - 8
  let B_hi := 719920 + (j + 1) * 24341
  let T_num := 720000
  let T_den := 3997200 - B_hi
  let fvc := fvCertT2.getD j 0
  let lrc := lrCertT2.getD j 0
  let lr_ok := decide (10 ≤ lrc ∧ B_hi ≥ A_lo ∧ 1000000 * lrNumNat B_hi A_lo ≤ (lrc - 10) * lrDenNat B_hi A_lo)
  let fv_ok :=
    if 3 * T_num ≤ T_den then
      let c_base := 800000 * T_den ^ 5
      let c_e2 := if 5 * T_num ≤ T_den then 0
        else min (83200 * T_den ^ 5) (289600 * (5 * T_num - T_den) ^ 3 * T_den ^ 2 + 40 * T_den ^ 5)
      let c_tail := 125000 * 243 * T_num ^ 5
      decide (c_base + c_e2 + c_tail ≤ 8 * fvc * T_den ^ 5)
    else
      decide (378200 * T_num ≤ fvc * T_den)
  lr_ok && fv_ok

theorem panelCertT2_nat_verified :
    (∀ j ∈ List.range 80, checkPanelT2Nat j = true) ∧
    ((List.range 80).map (fun j => fvCertT2.getD j 0 * lrCertT2.getD j 0)).sum ≤ 2 * 799 * 100000000 := by
  decide


def lr1CertT3 : List ℕ := [54842, 51992, 49423, 47097, 44979, 43044, 41269, 39634, 38124, 36725, 35425, 34214, 33083, 32024, 31031, 30098, 29219, 28390, 27607, 26866, 26164, 25497, 24864, 24261, 23687, 23140, 22617, 22117, 21639, 21181, 20743, 20322, 19917, 19529, 19155, 18796, 18449, 18115, 17794, 17483, 17183, 16893, 16613, 16342, 16079, 15825, 15579, 15340]
def q2CertT3 : List ℕ := [60651, 60008, 59349, 58673, 57981, 57272, 56544, 55799, 55035, 54251, 53448, 52624, 51780, 50914, 50025, 49114, 48179, 47220, 46236, 45226, 44189, 43126, 42034, 40913, 39762, 38580, 37367, 36120, 34840, 33524, 32172, 30783, 29356, 27888, 26379, 24828, 23232, 21591, 19903, 18165, 16377, 14537, 12642, 10692, 8682, 6613, 4480, 2282]

def checkPanelT3Nat (j : ℕ) : Bool :=
  let A_lo := 4319520 + j * 243410 - 48
  let B_hi := 4319520 + (j + 1) * 243410
  let c1 := lr1CertT3.getD j 0
  let c2 := q2CertT3.getD j 0
  let W_num := 96014400 - 3 * A_lo
  let W_den := 48000000
  let D_rem := 47990400 - B_hi
  decide (10 ≤ c1 ∧ B_hi ≥ A_lo ∧ 1000000 * lrNumNat B_hi A_lo ≤ (c1 - 10) * lrDenNat B_hi A_lo) &&
  decide (1 ≤ c2 ∧ W_num ≥ W_den ∧ 100000 * lrNumNat W_num W_den * W_den ≤ (c2 - 1) * lrDenNat W_num W_den * D_rem)

theorem panelCertT3_nat_verified :
    (∀ j ∈ List.range 48, checkPanelT3Nat j = true) ∧
    ((List.range 48).map (fun j => lr1CertT3.getD j 0 * q2CertT3.getD j 0)).sum ≤ 566 * 100000000 := by
  decide

lemma lrNumNat_cast_eq {A B : ℕ} (hAB : B ≤ A) (hB : 0 < B) :
    ((lrNumNat A B : ℕ) : ℝ) / ((lrDenNat A B : ℕ) : ℝ) = logRat3 ((A : ℝ) / (B : ℝ)) := by
  have hA : 0 < A := lt_of_lt_of_le hB hAB
  rw [logRat3_lipschitz_and_identities.2.2.1 (Nat.cast_pos.mpr hA) (Nat.cast_pos.mpr hB)]
  unfold lrNumNat lrDenNat
  rw [Nat.cast_mul, Nat.cast_sub hAB]
  push_cast
  ring

lemma finset_Ioc_log_panel_partition
    {A B : ℕ} {LX : ℝ}
    (hA_big : 200000000 ≤ A)
    (hAB : A ≤ B)
    (hLX : (2000000000 : ℝ) ≤ LX)
    (N : ℕ) (u : ℕ → ℝ)
    (hu_mono : ∀ j < N, u j ≤ u (j + 1))
    (hu0 : u 0 * LX ≤ Real.log (A : ℝ))
    (huN : Real.log (B : ℝ) ≤ u N * LX)
    (hu_min : ∀ j < N, (8 / 100 : ℝ) ≤ u j - 1 / 1000000)
    (f : ℕ → ℝ) :
    let cut : ℕ → ℕ := fun j => max A (min B (Nat.floor (Real.exp (u j * LX))))
    (∑ q ∈ (Finset.Ioc A B).filter Nat.Prime, f q) =
      (∑ j ∈ Finset.range N, ∑ q ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime, f q) ∧
    (∀ j < N, cut j < cut (j + 1) →
      A ≤ cut j ∧ cut (j + 1) ≤ B ∧
      (u j - 1 / 1000000) * LX ≤ Real.log ((cut j : ℕ) : ℝ) ∧
      Real.log ((cut (j + 1) : ℕ) : ℝ) ≤ u (j + 1) * LX ∧
      (∑ q ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 2)) ≤
        logRat3 (u (j + 1) / (u j - 1 / 1000000)) + 10 / 1000000) := by
  intro cut
  have hcut0 : cut 0 = A := by
    dsimp [cut]
    have hfl : Nat.floor (Real.exp (u 0 * LX)) ≤ A := by
      by_cases hneg : Real.exp (u 0 * LX) < 1
      · have : Nat.floor (Real.exp (u 0 * LX)) = 0 := Nat.floor_eq_zero.mpr hneg
        omega
      · push_neg at hneg
        have h1 : (Nat.floor (Real.exp (u 0 * LX)) : ℝ) ≤ (A : ℝ) :=
          le_trans (Nat.floor_le (le_of_lt (Real.exp_pos _)))
            (le_trans (Real.exp_le_exp.mpr hu0) (by rw [Real.exp_log (Nat.cast_pos.mpr (by omega))]))
        exact_mod_cast h1
    rw [min_eq_right (le_trans hfl hAB), max_eq_left hfl]
  have hcutN : cut N = B := by
    dsimp [cut]
    have hfl : B ≤ Nat.floor (Real.exp (u N * LX)) := by
      refine Nat.le_floor ?_
      calc (B : ℝ) = Real.exp (Real.log (B : ℝ)) := (Real.exp_log (Nat.cast_pos.mpr (by omega))).symm
        _ ≤ Real.exp (u N * LX) := Real.exp_le_exp.mpr huN
    rw [min_eq_left hfl, max_eq_right hAB]
  have hcut_step : ∀ j < N, cut j ≤ cut (j + 1) := fun j hj => by
    dsimp [cut]
    exact max_le_max le_rfl (min_le_min le_rfl (Nat.floor_mono (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (hu_mono j hj) (by linarith)))))
  have hcut_geA : ∀ j ≤ N, A ≤ cut j := fun j _ => le_max_left _ _
  have htelescope : ∀ n ≤ N,
      (∑ q ∈ (Finset.Ioc A (cut n)).filter Nat.Prime, f q) =
        ∑ j ∈ Finset.range n, ∑ q ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime, f q := by
    intro n
    induction n with
    | zero =>
        intro _
        rw [hcut0, Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, Finset.range_zero, Finset.sum_empty]
    | succ n ih =>
        intro hn1
        have hacn : A ≤ cut n := hcut_geA n (by omega)
        have hcn1 : cut n ≤ cut (n + 1) := hcut_step n (by omega)
        have hunion : ((Finset.Ioc A (cut n)).filter Nat.Prime) ∪ ((Finset.Ioc (cut n) (cut (n + 1))).filter Nat.Prime) =
            (Finset.Ioc A (cut (n + 1))).filter Nat.Prime := by
          ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨by rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩,
            fun ⟨⟨h1, h2⟩, hp⟩ => if h : q ≤ cut n then Or.inl ⟨⟨h1, h⟩, hp⟩ else Or.inr ⟨⟨by omega, h2⟩, hp⟩⟩
        have hdisj : Disjoint ((Finset.Ioc A (cut n)).filter Nat.Prime) ((Finset.Ioc (cut n) (cut (n + 1))).filter Nat.Prime) := by
          rw [Finset.disjoint_left]; intro q h1 h2
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
          omega
        rw [Finset.sum_range_succ, ← ih (by omega), ← Finset.sum_union hdisj, hunion]
  refine ⟨by rw [← hcutN]; exact htelescope N le_rfl, ?_⟩
  intro j hj hlt
  have hcj_geA : A ≤ cut j := le_max_left _ _
  have hcj1_leB : cut (j + 1) ≤ B := max_le hAB (min_le_left _ _)
  have hcj1_hi : Real.log ((cut (j + 1) : ℕ) : ℝ) ≤ u (j + 1) * LX := by
    have hgtA : A < cut (j + 1) := lt_of_le_of_lt hcj_geA hlt
    have heq : cut (j + 1) = min B (Nat.floor (Real.exp (u (j + 1) * LX))) := by
      dsimp [cut]; exact max_eq_right (by
        by_contra hnot; push_neg at hnot
        have : cut (j + 1) = A := max_eq_left (le_of_lt hnot)
        omega)
    have hfl : cut (j + 1) ≤ Nat.floor (Real.exp (u (j + 1) * LX)) := by rw [heq]; exact min_le_right _ _
    have hexp : ((cut (j + 1) : ℕ) : ℝ) ≤ Real.exp (u (j + 1) * LX) :=
      le_trans (by exact_mod_cast hfl) (Nat.floor_le (le_of_lt (Real.exp_pos _)))
    have hl := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hexp
    rwa [Real.log_exp] at hl
  have hcj_lo : (u j - 1 / 1000000) * LX ≤ Real.log ((cut j : ℕ) : ℝ) := by
    have hltB : cut j < B := lt_of_lt_of_le hlt hcj1_leB
    have hfl : Nat.floor (Real.exp (u j * LX)) ≤ cut j := by
      have hmin : min B (Nat.floor (Real.exp (u j * LX))) = Nat.floor (Real.exp (u j * LX)) := by
        by_contra hnot
        have hB_le : B ≤ Nat.floor (Real.exp (u j * LX)) := le_of_not_ge fun h => hnot (min_eq_right h)
        have : B ≤ cut j := le_trans (le_min le_rfl hB_le) (le_max_right _ _)
        omega
      dsimp [cut]; rw [hmin]; exact le_max_right _ _
    have hexp_lt : Real.exp (u j * LX) < ((cut j + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast Nat.add_le_add_right hfl 1)
    have hl := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rw [Real.log_exp] at hl
    have hcj_pos : (0 : ℝ) < ((cut j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((cut j + 1 : ℕ) : ℝ)) hcj_pos)
    rw [Real.log_div (by positivity) (ne_of_gt hcj_pos)] at hstep
    have hd : ((cut j + 1 : ℕ) : ℝ) / ((cut j : ℕ) : ℝ) - 1 = 1 / ((cut j : ℕ) : ℝ) := by
      have : ((cut j : ℕ) : ℝ) ≠ 0 := ne_of_gt hcj_pos
      push_cast; field_simp; ring
    have hinv : 1 / ((cut j : ℕ) : ℝ) ≤ 1 / 200000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 200000000 ≤ cut j))
    linarith only [hl, hstep, hd, hinv, hLX]
  refine ⟨hcj_geA, hcj1_leB, hcj_lo, hcj1_hi, ?_⟩
  have hmert := sum_prime_inv_sub_two_Ioc_le (u := cut j) (z := cut (j + 1)) (by omega) (le_of_lt hlt)
  have hlcj_ge : (160000000 : ℝ) ≤ Real.log ((cut j : ℕ) : ℝ) := by
    have h1 := hu_min j hj
    nlinarith only [hcj_lo, h1, hLX]
  have h16 : 16 / Real.log ((cut j : ℕ) : ℝ) ≤ 10 / 1000000 := by
    have h1 : 16 / Real.log ((cut j : ℕ) : ℝ) ≤ 16 / 160000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlcj_ge
    linarith only [h1]
  have hrat_ge1 : 1 ≤ Real.log ((cut (j + 1) : ℕ) : ℝ) / Real.log ((cut j : ℕ) : ℝ) := by
    rw [one_le_div (by linarith)]
    exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hlt))
  have hrat_le : Real.log ((cut (j + 1) : ℕ) : ℝ) / Real.log ((cut j : ℕ) : ℝ) ≤
      u (j + 1) / (u j - 1 / 1000000) := by
    have hulo_pos : 0 < u j - 1 / 1000000 := lt_of_lt_of_le (by norm_num) (hu_min j hj)
    have hden_pos : 0 < (u j - 1 / 1000000) * LX := mul_pos hulo_pos (by linarith)
    calc Real.log ((cut (j + 1) : ℕ) : ℝ) / Real.log ((cut j : ℕ) : ℝ)
        ≤ (u (j + 1) * LX) / ((u j - 1 / 1000000) * LX) :=
          div_le_div₀ (mul_nonneg (le_trans (by linarith) (hu_mono j hj)) (by linarith)) hcj1_hi hden_pos hcj_lo
      _ = u (j + 1) / (u j - 1 / 1000000) := mul_div_mul_right _ _ (by linarith)
  have hlog_lr := le_trans (log_le_logRat3.2.1 hrat_ge1)
    (log_le_logRat3.2.2.1 (lt_of_lt_of_le zero_lt_one hrat_ge1) hrat_le)
  linarith only [hmert, hlog_lr, h16]

-- =========================================================================
-- MAIN THEOREM OF SECTION 1B: UNIVERSAL B=3 UPPER, TERM 1 LOWER, TERM 2 PANEL UPPER
-- =========================================================================

private lemma rosser_B3_mainTerm_upper_and_lower
    {w₀ : ℕ} (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ)) :
    (∀ (z' D' : ℕ), 2 ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      rosserListMainTerm true 3 D' 1 L ≤
        (max 1 ((3000001 / 1000000 : ℝ) * τ) + chenB3E2Factor τ + (5 / 32 : ℝ) * chenB3Phi5 τ) *
          rosserPrimeDensity L ∧
      (1 / 3 < τ →
        rosserListMainTerm true 3 D' 1 L ≤ (378200 / 100000 : ℝ) * τ * rosserPrimeDensity L)) ∧
    (∀ (z D : ℕ), 2 ≤ D → z ^ (5 : ℕ) ≤ D → Real.log (z : ℝ) / Real.log (D : ℝ) ≤ 181 / 1000 →
      (995 / 1000 : ℝ) * rosserPrimeDensity (rosserPrimeList w₀ z) ≤
        rosserListMainTerm false 3 D 1 (rosserPrimeList w₀ z)) := by
  rcases w0_large_cutoff_estimates hw₀ with ⟨hw₀_ge, hw₀5, _, _⟩
  rcases rosserErrAtDepth_B3_m0_m1_m2 hw₀ with ⟨hm0_raw, _, hm1_raw, hm2_raw⟩
  have hm0 : ∀ (z' D' : ℕ), 2 ≤ D' → rosserPrimeDensity (rosserPrimeList w₀ z') + rosserErrAtDepth 0 true 3 D' 1 (rosserPrimeList w₀ z') ≤ max 1 ((3000001 / 1000000 : ℝ) * (Real.log (z' : ℝ) / Real.log (D' : ℝ))) * rosserPrimeDensity (rosserPrimeList w₀ z') := fun z' D' hD2 => (hm0_raw z' D' hD2).2.1
  have hm1_vanish : ∀ (z' D' : ℕ), 2 ≤ D' → z' ^ (2 : ℕ) ≤ D' → z' ^ (4 : ℕ) ≤ D' → rosserErrAtDepth 1 false 3 D' 1 (rosserPrimeList w₀ z') = 0 := fun z' D' hD2 hz2 hz4 => (hm1_raw z' D' hD2 hz2).1 hz4
  have hm2 : ∀ (z' D' : ℕ), 2 ≤ D' → rosserErrAtDepth 2 true 3 D' 1 (rosserPrimeList w₀ z') ≤ chenB3E2Factor (Real.log (z' : ℝ) / Real.log (D' : ℝ)) * rosserPrimeDensity (rosserPrimeList w₀ z') := fun z' D' hD2 => (hm2_raw z' D' hD2).2
  have hm3 : ∀ (z' D' : ℕ), 2 ≤ D' → z' ^ (2 : ℕ) ≤ D' → rosserErrAtDepth 3 false 3 D' 1 (rosserPrimeList w₀ z') ≤ chenB3E3Factor (Real.log (z' : ℝ) / Real.log (D' : ℝ)) * rosserPrimeDensity (rosserPrimeList w₀ z') := fun z' D' hD2 hz2 => ((rosserErrAtDepth_B3_m3_m4 hw₀).1 z' D' hD2 hz2).2
  have hphi5 := rosserErrAtDepth_B3_Phi5_ge2 hw₀
  have hgeom : ∀ K : ℕ, (∑ k ∈ Finset.range K, (648 / 1000 : ℝ) ^ k) ≤ 125 / 44 := by
    intro K
    have hid : (1 - 648 / 1000 : ℝ) * (∑ k ∈ Finset.range K, (648 / 1000 : ℝ) ^ k) =
        1 - (648 / 1000 : ℝ) ^ K := by
      induction K with
      | zero => simp
      | succ K ih =>
          rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
          ring
    have hpow_nn : 0 ≤ (648 / 1000 : ℝ) ^ K := pow_nonneg (by norm_num) K
    linarith only [hid, hpow_nn]
  have hge2_L : ∀ z' : ℕ, ∀ q ∈ rosserPrimeList w₀ z', 2 ≤ q :=
    fun z' q hq => ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z' 3 1).2.2.1 q hq).2.2.two_le
  -- Even-depth and odd-depth finite range splitting
  have heven_sum : ∀ (D' : ℕ) (L : List ℕ) (K : ℕ),
      (∑ m ∈ Finset.range (2 * (K + 2)), rosserErrAtDepth m true 3 D' 1 L) =
        rosserErrAtDepth 0 true 3 D' 1 L + rosserErrAtDepth 2 true 3 D' 1 L +
          ∑ k ∈ Finset.range K, rosserErrAtDepth (2 * (2 + k)) true 3 D' 1 L := by
    intro D' L K
    induction K with
    | zero =>
        simp only [Nat.zero_add, Finset.range_zero, Finset.sum_empty, add_zero]
        have h1 : rosserErrAtDepth 1 true 3 D' 1 L = 0 := (rosserErrAtDepth_structural_laws.2.1 0 3 D' L 1).2
        have h3 : rosserErrAtDepth 3 true 3 D' 1 L = 0 := (rosserErrAtDepth_structural_laws.2.1 1 3 D' L 1).2
        simp only [show 2 * 2 = 4 from rfl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        linarith only [h1, h3]
    | succ K ih =>
        have hrew : 2 * (K + 1 + 2) = 2 * (K + 2) + 1 + 1 := by omega
        rw [hrew, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have hodd : rosserErrAtDepth (2 * (K + 2) + 1) true 3 D' 1 L = 0 :=
          (rosserErrAtDepth_structural_laws.2.1 (K + 2) 3 D' L 1).2
        have heq : 2 * (K + 2) = 2 * (2 + K) := by omega
        rw [hodd, heq]
        ring
  have hodd_sum : ∀ (D' : ℕ) (L : List ℕ) (K : ℕ),
      (∑ m ∈ Finset.range (2 * (K + 2)), rosserErrAtDepth m false 3 D' 1 L) =
        rosserErrAtDepth 1 false 3 D' 1 L + rosserErrAtDepth 3 false 3 D' 1 L +
          ∑ k ∈ Finset.range K, rosserErrAtDepth (2 * (2 + k) + 1) false 3 D' 1 L := by
    intro D' L K
    induction K with
    | zero =>
        simp only [Nat.zero_add, Finset.range_zero, Finset.sum_empty, add_zero]
        have h0 : rosserErrAtDepth 0 false 3 D' 1 L = 0 := (rosserErrAtDepth_structural_laws.2.1 0 3 D' L 1).1
        have h2 : rosserErrAtDepth 2 false 3 D' 1 L = 0 := (rosserErrAtDepth_structural_laws.2.1 1 3 D' L 1).1
        simp only [show 2 * 2 = 4 from rfl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        linarith only [h0, h2]
    | succ K ih =>
        have hrew : 2 * (K + 1 + 2) = 2 * (K + 2) + 1 + 1 := by omega
        rw [hrew, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have hev : rosserErrAtDepth (2 * (K + 2)) false 3 D' 1 L = 0 :=
          (rosserErrAtDepth_structural_laws.2.1 (K + 2) 3 D' L 1).1
        have heq : 2 * (K + 2) + 1 = 2 * (2 + K) + 1 := by omega
        rw [hev, heq]
        ring
  -- Part 1: Universal `B = 3` upper bound
  have hpart1 : ∀ (z' D' : ℕ), 2 ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      rosserListMainTerm true 3 D' 1 L ≤
        (max 1 ((3000001 / 1000000 : ℝ) * τ) + chenB3E2Factor τ + (5 / 32 : ℝ) * chenB3Phi5 τ) *
          rosserPrimeDensity L ∧
      (1 / 3 < τ →
        rosserListMainTerm true 3 D' 1 L ≤ (378200 / 100000 : ℝ) * τ * rosserPrimeDensity L) := by
    intro z' D' hD2
    let L := rosserPrimeList w₀ z'
    let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
    have hLD_pos : 0 < Real.log (D' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D'))
    have hτ_nn : 0 ≤ τ := by
      dsimp [τ]; by_cases h0 : z' = 0
      · subst h0; simp
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z'))) (le_of_lt hLD_pos)
    have hV_nn := (rosserListMainTerm_deficit_and_excess_identities 3 1 (rosserPrimeList w₀ z') (hge2_L z')).1
    have hmt := (rosserListMainTerm_deficit_and_excess_identities 3 D' L (hge2_L z')).2.2.2 1
    have herr_eq := rosserErr_eq_sum_rosserErrAtDepth 3 D' L (2 * (L.length + 2) - 1) (by omega) true 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * (L.length + 2)), heven_sum] at herr_eq
    have hphi5_nn : 0 ≤ chenB3Phi5 τ := by
      unfold chenB3Phi5
      have : 0 ≤ min τ (1 / 3) := le_min hτ_nn (by norm_num)
      have : (0 : ℝ) ≤ max 1 ((3000001 / 1000000) * τ) := le_trans (by norm_num) (le_max_left 1 _)
      positivity
    have htail_le : (∑ k ∈ Finset.range L.length, rosserErrAtDepth (2 * (2 + k)) true 3 D' 1 L) ≤
        (5 / 32 : ℝ) * chenB3Phi5 τ * rosserPrimeDensity L := by
      calc (∑ k ∈ Finset.range L.length, rosserErrAtDepth (2 * (2 + k)) true 3 D' 1 L)
          ≤ ∑ k ∈ Finset.range L.length, ((55 / 1000 : ℝ) * (648 / 1000 : ℝ) ^ k * chenB3Phi5 τ * rosserPrimeDensity L) :=
            Finset.sum_le_sum fun k _ => (hphi5 k).1 z' D' hD2
        _ = (55 / 1000 : ℝ) * (∑ k ∈ Finset.range L.length, (648 / 1000 : ℝ) ^ k) * (chenB3Phi5 τ * rosserPrimeDensity L) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring
        _ ≤ (55 / 1000 : ℝ) * (125 / 44 : ℝ) * (chenB3Phi5 τ * rosserPrimeDensity L) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgeom L.length) (by norm_num))
              (mul_nonneg hphi5_nn hV_nn)
        _ = (5 / 32 : ℝ) * chenB3Phi5 τ * rosserPrimeDensity L := by ring
    have hmain_upper : rosserListMainTerm true 3 D' 1 L ≤
        (max 1 ((3000001 / 1000000 : ℝ) * τ) + chenB3E2Factor τ + (5 / 32 : ℝ) * chenB3Phi5 τ) *
          rosserPrimeDensity L := by
      rw [hmt, herr_eq]
      have h0 := hm0 z' D' hD2
      have h2 := hm2 z' D' hD2
      linarith only [h0, h2, htail_le]
    refine ⟨hmain_upper, fun hτ_gt => ?_⟩
    have hmax_eq : max (1 : ℝ) ((3000001 / 1000000) * τ) = (3000001 / 1000000) * τ :=
      max_eq_right (by linarith)
    have he2_le : chenB3E2Factor τ ≤ (104 / 1000 : ℝ) * ((3000001 / 1000000) * τ) := by
      unfold chenB3E2Factor; dsimp only
      rw [if_neg (by linarith : ¬ τ ≤ 1 / 5), hmax_eq]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
    have hphi_eq : chenB3Phi5 τ = (3000001 / 1000000 : ℝ) * τ := by
      unfold chenB3Phi5; rw [min_eq_right (le_of_lt hτ_gt), hmax_eq]; ring
    have hfac_le : max 1 ((3000001 / 1000000 : ℝ) * τ) + chenB3E2Factor τ + (5 / 32 : ℝ) * chenB3Phi5 τ ≤
        (378200 / 100000 : ℝ) * τ := by
      rw [hmax_eq, hphi_eq]; linarith only [he2_le, hτ_gt]
    exact le_trans hmain_upper (mul_le_mul_of_nonneg_right hfac_le hV_nn)
  refine ⟨hpart1, ?_⟩
  -- Part 2: Term 1 lower main-term bound (`≥ 995 / 1000 · V(L)`)
  · intro z D hD2 hz5 hτ_hi
    let L := rosserPrimeList w₀ z
    let τ := Real.log (z : ℝ) / Real.log (D : ℝ)
    have hLD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
    have hτ_nn : 0 ≤ τ := by
      dsimp [τ]; by_cases h0 : z = 0
      · subst h0; simp
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z))) (le_of_lt hLD_pos)
    have hV_nn := (rosserListMainTerm_deficit_and_excess_identities 3 1 (rosserPrimeList w₀ z) (fun q hq => ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z 3 1).2.2.1 q hq).2.2.two_le)).1
    by_cases hz0 : z = 0
    · subst hz0
      have hnil : rosserPrimeList w₀ 0 = [] := by
        unfold rosserPrimeList; rw [Finset.Ioc_eq_empty (by omega), Finset.filter_empty]; simp
      rw [hnil]
      have hmt := (rosserListMainTerm_deficit_and_excess_identities 3 D [] (by simp)).2.2.1 1
      rw [hmt]; simp [rosserPrimeDensity, rosserErr]; norm_num
    · have hz1 : 1 ≤ z := by omega
      have hz2 : z ^ (2 : ℕ) ≤ D := le_trans (Nat.pow_le_pow_right hz1 (by omega : 2 ≤ 5)) hz5
      have hz4 : z ^ (4 : ℕ) ≤ D := le_trans (Nat.pow_le_pow_right hz1 (by omega : 4 ≤ 5)) hz5
      have hmt := (rosserListMainTerm_deficit_and_excess_identities 3 D L (hge2_L z)).2.2.1 1
      have herr_eq := rosserErr_eq_sum_rosserErrAtDepth 3 D L (2 * (L.length + 2) - 1) (by omega) false 1
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * (L.length + 2)), hodd_sum] at herr_eq
      have h1_0 : rosserErrAtDepth 1 false 3 D 1 L = 0 := hm1_vanish z D hD2 hz2 hz4
      have h3_le : rosserErrAtDepth 3 false 3 D 1 L ≤ (2 / 10000 : ℝ) * rosserPrimeDensity L := by
        refine le_trans (hm3 z D hD2 hz2) (mul_le_mul_of_nonneg_right ?_ hV_nn)
        change chenB3E3Factor τ ≤ 2 / 10000
        unfold chenB3E3Factor
        split_ifs with ha hb
        · norm_num
        · push_neg at ha
          have hs : 0 ≤ 6 * τ - 1 ∧ 6 * τ - 1 ≤ 86 / 1000 := ⟨by linarith, by linarith⟩
          have hs4 : (6 * τ - 1) ^ (4 : ℕ) ≤ (86 / 1000 : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ hs.1 hs.2 4
          have hs5 : 0 ≤ (6 * τ - 1) ^ (5 : ℕ) := pow_nonneg hs.1 5
          nlinarith only [hs4, hs5, ha, hτ_hi]
        · exfalso; linarith
      have hpsi_nn : 0 ≤ chenB3Psi5 τ := by
        unfold chenB3Psi5; rw [if_pos (by linarith : τ ≤ 1 / 4)]
        have : 0 < 1 - τ := by linarith
        positivity
      have hpsi_le : (5 / 32 : ℝ) * chenB3Psi5 τ ≤ 42 / 10000 := by
        unfold chenB3Psi5; rw [if_pos (by linarith : τ ≤ 1 / 4)]
        have hp5 : τ ^ (5 : ℕ) ≤ (181 / 1000 : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ hτ_nn hτ_hi 5
        have hp4 : (819 / 1000 : ℝ) ^ (4 : ℕ) ≤ (1 - τ) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith) 4
        have hd := div_le_div₀ (by norm_num) hp5 (by norm_num) hp4
        calc (5 / 32 : ℝ) * ((24305 / 400 : ℝ) * (τ ^ (5 : ℕ) / (1 - τ) ^ (4 : ℕ)))
            ≤ (5 / 32 : ℝ) * ((24305 / 400 : ℝ) * ((181 / 1000 : ℝ) ^ (5 : ℕ) / (819 / 1000 : ℝ) ^ (4 : ℕ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by norm_num)) (by norm_num)
          _ ≤ 42 / 10000 := by norm_num
      have htail_le : (∑ k ∈ Finset.range L.length, rosserErrAtDepth (2 * (2 + k) + 1) false 3 D 1 L) ≤
          (42 / 10000 : ℝ) * rosserPrimeDensity L := by
        calc (∑ k ∈ Finset.range L.length, rosserErrAtDepth (2 * (2 + k) + 1) false 3 D 1 L)
            ≤ ∑ k ∈ Finset.range L.length, ((55 / 1000 : ℝ) * (648 / 1000 : ℝ) ^ k * chenB3Psi5 τ * rosserPrimeDensity L) :=
              Finset.sum_le_sum fun k _ => (hphi5 k).2 z D hD2 hz2
          _ = (55 / 1000 : ℝ) * (∑ k ∈ Finset.range L.length, (648 / 1000 : ℝ) ^ k) * (chenB3Psi5 τ * rosserPrimeDensity L) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring
          _ ≤ (55 / 1000 : ℝ) * (125 / 44 : ℝ) * (chenB3Psi5 τ * rosserPrimeDensity L) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgeom L.length) (by norm_num))
                (mul_nonneg hpsi_nn hV_nn)
          _ = ((5 / 32 : ℝ) * chenB3Psi5 τ) * rosserPrimeDensity L := by ring
          _ ≤ (42 / 10000 : ℝ) * rosserPrimeDensity L := mul_le_mul_of_nonneg_right hpsi_le hV_nn
      have hVL_nn : 0 ≤ rosserPrimeDensity L := hV_nn
      change (995 / 1000 : ℝ) * rosserPrimeDensity L ≤ rosserListMainTerm false 3 D 1 L
      rw [hmt, herr_eq, h1_0, zero_add]
      linarith only [h3_le, htail_le, hVL_nn]

private lemma rosser_B3_T2_panel_fv_bound
    {w₀ X z D j q : ℕ}
    (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ))
    (hpart1 : ∀ (z' D' : ℕ), 2 ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      rosserListMainTerm true 3 D' 1 L ≤
        (max 1 ((3000001 / 1000000 : ℝ) * τ) + chenB3E2Factor τ + (5 / 32 : ℝ) * chenB3Phi5 τ) *
          rosserPrimeDensity L ∧
      (1 / 3 < τ →
        rosserListMainTerm true 3 D' 1 L ≤ (378200 / 100000 : ℝ) * τ * rosserPrimeDensity L))
    (hLX : (2000000000 : ℝ) ≤ Real.log (X : ℝ))
    (hwz : w₀ ≤ z)
    (hlz_hi : Real.log (z : ℝ) ≤ (9 / 100 : ℝ) * Real.log (X : ℝ))
    (hlD_lo : (3997300 / 8000000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (D : ℝ))
    (hj_lt : j < 80)
    (hq_pos : 0 < q)
    (hlq_hi : Real.log (q : ℝ) ≤ (((719920 + (j + 1) * 24341 : ℕ) : ℝ) / 8000000) * Real.log (X : ℝ))
    (hfv_ok :
      (if 3 * 720000 ≤ 3997200 - (719920 + (j + 1) * 24341) then
        decide (800000 * (3997200 - (719920 + (j + 1) * 24341)) ^ 5 +
          (if 5 * 720000 ≤ 3997200 - (719920 + (j + 1) * 24341) then 0
           else min (83200 * (3997200 - (719920 + (j + 1) * 24341)) ^ 5)
             (289600 * (5 * 720000 - (3997200 - (719920 + (j + 1) * 24341))) ^ 3 *
               (3997200 - (719920 + (j + 1) * 24341)) ^ 2 + 40 * (3997200 - (719920 + (j + 1) * 24341)) ^ 5)) +
          125000 * 243 * 720000 ^ 5 ≤ 8 * fvCertT2.getD j 0 * (3997200 - (719920 + (j + 1) * 24341)) ^ 5)
      else
        decide (378200 * 720000 ≤ fvCertT2.getD j 0 * (3997200 - (719920 + (j + 1) * 24341)))) = true) :
    rosserListMainTerm true 3 (D / q) 1 (rosserPrimeList w₀ z) ≤
      (((fvCertT2.getD j 0 : ℕ) : ℝ) / 100000) * rosserPrimeDensity (rosserPrimeList w₀ z) := by
  rcases w0_large_cutoff_estimates hw₀ with ⟨hw₀_ge, hw₀5, _, _⟩
  have hV_nn := (rosserListMainTerm_deficit_and_excess_identities 3 1 (rosserPrimeList w₀ z) (fun q hq => ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z 3 1).2.2.1 q hq).2.2.two_le)).1
  obtain ⟨B_hi, hB_def⟩ : ∃ B_hi : ℕ, B_hi = 719920 + (j + 1) * 24341 := ⟨_, rfl⟩
  obtain ⟨T_num, hTn_def⟩ : ∃ T_num : ℕ, T_num = 720000 := ⟨_, rfl⟩
  obtain ⟨T_den, hTd_def⟩ : ∃ T_den : ℕ, T_den = 3997200 - B_hi := ⟨_, rfl⟩
  rw [← hB_def] at hlq_hi hfv_ok
  rw [← hTn_def, ← hTd_def] at hfv_ok
  have hB_le : B_hi ≤ 2667200 := by omega
  have hTden_pos : 0 < T_den := by omega
  have hD_pos_n : 0 < D := by
    by_cases h0 : D = 0
    · subst h0; simp at hlD_lo; linarith
    · exact Nat.pos_of_ne_zero h0
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos_n
  have hDq_ge : (1000 : ℝ) ≤ (D : ℝ) / (q : ℝ) := by
    have hl_diff : (10 : ℝ) ≤ Real.log ((D : ℝ) / (q : ℝ)) := by
      rw [Real.log_div (ne_of_gt hD_pos) (Nat.cast_ne_zero.mpr (by omega))]
      have hB_max : (B_hi : ℝ) ≤ 2667200 := by exact_mod_cast hB_le
      nlinarith only [hlD_lo, hlq_hi, hB_max, hLX]
    have hexp10 : Real.exp 10 ≤ (D : ℝ) / (q : ℝ) := by
      calc Real.exp 10 ≤ Real.exp (Real.log ((D : ℝ) / (q : ℝ))) := Real.exp_le_exp.mpr hl_diff
        _ = (D : ℝ) / (q : ℝ) := Real.exp_log (div_pos hD_pos (Nat.cast_pos.mpr hq_pos))
    have h1000 : (1000 : ℝ) ≤ Real.exp 10 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hp10 : (2 : ℝ) ^ (10 : ℕ) ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) he1 10
      rw [← Real.exp_nat_mul] at hp10
      norm_num at hp10; linarith only [hp10]
    linarith only [hexp10, h1000]
  have hDq_nat2 : 2 ≤ D / q := by
    have h1 : (1000 : ℝ) < ((D / q + 1 : ℕ) : ℝ) := by
      refine lt_of_le_of_lt hDq_ge ?_
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hq_pos)]
      have hlt_n : D < (D / q + 1) * q := by rw [add_one_mul]; exact Nat.lt_div_mul_add hq_pos
      exact_mod_cast hlt_n
    have : 1000 < D / q + 1 := by exact_mod_cast h1
    omega
  have hlDq_lo : ((T_den : ℝ) / 8000000) * Real.log (X : ℝ) ≤ Real.log ((D / q : ℕ) : ℝ) := by
    have hDq_r_pos : (0 : ℝ) < ((D / q : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (D : ℝ) / (q : ℝ) ≤ ((D / q + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hq_pos)]
      have hle_n : D ≤ (D / q + 1) * q := by rw [add_one_mul]; exact le_of_lt (Nat.lt_div_mul_add hq_pos)
      exact_mod_cast hle_n
    have h2 : Real.log (D : ℝ) - Real.log (q : ℝ) ≤ Real.log ((D / q + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (ne_of_gt hD_pos) (Nat.cast_ne_zero.mpr (by omega))]
      exact Real.log_le_log (div_pos hD_pos (Nat.cast_pos.mpr hq_pos)) h1
    have h3 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((D / q + 1 : ℕ) : ℝ)) hDq_r_pos)
    rw [Real.log_div (by positivity) (ne_of_gt hDq_r_pos)] at h3
    have h4 : ((D / q + 1 : ℕ) : ℝ) / ((D / q : ℕ) : ℝ) - 1 ≤ 1 := by
      have : ((D / q : ℕ) : ℝ) ≠ 0 := ne_of_gt hDq_r_pos
      have hd : ((D / q + 1 : ℕ) : ℝ) / ((D / q : ℕ) : ℝ) - 1 = 1 / ((D / q : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [hd]; exact (div_le_one hDq_r_pos).mpr (by exact_mod_cast (by omega : 1 ≤ D / q))
    have hTden_cast : (T_den : ℝ) = 3997200 - (B_hi : ℝ) := by
      rw [hTd_def, Nat.cast_sub (by omega : B_hi ≤ 3997200)]; push_cast; rfl
    rw [hTden_cast]
    linarith only [hlD_lo, hlq_hi, h2, h3, h4, hLX]
  let τ_q := Real.log (z : ℝ) / Real.log ((D / q : ℕ) : ℝ)
  let T_rat : ℝ := (T_num : ℝ) / (T_den : ℝ)
  have hTden_r_pos : (0 : ℝ) < (T_den : ℝ) := Nat.cast_pos.mpr hTden_pos
  have hTn_r : (T_num : ℝ) = 720000 := by rw [hTn_def]; norm_num
  have hτq_le_T : τ_q ≤ T_rat := by
    dsimp [τ_q, T_rat]
    have hden_pos : 0 < ((T_den : ℝ) / 8000000) * Real.log (X : ℝ) := mul_pos (by positivity) (by linarith)
    calc Real.log (z : ℝ) / Real.log ((D / q : ℕ) : ℝ)
        ≤ ((9 / 100 : ℝ) * Real.log (X : ℝ)) / (((T_den : ℝ) / 8000000) * Real.log (X : ℝ)) :=
          div_le_div₀ (by linarith) hlz_hi hden_pos hlDq_lo
      _ = (T_num : ℝ) / (T_den : ℝ) := by
          rw [hTn_r]
          have : Real.log (X : ℝ) ≠ 0 := by linarith
          have : (T_den : ℝ) ≠ 0 := ne_of_gt hTden_r_pos
          field_simp; norm_num
  have hτq_nn : 0 ≤ τ_q := div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z)))
    (le_of_lt (Real.log_pos (by exact_mod_cast (by omega : 1 < D / q))))
  by_cases h3T : 3 * T_num ≤ T_den
  · rw [if_pos h3T] at hfv_ok
    simp only [decide_eq_true_eq] at hfv_ok
    have hup := (hpart1 z (D / q) hDq_nat2).1
    refine le_trans hup (mul_le_mul_of_nonneg_right ?_ hV_nn)
    change max 1 ((3000001 / 1000000 : ℝ) * τ_q) + chenB3E2Factor τ_q + (5 / 32 : ℝ) * chenB3Phi5 τ_q ≤ _
    have hTden_strict : (3000001 : ℝ) * (T_num : ℝ) ≤ 1000000 * (T_den : ℝ) := by
      have hj44 : j ≤ 44 := by omega
      have hTd_ge : 2181935 ≤ T_den := by omega
      have hr1 : (2181935 : ℝ) ≤ (T_den : ℝ) := by exact_mod_cast hTd_ge
      linarith only [hr1, hTn_r]
    have hmax_one : max (1 : ℝ) ((3000001 / 1000000) * τ_q) = 1 := by
      refine max_eq_left ?_
      have h1 : (3000001 / 1000000 : ℝ) * T_rat ≤ 1 := by
        dsimp [T_rat]
        have hrew : (3000001 / 1000000 : ℝ) * ((T_num : ℝ) / (T_den : ℝ)) =
            (3000001 * (T_num : ℝ)) / (1000000 * (T_den : ℝ)) := by ring
        rw [hrew, div_le_one (by positivity)]
        linarith only [hTden_strict]
      exact le_trans (mul_le_mul_of_nonneg_left hτq_le_T (by norm_num)) h1
    have he2_T : chenB3E2Factor τ_q ≤
        if 5 * T_num ≤ T_den then 0
        else min (104 / 1000) ((362 / 1000) * (5 * T_rat - 1) ^ (3 : ℕ) + 1 / 20000) := by
      unfold chenB3E2Factor
      rw [hmax_one, mul_one]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · have hT5 : (1 / 5 : ℝ) < T_rat := by
          dsimp [T_rat]; rw [lt_div_iff₀ hTden_r_pos]
          have hlt5 : T_den < 5 * T_num := by omega
          have hr : (T_den : ℝ) < ((5 * T_num : ℕ) : ℝ) := by exact_mod_cast hlt5
          push_cast at hr; linarith only [hr]
        have : 0 ≤ 5 * T_rat - 1 := by linarith
        positivity
      · exfalso
        have hT5 : T_rat ≤ 1 / 5 := by
          dsimp [T_rat]; rw [div_le_iff₀ hTden_r_pos]
          have hr : ((5 * T_num : ℕ) : ℝ) ≤ (T_den : ℝ) := by exact_mod_cast h2
          push_cast at hr; linarith only [hr]
        exact h1 (le_trans hτq_le_T hT5)
      · refine min_le_min le_rfl (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 362 / 1000)) le_rfl)
        have hm_le : min τ_q (1 / 3) ≤ T_rat := le_trans (min_le_left _ _) hτq_le_T
        have hm_ge : (1 / 5 : ℝ) ≤ min τ_q (1 / 3) := le_min (le_of_not_ge h1) (by norm_num)
        exact pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hphi_T : chenB3Phi5 τ_q ≤ 243 * T_rat ^ (5 : ℕ) := by
      unfold chenB3Phi5; rw [hmax_one, mul_one]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_min hτq_nn (by norm_num)) (le_trans (min_le_left _ _) hτq_le_T) 5) (by norm_num)
    have hfv_r : ((800000 * T_den ^ 5 +
        (if 5 * T_num ≤ T_den then 0
         else min (83200 * T_den ^ 5) (289600 * (5 * T_num - T_den) ^ 3 * T_den ^ 2 + 40 * T_den ^ 5)) +
        125000 * 243 * T_num ^ 5 : ℕ) : ℝ) ≤ ((8 * fvCertT2.getD j 0 * T_den ^ 5 : ℕ) : ℝ) := by
      exact_mod_cast hfv_ok
    have hTd5_pos : (0 : ℝ) < (T_den : ℝ) ^ (5 : ℕ) := pow_pos hTden_r_pos 5
    suffices hscaled :
        (1 + (if 5 * T_num ≤ T_den then (0 : ℝ)
              else min (104 / 1000) ((362 / 1000) * (5 * T_rat - 1) ^ (3 : ℕ) + 1 / 20000)) +
          (5 / 32 : ℝ) * (243 * T_rat ^ (5 : ℕ))) * (800000 * (T_den : ℝ) ^ (5 : ℕ)) ≤
        (((fvCertT2.getD j 0 : ℕ) : ℝ) / 100000) * (800000 * (T_den : ℝ) ^ (5 : ℕ)) by
      have h1 := le_of_mul_le_mul_right hscaled (by positivity)
      rw [hmax_one]
      linarith only [h1, he2_T, hphi_T]
    have he2_scaled :
        (if 5 * T_num ≤ T_den then (0 : ℝ)
         else min (104 / 1000) ((362 / 1000) * (5 * T_rat - 1) ^ (3 : ℕ) + 1 / 20000)) *
          (800000 * (T_den : ℝ) ^ (5 : ℕ)) =
        ((if 5 * T_num ≤ T_den then 0
          else min (83200 * T_den ^ 5) (289600 * (5 * T_num - T_den) ^ 3 * T_den ^ 2 + 40 * T_den ^ 5) : ℕ) : ℝ) := by
      split_ifs with h5
      · simp
      · push_cast
        rw [min_mul_of_nonneg _ _ (by positivity)]
        congr 1
        · ring
        · dsimp [T_rat]
          have hsub5 : (5 * ((T_num : ℝ) / (T_den : ℝ)) - 1) = (((5 * T_num - T_den : ℕ) : ℝ)) / (T_den : ℝ) := by
            rw [Nat.cast_sub (by omega : T_den ≤ 5 * T_num)]
            have : (T_den : ℝ) ≠ 0 := ne_of_gt hTden_r_pos
            push_cast; field_simp
          rw [hsub5, div_pow]
          have : (T_den : ℝ) ≠ 0 := ne_of_gt hTden_r_pos
          field_simp; ring
    have htot_eq :
        (1 + (if 5 * T_num ≤ T_den then (0 : ℝ)
              else min (104 / 1000) ((362 / 1000) * (5 * T_rat - 1) ^ (3 : ℕ) + 1 / 20000)) +
          (5 / 32 : ℝ) * (243 * T_rat ^ (5 : ℕ))) * (800000 * (T_den : ℝ) ^ (5 : ℕ)) =
        ((800000 * T_den ^ 5 +
          (if 5 * T_num ≤ T_den then 0
           else min (83200 * T_den ^ 5) (289600 * (5 * T_num - T_den) ^ 3 * T_den ^ 2 + 40 * T_den ^ 5)) +
          125000 * 243 * T_num ^ 5 : ℕ) : ℝ) := by
      rw [add_mul, add_mul, one_mul, he2_scaled]
      have htail_sc : ((5 / 32 : ℝ) * (243 * T_rat ^ (5 : ℕ))) * (800000 * (T_den : ℝ) ^ (5 : ℕ)) =
          ((125000 * 243 * T_num ^ 5 : ℕ) : ℝ) := by
        dsimp [T_rat]; rw [div_pow]
        have : (T_den : ℝ) ^ (5 : ℕ) ≠ 0 := ne_of_gt hTd5_pos
        push_cast; field_simp; ring
      rw [htail_sc]; push_cast; ring
    rw [htot_eq]
    refine le_trans hfv_r ?_
    push_cast; linarith
  · rw [if_neg h3T] at hfv_ok
    simp only [decide_eq_true_eq] at hfv_ok
    have hfv_r : ((378200 * T_num : ℕ) : ℝ) ≤ ((fvCertT2.getD j 0 * T_den : ℕ) : ℝ) := by
      exact_mod_cast hfv_ok
    push_cast at hfv_r
    have hTrat_le_fv : (378200 / 100000 : ℝ) * T_rat ≤ ((fvCertT2.getD j 0 : ℕ) : ℝ) / 100000 := by
      dsimp [T_rat]
      have hrew : (378200 / 100000 : ℝ) * ((T_num : ℝ) / (T_den : ℝ)) =
          (378200 * (T_num : ℝ)) / (100000 * (T_den : ℝ)) := by ring
      rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hfv_r]
    by_cases hτ3 : 1 / 3 < τ_q
    · refine le_trans ((hpart1 z (D / q) hDq_nat2).2 hτ3) ?_
      have hm : (378200 / 100000 : ℝ) * τ_q ≤ ((fvCertT2.getD j 0 : ℕ) : ℝ) / 100000 :=
        le_trans (mul_le_mul_of_nonneg_left hτq_le_T (by norm_num)) hTrat_le_fv
      exact mul_le_mul_of_nonneg_right hm hV_nn
    · push_neg at hτ3
      have hup := (hpart1 z (D / q) hDq_nat2).1
      have h1 : max (1 : ℝ) ((3000001 / 1000000) * τ_q) ≤ 3000001 / 3000000 :=
        max_le (by norm_num) (by linarith)
      have h2 : chenB3E2Factor τ_q ≤ (104 / 1000 : ℝ) * (3000001 / 3000000) := by
        unfold chenB3E2Factor; split_ifs with hle
        · norm_num
        · exact mul_le_mul (min_le_left _ _) h1 (le_trans (by norm_num) (le_max_left 1 _)) (by norm_num)
      have h3 : chenB3Phi5 τ_q ≤ 3000001 / 3000000 := by
        unfold chenB3Phi5
        have hp : 243 * (min τ_q (1 / 3)) ^ (5 : ℕ) ≤ 1 := by
          have : (min τ_q (1 / 3)) ^ (5 : ℕ) ≤ (1 / 3 : ℝ) ^ (5 : ℕ) :=
            pow_le_pow_left₀ (le_min hτq_nn (by norm_num)) (min_le_right _ _) 5
          linarith
        calc 243 * (min τ_q (1 / 3)) ^ (5 : ℕ) * max 1 ((3000001 / 1000000) * τ_q)
            ≤ 1 * (3000001 / 3000000) := mul_le_mul hp h1 (le_trans (by norm_num) (le_max_left 1 _)) (by norm_num)
          _ = 3000001 / 3000000 := one_mul _
      have hTrat_gt3 : (1 / 3 : ℝ) < T_rat := by
        dsimp [T_rat]; rw [lt_div_iff₀ hTden_r_pos]
        have hlt3 : T_den < 3 * T_num := by omega
        have hr : (T_den : ℝ) < ((3 * T_num : ℕ) : ℝ) := by exact_mod_cast hlt3
        push_cast at hr; linarith only [hr]
      have hsum_le : max 1 ((3000001 / 1000000 : ℝ) * τ_q) + chenB3E2Factor τ_q + (5 / 32 : ℝ) * chenB3Phi5 τ_q ≤
          ((fvCertT2.getD j 0 : ℕ) : ℝ) / 100000 := by
        linarith only [h1, h2, h3, hTrat_gt3, hTrat_le_fv]
      exact le_trans hup (mul_le_mul_of_nonneg_right hsum_le hV_nn)

theorem rosser_B3_mainTerm_surplus_bounds
    {w₀ : ℕ} (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ)) :
    (∀ (z' D' : ℕ), 2 ≤ D' →
      let L := rosserPrimeList w₀ z'
      let τ := Real.log (z' : ℝ) / Real.log (D' : ℝ)
      rosserListMainTerm true 3 D' 1 L ≤
        (max 1 ((3000001 / 1000000 : ℝ) * τ) + chenB3E2Factor τ + (5 / 32 : ℝ) * chenB3Phi5 τ) *
          rosserPrimeDensity L ∧
      (1 / 3 < τ →
        rosserListMainTerm true 3 D' 1 L ≤ (378200 / 100000 : ℝ) * τ * rosserPrimeDensity L)) ∧
    (∀ (z D : ℕ), 2 ≤ D → z ^ (5 : ℕ) ≤ D → Real.log (z : ℝ) / Real.log (D : ℝ) ≤ 181 / 1000 →
      (995 / 1000 : ℝ) * rosserPrimeDensity (rosserPrimeList w₀ z) ≤
        rosserListMainTerm false 3 D 1 (rosserPrimeList w₀ z)) ∧
    (∀ {X z y D : ℕ},
      (2000000000 : ℝ) ≤ Real.log (X : ℝ) →
      w₀ ≤ z → z ≤ y →
      (719920 / 8000000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z : ℝ) →
      Real.log (z : ℝ) ≤ (9 / 100 : ℝ) * Real.log (X : ℝ) →
      Real.log (y : ℝ) ≤ (2667200 / 8000000 : ℝ) * Real.log (X : ℝ) →
      (3997300 / 8000000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (D : ℝ) →
      (1 / 2 : ℝ) * (∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
          (1 / ((q : ℝ) - 1)) * rosserListMainTerm true 3 (D / q) 1 (rosserPrimeList w₀ z)) ≤
        (799 / 1000 : ℝ) * rosserPrimeDensity (rosserPrimeList w₀ z)) := by
  rcases w0_large_cutoff_estimates hw₀ with ⟨hw₀_ge, hw₀5, _, _⟩
  rcases rosser_B3_mainTerm_upper_and_lower hw₀ with ⟨hpart1, hpart2⟩
  refine ⟨hpart1, hpart2, ?_⟩
  -- Part 3: Term 2 80-panel upper bound (`≤ 799 / 1000 · V(L)`)
  · intro X z y D hLX hwz hzy hlz_lo hlz_hi hly_hi hlD_lo
    let L := rosserPrimeList w₀ z
    let V := rosserPrimeDensity L
    have hV_nn : 0 ≤ V := (rosserListMainTerm_deficit_and_excess_identities 3 1 (rosserPrimeList w₀ z) (fun q hq => ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z 3 1).2.2.1 q hq).2.2.two_le)).1
    let uT2 : ℕ → ℝ := fun j => ((719920 + j * 24341 : ℕ) : ℝ) / 8000000
    have hpart_T2 := finset_Ioc_log_panel_partition (A := z) (B := y) (LX := Real.log (X : ℝ))
      (by omega : 200000000 ≤ z) hzy hLX 80 uT2
      (fun j _ => by dsimp [uT2]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 719920 + j * 24341 ≤ 719920 + (j + 1) * 24341)) (by norm_num))
      (by dsimp [uT2]; simpa using hlz_lo)
      (by
        dsimp [uT2]
        refine le_trans hly_hi (mul_le_mul_of_nonneg_right ?_ (by linarith))
        norm_num)
      (fun j _ => by
        dsimp [uT2]
        have : (719920 : ℝ) ≤ ((719920 + j * 24341 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_right 719920 _)
        linarith)
      (fun q => (1 / ((q : ℝ) - 1)) * rosserListMainTerm true 3 (D / q) 1 L)
    rcases hpart_T2 with ⟨hsum_eq, hpanel_spec⟩
    let cut : ℕ → ℕ := fun j => max z (min y (Nat.floor (Real.exp (uT2 j * Real.log (X : ℝ)))))
    rw [hsum_eq]
    -- Bound each panel `j ∈ Finset.range 80` by `((fvCertT2.getD j 0 : ℝ) / 100000) * ((lrCertT2.getD j 0 : ℝ) / 1000000) * V`
    have hpanel_le : ∀ j ∈ Finset.range 80,
        (∑ q ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime,
          (1 / ((q : ℝ) - 1)) * rosserListMainTerm true 3 (D / q) 1 L) ≤
        (((fvCertT2.getD j 0 * lrCertT2.getD j 0 : ℕ) : ℝ) / 100000000000) * V := by
      intro j hj
      have hj_lt : j < 80 := Finset.mem_range.mp hj
      by_cases hlt : cut j < cut (j + 1)
      · rcases hpanel_spec j hj_lt hlt with ⟨hcj_ge, hcj1_le, hcj_lo, hcj1_hi, hsum_inv⟩
        have hcert : checkPanelT2Nat j = true :=
          panelCertT2_nat_verified.1 j (List.mem_range.mpr hj_lt)
        unfold checkPanelT2Nat at hcert
        simp only [Bool.and_eq_true] at hcert
        rcases hcert with ⟨hlr_ok, hfv_ok⟩
        simp only [decide_eq_true_eq] at hlr_ok
        rcases hlr_ok with ⟨hlrc_ge10, hBA, hlr_nat⟩
        obtain ⟨A_lo, hAlo_def⟩ : ∃ A_lo : ℕ, A_lo = 719920 + j * 24341 - 8 := ⟨_, rfl⟩
        obtain ⟨B_hi, hBhi_def⟩ : ∃ B_hi : ℕ, B_hi = 719920 + (j + 1) * 24341 := ⟨_, rfl⟩
        rw [← hAlo_def, ← hBhi_def] at hBA hlr_nat
        have hAlo_pos : 0 < A_lo := by omega
        -- Check `uT2 (j + 1) / (uT2 j - 1 / 1000000) = (B_hi : ℝ) / (A_lo : ℝ)`
        have hrat_eq : uT2 (j + 1) / (uT2 j - 1 / 1000000) = (B_hi : ℝ) / (A_lo : ℝ) := by
          dsimp only [uT2]
          have hsub : ((719920 + j * 24341 : ℕ) : ℝ) / 8000000 - 1 / 1000000 =
              (A_lo : ℝ) / 8000000 := by
            rw [hAlo_def, Nat.cast_sub (by omega : 8 ≤ 719920 + j * 24341)]
            push_cast; ring
          rw [hsub, ← hBhi_def, div_div_div_cancel_right₀ (by norm_num : (8000000 : ℝ) ≠ 0)]
        -- So `logRat3(...) + 10 / 1000000 ≤ (lrCertT2.getD j 0 : ℝ) / 1000000`
        have hlr_bound : (∑ q ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 1)) ≤
            ((lrCertT2.getD j 0 : ℕ) : ℝ) / 1000000 := by
          have h12 : (∑ q ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 1)) ≤
              ∑ q ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 2) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by
              have hgt : z < q := lt_of_le_of_lt hcj_ge (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
              omega)
            exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
          refine le_trans h12 (le_trans hsum_inv ?_)
          rw [hrat_eq, ← lrNumNat_cast_eq hBA hAlo_pos]
          have hden_pos : (0 : ℝ) < ((lrDenNat B_hi A_lo : ℕ) : ℝ) := by
            unfold lrDenNat; have hBp : 0 < B_hi := by omega
            exact_mod_cast (by positivity : 0 < 6 * B_hi * A_lo * (B_hi + A_lo))
          have hnat_r : ((1000000 * lrNumNat B_hi A_lo : ℕ) : ℝ) ≤
              (((lrCertT2.getD j 0 - 10) * lrDenNat B_hi A_lo : ℕ) : ℝ) := by
            exact_mod_cast hlr_nat
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlrc_ge10] at hnat_r
          push_cast at hnat_r
          have hdiv : ((lrNumNat B_hi A_lo : ℕ) : ℝ) / ((lrDenNat B_hi A_lo : ℕ) : ℝ) ≤
              (((lrCertT2.getD j 0 : ℕ) : ℝ) - 10) / 1000000 := by
            rw [div_le_div_iff₀ hden_pos (by norm_num)]
            nlinarith only [hnat_r]
          linarith only [hdiv]
        -- Now bound `rosserListMainTerm true 3 (D / q) 1 L ≤ ((fvCertT2.getD j 0 : ℝ) / 100000) * V` for all `q ∈ Ioc (cut j) (cut (j + 1))`
        have hfv_pt : ∀ q ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime,
            rosserListMainTerm true 3 (D / q) 1 L ≤ (((fvCertT2.getD j 0 : ℕ) : ℝ) / 100000) * V := by
          intro q hq
          rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1 with ⟨hq_gt, hq_le⟩
          have hgt_z : z < q := lt_of_le_of_lt hcj_ge hq_gt
          have hq_pos : 0 < q := by omega
          have hlq_hi : Real.log (q : ℝ) ≤ (((719920 + (j + 1) * 24341 : ℕ) : ℝ) / 8000000) * Real.log (X : ℝ) := by
            have hq_le_r : (q : ℝ) ≤ ((cut (j + 1) : ℕ) : ℝ) := by exact_mod_cast hq_le
            exact le_trans (Real.log_le_log (Nat.cast_pos.mpr hq_pos) hq_le_r)
              (by simpa only [cut, uT2] using hcj1_hi)
          exact rosser_B3_T2_panel_fv_bound hw₀ hpart1 hLX hwz hlz_hi hlD_lo hj_lt hq_pos hlq_hi hfv_ok
        -- Combine `hfv_pt` and `hlr_bound` on panel `j`!
        calc (∑ q ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime,
                (1 / ((q : ℝ) - 1)) * rosserListMainTerm true 3 (D / q) 1 L)
            ≤ ∑ q ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime,
                (1 / ((q : ℝ) - 1)) * ((((fvCertT2.getD j 0 : ℕ) : ℝ) / 100000) * V) := by
              refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hfv_pt q hq) ?_
              have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
              exact div_nonneg zero_le_one (by linarith)
          _ = (∑ q ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 1)) *
                ((((fvCertT2.getD j 0 : ℕ) : ℝ) / 100000) * V) := by
              rw [← Finset.sum_mul]
          _ ≤ (((lrCertT2.getD j 0 : ℕ) : ℝ) / 1000000) * ((((fvCertT2.getD j 0 : ℕ) : ℝ) / 100000) * V) :=
              mul_le_mul_of_nonneg_right hlr_bound (mul_nonneg (by positivity) hV_nn)
          _ = (((fvCertT2.getD j 0 * lrCertT2.getD j 0 : ℕ) : ℝ) / 100000000000) * V := by
              push_cast; ring
      · have hemp : Finset.Ioc (cut j) (cut (j + 1)) = ∅ := Finset.Ioc_eq_empty hlt
        rw [hemp, Finset.filter_empty, Finset.sum_empty]
        exact mul_nonneg (by positivity) hV_nn
    -- Sum over all 80 panels and apply `panelCertT2_nat_verified.2`!
    have hsum80 :
        (∑ j ∈ Finset.range 80, (((fvCertT2.getD j 0 * lrCertT2.getD j 0 : ℕ) : ℝ) / 100000000000)) ≤
          2 * (799 / 1000 : ℝ) := by
      rw [← Finset.sum_div]
      have hlist_eq : ∀ n : ℕ,
          (∑ j ∈ Finset.range n, ((fvCertT2.getD j 0 * lrCertT2.getD j 0 : ℕ) : ℝ)) =
          ((((List.range n).map (fun j => fvCertT2.getD j 0 * lrCertT2.getD j 0)).sum : ℕ) : ℝ) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
          simp
      rw [hlist_eq 80]
      have htot_nat : ((List.range 80).map (fun j => fvCertT2.getD j 0 * lrCertT2.getD j 0)).sum ≤ 159800000000 := by
        simpa using panelCertT2_nat_verified.2
      have htot : ((((List.range 80).map (fun j => fvCertT2.getD j 0 * lrCertT2.getD j 0)).sum : ℕ) : ℝ) ≤
          159800000000 := by exact_mod_cast htot_nat
      rw [div_le_iff₀ (by norm_num)]
      linarith only [htot]
    calc (1 / 2 : ℝ) * (∑ j ∈ Finset.range 80, ∑ q ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime,
            (1 / ((q : ℝ) - 1)) * rosserListMainTerm true 3 (D / q) 1 L)
        ≤ (1 / 2 : ℝ) * (∑ j ∈ Finset.range 80, (((fvCertT2.getD j 0 * lrCertT2.getD j 0 : ℕ) : ℝ) / 100000000000) * V) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpanel_le) (by norm_num)
      _ = (1 / 2 : ℝ) * (∑ j ∈ Finset.range 80, (((fvCertT2.getD j 0 * lrCertT2.getD j 0 : ℕ) : ℝ) / 100000000000)) * V := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (1 / 2 : ℝ) * (2 * (799 / 1000 : ℝ)) * V :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum80 (by norm_num)) hV_nn
      _ = (799 / 1000 : ℝ) * V := by ring



/-!
## 2. Type-II Prime × Semiprime Hyperbolic Bilinear Progression Equidistribution from `BombieriVinogradovTheorem` Alone (`θ = 1 / 2`)
-/

/-- Chen's switched `Ω = 3` triple predicate: `n = q₁ * q₂ * q₃` with primes `z < q₁ < y ≤ q₂ < q₃`. -/
def isChenTriple (z y n : ℕ) : Prop :=
  ∃ q₁ q₂ q₃ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ Nat.Prime q₃ ∧
    z < q₁ ∧ q₁ < y ∧ y ≤ q₂ ∧ q₂ < q₃ ∧ n = q₁ * q₂ * q₃

/-- Real indicator of `isChenTriple z y n`. -/
def f_chen (z y n : ℕ) : ℝ :=
  if isChenTriple z y n then 1 else 0

/-- Upper semiprime factor `b = q₂ * q₃` with primes `y ≤ q₂ < q₃`. -/
def isUpperSemiprime (y b : ℕ) : Prop :=
  ∃ q₂ q₃ : ℕ, Nat.Prime q₂ ∧ Nat.Prime q₃ ∧ y ≤ q₂ ∧ q₂ < q₃ ∧ b = q₂ * q₃

/-- Exact Type-II bilinear decomposition and prime-divisor lower bound for `isChenTriple z y n`:
1. `isChenTriple z y n ↔ ∃ a b, (z < a ∧ a < y ∧ Nat.Prime a) ∧ isUpperSemiprime y b ∧ n = a * b`;
2. Unique factorization into `(a, b)`: if `(a₁, b₁)` and `(a₂, b₂)` both satisfy this for `n`,
   then `a₁ = a₂ ∧ b₁ = b₂`;
3. Every prime factor of `n` is strictly `> z` (hence `Nat.Coprime W n` for any `W ≥ 1` whose prime
   factors are `≤ z`). -/
lemma isChenTriple_bilinear_decomp_and_coprime {z y : ℕ} :
    (∀ n : ℕ, isChenTriple z y n ↔
      ∃ a b : ℕ, (z < a ∧ a < y ∧ Nat.Prime a) ∧ isUpperSemiprime y b ∧ n = a * b) ∧
    (∀ {a₁ b₁ a₂ b₂ : ℕ},
      (z < a₁ ∧ a₁ < y ∧ Nat.Prime a₁) → isUpperSemiprime y b₁ →
      (z < a₂ ∧ a₂ < y ∧ Nat.Prime a₂) → isUpperSemiprime y b₂ →
      a₁ * b₁ = a₂ * b₂ → a₁ = a₂ ∧ b₁ = b₂) ∧
    (∀ {W n : ℕ}, 1 ≤ W → (∀ p : ℕ, Nat.Prime p → p ∣ W → p ≤ z) →
      isChenTriple z y n → Nat.Coprime W n) := by
  refine ⟨fun n => ?_, fun {a₁ b₁ a₂ b₂} ha₁ hb₁ ha₂ hb₂ heq => ?_, fun {W n} hW1 hW_pr hn => ?_⟩
  · constructor
    · rintro ⟨q₁, q₂, q₃, h1, h2, h3, hzq1, hq1y, hyq2, hq23, rfl⟩
      exact ⟨q₁, q₂ * q₃, ⟨hzq1, hq1y, h1⟩, ⟨q₂, q₃, h2, h3, hyq2, hq23, rfl⟩, Nat.mul_assoc _ _ _⟩
    · rintro ⟨a, b, ⟨hza, hay, ha_pr⟩, ⟨q₂, q₃, h2, h3, hyq2, hq23, rfl⟩, rfl⟩
      exact ⟨a, q₂, q₃, ha_pr, h2, h3, hza, hay, hyq2, hq23, (Nat.mul_assoc _ _ _).symm⟩
  · rcases hb₂ with ⟨r₂, r₃, hr₂, hr₃, hyr₂, hr₂₃, rfl⟩
    have ha1_dvd : a₁ ∣ a₂ * (r₂ * r₃) := ⟨b₁, heq.symm.trans (Nat.mul_comm _ _) |> fun h => by
      rw [Nat.mul_comm] at h; exact heq.symm⟩
    rcases ha₁.2.2.dvd_mul.mp ha1_dvd with ha12 | ha1_r
    · have ha_eq : a₁ = a₂ := (Nat.prime_dvd_prime_iff_eq ha₁.2.2 ha₂.2.2).mp ha12
      subst ha_eq
      exact ⟨rfl, Nat.eq_of_mul_eq_mul_left ha₁.2.2.pos heq⟩
    · exfalso
      rcases ha₁.2.2.dvd_mul.mp ha1_r with hr2 | hr3
      · have := (Nat.prime_dvd_prime_iff_eq ha₁.2.2 hr₂).mp hr2; omega
      · have := (Nat.prime_dvd_prime_iff_eq ha₁.2.2 hr₃).mp hr3; omega
  · rcases hn with ⟨q₁, q₂, q₃, h1, h2, h3, hzq1, hq1y, hyq2, hq23, rfl⟩
    by_contra hncp
    let g := Nat.gcd W (q₁ * q₂ * q₃)
    have hg_gt1 : 1 < g := lt_of_le_of_ne (Nat.gcd_pos_of_pos_left _ hW1)
      (Ne.symm (Nat.coprime_iff_gcd_eq_one.not.mp hncp))
    let p := g.minFac
    have hp_pr : Nat.Prime p := Nat.minFac_prime (by omega)
    have hp_W : p ∣ W := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
    have hp_n : p ∣ (q₁ * q₂) * q₃ := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
    have hp_le_z : p ≤ z := hW_pr p hp_pr hp_W
    rcases hp_pr.dvd_mul.mp hp_n with hp12 | hp3
    · rcases hp_pr.dvd_mul.mp hp12 with hp1 | hp2
      · have := (Nat.prime_dvd_prime_iff_eq hp_pr h1).mp hp1; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp_pr h2).mp hp2; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp_pr h3).mp hp3; omega

/-- CRT unit & exact `mellendijkDelta` decomposition for Chen's switched progression
`d ∣ (W * m + (W - 1))` evaluated at `n = W * m + W + 1` (`m ∈ Finset.Icc X (2 * X)`):
whenever `2 ∣ W`, `2 ≤ W`, `1 ≤ d`, `1 ≤ X`, and `Nat.Coprime W d`, there exists a unit
`u_d : (ZMod (W * d))ˣ` (`NeZero (W * d)`) such that for every `f : ℕ → ℝ` (with `K₁ = W * X + W`,
`K₂ = 2 * W * X + W + 1`),
`∑_{m ∈ Icc X (2 * X), d ∣ (W * m + (W - 1))} f(W * m + W + 1) =
  mellendijkDelta f K₂ (W * d) u_d - mellendijkDelta f K₁ (W * d) u_d +
    ((φ(W) * φ(d)) : ℝ)⁻¹ * ∑_{n ∈ Ioc K₁ K₂, Coprime (W * d) n} f(n)`. -/
lemma chen_crt_progression_delta_eq
    {W d X : ℕ} (h2W : 2 ∣ W) (hW2 : 2 ≤ W) (hd1 : 1 ≤ d) (_hX1 : 1 ≤ X)
    (hcop : Nat.Coprime W d) (f : ℕ → ℝ) :
    haveI : NeZero (W * d) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) hd1)⟩
    ∃ u_d : (ZMod (W * d))ˣ,
      (∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => d ∣ (W * m + (W - 1))), f (W * m + W + 1)) =
        mellendijkDelta f ((2 * W * X + W + 1 : ℕ) : ℝ) (W * d) (u_d : ZMod (W * d)) -
          mellendijkDelta f ((W * X + W : ℕ) : ℝ) (W * d) (u_d : ZMod (W * d)) +
          (((Nat.totient W * Nat.totient d : ℕ) : ℝ)⁻¹) *
            (∑ n ∈ (Finset.Ioc (W * X + W) (2 * W * X + W + 1)).filter (fun n => Nat.Coprime (W * d) n), f n) := by
  haveI : NeZero (W * d) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) hd1)⟩
  let crt := Nat.chineseRemainder hcop 1 2
  let k_crt : ℕ := crt.val
  have hk_W : k_crt ≡ 1 [MOD W] := crt.prop.1
  have hk_d : k_crt ≡ 2 [MOD d] := crt.prop.2
  have hcop_kW : Nat.Coprime k_crt W := by
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hk_W, Nat.mod_eq_of_lt hW2, Nat.gcd_one_left]
  have hcop_2d : Nat.Coprime 2 d := hcop.coprime_dvd_left h2W
  have hcop_kd : Nat.Coprime k_crt d := by
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hk_d, ← Nat.gcd_rec]
    exact Nat.coprime_iff_gcd_eq_one.mp hcop_2d.symm
  have hcop_k : Nat.Coprime k_crt (W * d) := hcop_kW.mul_right hcop_kd
  let u_d : (ZMod (W * d))ˣ := ZMod.unitOfCoprime k_crt hcop_k
  have hu_coe : (u_d : ZMod (W * d)) = (k_crt : ZMod (W * d)) := ZMod.coe_unitOfCoprime k_crt hcop_k
  refine ⟨u_d, ?_⟩
  let K₁ : ℕ := W * X + W
  let K₂ : ℕ := 2 * W * X + W + 1
  have hmod_iff : ∀ n : ℕ, (n : ZMod (W * d)) = (u_d : ZMod (W * d)) ↔ (n ≡ 1 [MOD W] ∧ n ≡ 2 [MOD d]) := by
    intro n
    rw [hu_coe, ZMod.natCast_eq_natCast_iff]
    constructor
    · intro h
      exact ⟨(h.of_mul_right d).trans hk_W, (h.of_mul_left W).trans hk_d⟩
    · rintro ⟨h1, h2⟩
      have ha : n ≡ k_crt [MOD W] := h1.trans hk_W.symm
      have hb : n ≡ k_crt [MOD d] := h2.trans hk_d.symm
      rw [Nat.modEq_iff_dvd] at ha hb ⊢
      have hcop_int : IsCoprime (W : ℤ) (d : ℤ) := hcop.isCoprime
      simpa only [Nat.cast_mul] using hcop_int.mul_dvd ha hb
  -- Bijection `m ↦ W * m + W + 1` between the filtered `m`-set and the filtered `Ioc K₁ K₂` `n`-set!
  have hbij :
      (∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => d ∣ (W * m + (W - 1))), f (W * m + W + 1)) =
      ∑ n ∈ (Finset.Ioc K₁ K₂).filter (fun (n : ℕ) => ((n : ℕ) : ZMod (W * d)) = (u_d : ZMod (W * d))), f n := by
    refine Finset.sum_bij (fun m _ => W * m + W + 1)
      (fun m hm => ?_)
      (fun m₁ _ m₂ _ heq => by
        dsimp only at heq
        have : W * m₁ = W * m₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) this)
      (fun n hn => ?_)
      (fun _ _ => rfl)
    · rcases Finset.mem_filter.mp hm with ⟨hm_icc, hdvd⟩
      rcases Finset.mem_Icc.mp hm_icc with ⟨hm_lo, hm_hi⟩
      have hK1_lt : K₁ < W * m + W + 1 := by
        dsimp [K₁]; have : W * X ≤ W * m := Nat.mul_le_mul_left W hm_lo; omega
      have hK2_le : W * m + W + 1 ≤ K₂ := by
        dsimp [K₂]; have : W * m ≤ W * (2 * X) := Nat.mul_le_mul_left W hm_hi
        have : W * (2 * X) = 2 * W * X := by ring
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hK1_lt, hK2_le⟩, (hmod_iff _).mpr ⟨?_, ?_⟩⟩
      · change (W * m + W + 1) % W = 1 % W
        have hrew : W * m + W + 1 = 1 + W * (m + 1) := by ring
        rw [hrew, Nat.add_mul_mod_self_left]
      · rcases hdvd with ⟨q, hq⟩
        dsimp only
        have hrew : W * m + W + 1 = (W * m + (W - 1)) + 2 := by omega
        rw [hrew, hq]
        change (d * q + 2) % d = 2 % d
        rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    · rcases Finset.mem_filter.mp hn with ⟨hn_ioc, hmod⟩
      rcases Finset.mem_Ioc.mp hn_ioc with ⟨hn_gt, hn_le⟩
      rcases (hmod_iff n).mp hmod with ⟨hnW, hnd⟩
      have hrem1 : n % W = 1 := by
        change n % W = 1 % W at hnW; rwa [Nat.mod_eq_of_lt hW2] at hnW
      let q := n / W
      have hnq : W * q + 1 = n := by
        dsimp [q]; rw [← hrem1]; exact Nat.div_add_mod n W
      have hq_lo : X + 1 ≤ q := by
        by_contra hlt
        have hle : W * q ≤ W * X := Nat.mul_le_mul_left W (by omega)
        dsimp [K₁] at hn_gt; omega
      have hq_hi : q ≤ 2 * X + 1 := by
        by_contra hgt
        have hge : W * (2 * X + 2) ≤ W * q := Nat.mul_le_mul_left W (by omega)
        have hmul : W * (2 * X + 2) = 2 * W * X + 2 * W := by ring
        dsimp [K₂] at hn_le; omega
      let m := q - 1
      have hmq : m + 1 = q := Nat.sub_add_cancel (by omega)
      have hnm : W * m + W + 1 = n := by
        calc W * m + W + 1 = W * (m + 1) + 1 := by ring
          _ = W * q + 1 := by rw [hmq]
          _ = n := hnq
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, hnm⟩
      have hrew : n = (W * m + (W - 1)) + 2 := by omega
      rw [hrew] at hnd
      have h0 : (W * m + (W - 1)) + 2 ≡ 0 + 2 [MOD d] := by simpa using hnd
      have hd0 : W * m + (W - 1) ≡ 0 [MOD d] := Nat.ModEq.add_right_cancel' 2 h0
      exact Nat.dvd_of_mod_eq_zero hd0
  rw [hbij]
  -- Split `Ioc K₁ K₂` into `Icc 1 K₂ \ Icc 1 K₁` for both `mellendijkDelta` sums!
  have hK1_le : K₁ ≤ K₂ := by dsimp [K₁, K₂]; nlinarith
  have hK1_pos : 1 ≤ K₁ := by dsimp [K₁]; omega
  have hsplit_filt : ∀ (P : ℕ → Prop) [DecidablePred P],
      (∑ n ∈ (Finset.Ioc K₁ K₂).filter P, f n) =
        (∑ n ∈ (Finset.Icc 1 K₂).filter P, f n) - (∑ n ∈ (Finset.Icc 1 K₁).filter P, f n) := by
    intro P _
    have hu : (Finset.Icc 1 K₁).filter P ∪ (Finset.Ioc K₁ K₂).filter P = (Finset.Icc 1 K₂).filter P := by
      ext n; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      exact ⟨fun h => by rcases h with ⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩ <;> exact ⟨⟨by omega, by omega⟩, hp⟩,
        fun ⟨⟨h1, h2⟩, hp⟩ => by by_cases hle : n ≤ K₁; exact Or.inl ⟨⟨h1, hle⟩, hp⟩; exact Or.inr ⟨⟨by omega, h2⟩, hp⟩⟩
    have hdisj : Disjoint ((Finset.Icc 1 K₁).filter P) ((Finset.Ioc K₁ K₂).filter P) :=
      Finset.disjoint_left.mpr fun n h1 h2 => by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
        omega
    have hs := Finset.sum_union hdisj (f := f)
    rw [hu] at hs
    linarith only [hs]
  unfold mellendijkDelta
  rw [Nat.floor_natCast, Nat.floor_natCast, Nat.totient_mul hcop,
    hsplit_filt (fun (n : ℕ) => ((n : ℕ) : ZMod (W * d)) = (u_d : ZMod (W * d))),
    hsplit_filt (fun (n : ℕ) => Nat.Coprime (W * d) n)]
  dsimp [K₁, K₂]; push_cast; ring

/-- Non-coprime Chen triple stripping bound (`gcd(d, q₁ q₂ q₃) > 1` for `d ≤ D`):
since every prime factor of `n` satisfying `isChenTriple z y n` exceeds `z`, any `n ≤ K` with
`¬ Nat.Coprime d n` shares a prime factor `p ∈ Ioc z D` with both `d` and `n`; telescoping
`1 / (p * (p - 1)) = 1 / (p - 1) - 1 / p` over `p > z` yields
`∑_{1 ≤ d ≤ D} #{n ∈ Icc 1 K | isChenTriple z y n ∧ ¬ Coprime d n} / φ(d) ≤ K * (1 + ln D)^3 / z`. -/
lemma chen_bad_coprime_strip_sum_le
    {z y D K : ℕ} (hz1 : 1 ≤ z) (hD1 : 1 ≤ D) :
    (∑ d ∈ Finset.Icc 1 D,
      ((((Finset.Icc 1 K).filter (fun n => isChenTriple z y n ∧ ¬ Nat.Coprime d n)).card : ℕ) : ℝ) /
        (Nat.totient d : ℝ)) ≤
    (K : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ) / (z : ℝ) := by
  have hz_pos_r : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz1
  -- Every `(n ∈ Icc 1 K)` with `isChenTriple z y n ∧ ¬ Coprime d n` has a prime `p ∈ Ioc z D` with `p ∣ d ∧ p ∣ n`!
  have hbad_card : ∀ d ∈ Finset.Icc 1 D,
      ((((Finset.Icc 1 K).filter (fun n => isChenTriple z y n ∧ ¬ Nat.Coprime d n)).card : ℕ) : ℝ) ≤
      ∑ p ∈ ((Finset.Ioc z D).filter Nat.Prime).filter (fun p => p ∣ d), ((K / p : ℕ) : ℝ) := by
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hd_lo, hd_hi⟩
    let P_d := ((Finset.Ioc z D).filter Nat.Prime).filter (fun p => p ∣ d)
    have hsub :
        (Finset.Icc 1 K).filter (fun n => isChenTriple z y n ∧ ¬ Nat.Coprime d n) ⊆
          P_d.biUnion (fun p => (Finset.Icc 1 K).filter (fun n => p ∣ n)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_icc, hchen, hncp⟩
      let g := Nat.gcd d n
      have hg_gt1 : 1 < g := lt_of_le_of_ne (Nat.gcd_pos_of_pos_left _ hd_lo)
        (Ne.symm (Nat.coprime_iff_gcd_eq_one.not.mp hncp))
      let p := g.minFac
      have hp_pr : Nat.Prime p := Nat.minFac_prime (by omega)
      have hp_d : p ∣ d := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left d n)
      have hp_n : p ∣ n := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right d n)
      have hp_le_D : p ≤ D := le_trans (Nat.le_of_dvd hd_lo hp_d) hd_hi
      have hp_gt_z : z < p := by
        by_contra hle
        have hcp := isChenTriple_bilinear_decomp_and_coprime.2.2 hp_pr.one_le
          (fun q hq hqp => by have := (Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hqp; omega) hchen
        exact not_lt_of_ge (Nat.le_of_dvd one_pos (Nat.dvd_gcd (dvd_refl p) hp_n |> fun h => by
          rwa [Nat.coprime_iff_gcd_eq_one.mp hcp] at h)) hp_pr.one_lt
      exact Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt_z, hp_le_D⟩, hp_pr⟩, hp_d⟩,
         Finset.mem_filter.mpr ⟨hn_icc, hp_n⟩⟩
    have hcard_le :
        ((Finset.Icc 1 K).filter (fun n => isChenTriple z y n ∧ ¬ Nat.Coprime d n)).card ≤
          ∑ p ∈ P_d, ((Finset.Icc 1 K).filter (fun n => p ∣ n)).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hmult_card : ∀ p ∈ P_d, ((Finset.Icc 1 K).filter (fun n => p ∣ n)).card ≤ K / p := by
      intro p hp
      have hp_pos : 0 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.pos
      have hbij_m : ((Finset.Icc 1 K).filter (fun n => p ∣ n)).card ≤ (Finset.Icc 1 (K / p)).card := by
        refine Finset.card_le_card_of_injOn (fun n => n / p) (fun n hn => ?_) (fun n₁ h1 n₂ h2 heq => ?_)
        · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hn) with ⟨hn_icc, hpn⟩
          rcases Finset.mem_Icc.mp hn_icc with ⟨hn1, hnK⟩
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hpn) hp_pos, Nat.div_le_div_right hnK⟩)
        · dsimp only at heq
          have h1p := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
          have h2p := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
          rw [← Nat.mul_div_cancel' h1p, ← Nat.mul_div_cancel' h2p, heq]
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hbij_m
    exact_mod_cast le_trans hcard_le (Finset.sum_le_sum hmult_card)
  -- Swap `d` and `p ∈ (Finset.Ioc z D).filter Nat.Prime`!
  let P_all := (Finset.Ioc z D).filter Nat.Prime
  calc (∑ d ∈ Finset.Icc 1 D,
          ((((Finset.Icc 1 K).filter (fun n => isChenTriple z y n ∧ ¬ Nat.Coprime d n)).card : ℕ) : ℝ) /
            (Nat.totient d : ℝ))
      ≤ ∑ d ∈ Finset.Icc 1 D,
          (∑ p ∈ P_all.filter (fun p => p ∣ d), ((K / p : ℕ) : ℝ)) / (Nat.totient d : ℝ) :=
        Finset.sum_le_sum fun d hd => div_le_div_of_nonneg_right (hbad_card d hd) (Nat.cast_nonneg _)
    _ = ∑ p ∈ P_all, ((K / p : ℕ) : ℝ) *
          (∑ d ∈ (Finset.Icc 1 D).filter (fun d => p ∣ d), (1 : ℝ) / (Nat.totient d : ℝ)) := by
        simp_rw [Finset.sum_div, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ p ∈ P_all, ((K : ℝ) / (p : ℝ)) *
          ((1 / ((p : ℝ) - 1)) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
        have hp_pos_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
        have hKp : ((K / p : ℕ) : ℝ) ≤ (K : ℝ) / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos_r]; exact_mod_cast Nat.div_mul_le_self K p
        -- Reindex `d = p * m` (`m ∈ Icc 1 D`) and apply `nat_totient_supermultiplicative`!
        have hd_sum :
            (∑ d ∈ (Finset.Icc 1 D).filter (fun d => p ∣ d), (1 : ℝ) / (Nat.totient d : ℝ)) ≤
              (1 / ((p : ℝ) - 1)) * (∑ m ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient m : ℝ)) := by
          rw [Finset.mul_sum]
          have hinj_m :
              (∑ d ∈ (Finset.Icc 1 D).filter (fun d => p ∣ d), (1 : ℝ) / (Nat.totient d : ℝ)) ≤
                ∑ d ∈ (Finset.Icc 1 D).filter (fun d => p ∣ d),
                  (1 / ((p : ℝ) - 1)) * ((1 : ℝ) / (Nat.totient (d / p) : ℝ)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            rcases Finset.mem_filter.mp hd with ⟨hd_icc, hpd⟩
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_icc).1
            have hm1 : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd hd1 hpd) hp_pr.pos
            have hsup := nat_totient_supermultiplicative hp_pr.one_le hm1
            rw [Nat.mul_div_cancel' hpd, Nat.totient_prime hp_pr] at hsup
            have hpm1_pos : (0 : ℝ) < ((p : ℝ) - 1) := by
              have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
              linarith
            have htot_m_pos : (0 : ℝ) < (Nat.totient (d / p) : ℝ) :=
              Nat.cast_pos.mpr (Nat.totient_pos.mpr hm1)
            rw [one_div_mul_one_div]
            refine one_div_le_one_div_of_le (mul_pos hpm1_pos htot_m_pos) ?_
            have hr : (((p - 1) * Nat.totient (d / p) : ℕ) : ℝ) ≤ (Nat.totient d : ℝ) := by exact_mod_cast hsup
            rwa [Nat.cast_mul, Nat.cast_sub hp_pr.one_le, Nat.cast_one] at hr
          refine le_trans hinj_m ?_
          let img := ((Finset.Icc 1 D).filter (fun d => p ∣ d)).image (fun d => d / p)
          have hinj_div : Set.InjOn (fun d => d / p) (((Finset.Icc 1 D).filter (fun d => p ∣ d)) : Set ℕ) := by
            intro d₁ h1 d₂ h2 heq
            dsimp only at heq
            have hp1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
            have hp2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
            rw [← Nat.mul_div_cancel' hp1, ← Nat.mul_div_cancel' hp2, heq]
          rw [← Finset.sum_image (f := fun m => (1 / ((p : ℝ) - 1)) * ((1 : ℝ) / (Nat.totient m : ℝ))) hinj_div]
          have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_)
            (fun m _ _ => mul_nonneg (div_nonneg zero_le_one (by linarith)) (by positivity))
          rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
          rcases Finset.mem_filter.mp hd with ⟨hd_icc, hpd⟩
          rcases Finset.mem_Icc.mp hd_icc with ⟨hd1, hdD⟩
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd1 hpd) hp_pr.pos, Nat.div_le_self d p |>.trans hdD⟩
        have hcube := sum_one_div_totient_le_cube_log hD1
        have hpm1_nn : 0 ≤ 1 / ((p : ℝ) - 1) := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
          exact div_nonneg zero_le_one (by linarith)
        exact mul_le_mul hKp (le_trans hd_sum (mul_le_mul_of_nonneg_left hcube hpm1_nn))
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = (K : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ) *
          (∑ p ∈ P_all, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
        have : (p : ℝ) ≠ 0 := by linarith
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
    _ ≤ (K : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ) * (1 / (z : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsub_ioc : P_all ⊆ Finset.Ioc z D := Finset.filter_subset _ _
        have hpt_tele : ∀ k ∈ Finset.Ioc z D,
            1 / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
          intro k hk
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
            have := (Finset.mem_Ioc.mp hk).1; exact_mod_cast (by omega : 2 ≤ k)
          have : (k : ℝ) ≠ 0 := by linarith
          have : (k : ℝ) - 1 ≠ 0 := by linarith
          field_simp; ring
        calc (∑ p ∈ P_all, 1 / ((p : ℝ) * ((p : ℝ) - 1)))
            ≤ ∑ k ∈ Finset.Ioc z D, 1 / ((k : ℝ) * ((k : ℝ) - 1)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_ioc fun k hk _ => by
                have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
                  have := (Finset.mem_Ioc.mp hk).1; exact_mod_cast (by omega : 2 ≤ k)
                exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
          _ = ∑ k ∈ Finset.Ioc z D, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
              Finset.sum_congr rfl hpt_tele
          _ ≤ 1 / (z : ℝ) := by
              have hexact : ∀ M : ℕ, z ≤ M →
                  (∑ k ∈ Finset.Ioc z M, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))) = 1 / (z : ℝ) - 1 / (M : ℝ) := by
                intro M hle; induction M with
                | zero => omega
                | succ r ihr =>
                    rcases eq_or_lt_of_le hle with hzr | hzr
                    · have : z = r + 1 := hzr
                      subst this; simp
                    · have hr_le : z ≤ r := by omega
                      have hi : Finset.Ioc z (r + 1) = insert (r + 1) (Finset.Ioc z r) := by
                        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
                      have hn : r + 1 ∉ Finset.Ioc z r := by simp
                      rw [hi, Finset.sum_insert hn, ihr hr_le]
                      push_cast; ring
              by_cases hzD : z ≤ D
              · rw [hexact D hzD]
                have : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
                linarith only [this]
              · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
                positivity
    _ = (K : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ) / (z : ℝ) := by ring

set_option maxHeartbeats 400000 in
private lemma chen_large_conductor_single_box_le
    {z y K Q D_0 r s j : ℕ}
    (hK2 : 2 ≤ K) (hz1 : 1 ≤ z) (hzy : z < y) (hyK : y ≤ K)
    (hD0_1 : 1 ≤ D_0) (hQK : Q ≤ K)
    (hs_lt : 2 ^ s * D_0 < Q / r) (hj_lt : (2 ^ j * z) * y < K) :
    let ABlock := Finset.Ioc (2 ^ j * z) (min y (2 ^ (j + 1) * z))
    let CBlock := Finset.Ioc (2 ^ s * D_0) (min (Q / r) (2 ^ (s + 1) * D_0))
    let α_r : ℕ → ℂ := fun a => if (z < a ∧ a < y ∧ Nat.Prime a) ∧ Nat.Coprime a r then 1 else 0
    let β_r : ℕ → ℂ := fun b => if isUpperSemiprime y b ∧ Nat.Coprime b r then 1 else 0
    (∑ c ∈ CBlock,
      ((1 : ℝ) / (Nat.totient c : ℝ)) *
        ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
          ‖∑ a ∈ Finset.Icc 1 (min y (2 ^ (j + 1) * z)),
            ∑ b ∈ (Finset.Icc 1 (K / (2 ^ j * z + 1))).filter (fun b => a * b ≤ K),
              (if a ∈ ABlock then α_r a else 0) * β_r b * ξ ((a * b : ℕ) : ZMod c)‖) ≤
    360 * (1 + Real.log (K : ℝ)) *
      ((K : ℝ) / (((2 ^ s * D_0 : ℕ) : ℝ)) +
        2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
        2 * (((2 ^ s * D_0 : ℕ) : ℝ)) * Real.sqrt (K : ℝ)) := by
  intro ABlock CBlock α_r β_r
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_pos_r : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz1
  have hy_pos_r : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  let L_K : ℝ := 1 + Real.log (K : ℝ)
  have hQr_le_K : Q / r ≤ K := le_trans (Nat.div_le_self Q r) hQK
  let C_s : ℕ := 2 ^ s * D_0
  let C_top : ℕ := min (Q / r) (2 ^ (s + 1) * D_0)
  have hCs_pos : 1 ≤ C_s := Nat.mul_pos (Nat.pow_pos (by norm_num)) hD0_1
  have hCs_pos_r : (0 : ℝ) < (C_s : ℝ) := Nat.cast_pos.mpr hCs_pos
  have hCtop_ge1 : (1 : ℝ) ≤ (C_top : ℝ) := by
    exact_mod_cast (show 1 ≤ C_top from le_min (by omega) (Nat.mul_pos (Nat.pow_pos (by norm_num)) hD0_1))
  have hCtop_le_K : (C_top : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans (Nat.min_le_left _ _) hQr_le_K
  have hCtop_le_2Cs : (C_top : ℝ) ≤ 2 * (C_s : ℝ) := by
    have : C_top ≤ 2 * C_s := by dsimp [C_top, C_s]; rw [pow_succ', mul_assoc]; exact Nat.min_le_right _ _
    exact_mod_cast this
  let M_j : ℕ := 2 ^ j * z
  have hMj_pos : 1 ≤ M_j := Nat.mul_pos (Nat.pow_pos (by norm_num)) hz1
  have hMj_pos_r : (0 : ℝ) < (M_j : ℝ) := Nat.cast_pos.mpr hMj_pos
  let M_0 : ℕ := min y (2 ^ (j + 1) * z)
  let N_0 : ℕ := K / (M_j + 1)
  have hM0_pos : 1 ≤ M_0 := le_min (by omega) (Nat.mul_pos (Nat.pow_pos (by norm_num)) hz1)
  have hM0_le_K : M_0 ≤ K := le_trans (Nat.min_le_left _ _) hyK
  have hM0_le_2Mj : (M_0 : ℝ) ≤ 2 * (M_j : ℝ) := by
    have : M_0 ≤ 2 * M_j := by dsimp [M_0, M_j]; rw [pow_succ', mul_assoc]; exact Nat.min_le_right _ _
    exact_mod_cast this
  have hN0_pos : 1 ≤ N_0 := by
    dsimp [N_0, M_j]; refine Nat.div_pos ?_ (by omega)
    have : 2 ^ j * z ≤ (2 ^ j * z) * y := Nat.le_mul_of_pos_right _ (by omega); omega
  have hN0_le_K : N_0 ≤ K := Nat.div_le_self _ _
  have hN0_le_quot : (N_0 : ℝ) ≤ (K : ℝ) / (M_j : ℝ) := by
    rw [le_div_iff₀ hMj_pos_r]
    have : N_0 * M_j ≤ K := le_trans (Nat.mul_le_mul_left N_0 (Nat.le_succ M_j)) (Nat.div_mul_le_self K (M_j + 1))
    exact_mod_cast this
  let f_j : ℕ → ℂ := fun a => if a ∈ ABlock then α_r a else 0
  have hfj_L2 : Real.sqrt (∑ a ∈ Finset.Icc 1 M_0, ‖f_j a‖ ^ 2) ≤ Real.sqrt (2 * (M_j : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    have hpt : ∀ a ∈ Finset.Icc 1 M_0, ‖f_j a‖ ^ 2 ≤ if a ∈ ABlock then (1 : ℝ) else 0 := by
      intro a _; dsimp [f_j, α_r]; split_ifs <;> simp
    calc (∑ a ∈ Finset.Icc 1 M_0, ‖f_j a‖ ^ 2)
        ≤ ∑ a ∈ Finset.Icc 1 M_0, (if a ∈ ABlock then (1 : ℝ) else 0) := Finset.sum_le_sum hpt
      _ = (((Finset.Icc 1 M_0).filter (fun a => a ∈ ABlock)).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (ABlock.card : ℝ) := by exact_mod_cast Finset.card_le_card (fun a ha => (Finset.mem_filter.mp ha).2)
      _ ≤ 2 * (M_j : ℝ) := by
          dsimp [ABlock]; rw [Nat.card_Ioc]
          have : min y (2 ^ (j + 1) * z) - 2 ^ j * z ≤ M_j := by
            have : min y (2 ^ (j + 1) * z) ≤ 2 * M_j := by
              dsimp [M_j]; rw [pow_succ', mul_assoc]; exact Nat.min_le_right _ _
            dsimp [M_j] at this ⊢; omega
          have hr : ((min y (2 ^ (j + 1) * z) - 2 ^ j * z : ℕ) : ℝ) ≤ (M_j : ℝ) := by exact_mod_cast this
          linarith only [hr, hMj_pos_r]
  have hβ_L2 : Real.sqrt (∑ b ∈ Finset.Icc 1 N_0, ‖β_r b‖ ^ 2) ≤ Real.sqrt ((K : ℝ) / (M_j : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    have hpt : ∀ b ∈ Finset.Icc 1 N_0, ‖β_r b‖ ^ 2 ≤ 1 := by intro b _; dsimp [β_r]; split_ifs <;> simp
    calc (∑ b ∈ Finset.Icc 1 N_0, ‖β_r b‖ ^ 2)
        ≤ ∑ _b ∈ Finset.Icc 1 N_0, (1 : ℝ) := Finset.sum_le_sum hpt
      _ = (N_0 : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      _ ≤ (K : ℝ) / (M_j : ℝ) := hN0_le_quot
  have hnorm_prod :
      Real.sqrt (∑ a ∈ Finset.Icc 1 M_0, ‖f_j a‖ ^ 2) *
        Real.sqrt (∑ b ∈ Finset.Icc 1 N_0, ‖β_r b‖ ^ 2) ≤ Real.sqrt (2 * (K : ℝ)) := by
    calc Real.sqrt (∑ a ∈ Finset.Icc 1 M_0, ‖f_j a‖ ^ 2) *
          Real.sqrt (∑ b ∈ Finset.Icc 1 N_0, ‖β_r b‖ ^ 2)
        ≤ Real.sqrt (2 * (M_j : ℝ)) * Real.sqrt ((K : ℝ) / (M_j : ℝ)) :=
          mul_le_mul hfj_L2 hβ_L2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * (K : ℝ)) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1
          have : (M_j : ℝ) ≠ 0 := ne_of_gt hMj_pos_r; field_simp
  have hLS := large_sieve_hyperbolic_bilinear_unconditional
    hK2 hM0_pos hM0_le_K hN0_pos hN0_le_K (Q' := (C_top : ℝ)) hCtop_ge1 hCtop_le_K f_j β_r
  rw [Nat.floor_natCast] at hLS
  have hK_mem : K ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hC_sub : CBlock ⊆ Finset.Ioc 0 C_top := fun c hc =>
    Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le (by positivity) (Finset.mem_Ioc.mp hc).1, (Finset.mem_Ioc.mp hc).2⟩
  have hshell :
      (∑ c ∈ CBlock,
        ((1 : ℝ) / (Nat.totient c : ℝ)) *
          ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
            ‖∑ a ∈ Finset.Icc 1 M_0,
              ∑ b ∈ (Finset.Icc 1 N_0).filter (fun b => a * b ≤ K),
                f_j a * β_r b * ξ ((a * b : ℕ) : ZMod c)‖) ≤
      (1 / (C_s : ℝ)) *
        (120 * L_K * Real.sqrt (((M_0 : ℝ) + (C_top : ℝ) ^ 2) * ((N_0 : ℝ) + (C_top : ℝ) ^ 2)) *
          Real.sqrt (2 * (K : ℝ))) := by
    have h1 :
        (∑ c ∈ CBlock,
          ((1 : ℝ) / (Nat.totient c : ℝ)) *
            ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
              ‖∑ a ∈ Finset.Icc 1 M_0,
                ∑ b ∈ (Finset.Icc 1 N_0).filter (fun b => a * b ≤ K),
                  f_j a * β_r b * ξ ((a * b : ℕ) : ZMod c)‖) ≤
        (1 / (C_s : ℝ)) *
          ∑ c ∈ Finset.Ioc 0 C_top,
            ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
              ((c : ℝ) / (Nat.totient c : ℝ)) *
                ((Finset.Icc 1 K).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun K' =>
                  ‖∑ a ∈ Finset.Icc 1 M_0,
                    ∑ b ∈ (Finset.Icc 1 N_0).filter (fun b => a * b ≤ K'),
                      f_j a * β_r b * ξ ((a * b : ℕ) : ZMod c)‖) := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun c hc => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg hC_sub fun c _ _ =>
          mul_nonneg (by positivity) (Finset.sum_nonneg fun ξ _ =>
            mul_nonneg (by positivity) (le_trans (norm_nonneg _)
              (Finset.le_sup' (f := fun K' => ‖∑ a ∈ Finset.Icc 1 M_0,
                ∑ b ∈ (Finset.Icc 1 N_0).filter (fun b => a * b ≤ K'),
                  f_j a * β_r b * ξ ((a * b : ℕ) : ZMod c)‖) hK_mem))))
      have hCs_c : (C_s : ℝ) ≤ (c : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_Ioc.mp hc).1
      have htot_pos : (0 : ℝ) < (Nat.totient c : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (lt_of_le_of_lt (by omega) (Finset.mem_Ioc.mp hc).1))
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ξ _ => ?_
      have hc_div : (1 : ℝ) / (Nat.totient c : ℝ) ≤ (1 / (C_s : ℝ)) * ((c : ℝ) / (Nat.totient c : ℝ)) := by
        rw [div_mul_div_comm, one_mul, mul_comm (C_s : ℝ)]
        exact (div_le_div_iff₀ htot_pos (mul_pos htot_pos hCs_pos_r)).mpr (by nlinarith)
      rw [← mul_assoc]
      exact mul_le_mul hc_div
        (Finset.le_sup' (f := fun K' => ‖∑ a ∈ Finset.Icc 1 M_0,
          ∑ b ∈ (Finset.Icc 1 N_0).filter (fun b => a * b ≤ K'),
            f_j a * β_r b * ξ ((a * b : ℕ) : ZMod c)‖) hK_mem)
        (norm_nonneg _) (by positivity)
    refine le_trans h1 (mul_le_mul_of_nonneg_left (le_trans hLS ?_) (by positivity))
    rw [mul_assoc (120 * _ * _)]
    exact mul_le_mul_of_nonneg_left hnorm_prod (by positivity)
  have hMj_le_Ky : (M_j : ℝ) ≤ (K : ℝ) / (y : ℝ) := by
    rw [le_div_iff₀ hy_pos_r]; exact_mod_cast le_of_lt hj_lt
  have hKMj_le_Kz : (K : ℝ) / (M_j : ℝ) ≤ (K : ℝ) / (z : ℝ) := by
    refine div_le_div_of_nonneg_left (le_of_lt hK_pos_r) hz_pos_r ?_
    exact_mod_cast (Nat.le_mul_of_pos_left z (Nat.pow_pos (a := 2) (n := j) (by norm_num)) : z ≤ M_j)
  have hsqrt_bound :
      (1 / (C_s : ℝ)) *
        (Real.sqrt (((M_0 : ℝ) + (C_top : ℝ) ^ 2) * ((N_0 : ℝ) + (C_top : ℝ) ^ 2)) * Real.sqrt (2 * (K : ℝ))) ≤
      3 * ((K : ℝ) / (C_s : ℝ) + 2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
        2 * (C_s : ℝ) * Real.sqrt (K : ℝ)) := by
    have hprod_in :
        ((M_0 : ℝ) + (C_top : ℝ) ^ 2) * ((N_0 : ℝ) + (C_top : ℝ) ^ 2) * (2 * (K : ℝ)) ≤
          4 * (K : ℝ) ^ 2 + 24 * (K : ℝ) ^ 2 * (C_s : ℝ) ^ 2 / (z : ℝ) + 32 * (K : ℝ) * (C_s : ℝ) ^ 4 := by
      have hC2 : (C_top : ℝ) ^ 2 ≤ 4 * (C_s : ℝ) ^ 2 := by
        calc (C_top : ℝ) ^ 2 ≤ (2 * (C_s : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hCtop_le_2Cs 2
          _ = 4 * (C_s : ℝ) ^ 2 := by ring
      have h1 : ((M_0 : ℝ) + (C_top : ℝ) ^ 2) * ((N_0 : ℝ) + (C_top : ℝ) ^ 2) ≤
          (2 * (M_j : ℝ) + 4 * (C_s : ℝ) ^ 2) * ((K : ℝ) / (M_j : ℝ) + 4 * (C_s : ℝ) ^ 2) :=
        mul_le_mul (add_le_add hM0_le_2Mj hC2) (add_le_add hN0_le_quot hC2) (by positivity) (by positivity)
      have h2 : (2 * (M_j : ℝ) + 4 * (C_s : ℝ) ^ 2) * ((K : ℝ) / (M_j : ℝ) + 4 * (C_s : ℝ) ^ 2) =
          2 * (K : ℝ) + (8 * (M_j : ℝ) + 4 * ((K : ℝ) / (M_j : ℝ))) * (C_s : ℝ) ^ 2 +
            16 * (C_s : ℝ) ^ 4 := by
        have : (M_j : ℝ) ≠ 0 := ne_of_gt hMj_pos_r; field_simp; ring
      have hMj_le_Kz : (M_j : ℝ) ≤ (K : ℝ) / (z : ℝ) :=
        le_trans hMj_le_Ky (div_le_div_of_nonneg_left (le_of_lt hK_pos_r) hz_pos_r (by exact_mod_cast le_of_lt hzy))
      have h3 : (8 * (M_j : ℝ) + 4 * ((K : ℝ) / (M_j : ℝ))) * (C_s : ℝ) ^ 2 ≤
          12 * (K : ℝ) * (C_s : ℝ) ^ 2 / (z : ℝ) := by
        have hadd := mul_le_mul_of_nonneg_right
          (show 8 * (M_j : ℝ) + 4 * ((K : ℝ) / (M_j : ℝ)) ≤ 12 * ((K : ℝ) / (z : ℝ)) by linarith [hMj_le_Kz, hKMj_le_Kz])
          (sq_nonneg (C_s : ℝ))
        have hrew : 12 * ((K : ℝ) / (z : ℝ)) * (C_s : ℝ) ^ 2 = 12 * (K : ℝ) * (C_s : ℝ) ^ 2 / (z : ℝ) := by ring
        linarith only [hadd, hrew]
      calc ((M_0 : ℝ) + (C_top : ℝ) ^ 2) * ((N_0 : ℝ) + (C_top : ℝ) ^ 2) * (2 * (K : ℝ))
          ≤ (2 * (K : ℝ) + 12 * (K : ℝ) * (C_s : ℝ) ^ 2 / (z : ℝ) + 16 * (C_s : ℝ) ^ 4) * (2 * (K : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith [h1, h2, h3]) (by positivity)
        _ = 4 * (K : ℝ) ^ 2 + 24 * (K : ℝ) ^ 2 * (C_s : ℝ) ^ 2 / (z : ℝ) + 32 * (K : ℝ) * (C_s : ℝ) ^ 4 := by ring
    rw [one_div_mul_eq_div, div_le_iff₀ hCs_pos_r, ← Real.sqrt_mul (by positivity)]
    let a1 : ℝ := 3 * (K : ℝ)
    let a2 : ℝ := 6 * (K : ℝ) * (C_s : ℝ) / Real.sqrt (z : ℝ)
    let a3 : ℝ := 6 * (C_s : ℝ) ^ 2 * Real.sqrt (K : ℝ)
    have ha1_nn : 0 ≤ a1 := by positivity
    have ha2_nn : 0 ≤ a2 := by positivity
    have ha3_nn : 0 ≤ a3 := by positivity
    have ha_le_rhs :
        a1 + a2 + a3 ≤
          3 * ((K : ℝ) / (C_s : ℝ) + 2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
            2 * (C_s : ℝ) * Real.sqrt (K : ℝ)) * (C_s : ℝ) := by
      dsimp [a1, a2, a3]
      have : (C_s : ℝ) ≠ 0 := ne_of_gt hCs_pos_r
      have hpos_Ky : 0 ≤ 6 * (K : ℝ) * (C_s : ℝ) / (y : ℝ) := by positivity
      have heq : 3 * ((K : ℝ) / (C_s : ℝ) + 2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
          2 * (C_s : ℝ) * Real.sqrt (K : ℝ)) * (C_s : ℝ) =
        3 * (K : ℝ) + 6 * (K : ℝ) * (C_s : ℝ) / Real.sqrt (z : ℝ) +
          6 * (K : ℝ) * (C_s : ℝ) / (y : ℝ) + 6 * (C_s : ℝ) ^ 2 * Real.sqrt (K : ℝ) := by
        field_simp; ring
      linarith only [heq, hpos_Ky]
    refine le_trans ?_ ha_le_rhs
    rw [← Real.sqrt_sq (by linarith : 0 ≤ a1 + a2 + a3)]
    refine Real.sqrt_le_sqrt (le_trans hprod_in ?_)
    have hdiag : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 ≤ (a1 + a2 + a3) ^ 2 := by nlinarith only [ha1_nn, ha2_nn, ha3_nn]
    have hs1 : a1 ^ 2 = 9 * (K : ℝ) ^ 2 := by dsimp [a1]; ring
    have hs2 : a2 ^ 2 = 36 * (K : ℝ) ^ 2 * (C_s : ℝ) ^ 2 / (z : ℝ) := by
      dsimp [a2]; rw [div_pow, Real.sq_sqrt (le_of_lt hz_pos_r)]; ring
    have hs3 : a3 ^ 2 = 36 * (K : ℝ) * (C_s : ℝ) ^ 4 := by
      dsimp [a3]; rw [mul_pow, Real.sq_sqrt (le_of_lt hK_pos_r)]; ring
    have hle2 : 24 * (K : ℝ) ^ 2 * (C_s : ℝ) ^ 2 / (z : ℝ) ≤ a2 ^ 2 := by
      rw [hs2]; exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ((K : ℝ) * (C_s : ℝ))]) (le_of_lt hz_pos_r)
    nlinarith only [hdiag, hs1, hs3, hle2, sq_nonneg (K : ℝ), show 0 ≤ (K : ℝ) * (C_s : ℝ) ^ 4 by positivity]
  calc (∑ c ∈ CBlock,
        ((1 : ℝ) / (Nat.totient c : ℝ)) *
          ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
            ‖∑ a ∈ Finset.Icc 1 M_0,
              ∑ b ∈ (Finset.Icc 1 N_0).filter (fun b => a * b ≤ K),
                f_j a * β_r b * ξ ((a * b : ℕ) : ZMod c)‖)
      ≤ 120 * L_K *
          ((1 / (C_s : ℝ)) *
            (Real.sqrt (((M_0 : ℝ) + (C_top : ℝ) ^ 2) * ((N_0 : ℝ) + (C_top : ℝ) ^ 2)) * Real.sqrt (2 * (K : ℝ)))) := by
        linarith only [hshell, show (1 / (C_s : ℝ)) * (120 * L_K * Real.sqrt (((M_0 : ℝ) + (C_top : ℝ) ^ 2) * ((N_0 : ℝ) + (C_top : ℝ) ^ 2)) * Real.sqrt (2 * (K : ℝ))) = 120 * L_K * ((1 / (C_s : ℝ)) * (Real.sqrt (((M_0 : ℝ) + (C_top : ℝ) ^ 2) * ((N_0 : ℝ) + (C_top : ℝ) ^ 2)) * Real.sqrt (2 * (K : ℝ)))) by ring]
    _ ≤ 120 * L_K *
          (3 * ((K : ℝ) / (C_s : ℝ) + 2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
            2 * (C_s : ℝ) * Real.sqrt (K : ℝ))) :=
        mul_le_mul_of_nonneg_left hsqrt_bound (by positivity)
    _ = 360 * L_K *
          ((K : ℝ) / (C_s : ℝ) + 2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
            2 * (C_s : ℝ) * Real.sqrt (K : ℝ)) := by ring

/-- Unconditional hyperbolic large-sieve bound on large primitive conductors `c ∈ Finset.Ioc D_0 (Q / r)`
for `f_chen z y`: decomposing `n = a * b` uniquely into `a ∈ Ioo z y` (prime) and `b` (`isUpperSemiprime y b`,
so `b ≥ y^2`), partitioning `a` and `c` dyadically via `finset_Ioc_dyadic_partition`, and invoking
`large_sieve_hyperbolic_bilinear_unconditional` on each `(s, j)` shell yields:
`∑_{c ∈ Ioc D_0 (Q / r)} (1 / φ(c)) ∑_{ξ prim mod c} ‖∑_{1 ≤ n ≤ K, Coprime n r} f_chen(n) ξ(n)‖ ≤
  6000 * (1 + ln K)^3 * (K / D_0 + K * (1 / √z + 1 / y) + (Q / r) * √K)`. -/
lemma chen_large_conductor_bilinear_le
    {z y K Q D_0 r : ℕ}
    (hK2 : 2 ≤ K) (hz1 : 1 ≤ z) (hzy : z < y) (hyK : y ≤ K)
    (hD0_1 : 1 ≤ D_0) (hQ1 : 1 ≤ Q) (hQK : Q ≤ K) (hr1 : 1 ≤ r) :
    (∑ c ∈ Finset.Ioc D_0 (Q / r),
      ((1 : ℝ) / (Nat.totient c : ℝ)) *
        ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter
            DirichletCharacter.IsPrimitive,
          ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
            ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)‖) ≤
    6000 * (1 + Real.log (K : ℝ)) ^ (3 : ℕ) *
      ((K : ℝ) / (D_0 : ℝ) +
        (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
        ((Q : ℝ) / (r : ℝ)) * Real.sqrt (K : ℝ)) := by
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_pos_r : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz1
  have hy_pos_r : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD0_pos_r : (0 : ℝ) < (D_0 : ℝ) := Nat.cast_pos.mpr hD0_1
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  let L_K : ℝ := 1 + Real.log (K : ℝ)
  have hLK_ge1 : 1 ≤ L_K := by
    dsimp [L_K]; have := Real.log_pos (by exact_mod_cast hK2 : (1 : ℝ) < (K : ℝ)); linarith
  have hQr_le_K : Q / r ≤ K := le_trans (Nat.div_le_self Q r) hQK
  by_cases hD_emp : Q / r ≤ D_0
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity
  push_neg at hD_emp
  -- Dyadic step count `J := ⌊2 * Real.log K⌋₊ + 1 ≤ 2 * L_K` with `K ≤ 2 ^ J`
  let J : ℕ := Nat.floor (2 * Real.log (K : ℝ)) + 1
  have hJ_le : (J : ℝ) ≤ 2 * L_K := by
    dsimp [J, L_K]; push_cast
    have hK1_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    have := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.log_nonneg hK1_r))
    linarith
  have hK_le_2J : K ≤ 2 ^ J := by
    have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
      have he : Real.exp 1 < (2 : ℝ) ^ 2 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hl := Real.log_lt_log (Real.exp_pos 1) he
      rw [Real.log_exp, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
    have hJ_gt : 2 * Real.log (K : ℝ) < (J : ℝ) := by dsimp [J]; push_cast; exact Nat.lt_floor_add_one _
    have hlog_lt : Real.log (K : ℝ) < Real.log ((2 : ℝ) ^ J) := by
      rw [Real.log_pow]
      nlinarith only [hlog2_half, hJ_gt, Real.log_pos (by exact_mod_cast hK2 : (1 : ℝ) < (K : ℝ))]
    have hexp_lt : (K : ℝ) < (2 : ℝ) ^ J := by
      rw [← Real.exp_log hK_pos_r, ← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) J)]
      exact Real.exp_lt_exp.mpr hlog_lt
    exact le_of_lt (by exact_mod_cast hexp_lt)
  let α_r : ℕ → ℂ := fun a => if (z < a ∧ a < y ∧ Nat.Prime a) ∧ Nat.Coprime a r then 1 else 0
  let β_r : ℕ → ℂ := fun b => if isUpperSemiprime y b ∧ Nat.Coprime b r then 1 else 0
  have hy_le_2Jz : y ≤ 2 ^ J * z := le_trans hyK (le_trans hK_le_2J (Nat.le_mul_of_pos_right _ hz1))
  rcases finset_Ioc_dyadic_partition hz1 hy_le_2Jz with ⟨hA_disj, hA_part⟩
  let ABlock : ℕ → Finset ℕ := fun j => Finset.Ioc (2 ^ j * z) (min y (2 ^ (j + 1) * z))
  have hQr_le_2JD : Q / r ≤ 2 ^ J * D_0 := le_trans hQr_le_K (le_trans hK_le_2J (Nat.le_mul_of_pos_right _ hD0_1))
  rcases finset_Ioc_dyadic_partition hD0_1 hQr_le_2JD with ⟨hC_disj, hC_part⟩
  let CBlock : ℕ → Finset ℕ := fun s => Finset.Ioc (2 ^ s * D_0) (min (Q / r) (2 ^ (s + 1) * D_0))
  let ActS := (Finset.range J).filter (fun s => 2 ^ s * D_0 < Q / r)
  let ActJ := (Finset.range J).filter (fun j => (2 ^ j * z) * y < K)
  -- Decompose the character sum for any `c` and `ξ` across `j ∈ ActJ`!
  have hchar_decomp : ∀ {c : ℕ} (ξ : DirichletCharacter ℂ c),
      (∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
        ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)) =
      ∑ j ∈ ActJ,
        ∑ a ∈ Finset.Icc 1 (min y (2 ^ (j + 1) * z)),
          ∑ b ∈ (Finset.Icc 1 (K / (2 ^ j * z + 1))).filter (fun b => a * b ≤ K),
            (if a ∈ ABlock j then α_r a else 0) * β_r b * ξ ((a * b : ℕ) : ZMod c) := by
    intro c ξ
    -- First rewrite `∑_{1 ≤ n ≤ K, Coprime n r} f_chen(n) ξ(n)` as `∑_{(a, b) ∈ Ioc z y ×ˢ Icc 1 K, a*b ≤ K} α_r a * β_r b * ξ(a*b)`!
    have hstep1 :
        (∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
          ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)) =
        ∑ a ∈ Finset.Ioc z y,
          ∑ b ∈ (Finset.Icc 1 K).filter (fun b => a * b ≤ K),
            α_r a * β_r b * ξ ((a * b : ℕ) : ZMod c) := by
      let LSet := (Finset.Icc 1 K).filter (fun n => isChenTriple z y n ∧ Nat.Coprime n r)
      have hL :
          (∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
            ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)) =
          ∑ n ∈ LSet, ξ (n : ZMod c) := by
        have hLeq : LSet = ((Finset.Icc 1 K).filter (fun n => Nat.Coprime n r)).filter (isChenTriple z y) := by
          ext n; simp only [LSet, Finset.mem_filter]; tauto
        have hsum_f := Finset.sum_filter
          (s := (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r))
          (p := isChenTriple z y) (f := fun n : ℕ => ξ (n : ZMod c))
        rw [hLeq, hsum_f]
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold f_chen; split_ifs <;> simp
      let RSet := ((Finset.Ioc z y).sigma (fun a => (Finset.Icc 1 K).filter (fun b => a * b ≤ K))).filter
        (fun ab => ((z < ab.1 ∧ ab.1 < y ∧ Nat.Prime ab.1) ∧ Nat.Coprime ab.1 r) ∧
          (isUpperSemiprime y ab.2 ∧ Nat.Coprime ab.2 r))
      have hR :
          (∑ a ∈ Finset.Ioc z y,
            ∑ b ∈ (Finset.Icc 1 K).filter (fun b => a * b ≤ K),
              α_r a * β_r b * ξ ((a * b : ℕ) : ZMod c)) =
          ∑ ab ∈ RSet, ξ ((ab.1 * ab.2 : ℕ) : ZMod c) := by
        have hsum_r := Finset.sum_filter
          (s := (Finset.Ioc z y).sigma (fun a => (Finset.Icc 1 K).filter (fun b => a * b ≤ K)))
          (p := fun ab => ((z < ab.1 ∧ ab.1 < y ∧ Nat.Prime ab.1) ∧ Nat.Coprime ab.1 r) ∧
            (isUpperSemiprime y ab.2 ∧ Nat.Coprime ab.2 r))
          (f := fun ab => ξ ((ab.1 * ab.2 : ℕ) : ZMod c))
        dsimp only [RSet]
        rw [hsum_r, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        dsimp only [α_r, β_r]
        by_cases h1 : (z < a ∧ a < y ∧ Nat.Prime a) ∧ Nat.Coprime a r
        · by_cases h2 : isUpperSemiprime y b ∧ Nat.Coprime b r
          · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, one_mul, one_mul]
          · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), mul_zero, zero_mul]
        · rw [if_neg h1, zero_mul, zero_mul, if_neg (fun h => h1 h.1)]
      rw [hL, hR]
      symm
      refine Finset.sum_bij (fun ab _ => ab.1 * ab.2)
        (fun ab hab => ?_)
        (fun ab₁ h1 ab₂ h2 heq => ?_)
        (fun n hn => ?_)
        (fun _ _ => rfl)
      · rcases ab with ⟨a, b⟩
        dsimp only at hab ⊢
        rcases Finset.mem_filter.mp hab with ⟨h_sig, ⟨ha, ha_cp⟩, ⟨hb, hb_cp⟩⟩
        rcases Finset.mem_sigma.mp h_sig with ⟨_, hb_f⟩
        rcases Finset.mem_filter.mp hb_f with ⟨hb_icc, hab_K⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha.2.2.pos (Finset.mem_Icc.mp hb_icc).1, hab_K⟩,
           (isChenTriple_bilinear_decomp_and_coprime.1 (a * b)).mpr ⟨a, b, ha, hb, rfl⟩,
           Nat.Coprime.mul_left ha_cp hb_cp⟩
      · rcases ab₁ with ⟨a₁, b₁⟩
        rcases ab₂ with ⟨a₂, b₂⟩
        dsimp only at h1 h2 heq ⊢
        rcases (Finset.mem_filter.mp h1).2 with ⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨⟨ha2, _⟩, ⟨hb2, _⟩⟩
        rcases isChenTriple_bilinear_decomp_and_coprime.2.1 ha1 hb1 ha2 hb2 heq with ⟨rfl, rfl⟩
        rfl
      · rcases Finset.mem_filter.mp hn with ⟨hn_icc, hchen, hcp_n⟩
        rcases (isChenTriple_bilinear_decomp_and_coprime.1 n).mp hchen with ⟨a, b, ha, hb, rfl⟩
        rcases Nat.coprime_mul_iff_left.mp hcp_n with ⟨hcp_a, hcp_b⟩
        have hb1 : 1 ≤ b := by
          rcases hb with ⟨q₂, q₃, h2, h3, _, _, rfl⟩; exact Nat.mul_pos h2.pos h3.pos
        have hbK : b ≤ K := le_trans (Nat.le_mul_of_pos_left b (by omega : 0 < a)) (Finset.mem_Icc.mp hn_icc).2
        exact ⟨⟨a, b⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨ha.1, le_of_lt ha.2.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hbK⟩, (Finset.mem_Icc.mp hn_icc).2⟩⟩,
           ⟨ha, hcp_a⟩, ⟨hb, hcp_b⟩⟩, rfl⟩
    rw [hstep1, hA_part, Finset.sum_biUnion (fun j₁ h1 j₂ h2 hne => hA_disj j₁ h1 j₂ h2 hne)]
    -- Restrict `j ∈ range J` to `ActJ` (`(2^j * z) * y < K`) and match `a, b` ranges!
    have hact :
        (∑ j ∈ Finset.range J,
          ∑ a ∈ ABlock j, ∑ b ∈ (Finset.Icc 1 K).filter (fun b => a * b ≤ K),
            α_r a * β_r b * ξ ((a * b : ℕ) : ZMod c)) =
        ∑ j ∈ ActJ,
          ∑ a ∈ ABlock j, ∑ b ∈ (Finset.Icc 1 K).filter (fun b => a * b ≤ K),
            α_r a * β_r b * ξ ((a * b : ℕ) : ZMod c) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
      have hge : K ≤ (2 ^ j * z) * y := not_lt.mp fun hlt => hnot (Finset.mem_filter.mpr ⟨hj, hlt⟩)
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      have ha_gt : 2 ^ j * z < a := (Finset.mem_Ioc.mp ha).1
      have hab_K : a * b ≤ K := (Finset.mem_filter.mp hb).2
      by_cases hb_sp : isUpperSemiprime y b ∧ Nat.Coprime b r
      · exfalso
        rcases hb_sp.1 with ⟨q₂, q₃, _, _, hyq2, hq23, rfl⟩
        have hy_lt_b : y < q₂ * q₃ := by
          have : y * 1 < q₂ * q₃ := Nat.mul_lt_mul_of_le_of_lt hyq2 (by omega : 1 < q₃) (by omega)
          simpa using this
        have hgt_K : K < a * (q₂ * q₃) :=
          lt_of_le_of_lt hge (Nat.mul_lt_mul_of_lt_of_le ha_gt (le_of_lt hy_lt_b) (by omega))
        omega
      · dsimp [β_r]; rw [if_neg hb_sp, mul_zero, zero_mul]
    rw [hact]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub_a : ABlock j ⊆ Finset.Icc 1 (min y (2 ^ (j + 1) * z)) := fun a ha =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp ha).1; omega, (Finset.mem_Ioc.mp ha).2⟩
    have ha_ext :
        (∑ a ∈ ABlock j, ∑ b ∈ (Finset.Icc 1 K).filter (fun b => a * b ≤ K),
          α_r a * β_r b * ξ ((a * b : ℕ) : ZMod c)) =
        ∑ a ∈ Finset.Icc 1 (min y (2 ^ (j + 1) * z)),
          ∑ b ∈ (Finset.Icc 1 K).filter (fun b => a * b ≤ K),
            (if a ∈ ABlock j then α_r a else 0) * β_r b * ξ ((a * b : ℕ) : ZMod c) := by
      have h1 :
          (∑ a ∈ Finset.Icc 1 (min y (2 ^ (j + 1) * z)),
            ∑ b ∈ (Finset.Icc 1 K).filter (fun b => a * b ≤ K),
              (if a ∈ ABlock j then α_r a else 0) * β_r b * ξ ((a * b : ℕ) : ZMod c)) =
          ∑ a ∈ (Finset.Icc 1 (min y (2 ^ (j + 1) * z))).filter (fun a => a ∈ ABlock j),
            ∑ b ∈ (Finset.Icc 1 K).filter (fun b => a * b ≤ K),
              α_r a * β_r b * ξ ((a * b : ℕ) : ZMod c) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a ∈ ABlock j <;> simp [ha]
      rw [h1]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a; simp only [Finset.mem_filter]
      exact ⟨fun ha => ⟨hsub_a ha, ha⟩, fun h => h.2⟩
    rw [ha_ext]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha_in : a ∈ ABlock j
    · have ha_lo : 2 ^ j * z + 1 ≤ a := (Finset.mem_Ioc.mp ha_in).1
      have hfilt_b :
          (Finset.Icc 1 K).filter (fun b => a * b ≤ K) =
          (Finset.Icc 1 (K / (2 ^ j * z + 1))).filter (fun b => a * b ≤ K) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨⟨hb1, _⟩, hab⟩ => ⟨⟨hb1, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩, hab⟩,
          fun ⟨⟨hb1, hb2⟩, hab⟩ => ⟨⟨hb1, le_trans hb2 (Nat.div_le_self _ _)⟩, hab⟩⟩
        calc b * (2 ^ j * z + 1) = (2 ^ j * z + 1) * b := Nat.mul_comm _ _
          _ ≤ a * b := Nat.mul_le_mul_right b ha_lo
          _ ≤ K := hab
      rw [hfilt_b]
    · simp [ha_in]
  -- Bound each `(s ∈ ActS, j ∈ ActJ)` box via `chen_large_conductor_single_box_le`!
  have hbox : ∀ s ∈ ActS, ∀ j ∈ ActJ,
      (∑ c ∈ CBlock s,
        ((1 : ℝ) / (Nat.totient c : ℝ)) *
          ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
            ‖∑ a ∈ Finset.Icc 1 (min y (2 ^ (j + 1) * z)),
              ∑ b ∈ (Finset.Icc 1 (K / (2 ^ j * z + 1))).filter (fun b => a * b ≤ K),
                (if a ∈ ABlock j then α_r a else 0) * β_r b * ξ ((a * b : ℕ) : ZMod c)‖) ≤
      360 * L_K *
        ((K : ℝ) / (((2 ^ s * D_0 : ℕ) : ℝ)) +
          2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
          2 * (((2 ^ s * D_0 : ℕ) : ℝ)) * Real.sqrt (K : ℝ)) :=
    fun s hs j hj => chen_large_conductor_single_box_le hK2 hz1 hzy hyK hD0_1 hQK
      (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp hj).2
  -- Sum over `s ∈ ActS` and `j ∈ ActJ`!
  rw [hC_part, Finset.sum_biUnion (fun s₁ h1 s₂ h2 hne => hC_disj s₁ h1 s₂ h2 hne)]
  have hact_s :
      (∑ s ∈ Finset.range J, ∑ c ∈ CBlock s,
        ((1 : ℝ) / (Nat.totient c : ℝ)) *
          ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
            ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
              ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)‖) =
      ∑ s ∈ ActS, ∑ c ∈ CBlock s,
        ((1 : ℝ) / (Nat.totient c : ℝ)) *
          ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
            ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
              ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)‖ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot => ?_
    have hge : Q / r ≤ 2 ^ s * D_0 := not_lt.mp fun hlt => hnot (Finset.mem_filter.mpr ⟨hs, hlt⟩)
    have hemp : CBlock s = ∅ := Finset.Ioc_eq_empty (not_lt.mpr (le_trans (Nat.min_le_left _ _) hge))
    rw [hemp, Finset.sum_empty]
  rw [hact_s]
  have hsum_j_step : ∀ s ∈ ActS,
      (∑ c ∈ CBlock s,
        ((1 : ℝ) / (Nat.totient c : ℝ)) *
          ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
            ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
              ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)‖) ≤
      (J : ℝ) * (360 * L_K *
        ((K : ℝ) / (((2 ^ s * D_0 : ℕ) : ℝ)) +
          2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
          2 * (((2 ^ s * D_0 : ℕ) : ℝ)) * Real.sqrt (K : ℝ))) := by
    intro s hs
    calc (∑ c ∈ CBlock s,
          ((1 : ℝ) / (Nat.totient c : ℝ)) *
            ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
              ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
                ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)‖)
        ≤ ∑ j ∈ ActJ,
            ∑ c ∈ CBlock s,
              ((1 : ℝ) / (Nat.totient c : ℝ)) *
                ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
                  ‖∑ a ∈ Finset.Icc 1 (min y (2 ^ (j + 1) * z)),
                    ∑ b ∈ (Finset.Icc 1 (K / (2 ^ j * z + 1))).filter (fun b => a * b ≤ K),
                      (if a ∈ ABlock j then α_r a else 0) * β_r b * ξ ((a * b : ℕ) : ZMod c)‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun c _ => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun ξ _ => ?_
          rw [hchar_decomp ξ]
          exact norm_sum_le _ _
      _ ≤ ∑ _j ∈ ActJ,
            (360 * L_K *
              ((K : ℝ) / (((2 ^ s * D_0 : ℕ) : ℝ)) +
                2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
                2 * (((2 ^ s * D_0 : ℕ) : ℝ)) * Real.sqrt (K : ℝ))) :=
          Finset.sum_le_sum fun j hj => hbox s hs j hj
      _ ≤ (J : ℝ) * (360 * L_K *
            ((K : ℝ) / (((2 ^ s * D_0 : ℕ) : ℝ)) +
              2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
              2 * (((2 ^ s * D_0 : ℕ) : ℝ)) * Real.sqrt (K : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hActJ_le : (ActJ.card : ℝ) ≤ (J : ℝ) := by
            have hsub_J : ActJ ⊆ Finset.range J := Finset.filter_subset _ _
            have := Finset.card_le_card hsub_J
            rw [Finset.card_range] at this
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right hActJ_le (by positivity)
  -- Geometric sums over `s ∈ ActS`:
  -- `∑_{s ∈ ActS} 1 / (2^s * D_0) ≤ 2 / D_0`, `ActS.card ≤ J ≤ 2 * L_K`, `∑_{s ∈ ActS} (2^s * D_0) ≤ 2 * (Q / r)`!
  have hgeom_inv : (∑ s ∈ ActS, (1 : ℝ) / (((2 ^ s * D_0 : ℕ) : ℝ))) ≤ 2 / (D_0 : ℝ) := by
    have hsub : (∑ s ∈ ActS, (1 : ℝ) / (((2 ^ s * D_0 : ℕ) : ℝ))) ≤
        (1 / (D_0 : ℝ)) * ∑ s ∈ Finset.range J, ((1 / 2 : ℝ) ^ s) := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity) ?_
      refine Finset.sum_le_sum fun s _ => ?_
      push_cast; rw [one_div_pow, one_div_mul_one_div]; ring_nf; exact le_rfl
    have hg : (∑ s ∈ Finset.range J, (1 / 2 : ℝ) ^ s) ≤ 2 := by
      have hid : (1 - 1 / 2 : ℝ) * (∑ s ∈ Finset.range J, (1 / 2 : ℝ) ^ s) = 1 - (1 / 2 : ℝ) ^ J := by
        induction J with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := pow_nonneg (by norm_num) J
      linarith
    calc (∑ s ∈ ActS, (1 : ℝ) / (((2 ^ s * D_0 : ℕ) : ℝ)))
        ≤ (1 / (D_0 : ℝ)) * 2 := le_trans hsub (mul_le_mul_of_nonneg_left hg (by positivity))
      _ = 2 / (D_0 : ℝ) := by ring
  have hgeom_up : (∑ s ∈ ActS, (((2 ^ s * D_0 : ℕ) : ℝ))) ≤ 2 * ((Q : ℝ) / (r : ℝ)) := by
    by_cases hemp : ActS = ∅
    · rw [hemp, Finset.sum_empty]; positivity
    · obtain ⟨s_max, hs_mem, hs_max⟩ := ActS.exists_max_image id (Finset.nonempty_iff_ne_empty.mpr hemp)
      have hs_lt : 2 ^ s_max * D_0 < Q / r := (Finset.mem_filter.mp hs_mem).2
      have hsub : ActS ⊆ Finset.range (s_max + 1) := fun s hs =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hs_max s hs))
      have hsum_pow : ∀ m : ℕ, (∑ s ∈ Finset.range (m + 1), (2 : ℝ) ^ s) ≤ 2 * (2 : ℝ) ^ m := by
        intro m; induction m with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, pow_succ]; linarith
      calc (∑ s ∈ ActS, (((2 ^ s * D_0 : ℕ) : ℝ)))
          ≤ ∑ s ∈ Finset.range (s_max + 1), ((2 : ℝ) ^ s * (D_0 : ℝ)) := by
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) ?_
            exact Finset.sum_le_sum fun s _ => by push_cast; exact le_rfl
        _ = (∑ s ∈ Finset.range (s_max + 1), (2 : ℝ) ^ s) * (D_0 : ℝ) := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * (2 : ℝ) ^ s_max) * (D_0 : ℝ) := mul_le_mul_of_nonneg_right (hsum_pow s_max) (by positivity)
        _ = 2 * (((2 ^ s_max * D_0 : ℕ) : ℝ)) := by push_cast; ring
        _ ≤ 2 * ((Q / r : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_lt hs_lt) (by norm_num)
        _ ≤ 2 * ((Q : ℝ) / (r : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [le_div_iff₀ hr_pos_r]; exact_mod_cast Nat.div_mul_le_self Q r
  have hActS_card : (ActS.card : ℝ) ≤ 2 * L_K := by
    have h1 : ActS.card ≤ J := by
      have hsub_S : ActS ⊆ Finset.range J := Finset.filter_subset _ _
      have := Finset.card_le_card hsub_S
      rwa [Finset.card_range] at this
    exact le_trans (by exact_mod_cast h1) hJ_le
  -- Combine!
  calc (∑ s ∈ ActS, ∑ c ∈ CBlock s,
          ((1 : ℝ) / (Nat.totient c : ℝ)) *
            ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
              ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
                ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)‖)
      ≤ ∑ s ∈ ActS, (J : ℝ) * (360 * L_K *
          ((K : ℝ) / (((2 ^ s * D_0 : ℕ) : ℝ)) +
            2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
            2 * (((2 ^ s * D_0 : ℕ) : ℝ)) * Real.sqrt (K : ℝ))) :=
        Finset.sum_le_sum hsum_j_step
    _ ≤ (2 * L_K) * (360 * L_K *
          ((K : ℝ) * (∑ s ∈ ActS, (1 : ℝ) / (((2 ^ s * D_0 : ℕ) : ℝ))) +
            (ActS.card : ℝ) * (2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ))) +
            2 * Real.sqrt (K : ℝ) * (∑ s ∈ ActS, (((2 ^ s * D_0 : ℕ) : ℝ))))) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        refine mul_le_mul hJ_le (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity) (by positivity)
        have hlin :
            (∑ s ∈ ActS,
              ((K : ℝ) / (((2 ^ s * D_0 : ℕ) : ℝ)) +
                2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
                2 * (((2 ^ s * D_0 : ℕ) : ℝ)) * Real.sqrt (K : ℝ))) =
            (K : ℝ) * (∑ s ∈ ActS, (1 : ℝ) / (((2 ^ s * D_0 : ℕ) : ℝ))) +
              (ActS.card : ℝ) * (2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ))) +
              2 * Real.sqrt (K : ℝ) * (∑ s ∈ ActS, (((2 ^ s * D_0 : ℕ) : ℝ))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.mul_sum, Finset.mul_sum]
          congr 1; congr 1
          · exact Finset.sum_congr rfl fun _ _ => div_eq_mul_one_div _ _
          · exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hlin]
    _ ≤ 720 * L_K ^ 2 *
          ((K : ℝ) * (2 / (D_0 : ℝ)) +
            (2 * L_K) * (2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ))) +
            2 * Real.sqrt (K : ℝ) * (2 * ((Q : ℝ) / (r : ℝ)))) := by
        have h1 := mul_le_mul_of_nonneg_left hgeom_inv (le_of_lt hK_pos_r)
        have h2 := mul_le_mul_of_nonneg_right hActS_card (show 0 ≤ 2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) by positivity)
        have h3 := mul_le_mul_of_nonneg_left hgeom_up (show 0 ≤ 2 * Real.sqrt (K : ℝ) by positivity)
        have hsum3 : (K : ℝ) * (∑ s ∈ ActS, (1 : ℝ) / (((2 ^ s * D_0 : ℕ) : ℝ))) +
            (ActS.card : ℝ) * (2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ))) +
            2 * Real.sqrt (K : ℝ) * (∑ s ∈ ActS, (((2 ^ s * D_0 : ℕ) : ℝ))) ≤
          (K : ℝ) * (2 / (D_0 : ℝ)) +
            (2 * L_K) * (2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ))) +
            2 * Real.sqrt (K : ℝ) * (2 * ((Q : ℝ) / (r : ℝ))) := by linarith
        calc (2 * L_K) * (360 * L_K * _)
            = 720 * L_K ^ 2 * _ := by ring
          _ ≤ 720 * L_K ^ 2 * _ := mul_le_mul_of_nonneg_left hsum3 (by positivity)
    _ ≤ 6000 * L_K ^ (3 : ℕ) *
          ((K : ℝ) / (D_0 : ℝ) +
            (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
            ((Q : ℝ) / (r : ℝ)) * Real.sqrt (K : ℝ)) := by
        have hLK2_le : L_K ^ 2 ≤ L_K ^ (3 : ℕ) := by nlinarith only [hLK_ge1, sq_nonneg L_K]
        let ha_t : ℝ := (K : ℝ) / (D_0 : ℝ)
        let hb_t : ℝ := (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ))
        let hc_t : ℝ := ((Q : ℝ) / (r : ℝ)) * Real.sqrt (K : ℝ)
        have ha : 0 ≤ ha_t := by positivity
        have hb : 0 ≤ hb_t := by positivity
        have hc : 0 ≤ hc_t := by positivity
        have hlhs : 720 * L_K ^ 2 *
            ((K : ℝ) * (2 / (D_0 : ℝ)) +
              (2 * L_K) * (2 * (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ))) +
              2 * Real.sqrt (K : ℝ) * (2 * ((Q : ℝ) / (r : ℝ)))) =
            1440 * L_K ^ 2 * ha_t + 2880 * L_K ^ (3 : ℕ) * hb_t + 2880 * L_K ^ 2 * hc_t := by
          dsimp [ha_t, hb_t, hc_t]; ring
        change _ ≤ 6000 * L_K ^ (3 : ℕ) * (ha_t + hb_t + hc_t)
        rw [hlhs]
        nlinarith only [hLK_ge1, hLK2_le, ha, hb, hc]

/-- Small-conductor nonprincipal character sum over primes `q₁ ∈ Ioc z M_b` via discrete summation by
parts on `1 / ln k` and `chebyshevThetaAP`:
whenever `1 < c`, `ξ` is nonprincipal (`ξ ≠ 1`), `2 ≤ z ≤ M_b`, `1 ≤ r`, `0 ≤ B_err`, and
`∀ k ∈ Icc z M_b, maxChebyshevThetaAPError (k : ℝ) c ≤ B_err`,
`‖∑_{q₁ ∈ Ioc z M_b, Prime q₁, Coprime q₁ r} ξ(q₁)‖ ≤ r.primeFactors.card + 2 * φ(c) * B_err`. -/
lemma chen_small_conductor_single_interval_le
    {c z M_b r : ℕ} {B_err : ℝ} [NeZero c]
    (hc : 1 < c) (ξ : DirichletCharacter ℂ c) (hξ_ne : ξ ≠ 1)
    (hz2 : 2 ≤ z) (hB_nn : 0 ≤ B_err) (hr1 : 1 ≤ r)
    (hB_err : ∀ k ∈ Finset.Icc z M_b, maxChebyshevThetaAPError (k : ℝ) c ≤ B_err) :
    ‖∑ q₁ ∈ (Finset.Ioc z M_b).filter (fun q₁ => Nat.Prime q₁ ∧ Nat.Coprime q₁ r),
      ξ (q₁ : ZMod c)‖ ≤
    (r.primeFactors.card : ℝ) + 2 * (Nat.totient c : ℝ) * B_err := by
  have hξ_le1 : ∀ w : ZMod c, ‖ξ w‖ ≤ 1 := by
    intro w
    have hns := dirichletCharacter_normSq_apply ξ w
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hns]
    split_ifs <;> simp
  by_cases hzm : M_b ≤ z
  · rw [Finset.Ioc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty, norm_zero]
    positivity
  push_neg at hzm
  -- 1. Strip `¬ Nat.Coprime q₁ r` (at most `r.primeFactors.card` primes)!
  let S_all : ℂ := ∑ q₁ ∈ (Finset.Ioc z M_b).filter Nat.Prime, ξ (q₁ : ZMod c)
  let S_cp : ℂ := ∑ q₁ ∈ (Finset.Ioc z M_b).filter (fun q₁ => Nat.Prime q₁ ∧ Nat.Coprime q₁ r), ξ (q₁ : ZMod c)
  have hstrip_r : ‖S_all - S_cp‖ ≤ (r.primeFactors.card : ℝ) := by
    have hdiff : S_all - S_cp =
        ∑ q₁ ∈ ((Finset.Ioc z M_b).filter Nat.Prime).filter (fun q₁ => ¬ Nat.Coprime q₁ r), ξ (q₁ : ZMod c) := by
      dsimp [S_all, S_cp]
      rw [← Finset.filter_filter, ← Finset.sum_filter_add_sum_filter_not ((Finset.Ioc z M_b).filter Nat.Prime) (fun q₁ => Nat.Coprime q₁ r)]
      ring
    rw [hdiff]
    have hsub_pf : ((Finset.Ioc z M_b).filter Nat.Prime).filter (fun q₁ => ¬ Nat.Coprime q₁ r) ⊆ r.primeFactors := by
      intro q₁ hq₁
      rcases Finset.mem_filter.mp hq₁ with ⟨hq_f, hncp⟩
      have hpr : Nat.Prime q₁ := (Finset.mem_filter.mp hq_f).2
      have hdvd : q₁ ∣ r := by
        by_contra hnd; exact hncp (hpr.coprime_iff_not_dvd.mpr hnd)
      exact Nat.mem_primeFactors.mpr ⟨hpr, hdvd, Nat.ne_of_gt hr1⟩
    calc ‖∑ q₁ ∈ ((Finset.Ioc z M_b).filter Nat.Prime).filter (fun q₁ => ¬ Nat.Coprime q₁ r), ξ (q₁ : ZMod c)‖
        ≤ ∑ q₁ ∈ ((Finset.Ioc z M_b).filter Nat.Prime).filter (fun q₁ => ¬ Nat.Coprime q₁ r), (1 : ℝ) :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun q₁ _ => hξ_le1 _)
      _ ≤ (r.primeFactors.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_le_card hsub_pf
  -- 2. Group `S_all` by reduced residue classes `u : (ZMod c)ˣ`!
  have hS_units :
      S_all = ∑ u : (ZMod c)ˣ,
        (((∑ q₁ ∈ (Finset.Ioc z M_b).filter (fun q₁ => Nat.Prime q₁ ∧ (q₁ : ZMod c) = (u : ZMod c)),
          (1 : ℝ)) : ℝ) : ℂ) * ξ (u : ZMod c) := by
    dsimp [S_all]
    -- Split `S_all` into `IsUnit (q₁ : ZMod c)` + nonunits (`ξ = 0` on nonunits!)
    have hunit_only :
        (∑ q₁ ∈ (Finset.Ioc z M_b).filter Nat.Prime, ξ (q₁ : ZMod c)) =
        ∑ q₁ ∈ ((Finset.Ioc z M_b).filter Nat.Prime).filter (fun (q₁ : ℕ) => IsUnit ((q₁ : ℕ) : ZMod c)), ξ (q₁ : ZMod c) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q₁ _ hnot => ?_
      have hnu : ¬ IsUnit ((q₁ : ℕ) : ZMod c) := fun hu => hnot (Finset.mem_filter.mpr ⟨by assumption, hu⟩)
      exact MulChar.map_nonunit ξ hnu
    rw [hunit_only]
    -- Fiberwise over `u : (ZMod c)ˣ`!
    symm
    have hfib :
        (∑ u : (ZMod c)ˣ,
          (((∑ q₁ ∈ (Finset.Ioc z M_b).filter (fun (q₁ : ℕ) => Nat.Prime q₁ ∧ ((q₁ : ℕ) : ZMod c) = (u : ZMod c)),
            (1 : ℝ)) : ℝ) : ℂ) * ξ (u : ZMod c)) =
        ∑ u : (ZMod c)ˣ,
          ∑ q₁ ∈ (((Finset.Ioc z M_b).filter Nat.Prime).filter (fun (q₁ : ℕ) => IsUnit ((q₁ : ℕ) : ZMod c))).filter
              (fun (q₁ : ℕ) => ((q₁ : ℕ) : ZMod c) = (u : ZMod c)),
            ξ (q₁ : ZMod c) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hfeq :
          (Finset.Ioc z M_b).filter (fun (q₁ : ℕ) => Nat.Prime q₁ ∧ ((q₁ : ℕ) : ZMod c) = (u : ZMod c)) =
          (((Finset.Ioc z M_b).filter Nat.Prime).filter (fun (q₁ : ℕ) => IsUnit ((q₁ : ℕ) : ZMod c))).filter
            (fun (q₁ : ℕ) => ((q₁ : ℕ) : ZMod c) = (u : ZMod c)) := by
        ext q₁; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨⟨h1, h2⟩, h3 ▸ u.isUnit⟩, h3⟩,
          fun ⟨⟨⟨h1, h2⟩, _⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
      rw [hfeq, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
      rw [(Finset.mem_filter.mp hq₁).2]; simp
    rw [hfib]
    -- Partition by unique unit `u`!
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext q₁; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨u, h1, h2⟩ => h1, fun h => by rcases h.2 with ⟨u, hu⟩; exact ⟨u, h, hu.symm⟩⟩
    · intro u₁ _ u₂ _ hne
      refine Finset.disjoint_left.mpr fun q₁ h1 h2 => hne (Units.ext ?_)
      rw [← (Finset.mem_filter.mp h1).2, ← (Finset.mem_filter.mp h2).2]
  -- 3. For each `u : (ZMod c)ˣ`, express the prime count in `Ioc z M_b` via `chebyshevThetaAP`!
  let main_mean : ℝ := ((Nat.totient c : ℝ)⁻¹) * ∑ k ∈ Finset.Ioc z M_b, (1 / Real.log (k : ℝ))
  have hper_u : ∀ u : (ZMod c)ˣ,
      |(∑ q₁ ∈ (Finset.Ioc z M_b).filter (fun q₁ => Nat.Prime q₁ ∧ (q₁ : ZMod c) = (u : ZMod c)), (1 : ℝ)) -
        main_mean| ≤ 2 * B_err := by
    intro u
    let a := (u : ZMod c).val
    have ha_lt : a < c := ZMod.val_lt (u : ZMod c)
    have hcop_a : Nat.Coprime a c := by
      have hu : IsUnit ((a : ℕ) : ZMod c) := by rw [ZMod.natCast_zmod_val]; exact u.isUnit
      exact (ZMod.isUnit_iff_coprime a c).mp hu
    let θ_u : ℕ → ℝ := fun k => chebyshevThetaAP (k : ℝ) c a
    let R_u : ℕ → ℝ := fun k => θ_u k - (k : ℝ) / (Nat.totient c : ℝ)
    have hRu_le : ∀ k ∈ Finset.Icc z M_b, |R_u k| ≤ B_err := fun k hk =>
      le_trans (chebyshevThetaAP_error_le_max (k : ℝ) (by omega) hcop_a) (hB_err k hk)
    -- Check `θ_u k - θ_u (k - 1) = if Nat.Prime k ∧ (k : ZMod c) = u then Real.log k else 0` for `k ≥ 2`!
    have hθ_step : ∀ k : ℕ, 2 ≤ k →
        (θ_u k - θ_u (k - 1)) * (1 / Real.log (k : ℝ)) =
          if Nat.Prime k ∧ (k : ZMod c) = (u : ZMod c) then 1 else 0 := by
      intro k hk2
      have hlk_ne : Real.log (k : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))
      dsimp [θ_u]
      unfold chebyshevThetaAP
      rw [Nat.floor_natCast, Nat.floor_natCast]
      have hins : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
      have hmod_eq : (k % c = a % c) ↔ ((k : ZMod c) = (u : ZMod c)) := by
        rw [Nat.mod_eq_of_lt ha_lt]
        constructor
        · intro hm
          have hc1 := congrArg (fun n : ℕ => (n : ZMod c)) hm
          dsimp only at hc1
          rwa [ZMod.natCast_mod, ZMod.natCast_zmod_val] at hc1
        · intro hz
          have hv := congrArg ZMod.val hz
          rwa [ZMod.val_natCast] at hv
      rw [hins, Finset.filter_insert]
      split_ifs with h1 h2 h2
      · rw [Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1), add_sub_cancel_right]
        field_simp
      · exfalso; exact h2 ⟨h1.1, hmod_eq.mp h1.2⟩
      · exfalso; exact h1 ⟨h2.1, hmod_eq.mpr h2.2⟩
      · rw [sub_self, zero_mul]
    -- Rewrite the prime count sum as `main_mean + ∑_{k ∈ Ioc z M_b} (R_u k - R_u (k - 1)) * (1 / ln k)`!
    have hsum_rew :
        (∑ q₁ ∈ (Finset.Ioc z M_b).filter (fun q₁ => Nat.Prime q₁ ∧ (q₁ : ZMod c) = (u : ZMod c)), (1 : ℝ)) -
          main_mean =
        ∑ k ∈ Finset.Ioc z M_b, (R_u k - R_u (k - 1)) * (1 / Real.log (k : ℝ)) := by
      rw [Finset.sum_filter]
      have h1 :
          (∑ k ∈ Finset.Ioc z M_b, if Nat.Prime k ∧ (k : ZMod c) = (u : ZMod c) then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.Ioc z M_b, (θ_u k - θ_u (k - 1)) * (1 / Real.log (k : ℝ)) :=
        Finset.sum_congr rfl fun k hk => (hθ_step k (by have := (Finset.mem_Ioc.mp hk).1; omega)).symm
      rw [h1]; dsimp [main_mean, R_u]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
      rw [Nat.cast_sub hk1, Nat.cast_one]
      ring
    rw [hsum_rew]
    -- Discrete summation by parts on `∑_{k ∈ Ioc z M} (R_u k - R_u (k - 1)) * w k` (`w k = 1 / ln k`)!
    let w : ℕ → ℝ := fun k => 1 / Real.log (k : ℝ)
    have hw_pos : ∀ k : ℕ, 2 ≤ k → 0 < w k ∧ w k ≤ 2 := fun k hk => by
      dsimp [w]
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
        have he : Real.exp 1 < (2 : ℝ) ^ 2 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hl := Real.log_lt_log (Real.exp_pos 1) he
        rw [Real.log_exp, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
      have hlk : (1 / 2 : ℝ) < Real.log (k : ℝ) :=
        lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
      exact ⟨by positivity, (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
    have hw_anti : ∀ k : ℕ, 2 ≤ k → 0 ≤ w k - w (k + 1) := fun k hk => by
      dsimp [w]; refine sub_nonneg.mpr (one_div_le_one_div_of_le ?_ ?_)
      · exact Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      · exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ k)
    -- Prove by induction on `d = M_b - z ≥ 1` (`M = z + d`) that
    -- `∑_{k ∈ Ioc z (z + d)} (R_u k - R_u (k - 1)) * w k = R_u (z + d) * w (z + d) - R_u z * w (z + 1) + ∑_{k ∈ Ioc z (z + d - 1)} R_u k * (w k - w (k + 1))`
    -- and simultaneously `∑_{k ∈ Ioc z (z + d - 1)} (w k - w (k + 1)) = w (z + 1) - w (z + d)`!
    have hsbp_bound : ∀ d : ℕ, 1 ≤ d →
        (∀ k ∈ Finset.Icc z (z + d), |R_u k| ≤ B_err) →
        |∑ k ∈ Finset.Ioc z (z + d), (R_u k - R_u (k - 1)) * w k| ≤ B_err * (2 * w (z + 1)) := by
      intro d hd1
      have hid : ∀ m : ℕ, 1 ≤ m →
          (∑ k ∈ Finset.Ioc z (z + m), (R_u k - R_u (k - 1)) * w k) =
            R_u (z + m) * w (z + m) - R_u z * w (z + 1) +
              ∑ k ∈ Finset.Icc (z + 1) (z + m - 1), R_u k * (w k - w (k + 1)) ∧
          (∑ k ∈ Finset.Icc (z + 1) (z + m - 1), (w k - w (k + 1))) = w (z + 1) - w (z + m) := by
        intro m hm1
        induction m with
        | zero => omega
        | succ r ihr =>
            rcases Nat.eq_zero_or_pos r with rfl | hr_pos
            · have hioc : Finset.Ioc z (z + 1) = {z + 1} := by
                ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
              have hicc : Finset.Icc (z + 1) (z + 1 - 1) = ∅ := by
                ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
              rw [hioc, hicc, Finset.sum_singleton, Finset.sum_empty, Nat.add_sub_cancel]; simp; ring
            · rcases ihr hr_pos with ⟨ih1, ih2⟩
              have hioc : Finset.Ioc z (z + (r + 1)) = insert (z + r + 1) (Finset.Ioc z (z + r)) := by
                ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              have hnioc : z + r + 1 ∉ Finset.Ioc z (z + r) := by simp
              have hsub_eq : z + (r + 1) - 1 = z + r := by omega
              have hicc : Finset.Icc (z + 1) (z + r) = insert (z + r) (Finset.Icc (z + 1) (z + r - 1)) := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnicc : z + r ∉ Finset.Icc (z + 1) (z + r - 1) := by simp; omega
              refine ⟨?_, ?_⟩
              · rw [hioc, Finset.sum_insert hnioc, ih1, hsub_eq, hicc, Finset.sum_insert hnicc]
                have h1 : z + r + 1 - 1 = z + r := by omega
                have h2 : z + (r + 1) = z + r + 1 := by omega
                rw [h1, h2]; ring
              · rw [hsub_eq, hicc, Finset.sum_insert hnicc, ih2]
                have h2 : z + (r + 1) = z + r + 1 := by omega
                rw [h2]; ring
      intro hR_sub
      rcases hid d hd1 with ⟨heq1, heq2⟩
      rw [heq1]
      have h1 : |R_u (z + d) * w (z + d)| ≤ B_err * w (z + d) := by
        rw [abs_mul, abs_of_pos (hw_pos (z + d) (by omega)).1]
        exact mul_le_mul_of_nonneg_right (hR_sub (z + d) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
          (le_of_lt (hw_pos (z + d) (by omega)).1)
      have h2 : |R_u z * w (z + 1)| ≤ B_err * w (z + 1) := by
        rw [abs_mul, abs_of_pos (hw_pos (z + 1) (by omega)).1]
        exact mul_le_mul_of_nonneg_right (hR_sub z (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
          (le_of_lt (hw_pos (z + 1) (by omega)).1)
      have h3 : |∑ k ∈ Finset.Icc (z + 1) (z + d - 1), R_u k * (w k - w (k + 1))| ≤
          B_err * (w (z + 1) - w (z + d)) := by
        calc |∑ k ∈ Finset.Icc (z + 1) (z + d - 1), R_u k * (w k - w (k + 1))|
            ≤ ∑ k ∈ Finset.Icc (z + 1) (z + d - 1), |R_u k * (w k - w (k + 1))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Icc (z + 1) (z + d - 1), B_err * (w k - w (k + 1)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              rcases Finset.mem_Icc.mp hk with ⟨hk_lo, hk_hi⟩
              rw [abs_mul, abs_of_nonneg (hw_anti k (by omega))]
              exact mul_le_mul_of_nonneg_right (hR_sub k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (hw_anti k (by omega))
          _ = B_err * (w (z + 1) - w (z + d)) := by rw [← Finset.mul_sum, heq2]
      have htri1 := abs_add_le (R_u (z + d) * w (z + d) - R_u z * w (z + 1))
        (∑ k ∈ Finset.Icc (z + 1) (z + d - 1), R_u k * (w k - w (k + 1)))
      have htri2 := abs_sub (R_u (z + d) * w (z + d)) (R_u z * w (z + 1))
      linarith only [htri1, htri2, h1, h2, h3]
    have hM_eq : z + (M_b - z) = M_b := Nat.add_sub_cancel' (le_of_lt hzm)
    have hraw := hsbp_bound (M_b - z) (by omega) (by rw [hM_eq]; exact hRu_le)
    rw [hM_eq] at hraw
    have hw_le1 : w (z + 1) ≤ 1 := by
      -- Since `z ≥ 2`, `z + 1 ≥ 3 > e`, so `Real.log (z + 1) > 1` (`w (z + 1) ≤ 1`)!
      dsimp [w]
      have he3 : Real.exp 1 ≤ ((z + 1 : ℕ) : ℝ) := by
        have h1 : Real.exp 1 ≤ 3 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
        have h2 : (3 : ℝ) ≤ ((z + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ z + 1)
        exact le_trans h1 h2
      have hl1 : 1 ≤ Real.log ((z + 1 : ℕ) : ℝ) := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he3
      exact (div_le_one (by linarith)).mpr hl1
    nlinarith only [hraw, hw_le1, hB_nn]
  -- 4. Subtract `main_mean * ∑_u ξ(u) = 0` (`nonprincipal_char_sum_const_and_log_le.1`) and sum over `u`!
  have hunits_zero : (∑ u : (ZMod c)ˣ, ξ (u : ZMod c)) = 0 :=
    (nonprincipal_char_sum_const_and_log_le hc ξ hξ_ne).1
  have hS_centered :
      S_all = ∑ u : (ZMod c)ˣ,
        ((((∑ q₁ ∈ (Finset.Ioc z M_b).filter (fun q₁ => Nat.Prime q₁ ∧ (q₁ : ZMod c) = (u : ZMod c)),
          (1 : ℝ)) - main_mean) : ℝ) : ℂ) * ξ (u : ZMod c) := by
    rw [hS_units]
    have h0 : (∑ u : (ZMod c)ˣ, ((main_mean : ℝ) : ℂ) * ξ (u : ZMod c)) = 0 := by
      rw [← Finset.mul_sum, hunits_zero, mul_zero]
    rw [← sub_zero (∑ u : (ZMod c)ˣ, _), ← h0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    push_cast; ring
  have hS_all_le : ‖S_all‖ ≤ 2 * (Nat.totient c : ℝ) * B_err := by
    rw [hS_centered]
    have hcard_u : Fintype.card (ZMod c)ˣ = Nat.totient c := ZMod.card_units_eq_totient c
    calc ‖∑ u : (ZMod c)ˣ,
            ((((∑ q₁ ∈ (Finset.Ioc z M_b).filter (fun q₁ => Nat.Prime q₁ ∧ (q₁ : ZMod c) = (u : ZMod c)),
              (1 : ℝ)) - main_mean) : ℝ) : ℂ) * ξ (u : ZMod c)‖
        ≤ ∑ u : (ZMod c)ˣ, (2 * B_err) := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun u _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |((∑ q₁ ∈ (Finset.Ioc z M_b).filter (fun q₁ => Nat.Prime q₁ ∧ (q₁ : ZMod c) = (u : ZMod c)),
                  (1 : ℝ)) - main_mean)| * ‖ξ (u : ZMod c)‖
              ≤ (2 * B_err) * 1 := mul_le_mul (hper_u u) (hξ_le1 _) (norm_nonneg _) (by positivity)
            _ = 2 * B_err := mul_one _
      _ = 2 * (Nat.totient c : ℝ) * B_err := by
          rw [Finset.sum_const, Finset.card_univ, hcard_u, nsmul_eq_mul]; ring
  have htri : ‖S_cp‖ ≤ ‖S_all - S_cp‖ + ‖S_all‖ := by
    have := norm_sub_le S_all (S_all - S_cp)
    have heq : S_all - (S_all - S_cp) = S_cp := by ring
    rw [heq] at this; linarith only [this]
  linarith only [htri, hstrip_r, hS_all_le]

/-- Small-conductor (`c ∈ Finset.Ioc 1 D_0`) character sum bound for `f_chen z y` directly from
`BombieriVinogradovTheorem` at exponent `A = 35`:
since `c ≤ D_0 ≤ ⌊√z / (1 + ln K)^B⌋ ≤ ⌊√k / (1 + ln k)^B⌋` for every `k ∈ Icc z K`, the single
term `maxChebyshevThetaAPError k c` is bounded by `C_BV * k / (1 + ln k)^35 ≤ C_BV * (K / b) / (1 + ln z)^35`,
and summing `K / b` over `b ≤ K / z` yields `≤ K * (1 + ln K)`. -/
lemma chen_small_conductor_bv_sum_le
    {z y K Q D_0 : ℕ} {B_BV C_BV : ℝ}
    (hK2 : 2 ≤ K) (hz2 : 2 ≤ z) (hzy : z < y) (_hyK : y ≤ K)
    (hQ1 : 1 ≤ Q) (hQK : Q ≤ K)
    (hB_nn : 0 ≤ B_BV) (hC_pos : 0 < C_BV)
    (hBV35 : ∀ Y : ℝ, 2 ≤ Y →
      (∑ q ∈ Finset.Icc 1 (Nat.floor (Y ^ (1 / 2 : ℝ) / (1 + Real.log Y) ^ B_BV)),
        maxChebyshevThetaAPError Y q) ≤ C_BV * Y / (1 + Real.log Y) ^ (35 : ℝ))
    (hD0_fit : D_0 ≤ Nat.floor ((z : ℝ) ^ (1 / 2 : ℝ) / (1 + Real.log (K : ℝ)) ^ B_BV)) :
    (∑ r ∈ Finset.Icc 1 Q,
      ((1 : ℝ) / (Nat.totient r : ℝ)) *
        ∑ c ∈ Finset.Ioc 1 D_0,
          ((1 : ℝ) / (Nat.totient c : ℝ)) *
            ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter
                DirichletCharacter.IsPrimitive,
              ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
                ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)‖) ≤
    4 * (D_0 : ℝ) * (1 + Real.log (K : ℝ)) ^ (5 : ℕ) *
      ((K : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K : ℝ) / (1 + Real.log (z : ℝ)) ^ (35 : ℝ)) := by
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_pos_r : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
  let L_K : ℝ := 1 + Real.log (K : ℝ)
  let L_z : ℝ := 1 + Real.log (z : ℝ)
  have hLz_pos : 0 < L_z := by
    dsimp [L_z]; have := Real.log_pos (by exact_mod_cast (by omega : 1 < z) : (1 : ℝ) < (z : ℝ)); linarith
  have hLK_ge1 : 1 ≤ L_K := by
    dsimp [L_K]; have := Real.log_pos (by exact_mod_cast hK2 : (1 : ℝ) < (K : ℝ)); linarith
  -- Bound `∑_{b ∈ Icc 1 K} 1 / b ≤ 1 + Real.log K = L_K` via `Real.log` comparison (or `mertens` / `log_le_sub_one`)!
  have hharm : (∑ b ∈ Finset.Icc 1 K, (1 : ℝ) / (b : ℝ)) ≤ L_K := by
    dsimp [L_K]
    have hstep : ∀ M : ℕ, 1 ≤ M → (∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / (b : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
      intro M hM1; induction M with
      | zero => omega
      | succ m ih =>
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · simp
          · have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
            rw [hins, Finset.sum_insert hnot]
            have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
            -- `1 / (m + 1) ≤ Real.log (m + 1) - Real.log m` since `Real.log (m / (m + 1)) ≤ m / (m + 1) - 1 = - 1 / (m + 1)`!
            have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
              have hpos_div : 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
              have h1 := Real.log_le_sub_one_of_pos hpos_div
              rw [Real.log_div (ne_of_gt hm_r) (by positivity)] at h1
              have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
                push_cast; field_simp; ring
              linarith only [h1, hsub]
            have hih := ih hm_pos
            linarith only [hih, hlog_step]
    exact hstep K (by omega)
  -- Pointwise bound on `r.primeFactors.card ≤ 2 * L_K` for `1 ≤ r ≤ Q ≤ K`
  have hpf_le : ∀ r ∈ Finset.Icc 1 Q, (r.primeFactors.card : ℝ) ≤ 2 * L_K := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrQ⟩
    have h2pow : 2 ^ r.primeFactors.card ≤ r := by
      calc 2 ^ r.primeFactors.card
          = ∏ _p ∈ r.primeFactors, 2 := (Finset.prod_const 2).symm
        _ ≤ ∏ p ∈ r.primeFactors, p := Finset.prod_le_prod' fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
        _ ≤ r := Nat.le_of_dvd hr1 (Nat.prod_primeFactors_dvd r)
    have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
      have he : Real.exp 1 < (2 : ℝ) ^ 2 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hl := Real.log_lt_log (Real.exp_pos 1) he
      rw [Real.log_exp, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
    have hlr : Real.log ((2 : ℝ) ^ r.primeFactors.card) ≤ Real.log (K : ℝ) :=
      Real.log_le_log (pow_pos (by norm_num) _) (by exact_mod_cast le_trans h2pow (le_trans hrQ hQK))
    rw [Real.log_pow] at hlr
    dsimp [L_K]; nlinarith only [hlr, hlog2_half, Nat.cast_nonneg (α := ℝ) r.primeFactors.card]
  -- Pointwise `maxChebyshevThetaAPError` bound for `c ∈ Ioc 1 D_0` and `k ∈ Icc z K`!
  have htheta_err : ∀ c ∈ Finset.Ioc 1 D_0, ∀ k ∈ Finset.Icc z K,
      maxChebyshevThetaAPError (k : ℝ) c ≤ C_BV * (k : ℝ) / L_z ^ (35 : ℝ) := by
    intro c hc k hk
    rcases Finset.mem_Ioc.mp hc with ⟨hc1, hcD0⟩
    rcases Finset.mem_Icc.mp hk with ⟨hkz, hkK⟩
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans hz2 hkz
    have hc_mem : c ∈ Finset.Icc 1 (Nat.floor ((k : ℝ) ^ (1 / 2 : ℝ) / (1 + Real.log (k : ℝ)) ^ B_BV)) := by
      refine Finset.mem_Icc.mpr ⟨by omega, le_trans hcD0 (le_trans hD0_fit (Nat.floor_mono ?_))⟩
      refine div_le_div₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hkz) (by norm_num))
        (Real.rpow_pos_of_pos (by have := Real.log_pos (lt_of_lt_of_le one_lt_two hk2); linarith) _)
        (Real.rpow_le_rpow (by have := Real.log_pos (lt_of_lt_of_le one_lt_two hk2); linarith)
          (add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hkK))) hB_nn)
    have hsingle : maxChebyshevThetaAPError (k : ℝ) c ≤
        ∑ q ∈ Finset.Icc 1 (Nat.floor ((k : ℝ) ^ (1 / 2 : ℝ) / (1 + Real.log (k : ℝ)) ^ B_BV)),
          maxChebyshevThetaAPError (k : ℝ) q :=
      Finset.single_le_sum (fun q _ => maxChebyshevThetaAPError_nonneg (k : ℝ) q) hc_mem
    refine le_trans hsingle (le_trans (hBV35 (k : ℝ) hk2) ?_)
    refine div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hLz_pos _) ?_
    exact Real.rpow_le_rpow (le_of_lt hLz_pos)
      (add_le_add le_rfl (Real.log_le_log hz_pos_r (by exact_mod_cast hkz))) (by norm_num)
  -- Bound for each `(r, c, ξ)` by pulling `b` (`1 ≤ b ≤ K / z`) outside!
  have hper_rcξ : ∀ r ∈ Finset.Icc 1 Q, ∀ c ∈ Finset.Ioc 1 D_0,
      ∀ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
        ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
          ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)‖ ≤
        2 * L_K * ((K : ℝ) / (z : ℝ)) +
          2 * (Nat.totient c : ℝ) * C_BV * L_K * (K : ℝ) / L_z ^ (35 : ℝ) := by
    intro r hr c hc ξ hξ
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hc1 : 1 < c := (Finset.mem_Ioc.mp hc).1
    haveI : NeZero c := ⟨by omega⟩
    have hprim : ξ.IsPrimitive := (Finset.mem_filter.mp hξ).2
    have hξ_ne1 : ξ ≠ 1 := by
      intro h1
      have hcond := (DirichletCharacter.eq_one_iff_conductor_eq_one (by omega)).mp h1
      have hp := (DirichletCharacter.isPrimitive_def ξ).mp hprim
      omega
    have hξ_le1 : ∀ w : ZMod c, ‖ξ w‖ ≤ 1 := by
      intro w; have hns := dirichletCharacter_normSq_apply ξ w
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hns]; split_ifs <;> simp
    -- Factor `n = a * b` with `b ∈ BSet := (Finset.Icc 1 (K / z)).filter (fun b => isUpperSemiprime y b ∧ Coprime b r)`
    -- and `a ∈ (Finset.Ioc z (min (y - 1) (K / b))).filter (fun a => Prime a ∧ Coprime a r)`!
    let BSet := (Finset.Icc 1 (K / z)).filter (fun b => isUpperSemiprime y b ∧ Nat.Coprime b r)
    have hpull_b :
        (∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
          ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)) =
        ∑ b ∈ BSet, ξ (b : ZMod c) *
          (∑ a ∈ (Finset.Ioc z (min (y - 1) (K / b))).filter (fun a => Nat.Prime a ∧ Nat.Coprime a r),
            ξ (a : ZMod c)) := by
      let LSet := (Finset.Icc 1 K).filter (fun n => isChenTriple z y n ∧ Nat.Coprime n r)
      have hL :
          (∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
            ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)) = ∑ n ∈ LSet, ξ (n : ZMod c) := by
        have hLeq : LSet = ((Finset.Icc 1 K).filter (fun n => Nat.Coprime n r)).filter (isChenTriple z y) := by
          ext n; simp only [LSet, Finset.mem_filter]; tauto
        have hsum_f := Finset.sum_filter
          (s := (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r))
          (p := isChenTriple z y) (f := fun n : ℕ => ξ (n : ZMod c))
        rw [hLeq, hsum_f]
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold f_chen; split_ifs <;> simp
      let RSet := BSet.sigma (fun b => (Finset.Ioc z (min (y - 1) (K / b))).filter (fun a => Nat.Prime a ∧ Nat.Coprime a r))
      have hR :
          (∑ b ∈ BSet, ξ (b : ZMod c) *
            (∑ a ∈ (Finset.Ioc z (min (y - 1) (K / b))).filter (fun a => Nat.Prime a ∧ Nat.Coprime a r),
              ξ (a : ZMod c))) =
          ∑ ba ∈ RSet, ξ ((ba.2 * ba.1 : ℕ) : ZMod c) := by
        dsimp [RSet]; rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Nat.cast_mul, map_mul, mul_comm]
      rw [hL, hR]; symm
      refine Finset.sum_bij (fun ba _ => ba.2 * ba.1)
        (fun ba hba => ?_)
        (fun ba₁ h1 ba₂ h2 heq => ?_)
        (fun n hn => ?_)
        (fun _ _ => rfl)
      · rcases ba with ⟨b, a⟩
        dsimp only at hba ⊢
        rcases Finset.mem_sigma.mp hba with ⟨hb_f, ha_f⟩
        rcases Finset.mem_filter.mp hb_f with ⟨hb_icc, hb_sp, hb_cp⟩
        rcases Finset.mem_filter.mp ha_f with ⟨ha_ioc, ha_pr, ha_cp⟩
        rcases Finset.mem_Ioc.mp ha_ioc with ⟨hza, ha_min⟩
        have hy1 : 1 ≤ y := by omega
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb_icc).1
        have hab_K : a * b ≤ K := (Nat.le_div_iff_mul_le hb1).mp (le_trans ha_min (Nat.min_le_right _ _))
        have hay_m1 : a ≤ y - 1 := le_trans ha_min (Nat.min_le_left _ _)
        have hay : a < y := by omega
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha_pr.pos hb1, hab_K⟩,
           (isChenTriple_bilinear_decomp_and_coprime.1 (a * b)).mpr ⟨a, b, ⟨hza, hay, ha_pr⟩, hb_sp, rfl⟩,
           Nat.Coprime.mul_left ha_cp hb_cp⟩
      · rcases ba₁ with ⟨b₁, a₁⟩
        rcases ba₂ with ⟨b₂, a₂⟩
        dsimp only at h1 h2 heq ⊢
        have hy1 : 1 ≤ y := by omega
        rcases Finset.mem_sigma.mp h1 with ⟨hb1_f, ha1_f⟩
        rcases Finset.mem_sigma.mp h2 with ⟨hb2_f, ha2_f⟩
        rcases Finset.mem_filter.mp hb1_f with ⟨_, hb1_sp, _⟩
        rcases Finset.mem_filter.mp hb2_f with ⟨_, hb2_sp, _⟩
        rcases Finset.mem_filter.mp ha1_f with ⟨ha1_ioc, ha1_pr, _⟩
        rcases Finset.mem_filter.mp ha2_f with ⟨ha2_ioc, ha2_pr, _⟩
        have ha1_le : a₁ ≤ y - 1 := le_trans (Finset.mem_Ioc.mp ha1_ioc).2 (Nat.min_le_left _ _)
        have ha2_le : a₂ ≤ y - 1 := le_trans (Finset.mem_Ioc.mp ha2_ioc).2 (Nat.min_le_left _ _)
        have ha1y : a₁ < y := by omega
        have ha2y : a₂ < y := by omega
        rcases isChenTriple_bilinear_decomp_and_coprime.2.1
          ⟨(Finset.mem_Ioc.mp ha1_ioc).1, ha1y, ha1_pr⟩ hb1_sp
          ⟨(Finset.mem_Ioc.mp ha2_ioc).1, ha2y, ha2_pr⟩ hb2_sp heq with ⟨rfl, rfl⟩
        rfl
      · have hy1 : 1 ≤ y := by omega
        rcases Finset.mem_filter.mp hn with ⟨hn_icc, hchen, hcp_n⟩
        rcases (isChenTriple_bilinear_decomp_and_coprime.1 n).mp hchen with ⟨a, b, ⟨hza, hay, ha_pr⟩, hb_sp, rfl⟩
        rcases Nat.coprime_mul_iff_left.mp hcp_n with ⟨ha_cp, hb_cp⟩
        have hb1 : 1 ≤ b := by rcases hb_sp with ⟨q₂, q₃, h2, h3, _, _, rfl⟩; exact Nat.mul_pos h2.pos h3.pos
        have hb_Kz : b ≤ K / z := (Nat.le_div_iff_mul_le (by omega)).mpr
          (le_trans (Nat.mul_le_mul_left b (le_of_lt hza)) (by rw [Nat.mul_comm]; exact (Finset.mem_Icc.mp hn_icc).2))
        have ha_Kb : a ≤ K / b := (Nat.le_div_iff_mul_le hb1).mpr (Finset.mem_Icc.mp hn_icc).2
        have ha_ym1 : a ≤ y - 1 := by omega
        exact ⟨⟨b, a⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hb_Kz⟩, hb_sp, hb_cp⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hza, le_min ha_ym1 ha_Kb⟩, ha_pr, ha_cp⟩⟩, rfl⟩
    rw [hpull_b]
    calc ‖∑ b ∈ BSet, ξ (b : ZMod c) *
            (∑ a ∈ (Finset.Ioc z (min (y - 1) (K / b))).filter (fun a => Nat.Prime a ∧ Nat.Coprime a r),
              ξ (a : ZMod c))‖
        ≤ ∑ b ∈ BSet,
            ((r.primeFactors.card : ℝ) +
              2 * (Nat.totient c : ℝ) * (C_BV * ((K : ℝ) / (b : ℝ)) / L_z ^ (35 : ℝ))) := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b hb => ?_)
          rw [norm_mul]
          have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
          have hb_pos_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
          let M_b := min (y - 1) (K / b)
          have hMb_le_Kb : (M_b : ℝ) ≤ (K : ℝ) / (b : ℝ) := by
            have h1 : M_b ≤ K / b := Nat.min_le_right _ _
            have h2 : ((K / b : ℕ) : ℝ) ≤ (K : ℝ) / (b : ℝ) := by
              rw [le_div_iff₀ hb_pos_r]; exact_mod_cast Nat.div_mul_le_self K b
            exact le_trans (by exact_mod_cast h1) h2
          have hMb_le_K : M_b ≤ K := le_trans (Nat.min_le_right _ _) (Nat.div_le_self K b)
          have hsingle_b := chen_small_conductor_single_interval_le hc1 ξ hξ_ne1 hz2
            (by positivity : 0 ≤ C_BV * ((K : ℝ) / (b : ℝ)) / L_z ^ (35 : ℝ)) hr1
            (fun k hk => le_trans (htheta_err c hc k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, le_trans (Finset.mem_Icc.mp hk).2 hMb_le_K⟩))
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                (le_trans (by exact_mod_cast (Finset.mem_Icc.mp hk).2) hMb_le_Kb) (le_of_lt hC_pos))
                (le_of_lt (Real.rpow_pos_of_pos hLz_pos _))))
          calc ‖ξ (b : ZMod c)‖ * ‖∑ a ∈ (Finset.Ioc z M_b).filter (fun a => Nat.Prime a ∧ Nat.Coprime a r), ξ (a : ZMod c)‖
              ≤ 1 * _ := mul_le_mul (hξ_le1 _) hsingle_b (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ ≤ (2 * L_K) * ((K / z : ℕ) : ℝ) +
            (2 * (Nat.totient c : ℝ) * C_BV * (K : ℝ) / L_z ^ (35 : ℝ)) *
              (∑ b ∈ Finset.Icc 1 K, (1 : ℝ) / (b : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          refine add_le_add ?_ ?_
          · have hB_card : (BSet.card : ℝ) ≤ ((K / z : ℕ) : ℝ) := by
              have hsub_B : BSet ⊆ Finset.Icc 1 (K / z) := Finset.filter_subset _ _
              have h1 := Finset.card_le_card hsub_B
              rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
              exact_mod_cast h1
            calc (BSet.card : ℝ) * (r.primeFactors.card : ℝ)
                ≤ ((K / z : ℕ) : ℝ) * (2 * L_K) := mul_le_mul hB_card (hpf_le r hr) (Nat.cast_nonneg _) (by positivity)
              _ = (2 * L_K) * ((K / z : ℕ) : ℝ) := mul_comm _ _
          · have hB_sub : BSet ⊆ Finset.Icc 1 K := fun b hb =>
              Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1,
                le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2 (Nat.div_le_self K z)⟩
            calc (∑ b ∈ BSet, 2 * (Nat.totient c : ℝ) * (C_BV * ((K : ℝ) / (b : ℝ)) / L_z ^ (35 : ℝ)))
                ≤ ∑ b ∈ Finset.Icc 1 K, (2 * (Nat.totient c : ℝ) * C_BV * (K : ℝ) / L_z ^ (35 : ℝ)) * ((1 : ℝ) / (b : ℝ)) := by
                  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun _ _ _ => by positivity) ?_
                  exact Finset.sum_le_sum fun b _ => by ring_nf; exact le_rfl
              _ = (2 * (Nat.totient c : ℝ) * C_BV * (K : ℝ) / L_z ^ (35 : ℝ)) *
                    (∑ b ∈ Finset.Icc 1 K, (1 : ℝ) / (b : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * L_K * ((K : ℝ) / (z : ℝ)) +
            2 * (Nat.totient c : ℝ) * C_BV * L_K * (K : ℝ) / L_z ^ (35 : ℝ) := by
          have hKz : ((K / z : ℕ) : ℝ) ≤ (K : ℝ) / (z : ℝ) := by
            rw [le_div_iff₀ hz_pos_r]; exact_mod_cast Nat.div_mul_le_self K z
          have ha := mul_le_mul_of_nonneg_left hKz (show 0 ≤ 2 * L_K by positivity)
          have hb := mul_le_mul_of_nonneg_left hharm (show 0 ≤ 2 * (Nat.totient c : ℝ) * C_BV * (K : ℝ) / L_z ^ (35 : ℝ) by positivity)
          have hrew : (2 * (Nat.totient c : ℝ) * C_BV * (K : ℝ) / L_z ^ (35 : ℝ)) * L_K =
              2 * (Nat.totient c : ℝ) * C_BV * L_K * (K : ℝ) / L_z ^ (35 : ℝ) := by ring
          linarith only [ha, hb, hrew]
  -- Sum over `ξ` (`≤ φ(c)` primitive characters, cancelling `1 / φ(c)`!), `c ∈ Ioc 1 D_0` (`≤ D_0`), and `r ∈ Icc 1 Q` (`∑ 1/φ(r) ≤ L_K^3`)!
  have hper_r : ∀ r ∈ Finset.Icc 1 Q,
      (∑ c ∈ Finset.Ioc 1 D_0,
        ((1 : ℝ) / (Nat.totient c : ℝ)) *
          ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
            ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
              ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)‖) ≤
      2 * (D_0 : ℝ) * L_K * ((K : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K : ℝ) / L_z ^ (35 : ℝ)) := by
    intro r hr
    calc (∑ c ∈ Finset.Ioc 1 D_0,
            ((1 : ℝ) / (Nat.totient c : ℝ)) *
              ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
                ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
                  ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)‖)
        ≤ ∑ c ∈ Finset.Ioc 1 D_0,
            (2 * L_K * ((K : ℝ) / (z : ℝ)) +
              2 * (D_0 : ℝ) * C_BV * L_K * (K : ℝ) / L_z ^ (35 : ℝ)) := by
          refine Finset.sum_le_sum fun c hc => ?_
          rcases Finset.mem_Ioc.mp hc with ⟨hc1, hcD0⟩
          haveI : NeZero c := ⟨by omega⟩
          have htot_pos : (0 : ℝ) < (Nat.totient c : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
          have hcard_prim :
              (((Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive).card : ℝ) ≤
                (Nat.totient c : ℝ) := by
            have h1 : Fintype.card (DirichletCharacter ℂ c) = Nat.totient c := by
              rw [← Nat.card_eq_fintype_card]
              exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ c
            have h2 : ((Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive).card ≤
                Nat.totient c := by rw [← h1, ← Finset.card_univ]; exact Finset.card_filter_le _ _
            exact_mod_cast h2
          have htot_le_D0 : (Nat.totient c : ℝ) ≤ (D_0 : ℝ) :=
            le_trans (by exact_mod_cast Nat.totient_le c : (Nat.totient c : ℝ) ≤ (c : ℝ)) (by exact_mod_cast hcD0)
          calc ((1 : ℝ) / (Nat.totient c : ℝ)) *
                ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
                  ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
                    ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)‖
              ≤ ((1 : ℝ) / (Nat.totient c : ℝ)) *
                  ((Nat.totient c : ℝ) *
                    (2 * L_K * ((K : ℝ) / (z : ℝ)) +
                      2 * (Nat.totient c : ℝ) * C_BV * L_K * (K : ℝ) / L_z ^ (35 : ℝ))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                calc (∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive, _)
                    ≤ ∑ _ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
                        (2 * L_K * ((K : ℝ) / (z : ℝ)) +
                          2 * (Nat.totient c : ℝ) * C_BV * L_K * (K : ℝ) / L_z ^ (35 : ℝ)) :=
                      Finset.sum_le_sum fun ξ hξ => hper_rcξ r hr c hc ξ hξ
                  _ ≤ (Nat.totient c : ℝ) * _ := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                      exact mul_le_mul_of_nonneg_right hcard_prim (by positivity)
            _ = 2 * L_K * ((K : ℝ) / (z : ℝ)) +
                  2 * (Nat.totient c : ℝ) * C_BV * L_K * (K : ℝ) / L_z ^ (35 : ℝ) := by
                have : (Nat.totient c : ℝ) ≠ 0 := ne_of_gt htot_pos; field_simp
            _ ≤ 2 * L_K * ((K : ℝ) / (z : ℝ)) +
                  2 * (D_0 : ℝ) * C_BV * L_K * (K : ℝ) / L_z ^ (35 : ℝ) := by
                refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (le_of_lt (Real.rpow_pos_of_pos hLz_pos _)))
                have : 0 ≤ 2 * C_BV * L_K * (K : ℝ) := by positivity
                nlinarith only [htot_le_D0, this]
      _ ≤ 2 * (D_0 : ℝ) * L_K * ((K : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K : ℝ) / L_z ^ (35 : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
          have hcard : ((D_0 - 1 : ℕ) : ℝ) ≤ (D_0 : ℝ) := by exact_mod_cast Nat.sub_le D_0 1
          calc ((D_0 - 1 : ℕ) : ℝ) * (2 * L_K * ((K : ℝ) / (z : ℝ)) + 2 * (D_0 : ℝ) * C_BV * L_K * (K : ℝ) / L_z ^ (35 : ℝ))
              ≤ (D_0 : ℝ) * (2 * L_K * ((K : ℝ) / (z : ℝ)) + 2 * (D_0 : ℝ) * C_BV * L_K * (K : ℝ) / L_z ^ (35 : ℝ)) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = 2 * (D_0 : ℝ) * L_K * ((K : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K : ℝ) / L_z ^ (35 : ℝ)) := by ring
  have htot_Q : (∑ r ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient r : ℝ)) ≤ L_K ^ (3 : ℕ) := by
    refine le_trans (sum_one_div_totient_le_cube_log hQ1) ?_
    exact pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hQ1 : (1 : ℝ) ≤ (Q : ℝ)); linarith)
      (add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr hQ1) (by exact_mod_cast hQK))) 3
  calc (∑ r ∈ Finset.Icc 1 Q,
          ((1 : ℝ) / (Nat.totient r : ℝ)) *
            ∑ c ∈ Finset.Ioc 1 D_0,
              ((1 : ℝ) / (Nat.totient c : ℝ)) *
                ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
                  ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
                    ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)‖)
      ≤ ∑ r ∈ Finset.Icc 1 Q,
          ((1 : ℝ) / (Nat.totient r : ℝ)) *
            (2 * (D_0 : ℝ) * L_K * ((K : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K : ℝ) / L_z ^ (35 : ℝ))) :=
        Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hper_r r hr) (by positivity)
    _ ≤ L_K ^ (3 : ℕ) *
          (2 * (D_0 : ℝ) * L_K * ((K : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K : ℝ) / L_z ^ (35 : ℝ))) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right htot_Q (by positivity)
    _ ≤ 4 * (D_0 : ℝ) * L_K ^ (5 : ℕ) *
          ((K : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K : ℝ) / L_z ^ (35 : ℝ)) := by
        have h45 : L_K ^ (4 : ℕ) ≤ L_K ^ (5 : ℕ) := pow_le_pow_right₀ hLK_ge1 (by omega)
        have hpos : 0 ≤ (D_0 : ℝ) * ((K : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K : ℝ) / L_z ^ (35 : ℝ)) := by positivity
        have heq : L_K ^ (3 : ℕ) * (2 * (D_0 : ℝ) * L_K * ((K : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K : ℝ) / L_z ^ (35 : ℝ))) =
            2 * L_K ^ (4 : ℕ) * ((D_0 : ℝ) * ((K : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K : ℝ) / L_z ^ (35 : ℝ))) := by ring
        have hrhs : 4 * (D_0 : ℝ) * L_K ^ (5 : ℕ) * ((K : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K : ℝ) / L_z ^ (35 : ℝ)) =
            4 * L_K ^ (5 : ℕ) * ((D_0 : ℝ) * ((K : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K : ℝ) / L_z ^ (35 : ℝ))) := by ring
        nlinarith only [h45, hpos, heq, hrhs, show 0 ≤ L_K ^ (4 : ℕ) by positivity]

/-- Combined primitive-conductor sum bound across all moduli `q ∈ Finset.Icc 1 Q` (`Q ≤ K`):
reindexing `(q, c)` into `(r = q / c, c)` via `nat_totient_supermultiplicative` and splitting at `D_0`
combines `chen_small_conductor_bv_sum_le` (`1 < c ≤ D_0`) with `chen_large_conductor_bilinear_le`
(`D_0 < c ≤ Q / r`). -/
lemma chen_conductor_divisor_sum_le
    {z y K Q D_0 : ℕ} {B_BV C_BV : ℝ}
    (hK2 : 2 ≤ K) (hz2 : 2 ≤ z) (hzy : z < y) (hyK : y ≤ K)
    (hQ1 : 1 ≤ Q) (hQK : Q ≤ K) (hD0_1 : 1 ≤ D_0)
    (hB_nn : 0 ≤ B_BV) (hC_pos : 0 < C_BV)
    (hBV35 : ∀ Y : ℝ, 2 ≤ Y →
      (∑ q ∈ Finset.Icc 1 (Nat.floor (Y ^ (1 / 2 : ℝ) / (1 + Real.log Y) ^ B_BV)),
        maxChebyshevThetaAPError Y q) ≤ C_BV * Y / (1 + Real.log Y) ^ (35 : ℝ))
    (hD0_fit : D_0 ≤ Nat.floor ((z : ℝ) ^ (1 / 2 : ℝ) / (1 + Real.log (K : ℝ)) ^ B_BV)) :
    (∑ q ∈ Finset.Icc 1 Q,
      ((1 : ℝ) / (Nat.totient q : ℝ)) *
        ∑ c ∈ q.divisors.filter (fun c => 1 < c),
          ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
            ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n (q / c)),
              ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)‖) ≤
    4 * (D_0 : ℝ) * (1 + Real.log (K : ℝ)) ^ (5 : ℕ) *
      ((K : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K : ℝ) / (1 + Real.log (z : ℝ)) ^ (35 : ℝ)) +
    6000 * (1 + Real.log (K : ℝ)) ^ (6 : ℕ) *
      ((K : ℝ) / (D_0 : ℝ) + (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
        (Q : ℝ) * Real.sqrt (K : ℝ)) := by
  let L_K : ℝ := 1 + Real.log (K : ℝ)
  let charInner : ℕ → ℕ → ℝ := fun r c =>
    ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
      ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
        ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)‖
  have hchar_nn : ∀ r c : ℕ, 0 ≤ charInner r c := fun r c =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hreindex :
      (∑ q ∈ Finset.Icc 1 Q,
        ((1 : ℝ) / (Nat.totient q : ℝ)) *
          ∑ c ∈ q.divisors.filter (fun c => 1 < c), charInner (q / c) c) ≤
      ∑ r ∈ Finset.Icc 1 Q,
        ((1 : ℝ) / (Nat.totient r : ℝ)) *
          ∑ c ∈ Finset.Ioc 1 (Q / r), ((1 : ℝ) / (Nat.totient c : ℝ)) * charInner r c := by
    let LSig := (Finset.Icc 1 Q).sigma (fun q => q.divisors.filter (fun c => 1 < c))
    let RSig := (Finset.Icc 1 Q).sigma (fun r => Finset.Ioc 1 (Q / r))
    have hL :
        (∑ q ∈ Finset.Icc 1 Q,
          ((1 : ℝ) / (Nat.totient q : ℝ)) *
            ∑ c ∈ q.divisors.filter (fun c => 1 < c), charInner (q / c) c) =
        ∑ qc ∈ LSig, ((1 : ℝ) / (Nat.totient qc.1 : ℝ)) * charInner (qc.1 / qc.2) qc.2 := by
      dsimp [LSig]; rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun q _ => Finset.mul_sum _ _ _
    have hR :
        (∑ r ∈ Finset.Icc 1 Q,
          ((1 : ℝ) / (Nat.totient r : ℝ)) *
            ∑ c ∈ Finset.Ioc 1 (Q / r), ((1 : ℝ) / (Nat.totient c : ℝ)) * charInner r c) =
        ∑ rc ∈ RSig,
          ((1 : ℝ) / (Nat.totient rc.1 : ℝ)) * (((1 : ℝ) / (Nat.totient rc.2 : ℝ)) * charInner rc.1 rc.2) := by
      dsimp [RSig]; rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
    have hbij_eq :
        (∑ rc ∈ RSig,
          ((1 : ℝ) / (Nat.totient (rc.1 * rc.2) : ℝ)) * charInner rc.1 rc.2) =
        ∑ qc ∈ LSig, ((1 : ℝ) / (Nat.totient qc.1 : ℝ)) * charInner (qc.1 / qc.2) qc.2 := by
      refine Finset.sum_bij (fun rc _ => ⟨rc.1 * rc.2, rc.2⟩)
        (fun rc hrc => ?_)
        (fun rc₁ h1 rc₂ h2 heq => ?_)
        (fun qc hqc => ?_)
        (fun rc hrc => ?_)
      · rcases rc with ⟨r, c⟩
        rcases Finset.mem_sigma.mp hrc with ⟨hr_icc, hc_ioc⟩
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr_icc).1
        have hc1 : 1 < c := (Finset.mem_Ioc.mp hc_ioc).1
        have hc_Qr : c ≤ Q / r := (Finset.mem_Ioc.mp hc_ioc).2
        have hc_pos : 0 < c := lt_trans zero_lt_one hc1
        have hrc_pos : 1 ≤ r * c := Nat.mul_pos hr1 hc_pos
        have hrc_Q : r * c ≤ Q := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hr1).mp hc_Qr
        have h1_mem : r * c ∈ Finset.Icc 1 Q := Finset.mem_Icc.mpr ⟨hrc_pos, hrc_Q⟩
        have h2_mem : c ∈ (r * c).divisors.filter (fun c => 1 < c) :=
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨r, Nat.mul_comm r c⟩, Nat.ne_of_gt hrc_pos⟩, hc1⟩
        exact Finset.mem_sigma.mpr ⟨h1_mem, h2_mem⟩
      · rcases rc₁ with ⟨r₁, c₁⟩; rcases rc₂ with ⟨r₂, c₂⟩
        have hc_eq : c₁ = c₂ := congrArg Sigma.snd heq
        subst hc_eq
        have hc1 : 1 < c₁ := (Finset.mem_Ioc.mp (Finset.mem_sigma.mp h1).2).1
        have hr_eq : r₁ = r₂ := Nat.eq_of_mul_eq_mul_right (lt_trans zero_lt_one hc1) (congrArg Sigma.fst heq)
        subst hr_eq; rfl
      · rcases qc with ⟨q, c⟩
        rcases Finset.mem_sigma.mp hqc with ⟨hq_icc, hc_f⟩
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq_icc).1
        have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq_icc).2
        have hc_div : c ∈ q.divisors := (Finset.mem_filter.mp hc_f).1
        have hc1 : 1 < c := (Finset.mem_filter.mp hc_f).2
        have hcq : c ∣ q := (Nat.mem_divisors.mp hc_div).1
        let r := q / c
        have hrc_eq : r * c = q := Nat.div_mul_cancel hcq
        have hr1 : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hq1 hcq) (lt_trans zero_lt_one hc1)
        have hrQ : r ≤ Q := le_trans (Nat.div_le_self q c) hqQ
        have hc_Qr : c ≤ Q / r := (Nat.le_div_iff_mul_le hr1).mpr (by rw [Nat.mul_comm, hrc_eq]; exact hqQ)
        refine ⟨⟨r, c⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrQ⟩, Finset.mem_Ioc.mpr ⟨hc1, hc_Qr⟩⟩, ?_⟩
        dsimp only; rw [hrc_eq]
      · rcases rc with ⟨r, c⟩
        have hc1 : 1 < c := (Finset.mem_Ioc.mp (Finset.mem_sigma.mp hrc).2).1
        dsimp only
        rw [Nat.mul_div_left r (lt_trans zero_lt_one hc1)]
    rw [hL, ← hbij_eq, hR]
    refine Finset.sum_le_sum fun rc hrc => ?_
    rcases rc with ⟨r, c⟩; dsimp only at hrc ⊢
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hrc).1).1
    have hc1 : 1 ≤ c := le_of_lt (Finset.mem_Ioc.mp (Finset.mem_sigma.mp hrc).2).1
    have hsup := nat_totient_supermultiplicative hr1 hc1
    have htr_pos : (0 : ℝ) < (Nat.totient r : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
    have htc_pos : (0 : ℝ) < (Nat.totient c : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hc1)
    rw [← mul_assoc, one_div_mul_one_div]
    refine mul_le_mul_of_nonneg_right ?_ (hchar_nn r c)
    exact one_div_le_one_div_of_le (mul_pos htr_pos htc_pos) (by exact_mod_cast hsup)
  have hsplit_c :
      (∑ r ∈ Finset.Icc 1 Q,
        ((1 : ℝ) / (Nat.totient r : ℝ)) *
          ∑ c ∈ Finset.Ioc 1 (Q / r), ((1 : ℝ) / (Nat.totient c : ℝ)) * charInner r c) ≤
      (∑ r ∈ Finset.Icc 1 Q,
        ((1 : ℝ) / (Nat.totient r : ℝ)) *
          ∑ c ∈ Finset.Ioc 1 D_0, ((1 : ℝ) / (Nat.totient c : ℝ)) * charInner r c) +
      (∑ r ∈ Finset.Icc 1 Q,
        ((1 : ℝ) / (Nat.totient r : ℝ)) *
          ∑ c ∈ Finset.Ioc D_0 (Q / r), ((1 : ℝ) / (Nat.totient c : ℝ)) * charInner r c) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : Finset.Ioc 1 (Q / r) ⊆ Finset.Ioc 1 D_0 ∪ Finset.Ioc D_0 (Q / r) := by
      intro c hc; simp only [Finset.mem_union, Finset.mem_Ioc] at hc ⊢
      by_cases hle : c ≤ D_0; exact Or.inl ⟨hc.1, hle⟩; exact Or.inr ⟨by omega, hc.2⟩
    have hdisj : Disjoint (Finset.Ioc 1 D_0) (Finset.Ioc D_0 (Q / r)) := by
      rw [Finset.disjoint_left]; intro c h1 h2
      have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (by positivity) (hchar_nn _ _)
  have hsmall := chen_small_conductor_bv_sum_le hK2 hz2 hzy hyK hQ1 hQK hB_nn hC_pos hBV35 hD0_fit
  have htot_Q : (∑ r ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient r : ℝ)) ≤ L_K ^ (3 : ℕ) := by
    refine le_trans (sum_one_div_totient_le_cube_log hQ1) ?_
    exact pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hQ1 : (1 : ℝ) ≤ (Q : ℝ)); linarith)
      (add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr hQ1) (by exact_mod_cast hQK))) 3
  have hlarge :
      (∑ r ∈ Finset.Icc 1 Q,
        ((1 : ℝ) / (Nat.totient r : ℝ)) *
          ∑ c ∈ Finset.Ioc D_0 (Q / r), ((1 : ℝ) / (Nat.totient c : ℝ)) * charInner r c) ≤
      6000 * L_K ^ (6 : ℕ) *
        ((K : ℝ) / (D_0 : ℝ) + (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
          (Q : ℝ) * Real.sqrt (K : ℝ)) := by
    have hper_r : ∀ r ∈ Finset.Icc 1 Q,
        (∑ c ∈ Finset.Ioc D_0 (Q / r), ((1 : ℝ) / (Nat.totient c : ℝ)) * charInner r c) ≤
        6000 * L_K ^ (3 : ℕ) *
          ((K : ℝ) / (D_0 : ℝ) + (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
            (Q : ℝ) * Real.sqrt (K : ℝ)) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      refine le_trans (chen_large_conductor_bilinear_le hK2 (by omega) hzy hyK hD0_1 hQ1 hQK hr1) ?_
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))) (by positivity)
      exact div_le_self (Nat.cast_nonneg Q) (by exact_mod_cast hr1)
    calc (∑ r ∈ Finset.Icc 1 Q,
            ((1 : ℝ) / (Nat.totient r : ℝ)) *
              ∑ c ∈ Finset.Ioc D_0 (Q / r), ((1 : ℝ) / (Nat.totient c : ℝ)) * charInner r c)
        ≤ ∑ r ∈ Finset.Icc 1 Q,
            ((1 : ℝ) / (Nat.totient r : ℝ)) *
              (6000 * L_K ^ (3 : ℕ) *
                ((K : ℝ) / (D_0 : ℝ) + (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
                  (Q : ℝ) * Real.sqrt (K : ℝ))) :=
          Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hper_r r hr) (by positivity)
      _ ≤ L_K ^ (3 : ℕ) *
            (6000 * L_K ^ (3 : ℕ) *
              ((K : ℝ) / (D_0 : ℝ) + (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
                (Q : ℝ) * Real.sqrt (K : ℝ))) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right htot_Q (by positivity)
      _ = 6000 * L_K ^ (6 : ℕ) *
            ((K : ℝ) / (D_0 : ℝ) + (K : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
              (Q : ℝ) * Real.sqrt (K : ℝ)) := by ring
  exact le_trans hreindex (le_trans hsplit_c (add_le_add hsmall hlarge))

/-- **Master Switched-Sieve Bilinear Progression Upper Bound (`chen_switched_sieve_progression_upper_bound`)**:
Majorizes the prime indicator `1_{Prime (W * m + (W - 1))}` across `m ∈ Finset.Icc X (2 * X)` by the
degree-`3` Rosser upper sieve `rosserListSieveSum true 3 D 1 L_sw (W * m + (W - 1))`, switches via CRT
(`chen_crt_progression_delta_eq`) onto `n = W * m + W + 1 ∈ Ioc K₁ K₂` (`K₁ = W * X + W`,
`K₂ = 2 * W * X + W + 1`), strips non-coprime triples via `chen_bad_coprime_strip_sum_le`, and bounds
the arithmetic-progression discrepancies over `q = W * d ≤ W * D` directly from
`BombieriVinogradovTheorem` (`θ = 1 / 2`) via `chen_conductor_divisor_sum_le`. -/
theorem chen_switched_sieve_progression_upper_bound
    {z z_sw y W X D D_0 : ℕ} {L_sw : List ℕ} {B_BV C_BV : ℝ}
    (hz2 : 2 ≤ z) (hzy : z < y)
    (hW2 : 2 ≤ W) (h2W : 2 ∣ W)
    (hW_pr : ∀ p : ℕ, Nat.Prime p → p ∣ W → p ≤ z)
    (hpw_L : L_sw.Pairwise (· > ·))
    (hpr_L : ∀ p ∈ L_sw, Nat.Prime p)
    (hcop_WL : ∀ p ∈ L_sw, Nat.Coprime W p)
    (hle_L : ∀ p ∈ L_sw, p ≤ z_sw)
    (hX1 : 1 ≤ X) (hzsw_WX : z_sw < W * X)
    (hD1 : 1 ≤ D) (hWD_K1 : W * D ≤ W * X + W) (hy_K1 : y ≤ W * X + W)
    (hD0_1 : 1 ≤ D_0) (hB_nn : 0 ≤ B_BV) (hC_pos : 0 < C_BV)
    (hBV35 : ∀ Y : ℝ, 2 ≤ Y →
      (∑ q ∈ Finset.Icc 1 (Nat.floor (Y ^ (1 / 2 : ℝ) / (1 + Real.log Y) ^ B_BV)),
        maxChebyshevThetaAPError Y q) ≤ C_BV * Y / (1 + Real.log Y) ^ (35 : ℝ))
    (hD0_fit : D_0 ≤ Nat.floor ((z : ℝ) ^ (1 / 2 : ℝ) / (1 + Real.log ((2 * W * X + W + 1 : ℕ) : ℝ)) ^ B_BV)) :
    let K₁ : ℕ := W * X + W
    let K₂ : ℕ := 2 * W * X + W + 1
    let L_K₂ : ℝ := 1 + Real.log (K₂ : ℝ)
    let L_z : ℝ := 1 + Real.log (z : ℝ)
    (∑ m ∈ Finset.Icc X (2 * X),
      f_chen z y (W * m + W + 1) *
        (if Nat.Prime (W * m + (W - 1)) then Real.log ((W * m + (W - 1) : ℕ) : ℝ) else 0)) ≤
    Real.log (K₂ : ℝ) *
      ((((1 : ℝ) / (Nat.totient W : ℝ)) * rosserListMainTerm true 3 D 1 L_sw) *
          (∑ n ∈ Finset.Ioc K₁ K₂, f_chen z y n) +
        ((1 : ℝ) / (Nat.totient W : ℝ)) *
          ((K₂ : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ) / (z : ℝ)) +
        8 * (D_0 : ℝ) * L_K₂ ^ (5 : ℕ) *
          ((K₂ : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K₂ : ℝ) / L_z ^ (35 : ℝ)) +
        12000 * L_K₂ ^ (6 : ℕ) *
          ((K₂ : ℝ) / (D_0 : ℝ) + (K₂ : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
            ((W * D : ℕ) : ℝ) * Real.sqrt (K₂ : ℝ))) := by
  intro K₁ K₂ L_K₂ L_z
  have hK1_ge2 : 2 ≤ K₁ := by dsimp [K₁]; nlinarith
  have hK1_le_K2 : K₁ ≤ K₂ := by dsimp [K₁, K₂]; nlinarith
  have hK2_ge2 : 2 ≤ K₂ := le_trans hK1_ge2 hK1_le_K2
  have hLK2_nn : 0 ≤ Real.log (K₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K₂))
  have hf_nn : ∀ n : ℕ, 0 ≤ f_chen z y n := fun n => by unfold f_chen; split_ifs <;> norm_num
  have hpt_sieve : ∀ m ∈ Finset.Icc X (2 * X),
      f_chen z y (W * m + W + 1) *
          (if Nat.Prime (W * m + (W - 1)) then Real.log ((W * m + (W - 1) : ℕ) : ℝ) else 0) ≤
        Real.log (K₂ : ℝ) *
          (f_chen z y (W * m + W + 1) * rosserListSieveSum true 3 D 1 L_sw (W * m + (W - 1))) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm_lo, hm_hi⟩
    let p_m := W * m + (W - 1)
    have hpm_le_K2 : p_m ≤ K₂ := by
      dsimp [p_m, K₂]
      have : W * m ≤ W * (2 * X) := Nat.mul_le_mul_left W hm_hi
      have : W * (2 * X) = 2 * W * X := by ring
      omega
    have hhi_sieve := (rosserListSieveSum_lower_and_upper_bounds 3 D L_sw 1 p_m).2
    have hsieve_nn : 0 ≤ rosserListSieveSum true 3 D 1 L_sw p_m := by
      refine le_trans ?_ hhi_sieve; split_ifs <;> norm_num
    rw [← mul_assoc, mul_comm (Real.log (K₂ : ℝ)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hf_nn _)
    split_ifs with hpr
    · have hall : ∀ p ∈ L_sw, ¬ (p ∣ p_m) := by
        intro p hp hdvd
        have hp_le : p ≤ z_sw := hle_L p hp
        have hWX_le : W * X ≤ p_m := by
          dsimp [p_m]; exact le_trans (Nat.mul_le_mul_left W hm_lo) (Nat.le_add_right _ _)
        have hlt_pm : p < p_m := lt_of_le_of_lt hp_le (lt_of_lt_of_le hzsw_WX hWX_le)
        have heq := (Nat.prime_dvd_prime_iff_eq (hpr_L p hp) hpr).mp hdvd
        omega
      rw [if_pos hall] at hhi_sieve
      have hlog_le : Real.log (p_m : ℝ) ≤ Real.log (K₂ : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hpr.pos) (by exact_mod_cast hpm_le_K2)
      calc Real.log (p_m : ℝ) = Real.log (p_m : ℝ) * 1 := (mul_one _).symm
        _ ≤ Real.log (K₂ : ℝ) * rosserListSieveSum true 3 D 1 L_sw p_m :=
            mul_le_mul hlog_le hhi_sieve zero_le_one hLK2_nn
    · exact mul_nonneg hLK2_nn hsieve_nn
  have hstep_log :
      (∑ m ∈ Finset.Icc X (2 * X),
        f_chen z y (W * m + W + 1) *
          (if Nat.Prime (W * m + (W - 1)) then Real.log ((W * m + (W - 1) : ℕ) : ℝ) else 0)) ≤
      Real.log (K₂ : ℝ) *
        (∑ m ∈ Finset.Icc X (2 * X),
          f_chen z y (W * m + W + 1) * rosserListSieveSum true 3 D 1 L_sw (W * m + (W - 1))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpt_sieve
  refine le_trans hstep_log (mul_le_mul_of_nonneg_left ?_ hLK2_nn)
  let Ts := rosserSublists true 3 D 1 L_sw
  have hpos_L : ∀ p ∈ L_sw, 1 ≤ p := fun p hp => (hpr_L p hp).one_le
  have hsub_pairwise : ∀ {M₁ M₂ : List ℕ}, M₁.Sublist M₂ → M₂.Pairwise (· > ·) → M₁.Pairwise (· > ·) := by
    intro M₁ M₂ hsub; induction hsub with
    | slnil => intro _; exact List.Pairwise.nil
    | @cons a l₁ l₂ _ ih => intro hpw; exact ih (List.pairwise_cons.mp hpw).2
    | @cons₂ a l₁ l₂ hsub ih =>
        intro hpw; rcases List.pairwise_cons.mp hpw with ⟨ha, hpw₂⟩
        exact List.pairwise_cons.mpr ⟨fun x hx => ha x (hsub.subset hx), ih hpw₂⟩
  have hnot_dvd_lt : ∀ (p : ℕ), Nat.Prime p → ∀ (M : List ℕ),
      (∀ r ∈ M, r < p ∧ Nat.Prime r) → ¬ (p ∣ M.prod) := by
    intro p hp M; induction M with
    | nil => intro _ hd; simp only [List.prod_nil] at hd; exact not_lt_of_ge (Nat.le_of_dvd one_pos hd) hp.one_lt
    | cons r rs ihr =>
        intro hall hd; rcases hall r List.mem_cons_self with ⟨hr_lt, hr_pr⟩
        simp only [List.prod_cons] at hd
        rcases hp.dvd_mul.mp hd with hpr | hprs
        · exact not_lt_of_ge (Nat.le_of_dvd hr_pr.pos hpr) hr_lt
        · exact ihr (fun x hx => hall x (List.mem_cons_of_mem r hx)) hprs
  have htuple_props : ∀ {T : List ℕ}, T.Sublist L_sw →
      1 ≤ T.prod ∧
      Nat.Coprime W T.prod ∧
      (∀ n : ℕ, (∀ p ∈ T, p ∣ n) ↔ T.prod ∣ n) ∧
      (T.map (fun p => -(1 / ((p : ℝ) - 1)))).prod =
        (-1 : ℝ) ^ T.length * (1 / (T.prod.totient : ℝ)) := by
    intro T hsub
    have hpw_T : T.Pairwise (· > ·) := hsub_pairwise hsub hpw_L
    have hmem_T : ∀ p ∈ T, p ∈ L_sw := fun p hp => hsub.subset hp
    clear hsub
    induction T with
    | nil => exact ⟨by simp, by simp, fun _ => by simp, by simp⟩
    | cons p ps ih =>
        rcases List.pairwise_cons.mp hpw_T with ⟨hp_gt, hpw_ps⟩
        have hp_L := hmem_T p List.mem_cons_self
        have hp_pr := hpr_L p hp_L
        rcases ih hpw_ps (fun r hr => hmem_T r (List.mem_cons_of_mem p hr)) with
          ⟨hps1, hps_cpW, hdvd_ps, htot_ps⟩
        have hcop_p_ps : Nat.Coprime p ps.prod :=
          hp_pr.coprime_iff_not_dvd.mpr
            (hnot_dvd_lt p hp_pr ps fun r hr => ⟨hp_gt r hr, hpr_L r (hmem_T r (List.mem_cons_of_mem p hr))⟩)
        refine ⟨Nat.mul_pos hp_pr.pos hps1, (hcop_WL p hp_L).mul_right hps_cpW, fun n => ?_, ?_⟩
        · simp only [List.mem_cons, forall_eq_or_imp, List.prod_cons, hdvd_ps n]
          exact ⟨fun ⟨h1, h2⟩ => hcop_p_ps.mul_dvd_of_dvd_of_dvd h1 h2,
            fun h => ⟨dvd_trans ⟨ps.prod, rfl⟩ h, dvd_trans ⟨p, mul_comm _ _⟩ h⟩⟩
        · have hmc : ((p :: ps).map (fun q => -(1 / ((q : ℝ) - 1)))).prod =
              -(1 / ((p : ℝ) - 1)) * (ps.map (fun q => -(1 / ((q : ℝ) - 1)))).prod := by simp
          rw [hmc, htot_ps, List.prod_cons, List.length_cons,
            Nat.totient_mul hcop_p_ps, Nat.totient_prime hp_pr, Nat.cast_mul,
            Nat.cast_sub hp_pr.one_le, Nat.cast_one, pow_succ]
          have hpm1 : (p : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
            linarith
          have htot_ne : (ps.prod.totient : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hps1))
          field_simp
  have hsum_list_comm : ∀ (F : Finset ℕ) (l : List (List ℕ)) (g : List ℕ → ℕ → ℝ),
      (∑ m ∈ F, (l.map (fun t => g t m)).sum) = (l.map (fun t => ∑ m ∈ F, g t m)).sum := by
    intro F l g; induction l with
    | nil => simp
    | cons t ts ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  have hlist_mul : ∀ (c : ℝ) (l : List (List ℕ)) (g : List ℕ → ℝ),
      (l.map (fun t => c * g t)).sum = c * (l.map g).sum := by
    intro c l g; induction l with
    | nil => simp
    | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hlist_abs_sub : ∀ (l : List (List ℕ)) (a b : List ℕ → ℝ),
      |(l.map a).sum - (l.map b).sum| ≤ (l.map (fun t => |a t - b t|)).sum := by
    intro l a b; induction l with
    | nil => simp
    | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons]
        calc |(a t + (ts.map a).sum) - (b t + (ts.map b).sum)|
            = |(a t - b t) + ((ts.map a).sum - (ts.map b).sum)| := by ring_nf
          _ ≤ |a t - b t| + |(ts.map a).sum - (ts.map b).sum| := abs_add_le _ _
          _ ≤ |a t - b t| + (ts.map (fun u => |a u - b u|)).sum := add_le_add le_rfl ih
  have hlist_inj_sum : ∀ (l : List (List ℕ)) (g : List ℕ → ℕ) (v : List ℕ → ℝ)
      (e : ℕ → ℝ) (S : Finset ℕ),
      (l.map g).Nodup → (∀ T ∈ l, g T ∈ S) → (∀ M ∈ S, 0 ≤ e M) → (∀ T ∈ l, v T ≤ e (g T)) →
      (l.map v).sum ≤ ∑ M ∈ S, e M := by
    intro l g v e S; induction l generalizing S with
    | nil => intro _ _ he_nn _; simp only [List.map_nil, List.sum_nil]; exact Finset.sum_nonneg he_nn
    | cons T Ts' ih =>
        intro hnd hmem he_nn hv_le
        rw [List.map_cons, List.nodup_cons] at hnd; rcases hnd with ⟨hnot_in, hnd_Ts⟩
        rw [← Finset.add_sum_erase S e (hmem T List.mem_cons_self), List.map_cons, List.sum_cons]
        refine add_le_add (hv_le T List.mem_cons_self) (ih (S.erase (g T)) hnd_Ts ?_ ?_ ?_)
        · intro U hU; exact Finset.mem_erase.mpr ⟨fun heq => hnot_in (heq ▸ List.mem_map_of_mem hU), hmem U (List.mem_cons_of_mem T hU)⟩
        · exact fun M hM => he_nn M (Finset.mem_of_mem_erase hM)
        · exact fun U hU => hv_le U (List.mem_cons_of_mem T hU)
  have hrew_lhs :
      (∑ m ∈ Finset.Icc X (2 * X),
        f_chen z y (W * m + W + 1) * rosserListSieveSum true 3 D 1 L_sw (W * m + (W - 1))) =
      (Ts.map (fun T =>
        (-1 : ℝ) ^ T.length *
          ∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => T.prod ∣ (W * m + (W - 1))),
            f_chen z y (W * m + W + 1))).sum := by
    unfold rosserListSieveSum
    change (∑ m ∈ Finset.Icc X (2 * X), f_chen z y (W * m + W + 1) * (Ts.map _).sum) = _
    have hmul_in : ∀ m : ℕ,
        f_chen z y (W * m + W + 1) *
            (Ts.map (fun T : List ℕ =>
              if ∀ p ∈ T, p ∣ (W * m + (W - 1)) then (-1 : ℝ) ^ T.length else 0)).sum =
          (Ts.map (fun T : List ℕ =>
            if ∀ p ∈ T, p ∣ (W * m + (W - 1)) then
              (-1 : ℝ) ^ T.length * f_chen z y (W * m + W + 1) else 0)).sum := by
      intro m; rw [← hlist_mul]
      apply congrArg List.sum; apply List.map_congr_left; intro T _; dsimp; split_ifs <;> ring
    simp_rw [hmul_in]; rw [hsum_list_comm]
    apply congrArg List.sum
    refine List.map_congr_left fun T hT => ?_
    have hdvd_iff := (htuple_props (rosserSublists_sublist true 3 D 1 L_sw hT)).2.2.1
    rw [Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun m _ => by simp only [hdvd_iff]
  let T_all : ℝ := ∑ n ∈ Finset.Ioc K₁ K₂, f_chen z y n
  have hrew_mt :
      (((1 : ℝ) / (Nat.totient W : ℝ)) * rosserListMainTerm true 3 D 1 L_sw) * T_all =
      (Ts.map (fun T =>
        (-1 : ℝ) ^ T.length *
          ((((Nat.totient W * Nat.totient T.prod : ℕ) : ℝ)⁻¹) * T_all))).sum := by
    unfold rosserListMainTerm
    change (((1 : ℝ) / (Nat.totient W : ℝ)) * (Ts.map _).sum) * T_all = _
    rw [mul_comm _ T_all, ← mul_assoc, ← hlist_mul]
    apply congrArg List.sum
    refine List.map_congr_left fun T hT => ?_
    rw [(htuple_props (rosserSublists_sublist true 3 D 1 L_sw hT)).2.2.2]
    push_cast; ring
  let Q : ℕ := W * D
  have hQ1 : 1 ≤ Q := Nat.mul_pos (by omega) hD1
  let badTerm : ℕ → ℝ := fun d =>
    ((1 : ℝ) / (Nat.totient W : ℝ)) *
      ((((Finset.Icc 1 K₂).filter (fun n => isChenTriple z y n ∧ ¬ Nat.Coprime d n)).card : ℕ) : ℝ) /
        (Nat.totient d : ℝ)
  let condTerm : ℕ → ℕ → ℝ := fun K q =>
    ((1 : ℝ) / (Nat.totient q : ℝ)) *
      ∑ c ∈ q.divisors.filter (fun c => 1 < c),
        ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ c)).filter DirichletCharacter.IsPrimitive,
          ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n (q / c)),
            ((f_chen z y n : ℝ) : ℂ) * ξ (n : ZMod c)‖
  have hper_T : ∀ T ∈ Ts,
      |(-1 : ℝ) ^ T.length *
          (∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => T.prod ∣ (W * m + (W - 1))),
            f_chen z y (W * m + W + 1)) -
        (-1 : ℝ) ^ T.length * ((((Nat.totient W * Nat.totient T.prod : ℕ) : ℝ)⁻¹) * T_all)| ≤
      badTerm T.prod + condTerm K₂ (W * T.prod) + condTerm K₁ (W * T.prod) := by
    intro T hT
    rcases htuple_props (rosserSublists_sublist true 3 D 1 L_sw hT) with ⟨hd1, hcop_Wd, _, _⟩
    let d := T.prod
    haveI : NeZero (W * d) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) hd1)⟩
    obtain ⟨u_d, hcrt⟩ := chen_crt_progression_delta_eq h2W hW2 hd1 hX1 hcop_Wd (f_chen z y)
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    change |(∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => d ∣ (W * m + (W - 1))), f_chen z y (W * m + W + 1)) -
        (((Nat.totient W * Nat.totient d : ℕ) : ℝ)⁻¹) * T_all| ≤ _
    rw [hcrt]
    have hdiff_bad :
        |(((Nat.totient W * Nat.totient d : ℕ) : ℝ)⁻¹) *
            ((∑ n ∈ (Finset.Ioc K₁ K₂).filter (fun n => Nat.Coprime (W * d) n), f_chen z y n) - T_all)| ≤
          badTerm d := by
      dsimp [T_all]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc K₁ K₂) (fun n => Nat.Coprime (W * d) n)]
      have hcancel :
          (∑ n ∈ (Finset.Ioc K₁ K₂).filter (fun n => Nat.Coprime (W * d) n), f_chen z y n) -
            ((∑ n ∈ (Finset.Ioc K₁ K₂).filter (fun n => Nat.Coprime (W * d) n), f_chen z y n) +
             (∑ n ∈ (Finset.Ioc K₁ K₂).filter (fun n => ¬ Nat.Coprime (W * d) n), f_chen z y n)) =
          -(∑ n ∈ (Finset.Ioc K₁ K₂).filter (fun n => ¬ Nat.Coprime (W * d) n), f_chen z y n) := by ring
      rw [hcancel, mul_neg, abs_neg, abs_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (Finset.sum_nonneg fun n _ => hf_nn n)]
      have hsub_bad :
          (∑ n ∈ (Finset.Ioc K₁ K₂).filter (fun n => ¬ Nat.Coprime (W * d) n), f_chen z y n) ≤
            ((((Finset.Icc 1 K₂).filter (fun n => isChenTriple z y n ∧ ¬ Nat.Coprime d n)).card : ℕ) : ℝ) := by
        have hLeq : ((Finset.Ioc K₁ K₂).filter (fun n => ¬ Nat.Coprime (W * d) n)).filter (isChenTriple z y) ⊆
            (Finset.Icc 1 K₂).filter (fun n => isChenTriple z y n ∧ ¬ Nat.Coprime d n) := by
          intro n hn
          rcases Finset.mem_filter.mp hn with ⟨hn_f, hchen⟩
          rcases Finset.mem_filter.mp hn_f with ⟨hn_ioc, hncp_Wd⟩
          rcases Finset.mem_Ioc.mp hn_ioc with ⟨hn_gt, hn_le⟩
          have hcp_Wn : Nat.Coprime W n :=
            isChenTriple_bilinear_decomp_and_coprime.2.2 (by omega) hW_pr hchen
          have hncp_d : ¬ Nat.Coprime d n := fun hcp_d => hncp_Wd (hcp_Wn.mul_left hcp_d)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn_le⟩, hchen, hncp_d⟩
        dsimp [f_chen]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact Nat.cast_le.mpr (Finset.card_le_card hLeq)
      calc (((Nat.totient W * Nat.totient d : ℕ) : ℝ)⁻¹) *
              (∑ n ∈ (Finset.Ioc K₁ K₂).filter (fun n => ¬ Nat.Coprime (W * d) n), f_chen z y n)
          ≤ (((Nat.totient W * Nat.totient d : ℕ) : ℝ)⁻¹) *
              ((((Finset.Icc 1 K₂).filter (fun n => isChenTriple z y n ∧ ¬ Nat.Coprime d n)).card : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hsub_bad (by positivity)
        _ = badTerm d := by dsimp [badTerm]; push_cast; ring
    have hdK2 : |mellendijkDelta (f_chen z y) (K₂ : ℝ) (W * d) (u_d : ZMod (W * d))| ≤ condTerm K₂ (W * d) := by
      have h := mellendijkDelta_le_nonprincipal_conductor_sum (f_chen z y) (K₂ : ℝ) u_d
      rw [Nat.floor_natCast, ← one_div] at h
      exact h
    have hdK1 : |mellendijkDelta (f_chen z y) (K₁ : ℝ) (W * d) (u_d : ZMod (W * d))| ≤ condTerm K₁ (W * d) := by
      have h := mellendijkDelta_le_nonprincipal_conductor_sum (f_chen z y) (K₁ : ℝ) u_d
      rw [Nat.floor_natCast, ← one_div] at h
      exact h
    have halg :
        mellendijkDelta (f_chen z y) (K₂ : ℝ) (W * d) (u_d : ZMod (W * d)) -
          mellendijkDelta (f_chen z y) (K₁ : ℝ) (W * d) (u_d : ZMod (W * d)) +
          (((Nat.totient W * Nat.totient d : ℕ) : ℝ)⁻¹) *
            (∑ n ∈ (Finset.Ioc K₁ K₂).filter (fun n => Nat.Coprime (W * d) n), f_chen z y n) -
          (((Nat.totient W * Nat.totient d : ℕ) : ℝ)⁻¹) * T_all =
        (mellendijkDelta (f_chen z y) (K₂ : ℝ) (W * d) (u_d : ZMod (W * d)) -
          mellendijkDelta (f_chen z y) (K₁ : ℝ) (W * d) (u_d : ZMod (W * d))) +
          (((Nat.totient W * Nat.totient d : ℕ) : ℝ)⁻¹) *
            ((∑ n ∈ (Finset.Ioc K₁ K₂).filter (fun n => Nat.Coprime (W * d) n), f_chen z y n) - T_all) := by ring
    rw [halg]
    have ht1 := abs_add_le
      (mellendijkDelta (f_chen z y) (K₂ : ℝ) (W * d) (u_d : ZMod (W * d)) -
        mellendijkDelta (f_chen z y) (K₁ : ℝ) (W * d) (u_d : ZMod (W * d)))
      ((((Nat.totient W * Nat.totient d : ℕ) : ℝ)⁻¹) *
        ((∑ n ∈ (Finset.Ioc K₁ K₂).filter (fun n => Nat.Coprime (W * d) n), f_chen z y n) - T_all))
    have ht2 := abs_sub
      (mellendijkDelta (f_chen z y) (K₂ : ℝ) (W * d) (u_d : ZMod (W * d)))
      (mellendijkDelta (f_chen z y) (K₁ : ℝ) (W * d) (u_d : ZMod (W * d)))
    linarith only [ht1, ht2, hdK2, hdK1, hdiff_bad]
  have hnd_d : (Ts.map List.prod).Nodup :=
    rosserSublists_map_prod_nodup 3 D L_sw hpw_L hpr_L true 1
  have hnd_Wd : (Ts.map (fun T => W * T.prod)).Nodup := by
    have hcomp : (fun T : List ℕ => W * T.prod) = (fun d => W * d) ∘ List.prod := rfl
    rw [hcomp, ← List.map_map]
    exact hnd_d.map fun d₁ d₂ h => Nat.eq_of_mul_eq_mul_left (by omega) h
  have hsupp : ∀ {T : List ℕ}, T ∈ Ts → 1 * T.prod ≤ D :=
    (rosserSublists_support_le (B := 3) (D := D) (by omega) L_sw hpw_L hpos_L).1 hD1
  have hlist_split3 : ∀ (l : List (List ℕ)) (a b c : List ℕ → ℝ),
      (l.map (fun T => a T + b T + c T)).sum = (l.map a).sum + (l.map b).sum + (l.map c).sum := by
    intro l a b c; induction l with
    | nil => simp
    | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hlist_mono : ∀ (l : List (List ℕ)) (u v : List ℕ → ℝ),
      (∀ T ∈ l, u T ≤ v T) → (l.map u).sum ≤ (l.map v).sum := by
    intro l u v; induction l with
    | nil => intro _; simp
    | cons t ts ih =>
        intro h; simp only [List.map_cons, List.sum_cons]
        exact add_le_add (h t List.mem_cons_self) (ih fun u' hu' => h u' (List.mem_cons_of_mem t hu'))
  have habs_tot :
      |(∑ m ∈ Finset.Icc X (2 * X),
          f_chen z y (W * m + W + 1) * rosserListSieveSum true 3 D 1 L_sw (W * m + (W - 1))) -
        (((1 : ℝ) / (Nat.totient W : ℝ)) * rosserListMainTerm true 3 D 1 L_sw) * T_all| ≤
      (∑ d ∈ Finset.Icc 1 D, badTerm d) +
        (∑ q ∈ Finset.Icc 1 Q, condTerm K₂ q) +
        (∑ q ∈ Finset.Icc 1 Q, condTerm K₁ q) := by
    rw [hrew_lhs, hrew_mt]
    refine le_trans (hlist_abs_sub Ts _ _) ?_
    refine le_trans (hlist_mono Ts _ (fun T => badTerm T.prod + condTerm K₂ (W * T.prod) + condTerm K₁ (W * T.prod)) hper_T) ?_
    rw [hlist_split3]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · refine hlist_inj_sum Ts List.prod (fun T => badTerm T.prod) badTerm (Finset.Icc 1 D) hnd_d
        (fun T hT => Finset.mem_Icc.mpr ⟨(htuple_props (rosserSublists_sublist true 3 D 1 L_sw hT)).1, by simpa using hsupp hT⟩)
        (fun d _ => by dsimp [badTerm]; positivity) (fun _ _ => le_rfl)
    · refine hlist_inj_sum Ts (fun T => W * T.prod) (fun T => condTerm K₂ (W * T.prod)) (condTerm K₂) (Finset.Icc 1 Q) hnd_Wd
        (fun T hT => Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) (htuple_props (rosserSublists_sublist true 3 D 1 L_sw hT)).1,
          Nat.mul_le_mul_left W (by simpa using hsupp hT)⟩)
        (fun q _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _))
        (fun _ _ => le_rfl)
    · refine hlist_inj_sum Ts (fun T => W * T.prod) (fun T => condTerm K₁ (W * T.prod)) (condTerm K₁) (Finset.Icc 1 Q) hnd_Wd
        (fun T hT => Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) (htuple_props (rosserSublists_sublist true 3 D 1 L_sw hT)).1,
          Nat.mul_le_mul_left W (by simpa using hsupp hT)⟩)
        (fun q _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _))
        (fun _ _ => le_rfl)
  have hbad_le : (∑ d ∈ Finset.Icc 1 D, badTerm d) ≤
      ((1 : ℝ) / (Nat.totient W : ℝ)) * ((K₂ : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ) / (z : ℝ)) := by
    have h1 : (∑ d ∈ Finset.Icc 1 D, badTerm d) =
        ((1 : ℝ) / (Nat.totient W : ℝ)) *
          ∑ d ∈ Finset.Icc 1 D,
            ((((Finset.Icc 1 K₂).filter (fun n => isChenTriple z y n ∧ ¬ Nat.Coprime d n)).card : ℕ) : ℝ) /
              (Nat.totient d : ℝ) := by
      dsimp [badTerm]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (chen_bad_coprime_strip_sum_le (by omega) hD1) (by positivity)
  have hcond_K2 := chen_conductor_divisor_sum_le hK2_ge2 hz2 hzy (le_trans hy_K1 hK1_le_K2)
    hQ1 (le_trans hWD_K1 hK1_le_K2) hD0_1 hB_nn hC_pos hBV35 hD0_fit
  have hD0_fit_K1 : D_0 ≤ Nat.floor ((z : ℝ) ^ (1 / 2 : ℝ) / (1 + Real.log (K₁ : ℝ)) ^ B_BV) := by
    refine le_trans hD0_fit (Nat.floor_mono ?_)
    refine div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_pos_of_pos (by have := Real.log_pos (by exact_mod_cast (by omega : 1 < K₁) : (1 : ℝ) < (K₁ : ℝ)); linarith) _) ?_
    exact Real.rpow_le_rpow (by have := Real.log_pos (by exact_mod_cast (by omega : 1 < K₁) : (1 : ℝ) < (K₁ : ℝ)); linarith)
      (add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hK1_le_K2))) hB_nn
  have hcond_K1_raw := chen_conductor_divisor_sum_le hK1_ge2 hz2 hzy hy_K1
    hQ1 hWD_K1 hD0_1 hB_nn hC_pos hBV35 hD0_fit_K1
  have hcond_K1 :
      (∑ q ∈ Finset.Icc 1 Q, condTerm K₁ q) ≤
      4 * (D_0 : ℝ) * L_K₂ ^ (5 : ℕ) *
        ((K₂ : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K₂ : ℝ) / L_z ^ (35 : ℝ)) +
      6000 * L_K₂ ^ (6 : ℕ) *
        ((K₂ : ℝ) / (D_0 : ℝ) + (K₂ : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
          (Q : ℝ) * Real.sqrt (K₂ : ℝ)) := by
    refine le_trans hcond_K1_raw (add_le_add ?_ ?_)
    · have hLK_le : 1 + Real.log (K₁ : ℝ) ≤ L_K₂ :=
        add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hK1_le_K2))
      have hK_le : (K₁ : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hK1_le_K2
      have h1 : 4 * (D_0 : ℝ) * (1 + Real.log (K₁ : ℝ)) ^ (5 : ℕ) ≤ 4 * (D_0 : ℝ) * L_K₂ ^ (5 : ℕ) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K₁) : (1 : ℝ) ≤ (K₁ : ℝ)); linarith) hLK_le 5)
          (by positivity)
      have hLz_pos : 0 < L_z := by
        dsimp [L_z]; have := Real.log_pos (by exact_mod_cast (by omega : 1 < z) : (1 : ℝ) < (z : ℝ)); linarith
      have h2 : (K₁ : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K₁ : ℝ) / L_z ^ (35 : ℝ) ≤
          (K₂ : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K₂ : ℝ) / L_z ^ (35 : ℝ) :=
        add_le_add (div_le_div_of_nonneg_right hK_le (Nat.cast_nonneg _))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (by positivity))
            (le_of_lt (Real.rpow_pos_of_pos hLz_pos _)))
      have h1_nn : 0 ≤ (K₁ : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K₁ : ℝ) / L_z ^ (35 : ℝ) := by
        have := Real.rpow_pos_of_pos hLz_pos (35 : ℝ); positivity
      exact mul_le_mul h1 h2 h1_nn (by positivity)
    · have hLK_le : 1 + Real.log (K₁ : ℝ) ≤ L_K₂ :=
        add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hK1_le_K2))
      have hK_le : (K₁ : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hK1_le_K2
      have h1 : 6000 * (1 + Real.log (K₁ : ℝ)) ^ (6 : ℕ) ≤ 6000 * L_K₂ ^ (6 : ℕ) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K₁) : (1 : ℝ) ≤ (K₁ : ℝ)); linarith) hLK_le 6)
          (by norm_num)
      have h2 : (K₁ : ℝ) / (D_0 : ℝ) + (K₁ : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) + (Q : ℝ) * Real.sqrt (K₁ : ℝ) ≤
          (K₂ : ℝ) / (D_0 : ℝ) + (K₂ : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) + (Q : ℝ) * Real.sqrt (K₂ : ℝ) :=
        add_le_add (add_le_add (div_le_div_of_nonneg_right hK_le (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right hK_le (by positivity)))
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hK_le) (Nat.cast_nonneg _))
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hup_abs := (abs_le.mp habs_tot).2
  change _ ≤ _ + _ + _ + _
  dsimp only [T_all, Q, L_K₂, L_z] at hup_abs hcond_K2 hcond_K1 ⊢
  linarith only [hup_abs, hbad_le, hcond_K2, hcond_K1]


/-!
## 3. PNT Chen Triple-Count Majorant `|𝒯_all|`, Mertens Product Upper Ratio `V(L_sw) / V(L)`, & Injective `W`-Trick Progression Transfer
-/

/-- **Upper Mertens Product Ratio `V(L_sw) ≤ (1 + 1 / 4000000) · (ln(z + 1) / ln z_sw) · V(L)`**:
Complements `rosserPrimeDensity_filter_le_ratio_and_pos` in the opposite direction: for
`200000000 ≤ Real.log w₀`, `w₀ ≤ z ≤ z_sw`, and `Real.log z_sw ≤ 3 * Real.log (z + 1)`, bounding
`1 - 1 / (p - 1) ≤ exp(- 1 / (p - 1))` and applying discrete summation by parts against the lower
Mertens first theorem `ln k - ln z - 11 ≤ ∑_{z < p ≤ k} ln p / p` proves
`rosserPrimeDensity (rosserPrimeList w₀ z_sw) ≤
  (1 + 1 / 4000000) * (Real.log ((z + 1 : ℕ) : ℝ) / Real.log (z_sw : ℝ)) *
    rosserPrimeDensity (rosserPrimeList w₀ z)`. -/
lemma rosserPrimeDensity_upper_ratio_le
    {w₀ z z_sw : ℕ}
    (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ))
    (hwz : w₀ ≤ z) (hzz : z ≤ z_sw)
    (hl3 : Real.log (z_sw : ℝ) ≤ 3 * Real.log ((z + 1 : ℕ) : ℝ)) :
    rosserPrimeDensity (rosserPrimeList w₀ z_sw) ≤
      (1 + 1 / 4000000 : ℝ) * (Real.log ((z + 1 : ℕ) : ℝ) / Real.log (z_sw : ℝ)) *
        rosserPrimeDensity (rosserPrimeList w₀ z) := by
  rcases w0_large_cutoff_estimates hw₀ with ⟨hw₀_ge, hw₀5, _, hq_log⟩
  have hlz_pos : 0 < Real.log (z : ℝ) :=
    lt_of_lt_of_le (by norm_num) (le_trans hw₀ (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hwz)))
  have hlz1_pos : 0 < Real.log ((z + 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le hlz_pos (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ z))
  have hlzsw_pos : 0 < Real.log (z_sw : ℝ) :=
    lt_of_lt_of_le hlz_pos (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hzz))
  have hVz_nn : 0 ≤ rosserPrimeDensity (rosserPrimeList w₀ z) :=
    (rosserListMainTerm_deficit_and_excess_identities 3 1 (rosserPrimeList w₀ z)
      (fun q hq => ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z 3 1).2.2.1 q hq).2.2.two_le)).1
  rcases eq_or_lt_of_le hzz with rfl | hlt_zz
  · have hge1 : (1 : ℝ) ≤ (1 + 1 / 4000000 : ℝ) * (Real.log ((z + 1 : ℕ) : ℝ) / Real.log (z : ℝ)) := by
      have h1 : (1 : ℝ) ≤ Real.log ((z + 1 : ℕ) : ℝ) / Real.log (z : ℝ) :=
        (one_le_div hlz_pos).mpr (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ z))
      nlinarith only [h1]
    calc rosserPrimeDensity (rosserPrimeList w₀ z)
        = 1 * rosserPrimeDensity (rosserPrimeList w₀ z) := (one_mul _).symm
      _ ≤ ((1 + 1 / 4000000 : ℝ) * (Real.log ((z + 1 : ℕ) : ℝ) / Real.log (z : ℝ))) *
            rosserPrimeDensity (rosserPrimeList w₀ z) := mul_le_mul_of_nonneg_right hge1 hVz_nn
  -- 1. List induction: `V(M) ≤ exp(- ∑_{p ∈ M, z < p} 1 / (p - 1)) * V(M.filter (· ≤ z))`
  have hlist_upper : ∀ M : List ℕ, (∀ p ∈ M, 3 ≤ p) →
      rosserPrimeDensity M ≤
        Real.exp (- (((M.filter (fun p => decide (z < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum)) *
          rosserPrimeDensity (M.filter (fun p => decide (p ≤ z))) := by
    intro M; induction M with
    | nil => intro _; simp [rosserPrimeDensity]
    | cons q qs ih =>
        intro hge3
        have hq3 : 3 ≤ q := hge3 q List.mem_cons_self
        have hqs3 : ∀ p ∈ qs, 3 ≤ p := fun p hp => hge3 p (List.mem_cons_of_mem q hp)
        have hih := ih hqs3
        have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
        have h1_sub_nn : 0 ≤ 1 - 1 / ((q : ℝ) - 1) := by
          have : 1 / ((q : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith
        by_cases hqz : q ≤ z
        · have hnot_gt : ¬ (z < q) := not_lt.mpr hqz
          simp only [List.filter_cons, decide_eq_true hqz, decide_eq_false hnot_gt, Bool.false_eq_true,
            ↓reduceIte, rosserPrimeDensity]
          have hm := mul_le_mul_of_nonneg_left hih h1_sub_nn
          linarith only [hm]
        · have hgt : z < q := not_le.mp hqz
          simp only [List.filter_cons, decide_eq_false hqz, Bool.false_eq_true, decide_eq_true hgt,
            ↓reduceIte, List.map_cons, List.sum_cons, rosserPrimeDensity]
          have hexp_step : 1 - 1 / ((q : ℝ) - 1) ≤ Real.exp (-(1 / ((q : ℝ) - 1))) := by
            have := Real.add_one_le_exp (-(1 / ((q : ℝ) - 1)))
            linarith only [this]
          have hneg_add : -((1 : ℝ) / ((q : ℝ) - 1) +
              ((qs.filter (fun p => decide (z < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) =
            -(1 / ((q : ℝ) - 1)) +
              -(((qs.filter (fun p => decide (z < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum) := by ring
          rw [hneg_add, Real.exp_add]
          calc (1 - 1 / ((q : ℝ) - 1)) * rosserPrimeDensity qs
              ≤ Real.exp (-(1 / ((q : ℝ) - 1))) *
                  (Real.exp (-(((qs.filter (fun p => decide (z < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum)) *
                    rosserPrimeDensity (qs.filter (fun p => decide (p ≤ z)))) :=
                mul_le_mul hexp_step hih
                  (rosserListMainTerm_deficit_and_excess_identities 3 1 qs (fun p hp => le_trans (by omega) (hqs3 p hp))).1
                  (le_of_lt (Real.exp_pos _))
            _ = (Real.exp (-(1 / ((q : ℝ) - 1))) *
                  Real.exp (-(((qs.filter (fun p => decide (z < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum))) *
                  rosserPrimeDensity (qs.filter (fun p => decide (p ≤ z))) := by ring
  let L_sw := rosserPrimeList w₀ z_sw
  rcases rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z_sw 3 1 with ⟨hnd_sw, _, hmem_sw, hfilt_sw, _⟩
  have h1 := hlist_upper L_sw (fun p hp => by have := (hmem_sw p hp).1; omega)
  rw [hfilt_sw z hzz] at h1
  have htoFinset : (L_sw.filter (fun p => decide (z < p))).toFinset = (Finset.Ioc z z_sw).filter Nat.Prime := by
    ext p
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨hp, hzp⟩ => Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hzp, (hmem_sw p hp).2.1⟩, (hmem_sw p hp).2.2⟩,
      fun hp => by
        rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hpr⟩
        rcases Finset.mem_Ioc.mp hp_ioc with ⟨hzp, hp_le⟩
        have hmem_p : p ∈ L_sw := by
          dsimp [L_sw]; unfold rosserPrimeList
          rw [Finset.mem_sort (· ≥ ·)]
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hwz hzp, hp_le⟩, hpr⟩
        exact ⟨hmem_p, hzp⟩⟩
  have hlist_eq :
      ((L_sw.filter (fun p => decide (z < p))).map (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))).sum =
        ∑ p ∈ (Finset.Ioc z z_sw).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) := by
    rw [← htoFinset, ← List.sum_toFinset (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1)) (hnd_sw.filter _)]
  rw [hlist_eq] at h1
  -- 2. Lower bound `∑_{p ∈ Ioc z z_sw, Prime p} 1 / (p - 1)` by discrete summation by parts!
  let A : ℕ → ℝ := fun k => ∑ p ∈ (Finset.Ioc z k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  let B : ℕ → ℝ := fun k => if k ≤ z then 0 else Real.log (k : ℝ) - Real.log (z : ℝ) - 11
  let G : ℕ → ℝ := fun k => 1 / Real.log (k : ℝ)
  have hAz : A z = 0 := by dsimp [A]; rw [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty]
  have hBz : B z = 0 := by dsimp [B]; rw [if_pos le_rfl]
  have hBA : ∀ k ∈ Finset.Ioc z z_sw, B k ≤ A k := by
    intro k hk
    have hzk : z < k := (Finset.mem_Ioc.mp hk).1
    dsimp [B, A]; rw [if_neg (not_le.mpr hzk)]
    have hu : ((Finset.Icc 2 z).filter Nat.Prime) ∪ ((Finset.Ioc z k).filter Nat.Prime) =
        (Finset.Icc 2 k).filter Nat.Prime := by
      ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      exact ⟨by rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩,
        fun ⟨⟨h1, h2⟩, hp⟩ => if h : q ≤ z then Or.inl ⟨⟨h1, h⟩, hp⟩ else Or.inr ⟨⟨by omega, h2⟩, hp⟩⟩
    have hdisj : Disjoint ((Finset.Icc 2 z).filter Nat.Prime) ((Finset.Ioc z k).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro q a1 a2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp a1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp a2).1).1
      omega
    have hsum := Finset.sum_union hdisj (f := fun q : ℕ => Real.log (q : ℝ) / (q : ℝ))
    rw [hu] at hsum
    have hMz := (mertens_first_theorem_twoSided (N := z) (by omega)).2
    have hMk := (mertens_first_theorem_twoSided (N := k) (by omega)).1
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast
      linarith only [Real.log_two_lt_d9]
    linarith only [hsum, hMz, hMk, hlog4]
  have hG_anti : ∀ k, z + 1 ≤ k → k < z_sw → G (k + 1) ≤ G k := fun k hk _ => by
    dsimp [G]; refine one_div_le_one_div_of_le ?_ ?_
    · exact Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    · exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ k)
  have habel_lo :
      (∑ k ∈ Finset.Ioc z z_sw, G k * (B k - B (k - 1))) ≤
        ∑ k ∈ Finset.Ioc z z_sw, G k * (A k - A (k - 1)) :=
    abel_decreasing_comparison_Ioc hlt_zz G B A
      (by dsimp [G]; positivity) hG_anti hBz hAz hBA
  have hA_eq :
      (∑ k ∈ Finset.Ioc z z_sw, G k * (A k - A (k - 1))) ≤
        ∑ p ∈ (Finset.Ioc z z_sw).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun k hk => ?_
    have hzk : z + 1 ≤ k := (Finset.mem_Ioc.mp hk).1
    have hioc : Finset.Ioc z k = insert k (Finset.Ioc z (k - 1)) := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Ioc z (k - 1) := by simp only [Finset.mem_Ioc]; omega
    dsimp [A, G]; rw [hioc, Finset.filter_insert]
    by_cases hpr : Nat.Prime k
    · rw [if_pos hpr, if_pos hpr, Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1), add_sub_cancel_right]
      have hlk : Real.log (k : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))
      have heq : (1 / Real.log (k : ℝ)) * (Real.log (k : ℝ) / (k : ℝ)) = 1 / (k : ℝ) := by field_simp
      rw [heq]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpr.two_le
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · rw [if_neg hpr, if_neg hpr, sub_self, mul_zero]
  have hB_lo :
      (50000000 / 50000001 : ℝ) * Real.log (Real.log (z_sw : ℝ) / Real.log ((z + 1 : ℕ) : ℝ)) -
          11 / 200000000 ≤
        ∑ k ∈ Finset.Ioc z z_sw, G k * (B k - B (k - 1)) := by
    have hsplit : Finset.Ioc z z_sw = insert (z + 1) (Finset.Icc (z + 2) z_sw) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : (z + 1) ∉ Finset.Icc (z + 2) z_sw := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hfirst : -(11 / 200000000 : ℝ) ≤ G (z + 1) * (B (z + 1) - B (z + 1 - 1)) := by
      rw [Nat.add_sub_cancel, hBz, sub_zero]; dsimp [G, B]; rw [if_neg (by omega)]
      have hl_diff : 0 ≤ Real.log ((z + 1 : ℕ) : ℝ) - Real.log (z : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ z))
      have hlz1_ge : (200000000 : ℝ) ≤ Real.log ((z + 1 : ℕ) : ℝ) :=
        le_trans hw₀ (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : w₀ ≤ z + 1)))
      have h11 : 11 / Real.log ((z + 1 : ℕ) : ℝ) ≤ 11 / 200000000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlz1_ge
      have hge : -(11 / Real.log ((z + 1 : ℕ) : ℝ)) ≤
          (1 / Real.log ((z + 1 : ℕ) : ℝ)) * (Real.log ((z + 1 : ℕ) : ℝ) - Real.log (z : ℝ) - 11) := by
        have hpos : 0 ≤ (1 / Real.log ((z + 1 : ℕ) : ℝ)) * (Real.log ((z + 1 : ℕ) : ℝ) - Real.log (z : ℝ)) :=
          mul_nonneg (by positivity) hl_diff
        have hrew : (1 / Real.log ((z + 1 : ℕ) : ℝ)) * (Real.log ((z + 1 : ℕ) : ℝ) - Real.log (z : ℝ) - 11) =
            (1 / Real.log ((z + 1 : ℕ) : ℝ)) * (Real.log ((z + 1 : ℕ) : ℝ) - Real.log (z : ℝ)) -
              11 / Real.log ((z + 1 : ℕ) : ℝ) := by ring
        linarith only [hpos, hrew]
      linarith only [hge, h11]
    have hpt_tail : ∀ k ∈ Finset.Icc (z + 2) z_sw,
        (50000000 / 50000001 : ℝ) * (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) ≤
          G k * (B k - B (k - 1)) := by
      intro k hk
      have hk_lo : z + 2 ≤ k := (Finset.mem_Icc.mp hk).1
      dsimp [G, B]; rw [if_neg (by omega), if_neg (by omega)]
      have hsub_B : (Real.log (k : ℝ) - Real.log (z : ℝ) - 11) -
          (Real.log ((k - 1 : ℕ) : ℝ) - Real.log (z : ℝ) - 11) =
          Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by ring
      rw [hsub_B]
      have hlk1_pos : 0 < Real.log ((k - 1 : ℕ) : ℝ) :=
        lt_of_lt_of_le hlz_pos (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : z ≤ k - 1)))
      have hlk_pos : 0 < Real.log (k : ℝ) :=
        lt_of_lt_of_le hlk1_pos (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : k - 1 ≤ k)))
      have hlog_step : Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ)) ≤
          (1 / Real.log ((k - 1 : ℕ) : ℝ)) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) := by
        rw [← Real.log_div (ne_of_gt hlk_pos) (ne_of_gt hlk1_pos)]
        have h1 := Real.log_le_sub_one_of_pos (div_pos hlk_pos hlk1_pos)
        have h2 : Real.log (k : ℝ) / Real.log ((k - 1 : ℕ) : ℝ) - 1 =
            (1 / Real.log ((k - 1 : ℕ) : ℝ)) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) := by
          have : Real.log ((k - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hlk1_pos
          field_simp
        rwa [h2] at h1
      have hrec := (hq_log (by omega : w₀ < k)).2.2
      have hdiff_nn : 0 ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : k - 1 ≤ k)))
      have hm := le_trans hlog_step (mul_le_mul_of_nonneg_right hrec hdiff_nn)
      nlinarith only [hm]
    have htele : ∀ M : ℕ, z + 1 ≤ M →
        (∑ k ∈ Finset.Icc (z + 2) M,
          (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ)))) =
        Real.log (Real.log (M : ℝ) / Real.log ((z + 1 : ℕ) : ℝ)) := by
      intro M hle; induction M with
      | zero => omega
      | succ r ihr =>
          rcases eq_or_lt_of_le hle with hzr | hzr
          · rw [← hzr]
            have hemp : Finset.Icc (z + 2) (z + 1) = ∅ := by
              ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hemp, Finset.sum_empty, div_self (ne_of_gt hlz1_pos), Real.log_one]
          · have hr_ge : z + 1 ≤ r := by omega
            have hi : Finset.Icc (z + 2) (r + 1) = insert (r + 1) (Finset.Icc (z + 2) r) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hn : r + 1 ∉ Finset.Icc (z + 2) r := by simp
            have hlr_pos : 0 < Real.log (r : ℝ) :=
              lt_of_lt_of_le hlz1_pos (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hr_ge))
            have hlr1_pos : 0 < Real.log ((r + 1 : ℕ) : ℝ) :=
              lt_of_lt_of_le hlr_pos (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ r))
            rw [hi, Finset.sum_insert hn, ihr hr_ge, Nat.add_sub_cancel,
              Real.log_div (ne_of_gt hlr_pos) (ne_of_gt hlz1_pos),
              Real.log_div (ne_of_gt hlr1_pos) (ne_of_gt hlz1_pos)]
            ring
    have hsum_tail := Finset.sum_le_sum hpt_tail
    rw [← Finset.mul_sum, htele z_sw (by omega)] at hsum_tail
    linarith only [hfirst, hsum_tail]
  have hsum_lo := le_trans hB_lo (le_trans habel_lo hA_eq)
  have hrat_le3 : Real.log (z_sw : ℝ) / Real.log ((z + 1 : ℕ) : ℝ) ≤ 3 :=
    (div_le_iff₀ hlz1_pos).mpr hl3
  have hlog_rat_le2 : Real.log (Real.log (z_sw : ℝ) / Real.log ((z + 1 : ℕ) : ℝ)) ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (div_pos hlzsw_pos hlz1_pos)
    linarith only [this, hrat_le3]
  have hlog_rat_nn : 0 ≤ Real.log (Real.log (z_sw : ℝ) / Real.log ((z + 1 : ℕ) : ℝ)) := by
    by_cases hge : Real.log ((z + 1 : ℕ) : ℝ) ≤ Real.log (z_sw : ℝ)
    · exact Real.log_nonneg ((one_le_div hlz1_pos).mpr hge)
    · exfalso
      have : z_sw < z + 1 := by
        by_contra hnot
        exact hge (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (not_lt.mp hnot)))
      omega
  have hexp_bound :
      Real.exp (-(∑ p ∈ (Finset.Ioc z z_sw).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1))) ≤
        (1 + 1 / 4000000 : ℝ) * (Real.log ((z + 1 : ℕ) : ℝ) / Real.log (z_sw : ℝ)) := by
    have hneg_le :
        -(∑ p ∈ (Finset.Ioc z z_sw).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)) ≤
          -Real.log (Real.log (z_sw : ℝ) / Real.log ((z + 1 : ℕ) : ℝ)) + 1 / 8000000 := by
      linarith only [hsum_lo, hlog_rat_le2, hlog_rat_nn]
    calc Real.exp (-(∑ p ∈ (Finset.Ioc z z_sw).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1)))
        ≤ Real.exp (-Real.log (Real.log (z_sw : ℝ) / Real.log ((z + 1 : ℕ) : ℝ)) + 1 / 8000000) :=
          Real.exp_le_exp.mpr hneg_le
      _ = Real.exp (1 / 8000000 : ℝ) * (Real.log ((z + 1 : ℕ) : ℝ) / Real.log (z_sw : ℝ)) := by
          rw [Real.exp_add, Real.exp_neg, Real.exp_log (div_pos hlzsw_pos hlz1_pos), inv_div, mul_comm]
      _ ≤ (1 + 1 / 4000000 : ℝ) * (Real.log ((z + 1 : ℕ) : ℝ) / Real.log (z_sw : ℝ)) := by
          have hexp_lip := logRat3_lipschitz_and_identities.1 (x := 1 / 8000000) (by norm_num) (by norm_num)
          exact mul_le_mul_of_nonneg_right (by linarith only [hexp_lip]) (by positivity)
  exact le_trans h1 (mul_le_mul_of_nonneg_right hexp_bound hVz_nn)

/-- Exact prime-triple decomposition of `∑_{n ∈ Ioc K₁ K₂} f_chen z y n`:
each Chen triple `n = q₁ * q₂ * q₃ ∈ Ioc K₁ K₂` (`z < q₁ < y ≤ q₂ < q₃`) corresponds bijectively to
`q₁ ∈ (Ioc z (y - 1)).filter Prime`, `q₂ ∈ (Ioc (y - 1) ⌊√(K₂ / q₁)⌋).filter Prime`, and
`q₃ ∈ (Ioc (max q₂ (K₁ / (q₁ * q₂))) (K₂ / (q₁ * q₂))).filter Prime`. -/
lemma chen_T_all_exact_triple_sum
    {z y K₁ K₂ : ℕ} (hz1 : 1 ≤ z) (hzy : z < y) (_hK1 : 1 ≤ K₁) (_hK12 : K₁ ≤ K₂) :
    (∑ n ∈ Finset.Ioc K₁ K₂, f_chen z y n) =
      ∑ q₁ ∈ (Finset.Ioc z (y - 1)).filter Nat.Prime,
        ∑ q₂ ∈ (Finset.Ioc (y - 1) (Nat.sqrt (K₂ / q₁))).filter Nat.Prime,
          ((((Finset.Ioc (max q₂ (K₁ / (q₁ * q₂))) (K₂ / (q₁ * q₂))).filter Nat.Prime).card : ℕ) : ℝ) := by
  let Q1 := (Finset.Ioc z (y - 1)).filter Nat.Prime
  let Q2 : ℕ → Finset ℕ := fun q₁ => (Finset.Ioc (y - 1) (Nat.sqrt (K₂ / q₁))).filter Nat.Prime
  let Q3 : ℕ → ℕ → Finset ℕ := fun q₁ q₂ =>
    (Finset.Ioc (max q₂ (K₁ / (q₁ * q₂))) (K₂ / (q₁ * q₂))).filter Nat.Prime
  let TSig := Q1.sigma (fun q₁ => (Q2 q₁).sigma (fun q₂ => Q3 q₁ q₂))
  have hL : (∑ n ∈ Finset.Ioc K₁ K₂, f_chen z y n) =
      ∑ _n ∈ (Finset.Ioc K₁ K₂).filter (isChenTriple z y), (1 : ℝ) := by
    rw [Finset.sum_filter]; unfold f_chen; rfl
  have hR : (∑ q₁ ∈ Q1, ∑ q₂ ∈ Q2 q₁, (((Q3 q₁ q₂).card : ℕ) : ℝ)) =
      ∑ _t ∈ TSig, (1 : ℝ) := by
    dsimp only [TSig]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hL, hR]
  symm
  refine Finset.sum_bij (fun t _ => t.1 * t.2.1 * t.2.2)
    (fun t ht => ?_)
    (fun t₁ h1 t₂ h2 heq => ?_)
    (fun n hn => ?_)
    (fun _ _ => rfl)
  · rcases t with ⟨q₁, ⟨q₂, q₃⟩⟩
    rcases Finset.mem_sigma.mp ht with ⟨hq₁_m, h23⟩
    dsimp only [Q1, Q2, Q3] at hq₁_m h23
    rcases Finset.mem_sigma.mp h23 with ⟨hq₂_m, hq₃_m⟩
    dsimp only at hq₂_m hq₃_m
    rcases Finset.mem_filter.mp hq₁_m with ⟨hq₁_ioc, hq₁_pr⟩
    rcases Finset.mem_filter.mp hq₂_m with ⟨hq₂_ioc, hq₂_pr⟩
    rcases Finset.mem_filter.mp hq₃_m with ⟨hq₃_ioc, hq₃_pr⟩
    rcases Finset.mem_Ioc.mp hq₁_ioc with ⟨hz_q₁, hq₁_ym1⟩
    rcases Finset.mem_Ioc.mp hq₂_ioc with ⟨hym1_q₂, _⟩
    rcases Finset.mem_Ioc.mp hq₃_ioc with ⟨hmax_q₃, hq₃_hi⟩
    have hd_pos : 0 < q₁ * q₂ := Nat.mul_pos hq₁_pr.pos hq₂_pr.pos
    have hgt_K1 : K₁ < q₁ * q₂ * q₃ := by
      have h1 : K₁ / (q₁ * q₂) < q₃ := lt_of_le_of_lt (le_max_right _ _) hmax_q₃
      have h2 : K₁ < q₃ * (q₁ * q₂) := (Nat.div_lt_iff_lt_mul hd_pos).mp h1
      linarith [mul_comm q₃ (q₁ * q₂)]
    have hle_K2 : q₁ * q₂ * q₃ ≤ K₂ := by
      have h2 : q₃ * (q₁ * q₂) ≤ K₂ := (Nat.le_div_iff_mul_le hd_pos).mp hq₃_hi
      linarith [mul_comm q₃ (q₁ * q₂)]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hgt_K1, hle_K2⟩,
       ⟨q₁, q₂, q₃, hq₁_pr, hq₂_pr, hq₃_pr, hz_q₁, by omega, by omega,
         lt_of_le_of_lt (le_max_left _ _) hmax_q₃, rfl⟩⟩
  · rcases t₁ with ⟨a₁, ⟨b₁, c₁⟩⟩
    rcases t₂ with ⟨a₂, ⟨b₂, c₂⟩⟩
    dsimp only at heq
    rcases Finset.mem_sigma.mp h1 with ⟨ha1_m, hbc1⟩
    rcases Finset.mem_sigma.mp h2 with ⟨ha2_m, hbc2⟩
    dsimp only [Q1, Q2, Q3] at ha1_m hbc1 ha2_m hbc2
    rcases Finset.mem_sigma.mp hbc1 with ⟨hb1_m, hc1_m⟩
    rcases Finset.mem_sigma.mp hbc2 with ⟨hb2_m, hc2_m⟩
    dsimp only at hb1_m hc1_m hb2_m hc2_m
    have ha1_pr := (Finset.mem_filter.mp ha1_m).2
    have hb1_pr := (Finset.mem_filter.mp hb1_m).2
    have hc1_pr := (Finset.mem_filter.mp hc1_m).2
    have ha2_pr := (Finset.mem_filter.mp ha2_m).2
    have hb2_pr := (Finset.mem_filter.mp hb2_m).2
    have hc2_pr := (Finset.mem_filter.mp hc2_m).2
    have ha1_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp ha1_m).1
    have ha2_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp ha2_m).1
    have hb1_lt : b₁ < c₁ := lt_of_le_of_lt (le_max_left _ _) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hc1_m).1).1
    have hb2_lt : b₂ < c₂ := lt_of_le_of_lt (le_max_left _ _) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hc2_m).1).1
    have hy_b1 : y ≤ b₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb1_m).1).1; omega
    have hy_b2 : y ≤ b₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb2_m).1).1; omega
    have heq_assoc : a₁ * (b₁ * c₁) = a₂ * (b₂ * c₂) := by
      linarith [mul_assoc a₁ b₁ c₁, mul_assoc a₂ b₂ c₂]
    rcases isChenTriple_bilinear_decomp_and_coprime.2.1
      ⟨ha1_ioc.1, by omega, ha1_pr⟩ ⟨b₁, c₁, hb1_pr, hc1_pr, hy_b1, hb1_lt, rfl⟩
      ⟨ha2_ioc.1, by omega, ha2_pr⟩ ⟨b₂, c₂, hb2_pr, hc2_pr, hy_b2, hb2_lt, rfl⟩ heq_assoc with ⟨ha_eq, hbc_eq⟩
    subst ha_eq
    have hminFac : ∀ {p q : ℕ}, Nat.Prime p → Nat.Prime q → p < q → (p * q).minFac = p := by
      intro p q hp hq hpq
      have hmf_pr : Nat.Prime (p * q).minFac := Nat.minFac_prime (by have := hp.two_le; have := hq.two_le; nlinarith)
      have hmf_le : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
      rcases hmf_pr.dvd_mul.mp (Nat.minFac_dvd (p * q)) with h1 | h2
      · exact (hp.eq_one_or_self_of_dvd _ h1).resolve_left hmf_pr.ne_one
      · have := (hq.eq_one_or_self_of_dvd _ h2).resolve_left hmf_pr.ne_one; omega
    have hb_eq : b₁ = b₂ := by
      calc b₁ = (b₁ * c₁).minFac := (hminFac hb1_pr hc1_pr hb1_lt).symm
        _ = (b₂ * c₂).minFac := by rw [hbc_eq]
        _ = b₂ := hminFac hb2_pr hc2_pr hb2_lt
    subst hb_eq
    have hc_eq : c₁ = c₂ := Nat.eq_of_mul_eq_mul_left hb1_pr.pos hbc_eq
    subst hc_eq; rfl
  · rcases Finset.mem_filter.mp hn with ⟨hn_ioc, q₁, q₂, q₃, h1, h2, h3, hzq₁, hq₁y, hyq₂, hq₂₃, rfl⟩
    rcases Finset.mem_Ioc.mp hn_ioc with ⟨hgt_K1, hle_K2⟩
    have hq₂_sq : q₂ * q₂ ≤ K₂ / q₁ :=
      (Nat.le_div_iff_mul_le h1.pos).mpr (by
        calc (q₂ * q₂) * q₁ = q₁ * (q₂ * q₂) := mul_comm _ _
          _ ≤ q₁ * (q₂ * q₃) := Nat.mul_le_mul_left q₁ (Nat.mul_le_mul_left q₂ (le_of_lt hq₂₃))
          _ = q₁ * q₂ * q₃ := (mul_assoc q₁ q₂ q₃).symm
          _ ≤ K₂ := hle_K2)
    have hd_pos : 0 < q₁ * q₂ := Nat.mul_pos h1.pos h2.pos
    have hq₃_lo : K₁ / (q₁ * q₂) < q₃ :=
      (Nat.div_lt_iff_lt_mul hd_pos).mpr (by linarith [mul_comm q₃ (q₁ * q₂)])
    have hq₃_hi : q₃ ≤ K₂ / (q₁ * q₂) :=
      (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith [mul_comm q₃ (q₁ * q₂)])
    have hq₁_m : q₁ ∈ Q1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hzq₁, by omega⟩, h1⟩
    have hq₂_m : q₂ ∈ Q2 q₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, Nat.le_sqrt.mpr hq₂_sq⟩, h2⟩
    have hq₃_m : q₃ ∈ Q3 q₁ q₂ :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨max_lt hq₂₃ hq₃_lo, hq₃_hi⟩, h3⟩
    exact ⟨⟨q₁, ⟨q₂, q₃⟩⟩,
      Finset.mem_sigma.mpr ⟨hq₁_m, Finset.mem_sigma.mpr ⟨hq₂_m, hq₃_m⟩⟩,
      rfl⟩

private lemma q2CertT3_le_70000 : ∀ i ∈ List.range 48, q2CertT3.getD i 0 ≤ 70000 := by decide

private lemma chen_T_all_inner_q3_count_le
    {W X y q₁ q₂ : ℕ}
    (hW2 : 2 ≤ W) (hX1 : 1 ≤ X)
    (hy_big : 200000000 ≤ y - 1)
    (hq₁2 : 2 ≤ q₁) (hq₂_pr : Nat.Prime q₂) (hym1_q₂ : y - 1 < q₂)
    (hq₂_sq : q₂ * q₂ ≤ (2 * W * X + W + 1) / q₁)
    (hL1_sub_q2_ge : (200000000 : ℝ) ≤
      Real.log (((2 * W * X + W + 1 : ℕ) : ℝ) / (q₁ : ℝ)) - Real.log (q₂ : ℝ))
    (hPNT_y : ∀ M : ℕ, y ≤ M → M ≤ 2 * W * X + W + 1 →
      maxChebyshevThetaAPError (M : ℝ) 1 ≤ (1 / 600000000 : ℝ) * (M : ℝ)) :
    let K₁ : ℕ := W * X + W
    let K₂ : ℕ := 2 * W * X + W + 1
    let L₁ : ℝ := Real.log ((K₂ : ℝ) / (q₁ : ℝ))
    ((((Finset.Ioc (max q₂ (K₁ / (q₁ * q₂))) (K₂ / (q₁ * q₂))).filter Nat.Prime).card : ℕ) : ℝ) ≤
      (1 + 1 / 20000000 : ℝ) *
        (((W * X + 1 : ℕ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ) * (L₁ - Real.log (q₂ : ℝ)))) := by
  intro K₁ K₂ L₁
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK2_pos : (0 : ℝ) < (K₂ : ℝ) := Nat.cast_pos.mpr (by dsimp [K₂]; omega)
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂_pr.pos
  have hL1_sub : L₁ = Real.log (K₂ : ℝ) - Real.log (q₁ : ℝ) :=
    Real.log_div (ne_of_gt hK2_pos) (ne_of_gt hq1_pos)
  let A₃ := max q₂ (K₁ / (q₁ * q₂))
  let B₃ := K₂ / (q₁ * q₂)
  by_cases hBA3 : B₃ ≤ A₃
  · rw [Finset.Ioc_eq_empty (not_lt.mpr hBA3), Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    have : 0 < L₁ - Real.log (q₂ : ℝ) := by linarith only [hL1_sub_q2_ge]
    positivity
  have hlt3 : A₃ < B₃ := not_le.mp hBA3
  have hy_le_A3 : y ≤ A₃ := le_trans (by omega : y ≤ q₂) (le_max_left _ _)
  have hB3_le_K2 : B₃ ≤ K₂ := Nat.div_le_self K₂ _
  have htheta1_eq : ∀ N : ℕ,
      chebyshevThetaAP (N : ℝ) 1 1 = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) := by
    intro N; unfold chebyshevThetaAP; rw [Nat.floor_natCast]
    congr 1; ext p; simp [Nat.mod_one]
  have htheta_diff :
      (∑ q₃ ∈ (Finset.Ioc A₃ B₃).filter Nat.Prime, Real.log (q₃ : ℝ)) =
        chebyshevThetaAP (B₃ : ℝ) 1 1 - chebyshevThetaAP (A₃ : ℝ) 1 1 := by
    rw [htheta1_eq B₃, htheta1_eq A₃]
    have hu : ((Finset.Icc 1 A₃).filter Nat.Prime) ∪ ((Finset.Ioc A₃ B₃).filter Nat.Prime) =
        (Finset.Icc 1 B₃).filter Nat.Prime := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      exact ⟨by rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩,
        fun ⟨⟨h1, h2⟩, hp⟩ => if h : p ≤ A₃ then Or.inl ⟨⟨h1, h⟩, hp⟩ else Or.inr ⟨⟨by omega, h2⟩, hp⟩⟩
    have hdisj : Disjoint ((Finset.Icc 1 A₃).filter Nat.Prime) ((Finset.Ioc A₃ B₃).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
    have hs := Finset.sum_union hdisj (f := fun p : ℕ => Real.log (p : ℝ))
    rw [hu] at hs; linarith only [hs]
  have hB3_r_le : (B₃ : ℝ) ≤ 3 * (((W * X + 1 : ℕ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) := by
    have h1 : (B₃ : ℝ) ≤ (K₂ : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hq1_pos hq₂_pos)]
      have : B₃ * (q₁ * q₂) ≤ K₂ := Nat.div_mul_le_self K₂ (q₁ * q₂)
      exact_mod_cast this
    have hK2_3 : (K₂ : ℝ) ≤ 3 * ((W * X + 1 : ℕ) : ℝ) := by
      have : K₂ ≤ 3 * (W * X + 1) := by dsimp only [K₂]; nlinarith only [hW2, hX1]
      exact_mod_cast this
    calc (B₃ : ℝ) ≤ (K₂ : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := h1
      _ ≤ (3 * ((W * X + 1 : ℕ) : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ)) :=
          div_le_div_of_nonneg_right hK2_3 (by positivity)
      _ = 3 * (((W * X + 1 : ℕ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) := mul_div_assoc _ _ _
  have h1_le_ratio : (1 : ℝ) ≤ (1 / 50000000 : ℝ) * (((W * X + 1 : ℕ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) := by
    rw [mul_div_assoc', one_le_div (mul_pos hq1_pos hq₂_pos)]
    have hq_sq : q₁ * (q₂ * q₂) ≤ 3 * (W * X + 1) := by
      have h2 : q₁ * (q₂ * q₂) ≤ K₂ := by
        rw [mul_comm]; exact le_trans (Nat.mul_le_mul_right q₁ hq₂_sq) (Nat.div_mul_le_self K₂ q₁)
      exact le_trans h2 (by dsimp only [K₂]; nlinarith only [hW2, hX1])
    have h200M_q2 : 150000000 ≤ q₂ := by omega
    have hnat : 150000000 * (q₁ * q₂) ≤ 3 * (W * X + 1) := by
      calc 150000000 * (q₁ * q₂) = q₁ * (q₂ * 150000000) := by ring
        _ ≤ q₁ * (q₂ * q₂) := Nat.mul_le_mul_left q₁ (Nat.mul_le_mul_left q₂ h200M_q2)
        _ ≤ 3 * (W * X + 1) := hq_sq
    have hr : (150000000 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ≤ 3 * ((W * X + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith only [hr]
  have hBA3_diff : (B₃ : ℝ) - (A₃ : ℝ) ≤
      (1 + 1 / 50000000 : ℝ) * (((W * X + 1 : ℕ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) := by
    have hB_hi : (B₃ : ℝ) ≤ (K₂ : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hq1_pos hq₂_pos)]
      exact_mod_cast Nat.div_mul_le_self K₂ (q₁ * q₂)
    have hA_lo : (K₁ : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) - 1 ≤ (A₃ : ℝ) := by
      have h1 : (K₁ : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) ≤ (((K₁ / (q₁ * q₂) : ℕ) : ℝ) + 1) := by
        rw [div_le_iff₀ (mul_pos hq1_pos hq₂_pos)]
        have hlt_n : K₁ < (K₁ / (q₁ * q₂) + 1) * (q₁ * q₂) := by
          rw [add_one_mul]; exact Nat.lt_div_mul_add (Nat.mul_pos (by omega) hq₂_pr.pos)
        exact_mod_cast le_of_lt hlt_n
      have h2 : ((K₁ / (q₁ * q₂) : ℕ) : ℝ) ≤ (A₃ : ℝ) := by exact_mod_cast le_max_right q₂ _
      linarith only [h1, h2]
    have hK21 : (K₂ : ℝ) - (K₁ : ℝ) = ((W * X + 1 : ℕ) : ℝ) := by
      dsimp [K₂, K₁]; push_cast; ring
    have hsub_div : (K₂ : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) - (K₁ : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) =
        ((W * X + 1 : ℕ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      rw [← sub_div, hK21]
    linarith only [hB_hi, hA_lo, hsub_div, h1_le_ratio]
  have herr_B3 : chebyshevThetaAP (B₃ : ℝ) 1 1 - (B₃ : ℝ) ≤ (1 / 600000000 : ℝ) * (B₃ : ℝ) := by
    have h1 := (abs_le.mp (chebyshevThetaAP_error_le_max (B₃ : ℝ) le_rfl (Nat.coprime_one_left 1))).2
    rw [Nat.totient_one, Nat.cast_one, div_one] at h1
    exact le_trans h1 (hPNT_y B₃ (le_trans hy_le_A3 (le_of_lt hlt3)) hB3_le_K2)
  have herr_A3 : (A₃ : ℝ) - chebyshevThetaAP (A₃ : ℝ) 1 1 ≤ (1 / 600000000 : ℝ) * (B₃ : ℝ) := by
    have h1 := (abs_le.mp (chebyshevThetaAP_error_le_max (A₃ : ℝ) le_rfl (Nat.coprime_one_left 1))).1
    rw [Nat.totient_one, Nat.cast_one, div_one] at h1
    have h2 : (A₃ : ℝ) - chebyshevThetaAP (A₃ : ℝ) 1 1 ≤ maxChebyshevThetaAPError (A₃ : ℝ) 1 := by linarith only [h1]
    exact le_trans h2 (le_trans (hPNT_y A₃ hy_le_A3 (le_trans (le_of_lt hlt3) hB3_le_K2))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_lt hlt3) (by norm_num)))
  have htheta_hi :
      chebyshevThetaAP (B₃ : ℝ) 1 1 - chebyshevThetaAP (A₃ : ℝ) 1 1 ≤
        (1 + 3 / 100000000 : ℝ) * (((W * X + 1 : ℕ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) := by
    linarith only [hBA3_diff, herr_B3, herr_A3, hB3_r_le]
  have hlog_q3_lo : ∀ q₃ ∈ (Finset.Ioc A₃ B₃).filter Nat.Prime,
      (99999999 / 100000000 : ℝ) * (L₁ - Real.log (q₂ : ℝ)) ≤ Real.log (q₃ : ℝ) := by
    intro q₃ hq₃
    have hq₃_gt : K₁ / (q₁ * q₂) < q₃ :=
      lt_of_le_of_lt (le_max_right _ _) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₃).1).1
    have hq₃_pr : Nat.Prime q₃ := (Finset.mem_filter.mp hq₃).2
    have hK1_lt : K₁ < q₁ * q₂ * q₃ := by
      have h1 := (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by omega) hq₂_pr.pos)).mp hq₃_gt
      linarith only [h1, show q₃ * (q₁ * q₂) = q₁ * q₂ * q₃ from mul_comm q₃ (q₁ * q₂)]
    have hq₃_pos : (0 : ℝ) < (q₃ : ℝ) := Nat.cast_pos.mpr hq₃_pr.pos
    have hK2_le : (K₂ : ℝ) ≤ 3 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) := by
      have hn : K₂ ≤ 3 * (q₁ * q₂ * q₃) := by
        dsimp only [K₂, K₁] at hK1_lt ⊢
        nlinarith only [hW2, hX1, hK1_lt]
      calc (K₂ : ℝ) ≤ ((3 * (q₁ * q₂ * q₃) : ℕ) : ℝ) := Nat.cast_le.mpr hn
        _ = 3 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) := by push_cast; ring
    have hl := Real.log_le_log hK2_pos hK2_le
    rw [Real.log_mul (by norm_num) (ne_of_gt (mul_pos (mul_pos hq1_pos hq₂_pos) hq₃_pos)),
      Real.log_mul (ne_of_gt (mul_pos hq1_pos hq₂_pos)) (ne_of_gt hq₃_pos),
      Real.log_mul (ne_of_gt hq1_pos) (ne_of_gt hq₂_pos)] at hl
    have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith only [this]
    linarith only [hl, hL1_sub, hlog3, hL1_sub_q2_ge]
  have hcard_mul :
      (((99999999 / 100000000 : ℝ) * (L₁ - Real.log (q₂ : ℝ))) *
        ((((Finset.Ioc A₃ B₃).filter Nat.Prime).card : ℕ) : ℝ)) ≤
      chebyshevThetaAP (B₃ : ℝ) 1 1 - chebyshevThetaAP (A₃ : ℝ) 1 1 := by
    rw [← htheta_diff, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hlog_q3_lo
  have hden_pos : 0 < (99999999 / 100000000 : ℝ) * (L₁ - Real.log (q₂ : ℝ)) := by linarith only [hL1_sub_q2_ge]
  have hdiv_le :
      ((((Finset.Ioc A₃ B₃).filter Nat.Prime).card : ℕ) : ℝ) ≤
        ((1 + 3 / 100000000 : ℝ) / (99999999 / 100000000 : ℝ)) *
          (((W * X + 1 : ℕ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ) * (L₁ - Real.log (q₂ : ℝ)))) := by
    rw [← le_div_iff₀' hden_pos] at hcard_mul
    refine le_trans hcard_mul ?_
    have hrw : ((1 + 3 / 100000000 : ℝ) * (((W * X + 1 : ℕ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)))) /
        ((99999999 / 100000000 : ℝ) * (L₁ - Real.log (q₂ : ℝ))) =
      ((1 + 3 / 100000000 : ℝ) / (99999999 / 100000000 : ℝ)) *
        (((W * X + 1 : ℕ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ) * (L₁ - Real.log (q₂ : ℝ)))) := by
      field_simp
    rw [← hrw]
    exact div_le_div_of_nonneg_right htheta_hi (le_of_lt hden_pos)
  refine le_trans hdiv_le (mul_le_mul_of_nonneg_right (by norm_num) ?_)
  have : 0 < L₁ - Real.log (q₂ : ℝ) := by linarith only [hL1_sub_q2_ge]
  positivity

/-- Panelwise inner `(q₂, q₃)` prime-count bound for `T_all`:
on panel `j < 48` (`((4319520 + j * 243410 - 48) / 48000000) * LX ≤ ln q₁ ≤ ((4319520 + (j + 1) * 243410) / 48000000) * LX`),
bounding the `q₃`-count via `chebyshevThetaAP _ 1 1` + modulus-`1` PNT error and summing over `q₂`
via `mertens_stieltjes_decreasing_Ioc_le` with `g(x) = 1 / (x * (L₁ - x))` yields
`≤ ((q2CertT3.getD j 0 : ℝ) / 100000) * ((W * X + 1) / (q₁ * LX))`. -/
private lemma chen_T_all_inner_q2_q3_bound
    {W X y q₁ j : ℕ} {LX : ℝ}
    (hW2 : 2 ≤ W) (hX1 : 1 ≤ X)
    (hy_big : 200000000 ≤ y - 1)
    (hq₁2 : 2 ≤ q₁)
    (hLX : (2000000000 : ℝ) ≤ LX)
    (hly1_lo : (1 / 3 : ℝ) * LX ≤ Real.log ((y - 1 : ℕ) : ℝ))
    (hLK2_lo : (47990400 / 48000000 : ℝ) * LX ≤ Real.log ((2 * W * X + W + 1 : ℕ) : ℝ))
    (hLK2_hi : Real.log ((2 * W * X + W + 1 : ℕ) : ℝ) ≤ (1 + 1 / 10000 : ℝ) * LX)
    (hPNT_y : ∀ M : ℕ, y ≤ M → M ≤ 2 * W * X + W + 1 →
      maxChebyshevThetaAPError (M : ℝ) 1 ≤ (1 / 600000000 : ℝ) * (M : ℝ))
    (hj_lt : j < 48)
    (hlq1_lo : (((4319520 + j * 243410 - 48 : ℕ) : ℝ) / 48000000) * LX ≤ Real.log (q₁ : ℝ))
    (hlq1_hi : Real.log (q₁ : ℝ) ≤ (((4319520 + (j + 1) * 243410 : ℕ) : ℝ) / 48000000) * LX) :
    let K₁ : ℕ := W * X + W
    let K₂ : ℕ := 2 * W * X + W + 1
    (∑ q₂ ∈ (Finset.Ioc (y - 1) (Nat.sqrt (K₂ / q₁))).filter Nat.Prime,
      ((((Finset.Ioc (max q₂ (K₁ / (q₁ * q₂))) (K₂ / (q₁ * q₂))).filter Nat.Prime).card : ℕ) : ℝ)) ≤
    (((q2CertT3.getD j 0 : ℕ) : ℝ) / 100000) * (((W * X + 1 : ℕ) : ℝ) / ((q₁ : ℝ) * LX)) := by
  intro K₁ K₂
  let M₂ : ℕ := Nat.sqrt (K₂ / q₁)
  by_cases hM2_le : M₂ ≤ y - 1
  · rw [Finset.Ioc_eq_empty (not_lt.mpr hM2_le), Finset.filter_empty, Finset.sum_empty]
    have : 0 < LX := by linarith
    positivity
  have hlt_M2 : y - 1 < M₂ := not_le.mp hM2_le
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK2_pos : (0 : ℝ) < (K₂ : ℝ) := Nat.cast_pos.mpr (by dsimp [K₂]; omega)
  have hLX_pos : 0 < LX := by linarith
  let L₁ : ℝ := Real.log ((K₂ : ℝ) / (q₁ : ℝ))
  have hL1_sub : L₁ = Real.log (K₂ : ℝ) - Real.log (q₁ : ℝ) :=
    Real.log_div (ne_of_gt hK2_pos) (ne_of_gt hq1_pos)
  have hM2_sq_le : ((M₂ * M₂ : ℕ) : ℝ) ≤ (K₂ : ℝ) / (q₁ : ℝ) := by
    rw [le_div_iff₀ hq1_pos]
    have h1 : M₂ * M₂ ≤ K₂ / q₁ := Nat.sqrt_le (K₂ / q₁)
    have h2 : (M₂ * M₂) * q₁ ≤ K₂ := le_trans (Nat.mul_le_mul_right q₁ h1) (Nat.div_mul_le_self K₂ q₁)
    exact_mod_cast h2
  have h2logM2_le : 2 * Real.log (M₂ : ℝ) ≤ L₁ := by
    have hM2_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_mul] at hM2_sq_le
    have h1 := Real.log_le_log (mul_pos hM2_pos hM2_pos) hM2_sq_le
    rw [Real.log_mul (ne_of_gt hM2_pos) (ne_of_gt hM2_pos)] at h1
    dsimp [L₁]; linarith only [h1]
  have hly1_lt_M2 : Real.log ((y - 1 : ℕ) : ℝ) < Real.log (M₂ : ℝ) :=
    Real.log_lt_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hlt_M2)
  have hL1_pos : 0 < L₁ := by linarith only [hly1_lo, hly1_lt_M2, h2logM2_le, hLX]
  -- Step 1: Bound the inner `q₃`-count for each `q₂ ∈ (Ioc (y - 1) M₂).filter Prime`!
  have hq3_pt : ∀ q₂ ∈ (Finset.Ioc (y - 1) M₂).filter Nat.Prime,
      ((((Finset.Ioc (max q₂ (K₁ / (q₁ * q₂))) (K₂ / (q₁ * q₂))).filter Nat.Prime).card : ℕ) : ℝ) ≤
        (1 + 1 / 20000000 : ℝ) *
          (((W * X + 1 : ℕ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ) * (L₁ - Real.log (q₂ : ℝ)))) := by
    intro q₂ hq₂
    rcases Finset.mem_filter.mp hq₂ with ⟨hq₂_ioc, hq₂_pr⟩
    rcases Finset.mem_Ioc.mp hq₂_ioc with ⟨hym1_q₂, hq₂_M₂⟩
    have hlq2_hi : Real.log (q₂ : ℝ) ≤ Real.log (M₂ : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hq₂_pr.pos) (Nat.cast_le.mpr hq₂_M₂)
    exact chen_T_all_inner_q3_count_le hW2 hX1 hy_big hq₁2 hq₂_pr hym1_q₂
      (le_trans (Nat.mul_le_mul hq₂_M₂ hq₂_M₂) (Nat.sqrt_le _))
      (by linarith only [h2logM2_le, hlq2_hi, hly1_lt_M2, hly1_lo, hLX]) hPNT_y
  -- Step 2: Sum over `q₂ ∈ (Ioc (y - 1) M₂).filter Prime` via `mertens_stieltjes_decreasing_Ioc_le`!
  let g : ℝ → ℝ := fun x => 1 / (x * (L₁ - x))
  let G : ℝ → ℝ := fun x => (1 / L₁) * (Real.log x - Real.log (L₁ - x))
  have hx_bounds : ∀ x ∈ Set.Icc (Real.log ((y - 1 : ℕ) : ℝ)) (Real.log (M₂ : ℝ)),
      0 < x ∧ 0 < L₁ - x ∧ 2 * x ≤ L₁ := by
    intro x hx
    rcases hx with ⟨hx_lo, hx_hi⟩
    exact ⟨by linarith only [hx_lo, hly1_lo, hLX],
      by linarith only [hx_hi, h2logM2_le, hly1_lt_M2, hly1_lo, hLX],
      by linarith only [hx_hi, h2logM2_le]⟩
  have hg_nn : ∀ x ∈ Set.Icc (Real.log ((y - 1 : ℕ) : ℝ)) (Real.log (M₂ : ℝ)), 0 ≤ g x := by
    intro x hx; rcases hx_bounds x hx with ⟨h1, h2, _⟩; dsimp [g]; positivity
  have hg_anti : AntitoneOn g (Set.Icc (Real.log ((y - 1 : ℕ) : ℝ)) (Real.log (M₂ : ℝ))) := by
    intro x₁ hx₁ x₂ hx₂ h12
    rcases hx_bounds x₁ hx₁ with ⟨hx1_p, hL1_p, _⟩
    rcases hx_bounds x₂ hx₂ with ⟨hx2_p, hL2_p, h2x2⟩
    dsimp [g]
    refine one_div_le_one_div_of_le (mul_pos hx1_p hL1_p) ?_
    have hdiff : x₂ * (L₁ - x₂) - x₁ * (L₁ - x₁) = (x₂ - x₁) * (L₁ - x₁ - x₂) := by ring
    have hnn : 0 ≤ (x₂ - x₁) * (L₁ - x₁ - x₂) := mul_nonneg (by linarith) (by linarith)
    linarith only [hdiff, hnn]
  have hG_deriv : ∀ x ∈ Set.Icc (Real.log ((y - 1 : ℕ) : ℝ)) (Real.log (M₂ : ℝ)), HasDerivAt G (g x) x := by
    intro x hx
    rcases hx_bounds x hx with ⟨hx_p, hLx_p, _⟩
    have hd1 : HasDerivAt Real.log (1 / x) x := by
      simpa only [one_div] using Real.hasDerivAt_log (ne_of_gt hx_p)
    have hd_sub : HasDerivAt (fun t : ℝ => L₁ - t) (-1) x := by
      simpa using (hasDerivAt_const x L₁).sub (hasDerivAt_id x)
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (L₁ - t)) ((-1) / (L₁ - x)) x :=
      hd_sub.log (ne_of_gt hLx_p)
    have hd_comb := (hd1.sub hd2).const_mul (1 / L₁)
    refine hd_comb.congr_deriv ?_
    dsimp [g]
    have : x ≠ 0 := ne_of_gt hx_p
    have : L₁ - x ≠ 0 := ne_of_gt hLx_p
    have : L₁ ≠ 0 := ne_of_gt hL1_pos
    field_simp; ring
  have hmert := mertens_stieltjes_decreasing_Ioc_le (a := y - 1) (b := M₂)
    (by omega) (le_of_lt hlt_M2) g G hg_nn hg_anti hG_deriv
  have hq2_sum_le_mert :
      (∑ q₂ ∈ (Finset.Ioc (y - 1) M₂).filter Nat.Prime,
        (1 : ℝ) / ((q₂ : ℝ) * (L₁ - Real.log (q₂ : ℝ)))) ≤
      (1 + 1 / ((y - 1 : ℕ) : ℝ)) *
        (G (Real.log (M₂ : ℝ)) - G (Real.log ((y - 1 : ℕ) : ℝ)) +
          11 * g (Real.log ((y - 1 : ℕ) : ℝ))) := by
    refine le_trans (Finset.sum_le_sum fun q₂ hq₂ => ?_) hmert
    rcases Finset.mem_filter.mp hq₂ with ⟨hq₂_ioc, hq₂_pr⟩
    rcases Finset.mem_Ioc.mp hq₂_ioc with ⟨hym1_q₂, hq₂_M₂⟩
    have hlq2_pos : 0 < Real.log (q₂ : ℝ) :=
      Real.log_pos (by exact_mod_cast hq₂_pr.one_lt)
    have hL1_q2_pos : 0 < L₁ - Real.log (q₂ : ℝ) := by
      have hlq2_hi : Real.log (q₂ : ℝ) ≤ Real.log (M₂ : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hq₂_pr.pos) (by exact_mod_cast hq₂_M₂)
      linarith only [hlq2_hi, h2logM2_le, hly1_lt_M2, hly1_lo, hLX]
    have hgm : g (Real.log (q₂ : ℝ)) * Real.log (q₂ : ℝ) = 1 / (L₁ - Real.log (q₂ : ℝ)) := by
      dsimp [g]; have : Real.log (q₂ : ℝ) ≠ 0 := ne_of_gt hlq2_pos; field_simp
    rw [hgm, div_div, mul_comm (L₁ - Real.log (q₂ : ℝ)) ((q₂ : ℝ) - 1)]
    have hq2_ge2 : (2 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂_pr.two_le
    exact one_div_le_one_div_of_le (mul_pos (by linarith) hL1_q2_pos)
      (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hL1_q2_pos))
  -- Step 3: Compare with `checkPanelT3Nat j = true` (`q2CertT3.getD j 0`)!
  have hGM2_nonpos : G (Real.log (M₂ : ℝ)) ≤ 0 := by
    dsimp [G]
    have hM2_pos : 0 < Real.log (M₂ : ℝ) := lt_of_lt_of_le (by linarith only [hly1_lo, hLX]) (le_of_lt hly1_lt_M2)
    have hle := Real.log_le_log hM2_pos (by linarith only [h2logM2_le] : Real.log (M₂ : ℝ) ≤ L₁ - Real.log (M₂ : ℝ))
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [hle])
  have hcert : checkPanelT3Nat j = true := panelCertT3_nat_verified.1 j (List.mem_range.mpr hj_lt)
  unfold checkPanelT3Nat at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert.2 with ⟨hc2_ge1, hW_ge, hc2_nat⟩
  have hc2_le70k : q2CertT3.getD j 0 ≤ 70000 := q2CertT3_le_70000 j (List.mem_range.mpr hj_lt)
  obtain ⟨A_lo, hAlo_def⟩ : ∃ A_lo : ℕ, A_lo = 4319520 + j * 243410 - 48 := ⟨_, rfl⟩
  obtain ⟨B_hi, hBhi_def⟩ : ∃ B_hi : ℕ, B_hi = 4319520 + (j + 1) * 243410 := ⟨_, rfl⟩
  obtain ⟨W_num, hWn_def⟩ : ∃ W_num : ℕ, W_num = 96014400 - 3 * A_lo := ⟨_, rfl⟩
  obtain ⟨D_rem, hDr_def⟩ : ∃ D_rem : ℕ, D_rem = 47990400 - B_hi := ⟨_, rfl⟩
  rw [← hAlo_def] at hlq1_lo hW_ge hc2_nat
  rw [← hBhi_def] at hlq1_hi hc2_nat
  rw [← hWn_def] at hW_ge hc2_nat
  rw [← hDr_def] at hc2_nat
  have hDrem_pos : 0 < D_rem := by omega
  have hL1_lo_Drem : ((D_rem : ℝ) / 48000000) * LX ≤ L₁ := by
    have hDr_cast : (D_rem : ℝ) = 47990400 - (B_hi : ℝ) := by
      rw [hDr_def, Nat.cast_sub (by omega : B_hi ≤ 47990400)]; push_cast; rfl
    rw [hDr_cast, hL1_sub]; linarith only [hLK2_lo, hlq1_hi]
  have hL1_hi_Alo : L₁ ≤ ((1 + 1 / 10000 : ℝ) - (A_lo : ℝ) / 48000000) * LX := by
    rw [hL1_sub]; linarith only [hLK2_hi, hlq1_lo]
  have hneg_Gy1 :
      -G (Real.log ((y - 1 : ℕ) : ℝ)) ≤
        (1 / LX) * ((((q2CertT3.getD j 0 : ℕ) : ℝ) - 1) / 100000) := by
    have hly1_pos : 0 < Real.log ((y - 1 : ℕ) : ℝ) := by linarith only [hly1_lo, hLX]
    have hL1_y1_ge : Real.log ((y - 1 : ℕ) : ℝ) ≤ L₁ - Real.log ((y - 1 : ℕ) : ℝ) := by
      linarith only [hly1_lt_M2, h2logM2_le]
    have hrat_ge1 : (1 : ℝ) ≤ (L₁ - Real.log ((y - 1 : ℕ) : ℝ)) / Real.log ((y - 1 : ℕ) : ℝ) :=
      (one_le_div hly1_pos).mpr hL1_y1_ge
    have hrat_le_W :
        (L₁ - Real.log ((y - 1 : ℕ) : ℝ)) / Real.log ((y - 1 : ℕ) : ℝ) ≤
          (W_num : ℝ) / 48000000 := by
      have h1 : (L₁ - Real.log ((y - 1 : ℕ) : ℝ)) / Real.log ((y - 1 : ℕ) : ℝ) =
          L₁ / Real.log ((y - 1 : ℕ) : ℝ) - 1 := by
        have : Real.log ((y - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hly1_pos; field_simp
      rw [h1]
      have h2 : L₁ / Real.log ((y - 1 : ℕ) : ℝ) ≤
          (((1 + 1 / 10000 : ℝ) - (A_lo : ℝ) / 48000000) * LX) / ((1 / 3 : ℝ) * LX) :=
        div_le_div₀ (le_trans (le_of_lt hL1_pos) hL1_hi_Alo) hL1_hi_Alo (by linarith only [hLX_pos]) hly1_lo
      have hWn_cast : (W_num : ℝ) = 96014400 - 3 * (A_lo : ℝ) := by
        rw [hWn_def, Nat.cast_sub (by omega : 3 * A_lo ≤ 96014400)]; push_cast; rfl
      have h3 : (((1 + 1 / 10000 : ℝ) - (A_lo : ℝ) / 48000000) * LX) / ((1 / 3 : ℝ) * LX) - 1 =
          (W_num : ℝ) / 48000000 := by
        rw [hWn_cast]; have : LX ≠ 0 := ne_of_gt hLX_pos; field_simp; ring
      linarith only [h2, h3]
    have hG_eq : -G (Real.log ((y - 1 : ℕ) : ℝ)) =
        (1 / L₁) * Real.log ((L₁ - Real.log ((y - 1 : ℕ) : ℝ)) / Real.log ((y - 1 : ℕ) : ℝ)) := by
      dsimp [G]
      rw [Real.log_div (ne_of_gt (lt_of_lt_of_le hly1_pos hL1_y1_ge)) (ne_of_gt hly1_pos)]
      ring
    rw [hG_eq]
    have hlog_le_lr :
        Real.log ((L₁ - Real.log ((y - 1 : ℕ) : ℝ)) / Real.log ((y - 1 : ℕ) : ℝ)) ≤
          logRat3 ((W_num : ℝ) / ((48000000 : ℕ) : ℝ)) :=
      le_trans (log_le_logRat3.2.1 hrat_ge1)
        (log_le_logRat3.2.2.1 (lt_of_lt_of_le zero_lt_one hrat_ge1) (by simpa using hrat_le_W))
    have hinv_L1 : 1 / L₁ ≤ (1 / LX) * (48000000 / (D_rem : ℝ)) := by
      have hDr_r : (0 : ℝ) < (D_rem : ℝ) := Nat.cast_pos.mpr hDrem_pos
      have heq : (1 / LX) * (48000000 / (D_rem : ℝ)) = 1 / (((D_rem : ℝ) / 48000000) * LX) := by
        have : LX ≠ 0 := ne_of_gt hLX_pos; have : (D_rem : ℝ) ≠ 0 := ne_of_gt hDr_r; field_simp
      rw [heq]
      exact one_div_le_one_div_of_le (by positivity) hL1_lo_Drem
    have hlr_le_c2 :
        (48000000 / (D_rem : ℝ)) * logRat3 ((W_num : ℝ) / ((48000000 : ℕ) : ℝ)) ≤
          (((q2CertT3.getD j 0 : ℕ) : ℝ) - 1) / 100000 := by
      rw [← lrNumNat_cast_eq hW_ge (by omega)]
      have hden_pos : (0 : ℝ) < ((lrDenNat W_num 48000000 : ℕ) : ℝ) := by
        unfold lrDenNat; have hWp : 0 < W_num := by omega
        exact_mod_cast (by positivity : 0 < 6 * W_num * 48000000 * (W_num + 48000000))
      have hDr_r : (0 : ℝ) < (D_rem : ℝ) := Nat.cast_pos.mpr hDrem_pos
      have hc2_r : ((100000 * lrNumNat W_num 48000000 * 48000000 : ℕ) : ℝ) ≤
          (((q2CertT3.getD j 0 - 1) * lrDenNat W_num 48000000 * D_rem : ℕ) : ℝ) := by
        exact_mod_cast hc2_nat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hc2_ge1] at hc2_r
      push_cast at hc2_r
      have hrw : (48000000 / (D_rem : ℝ)) *
          (((lrNumNat W_num 48000000 : ℕ) : ℝ) / ((lrDenNat W_num 48000000 : ℕ) : ℝ)) =
        (48000000 * ((lrNumNat W_num 48000000 : ℕ) : ℝ)) /
          ((D_rem : ℝ) * ((lrDenNat W_num 48000000 : ℕ) : ℝ)) := by ring
      rw [hrw, div_le_div_iff₀ (mul_pos hDr_r hden_pos) (by norm_num)]
      nlinarith only [hc2_r]
    have hlog_nn : 0 ≤ Real.log ((L₁ - Real.log ((y - 1 : ℕ) : ℝ)) / Real.log ((y - 1 : ℕ) : ℝ)) :=
      Real.log_nonneg hrat_ge1
    calc (1 / L₁) * Real.log ((L₁ - Real.log ((y - 1 : ℕ) : ℝ)) / Real.log ((y - 1 : ℕ) : ℝ))
        ≤ ((1 / LX) * (48000000 / (D_rem : ℝ))) * logRat3 ((W_num : ℝ) / ((48000000 : ℕ) : ℝ)) :=
          mul_le_mul hinv_L1 hlog_le_lr hlog_nn (by positivity)
      _ = (1 / LX) * ((48000000 / (D_rem : ℝ)) * logRat3 ((W_num : ℝ) / ((48000000 : ℕ) : ℝ))) := mul_assoc _ _ _
      _ ≤ (1 / LX) * ((((q2CertT3.getD j 0 : ℕ) : ℝ) - 1) / 100000) :=
          mul_le_mul_of_nonneg_left hlr_le_c2 (by positivity)
  have h11g_le : 11 * g (Real.log ((y - 1 : ℕ) : ℝ)) ≤ (1 / LX) * (1 / 20000000 : ℝ) := by
    dsimp [g]
    have hly1_pos : 0 < Real.log ((y - 1 : ℕ) : ℝ) := by linarith only [hly1_lo, hLX]
    have hL1_y1_ge : (1 / 3 : ℝ) * LX ≤ L₁ - Real.log ((y - 1 : ℕ) : ℝ) := by
      linarith only [hly1_lo, hly1_lt_M2, h2logM2_le]
    have hprod_ge : ((1 / 9 : ℝ) * LX) * LX ≤ Real.log ((y - 1 : ℕ) : ℝ) * (L₁ - Real.log ((y - 1 : ℕ) : ℝ)) := by
      calc ((1 / 9 : ℝ) * LX) * LX = ((1 / 3 : ℝ) * LX) * ((1 / 3 : ℝ) * LX) := by ring
        _ ≤ Real.log ((y - 1 : ℕ) : ℝ) * (L₁ - Real.log ((y - 1 : ℕ) : ℝ)) :=
            mul_le_mul hly1_lo hL1_y1_ge (by linarith only [hLX_pos]) (le_of_lt hly1_pos)
    rw [mul_one_div, one_div_mul_one_div,
      div_le_div_iff₀ (mul_pos hly1_pos (by linarith only [hL1_y1_ge, hLX_pos])) (mul_pos hLX_pos (by norm_num))]
    nlinarith only [hprod_ge, hLX]
  have h1_ym1 : 1 + 1 / ((y - 1 : ℕ) : ℝ) ≤ 1 + 1 / 200000000 := by
    have : (200000000 : ℝ) ≤ ((y - 1 : ℕ) : ℝ) := by exact_mod_cast hy_big
    have hd : 1 / ((y - 1 : ℕ) : ℝ) ≤ 1 / 200000000 := one_div_le_one_div_of_le (by norm_num) this
    linarith only [hd]
  have hq2_tot :
      (1 + 1 / 20000000 : ℝ) *
        (∑ q₂ ∈ (Finset.Ioc (y - 1) M₂).filter Nat.Prime,
          (1 : ℝ) / ((q₂ : ℝ) * (L₁ - Real.log (q₂ : ℝ)))) ≤
      (((q2CertT3.getD j 0 : ℕ) : ℝ) / 100000) * (1 / LX) := by
    have hbr_nn : 0 ≤ G (Real.log (M₂ : ℝ)) - G (Real.log ((y - 1 : ℕ) : ℝ)) + 11 * g (Real.log ((y - 1 : ℕ) : ℝ)) := by
      have hsum_nn : 0 ≤ ∑ q₂ ∈ (Finset.Ioc (y - 1) M₂).filter Nat.Prime,
          (1 : ℝ) / ((q₂ : ℝ) * (L₁ - Real.log (q₂ : ℝ))) :=
        Finset.sum_nonneg fun q₂ hq₂ => by
          have hlq2_hi : Real.log (q₂ : ℝ) ≤ Real.log (M₂ : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_filter.mp hq₂).2.pos)
              (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1).2)
          have : 0 < L₁ - Real.log (q₂ : ℝ) := by linarith only [hlq2_hi, h2logM2_le, hly1_lt_M2, hly1_lo, hLX]
          positivity
      by_contra hlt; push_neg at hlt
      have hneg := mul_neg_of_pos_of_neg (by positivity : 0 < 1 + 1 / ((y - 1 : ℕ) : ℝ)) hlt
      linarith only [hneg, hsum_nn, hq2_sum_le_mert]
    have hinner :
        G (Real.log (M₂ : ℝ)) - G (Real.log ((y - 1 : ℕ) : ℝ)) + 11 * g (Real.log ((y - 1 : ℕ) : ℝ)) ≤
          (1 / LX) * ((((q2CertT3.getD j 0 : ℕ) : ℝ) - 1) / 100000 + 1 / 20000000) := by
      linarith only [hGM2_nonpos, hneg_Gy1, h11g_le]
    have hm1 := le_trans hq2_sum_le_mert (mul_le_mul h1_ym1 hinner hbr_nn (by norm_num))
    have hm2 := mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 20000000)
    have hc2_r70k : ((q2CertT3.getD j 0 : ℕ) : ℝ) ≤ 70000 := by exact_mod_cast hc2_le70k
    have hc2_r1 : (1 : ℝ) ≤ ((q2CertT3.getD j 0 : ℕ) : ℝ) := by exact_mod_cast hc2_ge1
    have hcoeff :
        (1 + 1 / 20000000 : ℝ) * (1 + 1 / 200000000 : ℝ) *
          ((((q2CertT3.getD j 0 : ℕ) : ℝ) - 1) / 100000 + 1 / 20000000) ≤
        ((q2CertT3.getD j 0 : ℕ) : ℝ) / 100000 := by
      linarith only [hc2_r70k, hc2_r1]
    calc (1 + 1 / 20000000 : ℝ) *
            (∑ q₂ ∈ (Finset.Ioc (y - 1) M₂).filter Nat.Prime,
              (1 : ℝ) / ((q₂ : ℝ) * (L₁ - Real.log (q₂ : ℝ))))
        ≤ (1 + 1 / 20000000 : ℝ) * ((1 + 1 / 200000000 : ℝ) *
            ((1 / LX) * ((((q2CertT3.getD j 0 : ℕ) : ℝ) - 1) / 100000 + 1 / 20000000))) := hm2
      _ = ((1 + 1 / 20000000 : ℝ) * (1 + 1 / 200000000 : ℝ) *
            ((((q2CertT3.getD j 0 : ℕ) : ℝ) - 1) / 100000 + 1 / 20000000)) * (1 / LX) := by ring
      _ ≤ (((q2CertT3.getD j 0 : ℕ) : ℝ) / 100000) * (1 / LX) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
  calc (∑ q₂ ∈ (Finset.Ioc (y - 1) M₂).filter Nat.Prime,
          ((((Finset.Ioc (max q₂ (K₁ / (q₁ * q₂))) (K₂ / (q₁ * q₂))).filter Nat.Prime).card : ℕ) : ℝ))
      ≤ ∑ q₂ ∈ (Finset.Ioc (y - 1) M₂).filter Nat.Prime,
          (1 + 1 / 20000000 : ℝ) *
            (((W * X + 1 : ℕ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ) * (L₁ - Real.log (q₂ : ℝ)))) :=
        Finset.sum_le_sum hq3_pt
    _ = (((W * X + 1 : ℕ) : ℝ) / (q₁ : ℝ)) *
          ((1 + 1 / 20000000 : ℝ) *
            ∑ q₂ ∈ (Finset.Ioc (y - 1) M₂).filter Nat.Prime,
              (1 : ℝ) / ((q₂ : ℝ) * (L₁ - Real.log (q₂ : ℝ)))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        rw [mul_assoc (q₁ : ℝ), ← div_div]
        ring
    _ ≤ (((W * X + 1 : ℕ) : ℝ) / (q₁ : ℝ)) * ((((q2CertT3.getD j 0 : ℕ) : ℝ) / 100000) * (1 / LX)) :=
        mul_le_mul_of_nonneg_left hq2_tot (by positivity)
    _ = (((q2CertT3.getD j 0 : ℕ) : ℝ) / 100000) * (((W * X + 1 : ℕ) : ℝ) / ((q₁ : ℝ) * LX)) := by
        have : (q₁ : ℝ) ≠ 0 := ne_of_gt hq1_pos; have : LX ≠ 0 := ne_of_gt hLX_pos; field_simp

/-- **48-Panel Certified PNT Majorant for `T_all = ∑_{n ∈ Ioc K₁ K₂} f_chen z y n`**:
Combines `chen_T_all_exact_triple_sum`, `finset_Ioc_log_panel_partition` (`N = 48`),
`chen_T_all_inner_q2_q3_bound`, and `panelCertT3_nat_verified` (`≤ 566 * 100000000`) to prove
`∑_{n ∈ Ioc K₁ K₂} f_chen z y n ≤ (566 / 1000) * ((W * X + 1) / Real.log X)`. -/
lemma chen_T_all_48panel_upper_bound
    {w₀ W X z y : ℕ}
    (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ))
    (hW2 : 2 ≤ W) (hX1 : 1 ≤ X)
    (hLX : (2000000000 : ℝ) ≤ Real.log (X : ℝ))
    (hwz : w₀ ≤ z) (hzy : z < y)
    (hlz_lo : (719920 / 8000000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z : ℝ))
    (hly1_lo : (1 / 3 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((y - 1 : ℕ) : ℝ))
    (hly_hi : Real.log (y : ℝ) ≤ (2667200 / 8000000 : ℝ) * Real.log (X : ℝ))
    (hLK2_hi : Real.log ((2 * W * X + W + 1 : ℕ) : ℝ) ≤ (1 + 1 / 10000 : ℝ) * Real.log (X : ℝ))
    (hPNT_y : ∀ M : ℕ, y ≤ M → M ≤ 2 * W * X + W + 1 →
      maxChebyshevThetaAPError (M : ℝ) 1 ≤ (1 / 600000000 : ℝ) * (M : ℝ)) :
    (∑ n ∈ Finset.Ioc (W * X + W) (2 * W * X + W + 1), f_chen z y n) ≤
      (566 / 1000 : ℝ) * (((W * X + 1 : ℕ) : ℝ) / Real.log (X : ℝ)) := by
  rcases w0_large_cutoff_estimates hw₀ with ⟨hw₀_ge, _, _, _⟩
  let K₁ : ℕ := W * X + W
  let K₂ : ℕ := 2 * W * X + W + 1
  let LX : ℝ := Real.log (X : ℝ)
  have hLX_pos : 0 < LX := by dsimp [LX]; linarith only [hLX]
  have hLK2_lo : (47990400 / 48000000 : ℝ) * LX ≤ Real.log (K₂ : ℝ) := by
    have hXK2 : LX ≤ Real.log (K₂ : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hX1) (by exact_mod_cast (show X ≤ K₂ by dsimp [K₂]; nlinarith))
    linarith only [hXK2, hLX_pos]
  rw [chen_T_all_exact_triple_sum (by omega) hzy (by nlinarith) (by nlinarith)]
  let uT3 : ℕ → ℝ := fun j => ((4319520 + j * 243410 : ℕ) : ℝ) / 48000000
  have hpart := finset_Ioc_log_panel_partition (A := z) (B := y - 1) (LX := LX)
    (by omega : 200000000 ≤ z) (by omega : z ≤ y - 1) hLX 48 uT3
    (fun j _ => by
      dsimp [uT3]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (by omega : 4319520 + j * 243410 ≤ 4319520 + (j + 1) * 243410)) (by norm_num))
    (by dsimp [uT3, LX]; linarith only [hlz_lo])
    (by
      dsimp [uT3, LX]
      have h1 : Real.log ((y - 1 : ℕ) : ℝ) ≤ Real.log (y : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : y - 1 ≤ y))
      linarith only [h1, hly_hi])
    (fun j _ => by
      dsimp [uT3]
      have : (4319520 : ℝ) ≤ ((4319520 + j * 243410 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
      linarith)
    (fun q₁ => ∑ q₂ ∈ (Finset.Ioc (y - 1) (Nat.sqrt (K₂ / q₁))).filter Nat.Prime,
      ((((Finset.Ioc (max q₂ (K₁ / (q₁ * q₂))) (K₂ / (q₁ * q₂))).filter Nat.Prime).card : ℕ) : ℝ))
  rcases hpart with ⟨hsum_eq, hpanel_spec⟩
  let cut : ℕ → ℕ := fun j => max z (min (y - 1) (Nat.floor (Real.exp (uT3 j * LX))))
  rw [hsum_eq]
  have hpanel_le : ∀ j ∈ Finset.range 48,
      (∑ q₁ ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime,
        ∑ q₂ ∈ (Finset.Ioc (y - 1) (Nat.sqrt (K₂ / q₁))).filter Nat.Prime,
          ((((Finset.Ioc (max q₂ (K₁ / (q₁ * q₂))) (K₂ / (q₁ * q₂))).filter Nat.Prime).card : ℕ) : ℝ)) ≤
      (((lr1CertT3.getD j 0 * q2CertT3.getD j 0 : ℕ) : ℝ) / 100000000000) *
        (((W * X + 1 : ℕ) : ℝ) / LX) := by
    intro j hj
    have hj_lt : j < 48 := Finset.mem_range.mp hj
    by_cases hlt : cut j < cut (j + 1)
    · rcases hpanel_spec j hj_lt hlt with ⟨hcj_ge, _, hcj_lo, hcj1_hi, hsum_inv⟩
      have hcert : checkPanelT3Nat j = true := panelCertT3_nat_verified.1 j (List.mem_range.mpr hj_lt)
      unfold checkPanelT3Nat at hcert
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
      rcases hcert.1 with ⟨hc1_ge10, hBA, hlr1_nat⟩
      obtain ⟨A_lo, hAlo_def⟩ : ∃ A_lo : ℕ, A_lo = 4319520 + j * 243410 - 48 := ⟨_, rfl⟩
      obtain ⟨B_hi, hBhi_def⟩ : ∃ B_hi : ℕ, B_hi = 4319520 + (j + 1) * 243410 := ⟨_, rfl⟩
      rw [← hAlo_def, ← hBhi_def] at hBA hlr1_nat
      have hAlo_pos : 0 < A_lo := by omega
      have hrat_eq : uT3 (j + 1) / (uT3 j - 1 / 1000000) = (B_hi : ℝ) / (A_lo : ℝ) := by
        dsimp only [uT3]
        have hsub : ((4319520 + j * 243410 : ℕ) : ℝ) / 48000000 - 1 / 1000000 = (A_lo : ℝ) / 48000000 := by
          rw [hAlo_def, Nat.cast_sub (by omega : 48 ≤ 4319520 + j * 243410)]; push_cast; ring
        rw [hsub, ← hBhi_def, div_div_div_cancel_right₀ (by norm_num : (48000000 : ℝ) ≠ 0)]
      have hlr1_bound :
          (∑ q₁ ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime, (1 : ℝ) / (q₁ : ℝ)) ≤
            ((lr1CertT3.getD j 0 : ℕ) : ℝ) / 1000000 := by
        have h12 : (∑ q₁ ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime, (1 : ℝ) / (q₁ : ℝ)) ≤
            ∑ q₁ ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime, (1 : ℝ) / ((q₁ : ℝ) - 2) := by
          refine Finset.sum_le_sum fun q₁ hq₁ => ?_
          have hq3 : (3 : ℝ) ≤ (q₁ : ℝ) := by
            have := lt_of_le_of_lt hcj_ge (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).1
            exact_mod_cast (by omega : 3 ≤ q₁)
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
        refine le_trans h12 (le_trans hsum_inv ?_)
        rw [hrat_eq, ← lrNumNat_cast_eq hBA hAlo_pos]
        have hden_pos : (0 : ℝ) < ((lrDenNat B_hi A_lo : ℕ) : ℝ) := by
          unfold lrDenNat; have hBp : 0 < B_hi := by omega
          exact_mod_cast (by positivity : 0 < 6 * B_hi * A_lo * (B_hi + A_lo))
        have hnat_r : ((1000000 * lrNumNat B_hi A_lo : ℕ) : ℝ) ≤
            (((lr1CertT3.getD j 0 - 10) * lrDenNat B_hi A_lo : ℕ) : ℝ) := by
          exact_mod_cast hlr1_nat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hc1_ge10] at hnat_r
        push_cast at hnat_r
        have hdiv : ((lrNumNat B_hi A_lo : ℕ) : ℝ) / ((lrDenNat B_hi A_lo : ℕ) : ℝ) ≤
            (((lr1CertT3.getD j 0 : ℕ) : ℝ) - 10) / 1000000 := by
          rw [div_le_div_iff₀ hden_pos (by norm_num)]; nlinarith only [hnat_r]
        linarith only [hdiv]
      have hq2_pt : ∀ q₁ ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime,
          (∑ q₂ ∈ (Finset.Ioc (y - 1) (Nat.sqrt (K₂ / q₁))).filter Nat.Prime,
            ((((Finset.Ioc (max q₂ (K₁ / (q₁ * q₂))) (K₂ / (q₁ * q₂))).filter Nat.Prime).card : ℕ) : ℝ)) ≤
          (((q2CertT3.getD j 0 : ℕ) : ℝ) / 100000) * (((W * X + 1 : ℕ) : ℝ) / LX) * ((1 : ℝ) / (q₁ : ℝ)) := by
        intro q₁ hq₁
        rcases Finset.mem_filter.mp hq₁ with ⟨hq₁_ioc, hq₁_pr⟩
        rcases Finset.mem_Ioc.mp hq₁_ioc with ⟨hq₁_gt, hq₁_le⟩
        have hlq1_lo : (((4319520 + j * 243410 - 48 : ℕ) : ℝ) / 48000000) * LX ≤ Real.log (q₁ : ℝ) := by
          have hsub : uT3 j - 1 / 1000000 = ((4319520 + j * 243410 - 48 : ℕ) : ℝ) / 48000000 := by
            dsimp [uT3]; rw [Nat.cast_sub (by omega : 48 ≤ 4319520 + j * 243410)]; push_cast; ring
          exact le_trans (by rw [← hsub]; exact hcj_lo)
            (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast le_of_lt hq₁_gt))
        have hlq1_hi : Real.log (q₁ : ℝ) ≤ (((4319520 + (j + 1) * 243410 : ℕ) : ℝ) / 48000000) * LX :=
          le_trans (Real.log_le_log (Nat.cast_pos.mpr hq₁_pr.pos) (Nat.cast_le.mpr hq₁_le))
            (by simpa only [uT3] using hcj1_hi)
        have hb := chen_T_all_inner_q2_q3_bound hW2 hX1 (by omega) hq₁_pr.two_le hLX
          hly1_lo hLK2_lo hLK2_hi hPNT_y hj_lt hlq1_lo hlq1_hi
        refine le_trans hb (le_of_eq ?_)
        have : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁_pr.ne_zero
        have : LX ≠ 0 := ne_of_gt hLX_pos
        field_simp; ring
      calc (∑ q₁ ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime, _)
          ≤ ∑ q₁ ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime,
              ((((q2CertT3.getD j 0 : ℕ) : ℝ) / 100000) * (((W * X + 1 : ℕ) : ℝ) / LX)) * ((1 : ℝ) / (q₁ : ℝ)) :=
            Finset.sum_le_sum hq2_pt
        _ = ((((q2CertT3.getD j 0 : ℕ) : ℝ) / 100000) * (((W * X + 1 : ℕ) : ℝ) / LX)) *
              (∑ q₁ ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime, (1 : ℝ) / (q₁ : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((((q2CertT3.getD j 0 : ℕ) : ℝ) / 100000) * (((W * X + 1 : ℕ) : ℝ) / LX)) *
              (((lr1CertT3.getD j 0 : ℕ) : ℝ) / 1000000) :=
            mul_le_mul_of_nonneg_left hlr1_bound (by positivity)
        _ = (((lr1CertT3.getD j 0 * q2CertT3.getD j 0 : ℕ) : ℝ) / 100000000000) *
              (((W * X + 1 : ℕ) : ℝ) / LX) := by push_cast; ring
    · rw [Finset.Ioc_eq_empty hlt, Finset.filter_empty, Finset.sum_empty]
      positivity
  have hsum48 :
      (∑ j ∈ Finset.range 48, (((lr1CertT3.getD j 0 * q2CertT3.getD j 0 : ℕ) : ℝ) / 100000000000)) ≤
        566 / 1000 := by
    rw [← Finset.sum_div]
    have hlist_eq : ∀ n : ℕ,
        (∑ j ∈ Finset.range n, ((lr1CertT3.getD j 0 * q2CertT3.getD j 0 : ℕ) : ℝ)) =
        ((((List.range n).map (fun j => lr1CertT3.getD j 0 * q2CertT3.getD j 0)).sum : ℕ) : ℝ) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp
    rw [hlist_eq 48]
    have htot : ((((List.range 48).map (fun j => lr1CertT3.getD j 0 * q2CertT3.getD j 0)).sum : ℕ) : ℝ) ≤
        56600000000 := by exact_mod_cast panelCertT3_nat_verified.2
    rw [div_le_iff₀ (by norm_num)]
    linarith only [htot]
  calc (∑ j ∈ Finset.range 48, ∑ q₁ ∈ (Finset.Ioc (cut j) (cut (j + 1))).filter Nat.Prime, _)
      ≤ ∑ j ∈ Finset.range 48,
          (((lr1CertT3.getD j 0 * q2CertT3.getD j 0 : ℕ) : ℝ) / 100000000000) *
            (((W * X + 1 : ℕ) : ℝ) / LX) := Finset.sum_le_sum hpanel_le
    _ = (∑ j ∈ Finset.range 48, (((lr1CertT3.getD j 0 * q2CertT3.getD j 0 : ℕ) : ℝ) / 100000000000)) *
          (((W * X + 1 : ℕ) : ℝ) / LX) := (Finset.sum_mul _ _ _).symm
    _ ≤ (566 / 1000 : ℝ) * (((W * X + 1 : ℕ) : ℝ) / LX) :=
        mul_le_mul_of_nonneg_right hsum48 (by positivity)

/-- **Injective `W`-Trick Progression Transfer for Chen's Degree-`3` Rosser + Switched `P_2` Weight**:
For arbitrary `w₀ ≥ 5`, `W = ∏_{2 ≤ p ≤ w₀, Prime p} p`, `w₀ ≤ z < y ≤ D`, and `1 ≤ X`, defines Chen's
pointwise switched sieve weight `wt_chen m` on `n = W * m + W + 1` (`p = W * m + (W - 1)`), proving:
1. Non-`z`-rough annihilation: `(W * m + W + 1).minFac ≤ z → wt_chen m ≤ 0`;
2. `z`-rough upper bounds against Chen's Buchstab–Möbius `P_2` expression and `mPrimeLog m`;
3. Cauchy–Schwarz-free injective progression lower bound via `wTrick_shifted_div_prime_log_approx`
   on pairwise-disjoint modulus fibers `S_fiber q ⊆ Finset.Icc 1 (W * D)`. -/
lemma chen_P2_injective_wTrick_lower_transfer
    {w₀ W X D z y : ℕ}
    (hw₀5 : 5 ≤ w₀)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w₀).filter Nat.Prime, p)
    (hX1 : 1 ≤ X) (hwz : w₀ ≤ z) (hzy : z < y) (hyD : y ≤ D) :
    let L : List ℕ := rosserPrimeList w₀ z
    let P_zy : Finset ℕ := (Finset.Ioo z y).filter Nat.Prime
    let mPrimeLog : ℕ → ℝ := fun m =>
      if Nat.Prime (W * m + (W - 1)) then Real.log ((W * m + (W - 1) : ℕ) : ℝ) else 0
    let wt_chen : ℕ → ℝ := fun m =>
      (rosserListSieveSum false 3 D 1 L (W * m + W + 1) -
        (1 / 2 : ℝ) * ∑ q ∈ P_zy,
          (if q ∣ (W * m + W + 1) then rosserListSieveSum true 3 (D / q) 1 L (W * m + W + 1) else 0) -
        (1 / 2 : ℝ) * f_chen z y (W * m + W + 1)) * mPrimeLog m
    let Y₂ : ℝ := ((2 * W * X + (W - 1) : ℕ) : ℝ)
    let Y₁ : ℝ := ((W * X + (W - 1) - 1 : ℕ) : ℝ)
    (∀ m : ℕ, (W * m + W + 1).minFac ≤ z → wt_chen m ≤ 0) ∧
    (∀ m : ℕ, z < (W * m + W + 1).minFac →
      wt_chen m ≤
        (1 - (1 / 2 : ℝ) *
            ((((Finset.Ioo z y).filter (fun q => Nat.Prime q ∧ q ∣ (W * m + W + 1))).card : ℕ) : ℝ) -
          (1 / 2 : ℝ) * f_chen z y (W * m + W + 1)) * mPrimeLog m ∧
      wt_chen m ≤ mPrimeLog m) ∧
    (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
        (rosserListMainTerm false 3 D 1 L -
          (1 / 2 : ℝ) * ∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
            ((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 3 (D / q) 1 L) -
      (3 / 2 : ℝ) *
        (∑ M_mod ∈ Finset.Icc 1 (W * D),
          (maxChebyshevThetaAPError Y₂ M_mod + maxChebyshevThetaAPError Y₁ M_mod)) -
      (1 / 2 : ℝ) * (∑ m ∈ Finset.Icc X (2 * X), f_chen z y (W * m + W + 1) * mPrimeLog m) ≤
      ∑ m ∈ Finset.Icc X (2 * X), wt_chen m := by
  intro L P_zy mPrimeLog wt_chen Y₂ Y₁
  have hD1 : 1 ≤ D := by omega
  have h2_mem : 2 ∈ (Finset.Icc 2 w₀).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩
  have h2W : 2 ∣ W := by rw [hW_eq]; exact Finset.dvd_prod_of_mem (fun p => p) h2_mem
  have hW_pos : 1 ≤ W := by
    rw [hW_eq]; exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have hW2 : 2 ≤ W := Nat.le_of_dvd hW_pos h2W
  have hn_shift : ∀ m : ℕ, W * m + (W - 1) + 2 = W * m + W + 1 := fun m => by omega
  have hmPL_nn : ∀ m : ℕ, 0 ≤ mPrimeLog m := fun m => by
    dsimp [mPrimeLog]; split_ifs with hpr
    · exact Real.log_nonneg (by exact_mod_cast hpr.one_le)
    · exact le_rfl
  have hf_nn : ∀ n : ℕ, 0 ≤ f_chen z y n := fun n => by unfold f_chen; split_ifs <;> norm_num
  rcases rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z 3 1 with ⟨hnd_L, hpw_L, hmem_L_tup, _, _⟩
  have hmem_L : ∀ {p : ℕ}, p ∈ L ↔ w₀ < p ∧ p ≤ z ∧ Nat.Prime p := by
    intro p; dsimp [L]; unfold rosserPrimeList
    rw [Finset.mem_sort, Finset.mem_filter, Finset.mem_Ioc, and_assoc]
  have hcop_pW : ∀ {p : ℕ}, Nat.Prime p → w₀ < p → Nat.Coprime p W := by
    intro p hp hgt
    refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
    rw [hW_eq] at hd
    rcases (hp.prime.dvd_finset_prod_iff _).mp hd with ⟨q, hq_mem, hpq⟩
    rcases Finset.mem_filter.mp hq_mem with ⟨hq_icc, hq_pr⟩
    have heq := (hq_pr.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
    have hq_le := (Finset.mem_Icc.mp hq_icc).2
    omega
  -- 1. Non-`z`-rough sign (`wt_chen m ≤ 0`)
  have hpt_not_rough : ∀ m : ℕ, (W * m + W + 1).minFac ≤ z → wt_chen m ≤ 0 := by
    intro m hle_z
    let n := W * m + W + 1
    let p₀ := n.minFac
    have hp₀_pr : Nat.Prime p₀ := Nat.minFac_prime (by dsimp [n]; omega)
    have hp₀_dvd : p₀ ∣ n := Nat.minFac_dvd n
    have hp₀_gt : w₀ < p₀ := by
      by_contra hle_w
      push_neg at hle_w
      have hp₀_W : p₀ ∣ W := by
        rw [hW_eq]; exact Finset.dvd_prod_of_mem (fun p => p)
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp₀_pr.two_le, hle_w⟩, hp₀_pr⟩)
      have hn_eq : n = W * (m + 1) + 1 := by dsimp [n]; ring
      rw [hn_eq] at hp₀_dvd
      have h1 : p₀ ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hp₀_W (m + 1))).mpr hp₀_dvd
      exact not_lt_of_ge (Nat.le_of_dvd one_pos h1) hp₀_pr.one_lt
    have hnot_all : ¬ (∀ p ∈ L, ¬ (p ∣ n)) := fun hall => hall p₀ (hmem_L.mpr ⟨hp₀_gt, hle_z, hp₀_pr⟩) hp₀_dvd
    have hlo : rosserListSieveSum false 3 D 1 L n ≤ 0 := by
      have h := (rosserListSieveSum_lower_and_upper_bounds 3 D L 1 n).1
      rwa [if_neg hnot_all] at h
    have hhi_nn : 0 ≤ ∑ q ∈ P_zy, (if q ∣ n then rosserListSieveSum true 3 (D / q) 1 L n else 0) := by
      refine Finset.sum_nonneg fun q _ => ?_
      split_ifs
      · have h := (rosserListSieveSum_lower_and_upper_bounds 3 (D / q) L 1 n).2
        rwa [if_neg hnot_all] at h
      · exact le_rfl
    have hfc := hf_nn n
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hlo, hhi_nn, hfc]) (hmPL_nn m)
  -- 2. `z`-rough upper bounds
  have hpt_rough : ∀ m : ℕ, z < (W * m + W + 1).minFac →
      wt_chen m ≤
        (1 - (1 / 2 : ℝ) *
            ((((Finset.Ioo z y).filter (fun q => Nat.Prime q ∧ q ∣ (W * m + W + 1))).card : ℕ) : ℝ) -
          (1 / 2 : ℝ) * f_chen z y (W * m + W + 1)) * mPrimeLog m ∧
      wt_chen m ≤ mPrimeLog m := by
    intro m hrough
    let n := W * m + W + 1
    have hall : ∀ p ∈ L, ¬ (p ∣ n) := fun p hp hdvd => by
      rcases hmem_L.mp hp with ⟨_, hp_z, hp_pr⟩
      exact not_lt_of_ge (le_trans (Nat.minFac_le_of_dvd hp_pr.two_le hdvd) hp_z) hrough
    have hlo1 : rosserListSieveSum false 3 D 1 L n ≤ 1 := by
      have h := (rosserListSieveSum_lower_and_upper_bounds 3 D L 1 n).1
      rwa [if_pos hall] at h
    have hcard_le :
        ((((Finset.Ioo z y).filter (fun q => Nat.Prime q ∧ q ∣ n)).card : ℕ) : ℝ) ≤
          ∑ q ∈ P_zy, (if q ∣ n then rosserListSieveSum true 3 (D / q) 1 L n else 0) := by
      have hfeq : (Finset.Ioo z y).filter (fun q => Nat.Prime q ∧ q ∣ n) = P_zy.filter (fun q => q ∣ n) := by
        ext q; simp only [P_zy, Finset.mem_filter]; tauto
      have hcard_sum : ((((P_zy.filter (fun q => q ∣ n)).card : ℕ) : ℝ)) =
          ∑ q ∈ P_zy, (if q ∣ n then (1 : ℝ) else 0) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hfeq, hcard_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      split_ifs with hqn
      · have h := (rosserListSieveSum_lower_and_upper_bounds 3 (D / q) L 1 n).2
        rwa [if_pos hall] at h
      · exact le_rfl
    have hfc := hf_nn n
    have hcard_nn : 0 ≤ ((((Finset.Ioo z y).filter (fun q => Nat.Prime q ∧ q ∣ n)).card : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have h1 : wt_chen m ≤
        (1 - (1 / 2 : ℝ) * ((((Finset.Ioo z y).filter (fun q => Nat.Prime q ∧ q ∣ n)).card : ℕ) : ℝ) -
          (1 / 2 : ℝ) * f_chen z y n) * mPrimeLog m :=
      mul_le_mul_of_nonneg_right (by linarith only [hlo1, hcard_le]) (hmPL_nn m)
    refine ⟨h1, le_trans h1 ?_⟩
    calc (1 - (1 / 2 : ℝ) * _ - (1 / 2 : ℝ) * f_chen z y n) * mPrimeLog m
        ≤ 1 * mPrimeLog m := mul_le_mul_of_nonneg_right (by linarith only [hcard_nn, hfc]) (hmPL_nn m)
      _ = mPrimeLog m := one_mul _
  -- 3. Injective progression transfer across `Finset.Icc 1 (W * D)`!
  have hsub_pairwise : ∀ {M₁ M₂ : List ℕ}, M₁.Sublist M₂ → M₂.Pairwise (· > ·) → M₁.Pairwise (· > ·) := by
    intro M₁ M₂ hsub; induction hsub with
    | slnil => intro _; exact List.Pairwise.nil
    | @cons a l₁ l₂ _ ih => intro hpw; exact ih (List.pairwise_cons.mp hpw).2
    | @cons₂ a l₁ l₂ hsub ih =>
        intro hpw; rcases List.pairwise_cons.mp hpw with ⟨ha, hpw₂⟩
        exact List.pairwise_cons.mpr ⟨fun x hx => ha x (hsub.subset hx), ih hpw₂⟩
  have hnot_dvd_lt : ∀ (p : ℕ), Nat.Prime p → ∀ (M : List ℕ),
      (∀ r ∈ M, r < p ∧ Nat.Prime r) → ¬ (p ∣ M.prod) := by
    intro p hp M; induction M with
    | nil => intro _ hd; simp only [List.prod_nil] at hd; exact not_lt_of_ge (Nat.le_of_dvd one_pos hd) hp.one_lt
    | cons r rs ihr =>
        intro hall hd; rcases hall r List.mem_cons_self with ⟨hr_lt, hr_pr⟩
        simp only [List.prod_cons] at hd
        rcases hp.dvd_mul.mp hd with hpr | hprs
        · exact not_lt_of_ge (Nat.le_of_dvd hr_pr.pos hpr) hr_lt
        · exact ihr (fun x hx => hall x (List.mem_cons_of_mem r hx)) hprs
  have htuple_props : ∀ {T : List ℕ}, T.Sublist L →
      1 ≤ T.prod ∧
      Nat.Coprime T.prod W ∧
      (∀ q : ℕ, Nat.Prime q → z < q → ¬ (q ∣ T.prod)) ∧
      (∀ n : ℕ, (∀ p ∈ T, p ∣ n) ↔ T.prod ∣ n) ∧
      (T.map (fun p => -(1 / ((p : ℝ) - 1)))).prod =
        (-1 : ℝ) ^ T.length * (1 / (T.prod.totient : ℝ)) := by
    intro T hsub
    have hpw_T : T.Pairwise (· > ·) := hsub_pairwise hsub hpw_L
    have hmem_T : ∀ p ∈ T, p ∈ L := fun p hp => hsub.subset hp
    clear hsub
    induction T with
    | nil =>
        refine ⟨by simp, by simp, fun q hq _ hd => not_lt_of_ge (Nat.le_of_dvd one_pos hd) hq.one_lt,
          fun _ => by simp, by simp⟩
    | cons p ps ih =>
        rcases List.pairwise_cons.mp hpw_T with ⟨hp_gt, hpw_ps⟩
        rcases hmem_L.mp (hmem_T p List.mem_cons_self) with ⟨hp_w, hp_z, hp_pr⟩
        rcases ih hpw_ps (fun r hr => hmem_T r (List.mem_cons_of_mem p hr)) with
          ⟨hps1, hps_cpW, hnot_q_ps, hdvd_ps, htot_ps⟩
        have hcop_p_ps : Nat.Coprime p ps.prod :=
          hp_pr.coprime_iff_not_dvd.mpr
            (hnot_dvd_lt p hp_pr ps fun r hr =>
              ⟨hp_gt r hr, (hmem_L.mp (hmem_T r (List.mem_cons_of_mem p hr))).2.2⟩)
        refine ⟨Nat.mul_pos hp_pr.pos hps1, (hcop_pW hp_pr hp_w).mul_left hps_cpW,
          fun q hq hqz hd => ?_, fun n => ?_, ?_⟩
        · simp only [List.prod_cons] at hd
          rcases hq.dvd_mul.mp hd with hqp | hqps
          · exact not_lt_of_ge (le_trans (Nat.le_of_dvd hp_pr.pos hqp) hp_z) hqz
          · exact hnot_q_ps q hq hqz hqps
        · simp only [List.mem_cons, forall_eq_or_imp, List.prod_cons, hdvd_ps n]
          exact ⟨fun ⟨h1, h2⟩ => hcop_p_ps.mul_dvd_of_dvd_of_dvd h1 h2,
            fun h => ⟨dvd_trans ⟨ps.prod, rfl⟩ h, dvd_trans ⟨p, mul_comm _ _⟩ h⟩⟩
        · have hmc : ((p :: ps).map (fun q => -(1 / ((q : ℝ) - 1)))).prod =
              -(1 / ((p : ℝ) - 1)) * (ps.map (fun q => -(1 / ((q : ℝ) - 1)))).prod := by simp
          rw [hmc, htot_ps, List.prod_cons, List.length_cons,
            Nat.totient_mul hcop_p_ps, Nat.totient_prime hp_pr, Nat.cast_mul,
            Nat.cast_sub hp_pr.one_le, Nat.cast_one, pow_succ]
          have hpm1 : (p : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
            linarith
          have htot_ne : (ps.prod.totient : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hps1))
          field_simp
  have hsum_list_comm : ∀ (F : Finset ℕ) (l : List (List ℕ)) (f : List ℕ → ℕ → ℝ),
      (∑ m ∈ F, (l.map (fun t => f t m)).sum) = (l.map (fun t => ∑ m ∈ F, f t m)).sum := by
    intro F l f; induction l with
    | nil => simp
    | cons t ts ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  have hlist_mul : ∀ (c : ℝ) (l : List (List ℕ)) (g : List ℕ → ℝ),
      (l.map (fun t => c * g t)).sum = c * (l.map g).sum := by
    intro c l g; induction l with
    | nil => simp
    | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hlist_abs_sub : ∀ (l : List (List ℕ)) (a b : List ℕ → ℝ),
      |(l.map a).sum - (l.map b).sum| ≤ (l.map (fun t => |a t - b t|)).sum := by
    intro l a b; induction l with
    | nil => simp
    | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons]
        calc |(a t + (ts.map a).sum) - (b t + (ts.map b).sum)|
            = |(a t - b t) + ((ts.map a).sum - (ts.map b).sum)| := by ring_nf
          _ ≤ |a t - b t| + |(ts.map a).sum - (ts.map b).sum| := abs_add_le _ _
          _ ≤ |a t - b t| + (ts.map (fun u => |a u - b u|)).sum := add_le_add le_rfl ih
  have hlist_inj_sum : ∀ (l : List (List ℕ)) (g : List ℕ → ℕ) (v : List ℕ → ℝ)
      (e : ℕ → ℝ) (S : Finset ℕ),
      (l.map g).Nodup → (∀ T ∈ l, g T ∈ S) → (∀ M ∈ S, 0 ≤ e M) → (∀ T ∈ l, v T ≤ e (g T)) →
      (l.map v).sum ≤ ∑ M ∈ S, e M := by
    intro l g v e S; induction l generalizing S with
    | nil => intro _ _ he_nn _; simp only [List.map_nil, List.sum_nil]; exact Finset.sum_nonneg he_nn
    | cons T Ts ih =>
        intro hnd hmem he_nn hv_le
        rw [List.map_cons, List.nodup_cons] at hnd; rcases hnd with ⟨hnot_in, hnd_Ts⟩
        rw [← Finset.add_sum_erase S e (hmem T List.mem_cons_self), List.map_cons, List.sum_cons]
        refine add_le_add (hv_le T List.mem_cons_self) (ih (S.erase (g T)) hnd_Ts ?_ ?_ ?_)
        · intro U hU; exact Finset.mem_erase.mpr ⟨fun heq => hnot_in (heq ▸ List.mem_map_of_mem hU), hmem U (List.mem_cons_of_mem T hU)⟩
        · exact fun M hM => he_nn M (Finset.mem_of_mem_erase hM)
        · exact fun U hU => hv_le U (List.mem_cons_of_mem T hU)
  let errMod : ℕ → ℝ := fun M_mod =>
    maxChebyshevThetaAPError Y₂ M_mod + maxChebyshevThetaAPError Y₁ M_mod
  have herr_nn : ∀ M_mod : ℕ, 0 ≤ errMod M_mod := fun M_mod =>
    add_nonneg (maxChebyshevThetaAPError_nonneg Y₂ M_mod) (maxChebyshevThetaAPError_nonneg Y₁ M_mod)
  have hpr_L : ∀ p ∈ L, Nat.Prime p := fun p hp => (hmem_L.mp hp).2.2
  have hpos_L : ∀ p ∈ L, 1 ≤ p := fun p hp => (hpr_L p hp).one_le
  -- Part 3a: Lower sieve progression bound
  have hS_lower :
      (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * rosserListMainTerm false 3 D 1 L -
          ∑ M_mod ∈ Finset.Icc 1 (W * D), errMod M_mod ≤
        ∑ m ∈ Finset.Icc X (2 * X),
          rosserListSieveSum false 3 D 1 L (W * m + W + 1) * mPrimeLog m := by
    let Ts := rosserSublists false 3 D 1 L
    have hrew_lhs :
        (∑ m ∈ Finset.Icc X (2 * X), rosserListSieveSum false 3 D 1 L (W * m + W + 1) * mPrimeLog m) =
        (Ts.map (fun T =>
          (-1 : ℝ) ^ T.length *
            ∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => T.prod ∣ (W * m + (W - 1) + 2)),
              mPrimeLog m)).sum := by
      unfold rosserListSieveSum
      change (∑ m ∈ Finset.Icc X (2 * X), (Ts.map _).sum * mPrimeLog m) = _
      have hmul_in : ∀ m : ℕ,
          (Ts.map (fun T : List ℕ =>
              if ∀ p ∈ T, p ∣ (W * m + W + 1) then (-1 : ℝ) ^ T.length else 0)).sum * mPrimeLog m =
          (Ts.map (fun T : List ℕ =>
              if ∀ p ∈ T, p ∣ (W * m + W + 1) then (-1 : ℝ) ^ T.length * mPrimeLog m else 0)).sum := by
        intro m; rw [mul_comm, ← hlist_mul]; apply congrArg List.sum; apply List.map_congr_left; intro T _; dsimp; split_ifs <;> ring
      simp_rw [hmul_in]; rw [hsum_list_comm]; apply congrArg List.sum
      refine List.map_congr_left fun T hT => ?_
      have hdvd_iff := (htuple_props (rosserSublists_sublist false 3 D 1 L hT)).2.2.2.1
      rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun m _ => by rw [hn_shift m]; simp only [hdvd_iff]
    have hrew_mt :
        (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * rosserListMainTerm false 3 D 1 L =
          (Ts.map (fun T =>
            (-1 : ℝ) ^ T.length *
              ((((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * (1 / (T.prod.totient : ℝ))))).sum := by
      unfold rosserListMainTerm
      change (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * (Ts.map _).sum = _
      rw [← hlist_mul]; apply congrArg List.sum
      refine List.map_congr_left fun T hT => ?_
      rw [(htuple_props (rosserSublists_sublist false 3 D 1 L hT)).2.2.2.2]; ring
    have hnd_W : (Ts.map (fun T => W * T.prod)).Nodup := by
      have hcomp : (fun T : List ℕ => W * T.prod) = (fun d => W * d) ∘ List.prod := rfl
      rw [hcomp, ← List.map_map]
      exact (rosserSublists_map_prod_nodup 3 D L hpw_L hpr_L false 1).map
        fun d₁ d₂ h => Nat.eq_of_mul_eq_mul_left (by omega) h
    have hsupp_false : ∀ {T : List ℕ}, T ∈ Ts → 1 * T.prod ≤ D :=
      (rosserSublists_support_le (B := 3) (D := D) (by omega) L hpw_L hpos_L).2
        hD1 (fun p hp => by rw [one_mul]; exact le_trans (hmem_L.mp hp).2.1 (le_trans (le_of_lt hzy) hyD))
    have habs :
        |(∑ m ∈ Finset.Icc X (2 * X), rosserListSieveSum false 3 D 1 L (W * m + W + 1) * mPrimeLog m) -
          (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * rosserListMainTerm false 3 D 1 L| ≤
        ∑ M_mod ∈ Finset.Icc 1 (W * D), errMod M_mod := by
      rw [hrew_lhs, hrew_mt]
      refine le_trans (hlist_abs_sub Ts _ _) ?_
      refine hlist_inj_sum Ts (fun T => W * T.prod) _ errMod (Finset.Icc 1 (W * D)) hnd_W
        (fun T hT => ?_) (fun M _ => herr_nn M) (fun T hT => ?_)
      · have h1 := (htuple_props (rosserSublists_sublist false 3 D 1 L hT)).1
        have h2 : T.prod ≤ D := by simpa only [one_mul] using hsupp_false hT
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) h1, Nat.mul_le_mul_left W h2⟩
      · rcases htuple_props (rosserSublists_sublist false 3 D 1 L hT) with ⟨hT1, hTcpW, _⟩
        rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact wTrick_shifted_div_prime_log_approx h2W hW_pos hX1 hT1 hTcpW
    linarith only [(abs_le.mp habs).1]
  -- Part 3b: Shifted upper sieve progression bound via pairwise-disjoint fibers `S_fiber q` (`q ∈ P_zy`)
  let S_fiber : ℕ → Finset ℕ := fun q =>
    (Finset.Icc 1 (W * D)).filter (fun M_mod => q ∣ M_mod ∧ ∀ r ∈ P_zy, r ∣ M_mod → r = q)
  have hS_upper :
      (∑ m ∈ Finset.Icc X (2 * X),
        ((1 / 2 : ℝ) * ∑ q ∈ P_zy,
          (if q ∣ (W * m + W + 1) then rosserListSieveSum true 3 (D / q) 1 L (W * m + W + 1) else 0)) *
        mPrimeLog m) ≤
      (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
          ((1 / 2 : ℝ) * ∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
            ((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 3 (D / q) 1 L) +
        (1 / 2 : ℝ) * ∑ M_mod ∈ Finset.Icc 1 (W * D), errMod M_mod := by
    have hswap_q :
        (∑ m ∈ Finset.Icc X (2 * X),
          ((1 / 2 : ℝ) * ∑ q ∈ P_zy,
            (if q ∣ (W * m + W + 1) then rosserListSieveSum true 3 (D / q) 1 L (W * m + W + 1) else 0)) *
          mPrimeLog m) =
        (1 / 2 : ℝ) * ∑ q ∈ P_zy,
          ∑ m ∈ Finset.Icc X (2 * X),
            (if q ∣ (W * m + W + 1) then rosserListSieveSum true 3 (D / q) 1 L (W * m + W + 1) else 0) *
              mPrimeLog m := by
      have h1 : ∀ m : ℕ,
          ((1 / 2 : ℝ) * ∑ q ∈ P_zy,
            (if q ∣ (W * m + W + 1) then rosserListSieveSum true 3 (D / q) 1 L (W * m + W + 1) else 0)) *
            mPrimeLog m =
          (1 / 2 : ℝ) * ∑ q ∈ P_zy,
            (if q ∣ (W * m + W + 1) then rosserListSieveSum true 3 (D / q) 1 L (W * m + W + 1) else 0) *
              mPrimeLog m := fun m => by rw [mul_assoc, Finset.sum_mul]
      simp_rw [h1, ← Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hswap_q]
    have hper_q : ∀ q ∈ P_zy,
        (∑ m ∈ Finset.Icc X (2 * X),
          (if q ∣ (W * m + W + 1) then rosserListSieveSum true 3 (D / q) 1 L (W * m + W + 1) else 0) *
            mPrimeLog m) ≤
        (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
            (((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 3 (D / q) 1 L) +
          ∑ M_mod ∈ S_fiber q, errMod M_mod := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq_ioo, hq_pr⟩
      rcases Finset.mem_Ioo.mp hq_ioo with ⟨hqz, hqy⟩
      have hDq1 : 1 ≤ D / q := Nat.div_pos (le_trans (le_of_lt hqy) hyD) hq_pr.pos
      let Ts_q := rosserSublists true 3 (D / q) 1 L
      have hrew_q_lhs :
          (∑ m ∈ Finset.Icc X (2 * X),
            (if q ∣ (W * m + W + 1) then rosserListSieveSum true 3 (D / q) 1 L (W * m + W + 1) else 0) *
              mPrimeLog m) =
          (Ts_q.map (fun T =>
            (-1 : ℝ) ^ T.length *
              ∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => (q * T.prod) ∣ (W * m + (W - 1) + 2)),
                mPrimeLog m)).sum := by
        unfold rosserListSieveSum
        change (∑ m ∈ Finset.Icc X (2 * X),
          (if q ∣ (W * m + W + 1) then (Ts_q.map _).sum else 0) * mPrimeLog m) = _
        have hmul_in : ∀ m : ℕ,
            (if q ∣ (W * m + W + 1) then
              (Ts_q.map (fun T : List ℕ =>
                if ∀ p ∈ T, p ∣ (W * m + W + 1) then (-1 : ℝ) ^ T.length else 0)).sum
            else 0) * mPrimeLog m =
            (Ts_q.map (fun T : List ℕ =>
              if q ∣ (W * m + W + 1) ∧ (∀ p ∈ T, p ∣ (W * m + W + 1)) then
                (-1 : ℝ) ^ T.length * mPrimeLog m else 0)).sum := by
          intro m
          by_cases hqn : q ∣ (W * m + W + 1)
          · rw [if_pos hqn, mul_comm, ← hlist_mul]; apply congrArg List.sum
            refine List.map_congr_left fun T _ => by simp only [hqn, true_and]; split_ifs <;> ring
          · rw [if_neg hqn, zero_mul]
            have hz0 : (Ts_q.map (fun T : List ℕ =>
                if q ∣ (W * m + W + 1) ∧ (∀ p ∈ T, p ∣ (W * m + W + 1)) then
                  (-1 : ℝ) ^ T.length * mPrimeLog m else 0)) = List.replicate Ts_q.length 0 := by
              rw [← List.map_const']; refine List.map_congr_left fun T _ => by simp only [hqn, false_and, ↓reduceIte]
            rw [hz0, List.sum_replicate, nsmul_zero]
        simp_rw [hmul_in]; rw [hsum_list_comm]; apply congrArg List.sum
        refine List.map_congr_left fun T hT => ?_
        rcases htuple_props (rosserSublists_sublist true 3 (D / q) 1 L hT) with ⟨_, _, hnot_q_T, hdvd_T, _⟩
        have hcop_qT : Nat.Coprime q T.prod := hq_pr.coprime_iff_not_dvd.mpr (hnot_q_T q hq_pr hqz)
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hn_shift m]
        have hiff : (q ∣ (W * m + W + 1) ∧ (∀ p ∈ T, p ∣ (W * m + W + 1))) ↔ q * T.prod ∣ (W * m + W + 1) := by
          rw [hdvd_T]
          exact ⟨fun ⟨h1, h2⟩ => hcop_qT.mul_dvd_of_dvd_of_dvd h1 h2,
            fun h => ⟨dvd_trans ⟨T.prod, rfl⟩ h, dvd_trans ⟨q, mul_comm _ _⟩ h⟩⟩
        simp only [hiff]
      have hrew_q_mt :
          (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
              (((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 3 (D / q) 1 L) =
            (Ts_q.map (fun T =>
              (-1 : ℝ) ^ T.length *
                ((((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * (1 / ((q * T.prod).totient : ℝ))))).sum := by
        unfold rosserListMainTerm
        change (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * (((1 : ℝ) / ((q : ℝ) - 1)) * (Ts_q.map _).sum) = _
        rw [← mul_assoc, ← hlist_mul]; apply congrArg List.sum
        refine List.map_congr_left fun T hT => ?_
        rcases htuple_props (rosserSublists_sublist true 3 (D / q) 1 L hT) with ⟨hT1, _, hnot_q_T, _, htot_T⟩
        have hcop_qT : Nat.Coprime q T.prod := hq_pr.coprime_iff_not_dvd.mpr (hnot_q_T q hq_pr hqz)
        rw [htot_T, Nat.totient_mul hcop_qT, Nat.totient_prime hq_pr, Nat.cast_mul,
          Nat.cast_sub hq_pr.one_le, Nat.cast_one]
        have hqm1 : (q : ℝ) - 1 ≠ 0 := by
          have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
          linarith
        have htot_ne : (T.prod.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hT1))
        field_simp
      have hnd_Wq : (Ts_q.map (fun T => W * (q * T.prod))).Nodup := by
        have hcomp : (fun T : List ℕ => W * (q * T.prod)) = (fun d => (W * q) * d) ∘ List.prod := by
          funext T; simp [Function.comp, mul_assoc]
        rw [hcomp, ← List.map_map]
        exact (rosserSublists_map_prod_nodup 3 (D / q) L hpw_L hpr_L true 1).map
          fun d₁ d₂ h => Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hW_pos hq_pr.pos) h
      have hsupp_true : ∀ {T : List ℕ}, T ∈ Ts_q → 1 * T.prod ≤ D / q :=
        (rosserSublists_support_le (B := 3) (D := D / q) (by omega) L hpw_L hpos_L).1 hDq1
      have habs_q :
          |(∑ m ∈ Finset.Icc X (2 * X),
              (if q ∣ (W * m + W + 1) then rosserListSieveSum true 3 (D / q) 1 L (W * m + W + 1) else 0) *
                mPrimeLog m) -
            (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
              (((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 3 (D / q) 1 L)| ≤
          ∑ M_mod ∈ S_fiber q, errMod M_mod := by
        rw [hrew_q_lhs, hrew_q_mt]
        refine le_trans (hlist_abs_sub Ts_q _ _) ?_
        refine hlist_inj_sum Ts_q (fun T => W * (q * T.prod)) _ errMod (S_fiber q) hnd_Wq
          (fun T hT => ?_) (fun M _ => herr_nn M) (fun T hT => ?_)
        · rcases htuple_props (rosserSublists_sublist true 3 (D / q) 1 L hT) with ⟨hT1, _, hnot_q_T, _⟩
          have hTq : T.prod ≤ D / q := by simpa only [one_mul] using hsupp_true hT
          have hqTq : q * T.prod ≤ D := le_trans (Nat.mul_le_mul_left q hTq) (Nat.mul_div_le D q)
          have hpos_M : 1 ≤ W * (q * T.prod) := Nat.mul_pos hW_pos (Nat.mul_pos hq_pr.pos hT1)
          dsimp only
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hpos_M, Nat.mul_le_mul_left W hqTq⟩,
             ⟨W * T.prod, by ring⟩, fun r hr hr_dvd => ?_⟩
          rcases Finset.mem_filter.mp hr with ⟨hr_ioo, hr_pr⟩
          have hrz : z < r := (Finset.mem_Ioo.mp hr_ioo).1
          have hr_notW : ¬ (r ∣ W) := fun hd =>
            Nat.not_coprime_of_dvd_of_dvd hr_pr.one_lt dvd_rfl hd (hcop_pW hr_pr (by omega))
          rcases hr_pr.dvd_mul.mp hr_dvd with hrW | hrqT
          · exact absurd hrW hr_notW
          · rcases hr_pr.dvd_mul.mp hrqT with hrq | hrT
            · exact (hq_pr.eq_one_or_self_of_dvd r hrq).resolve_left hr_pr.ne_one
            · exact absurd hrT (hnot_q_T r hr_pr hrz)
        · rcases htuple_props (rosserSublists_sublist true 3 (D / q) 1 L hT) with ⟨hT1, hTcpW, _⟩
          have hqT1 : 1 ≤ q * T.prod := Nat.mul_pos hq_pr.pos hT1
          have hqT_cpW : Nat.Coprime (q * T.prod) W := (hcop_pW hq_pr (by omega)).mul_left hTcpW
          rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact wTrick_shifted_div_prime_log_approx h2W hW_pos hX1 hqT1 hqT_cpW
      linarith only [(abs_le.mp habs_q).2]
    have hdisj_fibers : (P_zy : Set ℕ).PairwiseDisjoint S_fiber := by
      intro q₁ hq₁ q₂ hq₂ hne
      change Disjoint (S_fiber q₁) (S_fiber q₂)
      rw [Finset.disjoint_left]; intro M_mod h1 h2
      exact hne ((Finset.mem_filter.mp h2).2.2 q₁ hq₁ (Finset.mem_filter.mp h1).2.1)
    have hfibers_sum :
        (∑ q ∈ P_zy, ∑ M_mod ∈ S_fiber q, errMod M_mod) ≤ ∑ M_mod ∈ Finset.Icc 1 (W * D), errMod M_mod := by
      rw [← Finset.sum_biUnion hdisj_fibers]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun M_mod hM => ?_) (fun M _ _ => herr_nn M)
      rcases Finset.mem_biUnion.mp hM with ⟨q, _, hMq⟩
      exact (Finset.mem_filter.mp hMq).1
    have hPzy_le_Ioc :
        (∑ q ∈ P_zy, ((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 3 (D / q) 1 L) ≤
          ∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
            ((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 3 (D / q) 1 L := by
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (fun q hq => Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioo.mp (Finset.mem_filter.mp hq).1).1,
            le_of_lt (Finset.mem_Ioo.mp (Finset.mem_filter.mp hq).1).2⟩,
           (Finset.mem_filter.mp hq).2⟩)
        (fun q hq _ => ?_)
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
      have hmt_nn : 0 ≤ rosserListMainTerm true 3 (D / q) 1 L := by
        have h2 := (rosserListMainTerm_deficit_and_excess_identities 3 (D / q) L (fun r hr => (hpr_L r hr).two_le))
        rw [h2.2.2.2 1]; exact add_nonneg h2.1 (h2.2.1 true 1)
      exact mul_nonneg (div_nonneg zero_le_one (by linarith)) hmt_nn
    have hsum_q := Finset.sum_le_sum hper_q
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_q
    have hm1 := mul_le_mul_of_nonneg_left hsum_q (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hm2 := mul_le_mul_of_nonneg_left hfibers_sum (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hm3 := mul_le_mul_of_nonneg_left hPzy_le_Ioc
      (by positivity : 0 ≤ (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * (1 / 2 : ℝ))
    linarith only [hm1, hm2, hm3]
  have hwt_split :
      (∑ m ∈ Finset.Icc X (2 * X), wt_chen m) =
        (∑ m ∈ Finset.Icc X (2 * X), rosserListSieveSum false 3 D 1 L (W * m + W + 1) * mPrimeLog m) -
        (∑ m ∈ Finset.Icc X (2 * X),
          ((1 / 2 : ℝ) * ∑ q ∈ P_zy,
            (if q ∣ (W * m + W + 1) then rosserListSieveSum true 3 (D / q) 1 L (W * m + W + 1) else 0)) *
          mPrimeLog m) -
        (1 / 2 : ℝ) * (∑ m ∈ Finset.Icc X (2 * X), f_chen z y (W * m + W + 1) * mPrimeLog m) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by dsimp [wt_chen]; ring
  refine ⟨hpt_not_rough, hpt_rough, ?_⟩
  rw [hwt_split]
  linarith only [hS_lower, hS_upper]


/-!
## 4. Level-Half Squarefree `(p, P_2)` Twins, Strict `√(p + 2)`-Separated Two-Curve Shtuka Graph Collapse, & Upgraded `SiegelWalfiszTheorem` Chen–Möbius Endgame
-/

private def chenP2AbsSum : List ℝ → ℝ
  | [] => 0
  | x :: xs => |x| + chenP2AbsSum xs

private lemma chenP2AbsSum_nonneg : ∀ bs : List ℝ, 0 ≤ chenP2AbsSum bs
  | [] => le_rfl
  | x :: xs => add_nonneg (abs_nonneg x) (chenP2AbsSum_nonneg xs)

private lemma le_chenP2AbsSum_of_mem : ∀ {b : ℝ} {bs : List ℝ}, b ∈ bs → b ≤ chenP2AbsSum bs
  | b, x :: xs, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact le_trans (le_abs_self b) (le_add_of_nonneg_right (chenP2AbsSum_nonneg xs))
    · exact le_trans (le_chenP2AbsSum_of_mem hmem) (le_add_of_nonneg_left (abs_nonneg x))

private lemma chenP2_exists_nat_ge100_and_forall_le_log (N : ℕ) (bs : List ℝ) :
    ∃ X : ℕ, 100 ≤ X ∧ N ≤ X ∧ ∀ b ∈ bs, b ≤ Real.log (X : ℝ) := by
  let L : ℝ := chenP2AbsSum bs
  obtain ⟨X_raw, hX_raw⟩ := exists_nat_gt (Real.exp L)
  refine ⟨max X_raw (max 100 N), le_trans (le_max_left 100 N) (le_max_right _ _),
    le_trans (le_max_right 100 N) (le_max_right _ _), fun b hb => ?_⟩
  have hexp : Real.exp L < ((max X_raw (max 100 N) : ℕ) : ℝ) :=
    lt_of_lt_of_le hX_raw (by exact_mod_cast le_max_left X_raw (max 100 N))
  have hlt : L < Real.log ((max X_raw (max 100 N) : ℕ) : ℝ) := by
    rw [← Real.log_exp L]; exact Real.log_lt_log (Real.exp_pos L) hexp
  exact le_of_lt (lt_of_le_of_lt (le_chenP2AbsSum_of_mem hb) hlt)

/-- Non-squarefree `z`-rough pruning bound for general `w₀ ≥ 5`, `W = ∏_{2 ≤ p ≤ w₀, Prime p} p`,
and `z = ⌊X^(9 / 100)⌋` (`M_om = 12`, `(9 / 100) * 13 = 117 / 100`). -/
private lemma chen_P2_badSq_sum_lt
    {w₀ W X z : ℕ} {C_sq c₀ K_bad_const : ℝ} {wt : ℕ → ℝ}
    (hw₀5 : 5 ≤ w₀)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w₀).filter Nat.Prime, p)
    (hW2 : 2 ≤ W)
    (hX100 : 100 ≤ X)
    (hLX_2B : (2000000000 : ℝ) ≤ Real.log (X : ℝ))
    (hlog3W : Real.log ((3 * W : ℕ) : ℝ) ≤ Real.log (X : ℝ))
    (h4W_pow : ((4 * W : ℕ) : ℝ) ≤ (X : ℝ) ^ (17 / 100 : ℝ))
    (hz_eq : z = Nat.floor ((X : ℝ) ^ (9 / 100 : ℝ)))
    (hwz : w₀ ≤ z)
    (hz_half : (1 / 2 : ℝ) * (X : ℝ) ^ (9 / 100 : ℝ) ≤ (z : ℝ))
    (hCsq_pos : 0 < C_sq)
    (hCsq_bound : ∀ u : ℝ, 1 ≤ u → (1 + Real.log u) ^ (2 : ℝ) ≤ C_sq * u ^ (1 / 100 : ℝ))
    (hc₀_pos : 0 < c₀)
    (hKbad_eq : K_bad_const = (4 : ℝ) ^ (12 : ℕ) * (4 * C_sq) * (2 + 2 * Real.sqrt (W : ℝ)))
    (hX_bad : 4 * K_bad_const / c₀ + 1 ≤ (X : ℝ) ^ (2 / 25 : ℝ))
    (hpt_rough_hi : ∀ m : ℕ, z < (W * m + W + 1).minFac →
      wt m ≤ (if Nat.Prime (W * m + (W - 1)) then Real.log ((W * m + (W - 1) : ℕ) : ℝ) else 0)) :
    (∑ m ∈ (Finset.Icc X (2 * X)).filter
        (fun m => z < (W * m + W + 1).minFac ∧ ¬ Squarefree (W * m + W + 1)),
      wt m) < (c₀ / 4) * (X : ℝ) / Real.log (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hLX_pos : 0 < Real.log (X : ℝ) := by linarith only [hLX_2B]
  have hMom12 : 4 * W * X < (z + 1) ^ (12 + 1) := by
    have hz1_gt : (X : ℝ) ^ (9 / 100 : ℝ) < ((z + 1 : ℕ) : ℝ) := by
      rw [hz_eq]; push_cast; exact Nat.lt_floor_add_one _
    have hpow13 : (X : ℝ) ^ (117 / 100 : ℝ) < (((z + 1) ^ 13 : ℕ) : ℝ) := by
      have hexp : (117 / 100 : ℝ) = (9 / 100 : ℝ) * ((13 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_mul (le_of_lt hX_pos), Real.rpow_natCast, Nat.cast_pow]
      exact pow_lt_pow_left₀ hz1_gt (Real.rpow_nonneg (le_of_lt hX_pos) _) (by omega)
    have hr : ((4 * W * X : ℕ) : ℝ) < (((z + 1) ^ 13 : ℕ) : ℝ) := by
      calc ((4 * W * X : ℕ) : ℝ) = ((4 * W : ℕ) : ℝ) * (X : ℝ) := by push_cast; ring
        _ ≤ (X : ℝ) ^ (17 / 100 : ℝ) * (X : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h4W_pow (le_of_lt hX_pos)
        _ = (X : ℝ) ^ (117 / 100 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 2; norm_num
        _ < (((z + 1) ^ 13 : ℕ) : ℝ) := hpow13
    exact_mod_cast hr
  have hw1_eq : ∀ n : ℕ, shiftedSelberg1DWeight 1 W (fun _ => 1) n = 1 := by
    intro n
    have hS1 : sqfreeCoprimeFinset 1 W = {1} := by
      ext d; simp only [sqfreeCoprimeFinset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun h => by omega, fun h => by subst h; exact ⟨⟨le_rfl, le_rfl⟩, squarefree_one, Nat.coprime_one_left W⟩⟩
    unfold shiftedSelberg1DWeight
    rw [hS1, Finset.sum_singleton, if_pos (one_dvd n), one_pow]
  have hn_shift : ∀ m : ℕ, W * m + (W - 1) + 2 = W * m + W + 1 := fun m => by omega
  let BadSq := (Finset.Icc X (2 * X)).filter
    (fun m => z < (W * m + W + 1).minFac ∧ ¬ Squarefree (W * m + W + 1))
  have hBad_eq : BadSq = (Finset.Icc X (2 * X)).filter
      (fun m => z < (W * m + (W - 1) + 2).minFac ∧ ¬ Squarefree (W * m + (W - 1) + 2)) := by
    refine Finset.filter_congr fun m _ => by rw [hn_shift m]
  have hpt_bad : ∀ m ∈ BadSq,
      wt m ≤ shiftedSelberg1DWeight 1 W (fun _ => 1) (W * m + (W - 1) + 2) *
        (if Nat.Prime (W * m + (W - 1)) then Real.log ((W * m + (W - 1) : ℕ) : ℝ) else 0) := by
    intro m hm; rw [hw1_eq, one_mul]; exact hpt_rough_hi m (Finset.mem_filter.mp hm).2.1
  have hprune := shifted_rough_nonSquarefree_sum_le (w := w₀) (z₀ := z) (R := 1) (W := W)
    (X := X) (M_om := 12) (Λ_max := 1) (lam := fun _ => 1)
    hw₀5 hwz le_rfl (by omega) hW_eq hMom12 zero_le_one (fun _ => by norm_num)
  have hBad_raw :
      (∑ m ∈ BadSq, wt m) ≤
        (4 : ℝ) ^ (12 : ℕ) * 1 ^ 2 * Real.log ((3 * W * X : ℕ) : ℝ) *
          ((X : ℝ) / (z : ℝ) + Real.sqrt ((4 * W * X : ℕ) : ℝ)) := by
    refine le_trans (Finset.sum_le_sum hpt_bad) ?_
    rw [hBad_eq]; exact hprune
  have hlog3WX : Real.log ((3 * W * X : ℕ) : ℝ) * Real.log (X : ℝ) ≤
      4 * C_sq * (X : ℝ) ^ (1 / 100 : ℝ) := by
    have hl1 : Real.log ((3 * W * X : ℕ) : ℝ) ≤ 2 * (1 + Real.log (X : ℝ)) := by
      have h1 : ((3 * W * X : ℕ) : ℝ) = ((3 * W : ℕ) : ℝ) * (X : ℝ) := by push_cast; ring
      rw [h1, Real.log_mul (by positivity) (ne_of_gt hX_pos)]
      linarith only [hlog3W, hLX_2B]
    have hl2 : Real.log (X : ℝ) ≤ 2 * (1 + Real.log (X : ℝ)) := by linarith only [hLX_2B]
    have hsq2 : (1 + Real.log (X : ℝ)) ^ (2 : ℕ) ≤ C_sq * (X : ℝ) ^ (1 / 100 : ℝ) := by
      have h := hCsq_bound (X : ℝ) hX_ge1
      rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    calc Real.log ((3 * W * X : ℕ) : ℝ) * Real.log (X : ℝ)
        ≤ (2 * (1 + Real.log (X : ℝ))) * (2 * (1 + Real.log (X : ℝ))) :=
          mul_le_mul hl1 hl2 (le_of_lt hLX_pos) (by linarith only [hLX_2B])
      _ = 4 * (1 + Real.log (X : ℝ)) ^ (2 : ℕ) := by ring
      _ ≤ 4 * (C_sq * (X : ℝ) ^ (1 / 100 : ℝ)) := mul_le_mul_of_nonneg_left hsq2 (by norm_num)
      _ = 4 * C_sq * (X : ℝ) ^ (1 / 100 : ℝ) := by ring
  have hXz : (X : ℝ) / (z : ℝ) + Real.sqrt ((4 * W * X : ℕ) : ℝ) ≤
      (2 + 2 * Real.sqrt (W : ℝ)) * (X : ℝ) ^ (91 / 100 : ℝ) := by
    have h1 : (X : ℝ) / (z : ℝ) ≤ 2 * (X : ℝ) ^ (91 / 100 : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      calc (X : ℝ) = (X : ℝ) ^ ((91 / 100 : ℝ) + (9 / 100 : ℝ)) := by norm_num [Real.rpow_one]
        _ = (X : ℝ) ^ (91 / 100 : ℝ) * (X : ℝ) ^ (9 / 100 : ℝ) := Real.rpow_add hX_pos _ _
        _ = 2 * (X : ℝ) ^ (91 / 100 : ℝ) * ((1 / 2 : ℝ) * (X : ℝ) ^ (9 / 100 : ℝ)) := by ring
        _ ≤ 2 * (X : ℝ) ^ (91 / 100 : ℝ) * (z : ℝ) :=
            mul_le_mul_of_nonneg_left hz_half (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hX_pos) _))
    have h2 : Real.sqrt ((4 * W * X : ℕ) : ℝ) ≤ (2 * Real.sqrt (W : ℝ)) * (X : ℝ) ^ (91 / 100 : ℝ) := by
      have hs1 : Real.sqrt ((4 * W * X : ℕ) : ℝ) = (2 * Real.sqrt (W : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show ((4 * W * X : ℕ) : ℝ) = 4 * ((W : ℝ) * (X : ℝ)) by push_cast; ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_mul (Nat.cast_nonneg W),
          show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          Real.sqrt_eq_rpow (X : ℝ), mul_assoc]
      rw [hs1]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num : (1 / 2 : ℝ) ≤ 91 / 100)) (by positivity)
    linarith only [h1, h2]
  have hprod_bad :
      (∑ m ∈ BadSq, wt m) * Real.log (X : ℝ) ≤ K_bad_const * (X : ℝ) ^ (23 / 25 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hBad_raw (le_of_lt hLX_pos)
    calc (∑ m ∈ BadSq, wt m) * Real.log (X : ℝ)
        ≤ ((4 : ℝ) ^ (12 : ℕ) * 1 ^ 2 * Real.log ((3 * W * X : ℕ) : ℝ) *
            ((X : ℝ) / (z : ℝ) + Real.sqrt ((4 * W * X : ℕ) : ℝ))) * Real.log (X : ℝ) := hm
      _ = (4 : ℝ) ^ (12 : ℕ) * (Real.log ((3 * W * X : ℕ) : ℝ) * Real.log (X : ℝ)) *
            ((X : ℝ) / (z : ℝ) + Real.sqrt ((4 * W * X : ℕ) : ℝ)) := by ring
      _ ≤ (4 : ℝ) ^ (12 : ℕ) * (4 * C_sq * (X : ℝ) ^ (1 / 100 : ℝ)) *
            ((2 + 2 * Real.sqrt (W : ℝ)) * (X : ℝ) ^ (91 / 100 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog3WX (by positivity)) hXz (by positivity) (by positivity)
      _ = K_bad_const * ((X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (91 / 100 : ℝ)) := by rw [hKbad_eq]; ring
      _ = K_bad_const * (X : ℝ) ^ (23 / 25 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 2; norm_num
  have hKbad_lt : K_bad_const * (X : ℝ) ^ (23 / 25 : ℝ) < (c₀ / 4) * (X : ℝ) := by
    have hstrict : 4 * K_bad_const / c₀ < (X : ℝ) ^ (2 / 25 : ℝ) := by linarith only [hX_bad]
    have hm := (div_lt_iff₀ hc₀_pos).mp hstrict
    have hm2 := mul_lt_mul_of_pos_right hm (Real.rpow_pos_of_pos hX_pos (23 / 25 : ℝ))
    have hpow1 : (X : ℝ) ^ (2 / 25 : ℝ) * (X : ℝ) ^ (23 / 25 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hX_pos, show (2 / 25 : ℝ) + 23 / 25 = 1 by norm_num, Real.rpow_one]
    have halg : ((X : ℝ) ^ (2 / 25 : ℝ) * c₀) * (X : ℝ) ^ (23 / 25 : ℝ) =
        c₀ * ((X : ℝ) ^ (2 / 25 : ℝ) * (X : ℝ) ^ (23 / 25 : ℝ)) := by ring
    rw [halg, hpow1] at hm2
    linarith only [hm2]
  exact (lt_div_iff₀ hLX_pos).mpr (lt_of_le_of_lt hprod_bad hKbad_lt)

/-- Term-3 switched main-term majorant: combines `rosser_B3_mainTerm_surplus_bounds.1` at `z_sw`
(`τ_sw ≤ 16650 / 49969 < 1 / 3`), `rosserPrimeDensity_upper_ratio_le`, and `chen_T_all_48panel_upper_bound`
(`≤ 566 / 1000`) to prove the switched main term is `≤ (193 / 1000) * ((W * X + 1) / φ(W)) * V(L)`. -/
private lemma chen_P2_term3_mainTerm_le
    {w₀ W X D z z_sw y : ℕ}
    (hw₀ : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ))
    (hW2 : 2 ≤ W) (hX1 : 1 ≤ X) (hD2 : 2 ≤ D)
    (hLX : (2000000000 : ℝ) ≤ Real.log (X : ℝ))
    (hwz : w₀ ≤ z) (hzz : z ≤ z_sw)
    (hlz_lo : (719920 / 8000000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z : ℝ))
    (hlz1_hi : Real.log ((z + 1 : ℕ) : ℝ) ≤ (90001 / 1000000 : ℝ) * Real.log (X : ℝ))
    (hlzsw_lo : (166499 / 1000000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z_sw : ℝ))
    (hlzsw_hi : Real.log (z_sw : ℝ) ≤ (1665 / 10000 : ℝ) * Real.log (X : ℝ))
    (hlD_lo : (3997300 / 8000000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (D : ℝ))
    (hLK2_hi : Real.log ((2 * W * X + W + 1 : ℕ) : ℝ) ≤ (1 + 1 / 100000 : ℝ) * Real.log (X : ℝ))
    (hTall_le : (∑ n ∈ Finset.Ioc (W * X + W) (2 * W * X + W + 1), f_chen z y n) ≤
      (566 / 1000 : ℝ) * (((W * X + 1 : ℕ) : ℝ) / Real.log (X : ℝ))) :
    (1 / 2 : ℝ) * Real.log ((2 * W * X + W + 1 : ℕ) : ℝ) *
      ((((1 : ℝ) / (Nat.totient W : ℝ)) * rosserListMainTerm true 3 D 1 (rosserPrimeList w₀ z_sw)) *
        (∑ n ∈ Finset.Ioc (W * X + W) (2 * W * X + W + 1), f_chen z y n)) ≤
    (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) *
      ((193 / 1000 : ℝ) * rosserPrimeDensity (rosserPrimeList w₀ z)) := by
  let LX := Real.log (X : ℝ)
  have hLX_pos : 0 < LX := by dsimp [LX]; linarith only [hLX]
  let L := rosserPrimeList w₀ z
  let L_sw := rosserPrimeList w₀ z_sw
  have hVL_nn : 0 ≤ rosserPrimeDensity L :=
    (rosserListMainTerm_deficit_and_excess_identities 3 1 L
      (fun q hq => ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z 3 1).2.2.1 q hq).2.2.two_le)).1
  have hVsw_nn : 0 ≤ rosserPrimeDensity L_sw :=
    (rosserListMainTerm_deficit_and_excess_identities 3 1 L_sw
      (fun q hq => ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z_sw 3 1).2.2.1 q hq).2.2.two_le)).1
  -- 1. `rosserListMainTerm true 3 D 1 L_sw ≤ (5041 / 4000) * rosserPrimeDensity L_sw`
  let τ_sw := Real.log (z_sw : ℝ) / Real.log (D : ℝ)
  have hτ_hi : τ_sw ≤ 16650 / 49966 := by
    dsimp [τ_sw]
    have hD_pos : 0 < (3997300 / 8000000 : ℝ) * LX := by positivity
    calc Real.log (z_sw : ℝ) / Real.log (D : ℝ)
        ≤ ((1665 / 10000 : ℝ) * LX) / ((3997300 / 8000000 : ℝ) * LX) :=
          div_le_div₀ (by positivity) hlzsw_hi hD_pos hlD_lo
      _ ≤ 16650 / 49966 := by
          have : LX ≠ 0 := ne_of_gt hLX_pos
          field_simp; norm_num
  have hτ_nn : 0 ≤ τ_sw :=
    div_nonneg (by linarith only [hlzsw_lo, hLX_pos]) (by linarith only [hlD_lo, hLX_pos])
  have hmt_sw : rosserListMainTerm true 3 D 1 L_sw ≤ (5041 / 4000 : ℝ) * rosserPrimeDensity L_sw := by
    have h1 := ((rosser_B3_mainTerm_surplus_bounds hw₀).1 z_sw D hD2).1
    refine le_trans h1 (mul_le_mul_of_nonneg_right ?_ hVsw_nn)
    change max 1 ((3000001 / 1000000 : ℝ) * τ_sw) + chenB3E2Factor τ_sw + (5 / 32 : ℝ) * chenB3Phi5 τ_sw ≤ _
    have hmax1 : max (1 : ℝ) ((3000001 / 1000000) * τ_sw) = 1 :=
      max_eq_left (by linarith only [hτ_hi])
    have he2 : chenB3E2Factor τ_sw ≤ 104 / 1000 := by
      unfold chenB3E2Factor; rw [hmax1, mul_one]; split_ifs
      · norm_num
      · exact min_le_left _ _
    have hphi : chenB3Phi5 τ_sw ≤ 1 := by
      unfold chenB3Phi5; rw [hmax1, mul_one]
      have hp : (min τ_sw (1 / 3)) ^ (5 : ℕ) ≤ (1 / 3 : ℝ) ^ (5 : ℕ) :=
        pow_le_pow_left₀ (le_min hτ_nn (by norm_num)) (min_le_right _ _) 5
      linarith only [hp]
    rw [hmax1]; linarith only [he2, hphi]
  -- 2. `rosserPrimeDensity L_sw ≤ (5406 / 10000) * rosserPrimeDensity L`
  have hlz1_lo : (719920 / 8000000 : ℝ) * LX ≤ Real.log ((z + 1 : ℕ) : ℝ) :=
    le_trans hlz_lo (Real.log_le_log (Nat.cast_pos.mpr (by have := w0_large_cutoff_estimates hw₀; omega))
      (by exact_mod_cast Nat.le_succ z))
  have hV_ratio : rosserPrimeDensity L_sw ≤ (5406 / 10000 : ℝ) * rosserPrimeDensity L := by
    have hr := rosserPrimeDensity_upper_ratio_le hw₀ hwz hzz (by linarith only [hlzsw_hi, hlz1_lo, hLX_pos])
    refine le_trans hr (mul_le_mul_of_nonneg_right ?_ hVL_nn)
    have hdiv : Real.log ((z + 1 : ℕ) : ℝ) / Real.log (z_sw : ℝ) ≤ 90001 / 166499 := by
      calc Real.log ((z + 1 : ℕ) : ℝ) / Real.log (z_sw : ℝ)
          ≤ ((90001 / 1000000 : ℝ) * LX) / ((166499 / 1000000 : ℝ) * LX) :=
            div_le_div₀ (by positivity) hlz1_hi (by positivity) hlzsw_lo
        _ = 90001 / 166499 := by have : LX ≠ 0 := ne_of_gt hLX_pos; field_simp
    nlinarith only [hdiv]
  have hmt_L : rosserListMainTerm true 3 D 1 L_sw ≤
      ((5041 / 4000 : ℝ) * (5406 / 10000 : ℝ)) * rosserPrimeDensity L :=
    le_trans hmt_sw (by
      calc (5041 / 4000 : ℝ) * rosserPrimeDensity L_sw
          ≤ (5041 / 4000 : ℝ) * ((5406 / 10000 : ℝ) * rosserPrimeDensity L) :=
            mul_le_mul_of_nonneg_left hV_ratio (by norm_num)
        _ = ((5041 / 4000 : ℝ) * (5406 / 10000 : ℝ)) * rosserPrimeDensity L := by ring)
  -- 3. Multiply all factors together!
  let K₂ := 2 * W * X + W + 1
  have hLK2_nn : 0 ≤ Real.log (K₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K₂ by dsimp [K₂]; omega))
  have hmt_nn : 0 ≤ rosserListMainTerm true 3 D 1 L_sw := by
    have hid := rosserListMainTerm_deficit_and_excess_identities 3 D L_sw
      (fun q hq => ((rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z_sw 3 1).2.2.1 q hq).2.2.two_le)
    rw [hid.2.2.2 1]; exact add_nonneg hid.1 (hid.2.1 true 1)
  have hTall_nn : 0 ≤ ∑ n ∈ Finset.Ioc (W * X + W) K₂, f_chen z y n :=
    Finset.sum_nonneg fun n _ => by unfold f_chen; split_ifs <;> norm_num
  have hprod1 :
      rosserListMainTerm true 3 D 1 L_sw * (∑ n ∈ Finset.Ioc (W * X + W) K₂, f_chen z y n) ≤
        (((5041 / 4000 : ℝ) * (5406 / 10000 : ℝ)) * rosserPrimeDensity L) *
          ((566 / 1000 : ℝ) * (((W * X + 1 : ℕ) : ℝ) / LX)) :=
    mul_le_mul hmt_L hTall_le hTall_nn (mul_nonneg (by norm_num) hVL_nn)
  have hprod2 := mul_le_mul hLK2_hi
    (mul_le_mul_of_nonneg_left hprod1 (by positivity : 0 ≤ (1 / 2 : ℝ) * ((1 : ℝ) / (Nat.totient W : ℝ))))
    (by positivity) (by positivity)
  have hlhs_eq :
      (1 / 2 : ℝ) * Real.log (K₂ : ℝ) *
        ((((1 : ℝ) / (Nat.totient W : ℝ)) * rosserListMainTerm true 3 D 1 L_sw) *
          (∑ n ∈ Finset.Ioc (W * X + W) K₂, f_chen z y n)) =
      Real.log (K₂ : ℝ) *
        (((1 / 2 : ℝ) * ((1 : ℝ) / (Nat.totient W : ℝ))) *
          (rosserListMainTerm true 3 D 1 L_sw * (∑ n ∈ Finset.Ioc (W * X + W) K₂, f_chen z y n))) := by ring
  have hrhs_le :
      ((1 + 1 / 100000 : ℝ) * LX) *
        (((1 / 2 : ℝ) * ((1 : ℝ) / (Nat.totient W : ℝ))) *
          ((((5041 / 4000 : ℝ) * (5406 / 10000 : ℝ)) * rosserPrimeDensity L) *
            ((566 / 1000 : ℝ) * (((W * X + 1 : ℕ) : ℝ) / LX)))) ≤
      (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) * ((193 / 1000 : ℝ) * rosserPrimeDensity L) := by
    have hrew :
        ((1 + 1 / 100000 : ℝ) * LX) *
          (((1 / 2 : ℝ) * ((1 : ℝ) / (Nat.totient W : ℝ))) *
            ((((5041 / 4000 : ℝ) * (5406 / 10000 : ℝ)) * rosserPrimeDensity L) *
              ((566 / 1000 : ℝ) * (((W * X + 1 : ℕ) : ℝ) / LX)))) =
        (((1 + 1 / 100000 : ℝ) * (1 / 2 : ℝ) * (5041 / 4000 : ℝ) * (5406 / 10000 : ℝ) * (566 / 1000 : ℝ)) *
          rosserPrimeDensity L) *
          (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) := by
      have : LX ≠ 0 := ne_of_gt hLX_pos
      field_simp
    rw [hrew, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (by norm_num) hVL_nn
  rw [hlhs_eq]
  exact le_trans hprod2 hrhs_le

private def chenBVScaleConst : ℝ :=
  64 * (2 : ℝ) ^ (23 : ℕ) * (20 : ℝ) ^ (35 : ℕ)

private lemma chenBVScaleConst_pos : 0 < chenBVScaleConst := by
  unfold chenBVScaleConst; positivity

/-- Switched-sieve progression error majorant: with `D_0 = ⌊(1 + ln K₂)^9⌋`, bounds the sum of the
non-coprime strip error, small-conductor `BombieriVinogradovTheorem` (`A = 35`) error, and
large-conductor unconditional bilinear Large-Sieve error by `≤ (c₀ / 4) * X / Real.log X`. -/
private lemma chen_P2_switched_error_le
    {W X D z y D_0 : ℕ} {C_BV C_16 c₀ : ℝ}
    (hW2 : 2 ≤ W) (hX100 : 100 ≤ X)
    (hLX_2B : (2000000000 : ℝ) ≤ Real.log (X : ℝ))
    (hlog4W : 1 + Real.log ((4 * W : ℕ) : ℝ) ≤ Real.log (X : ℝ))
    (hD_hi : (D : ℝ) ≤ (X : ℝ) ^ (4997 / 10000 : ℝ))
    (hWD_K1 : W * D ≤ W * X + W)
    (hz_half : (1 / 2 : ℝ) * (X : ℝ) ^ (9 / 100 : ℝ) ≤ (z : ℝ))
    (hlz_lo : (1 / 20 : ℝ) * Real.log (X : ℝ) ≤ 1 + Real.log (z : ℝ))
    (hy_lo : (X : ℝ) ^ (1 / 3 : ℝ) ≤ (y : ℝ))
    (hD0_eq : D_0 = Nat.floor ((1 + Real.log ((2 * W * X + W + 1 : ℕ) : ℝ)) ^ (9 : ℕ)))
    (hC_pos : 0 < C_BV) (_hC16_pos : 0 < C_16)
    (hC16_bound : ∀ u : ℝ, 1 ≤ u → (1 + Real.log u) ^ (16 : ℝ) ≤ C_16 * u ^ (1 / 10000 : ℝ))
    (hc₀_pos : 0 < c₀)
    (hL_large : 12 * (96000 * (W : ℝ)) / c₀ ≤ Real.log (X : ℝ))
    (hL_small_bv :
      12 * (chenBVScaleConst * (W : ℝ) * C_BV) / c₀ ≤ Real.log (X : ℝ))
    (hX_pow_sw :
      12 * ((2 : ℝ) ^ (16 : ℕ) * (300000 * (W : ℝ) * Real.sqrt (W : ℝ)) * C_16) / c₀ ≤
        (X : ℝ) ^ (2 / 10000 : ℝ)) :
    let K₂ : ℕ := 2 * W * X + W + 1
    let L_K₂ : ℝ := 1 + Real.log (K₂ : ℝ)
    let L_z : ℝ := 1 + Real.log (z : ℝ)
    (1 / 2 : ℝ) * Real.log (K₂ : ℝ) *
      (((1 : ℝ) / (Nat.totient W : ℝ)) *
          ((K₂ : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ) / (z : ℝ)) +
        8 * (D_0 : ℝ) * L_K₂ ^ (5 : ℕ) *
          ((K₂ : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K₂ : ℝ) / L_z ^ (35 : ℝ)) +
        12000 * L_K₂ ^ (6 : ℕ) *
          ((K₂ : ℝ) / (D_0 : ℝ) + (K₂ : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
            ((W * D : ℕ) : ℝ) * Real.sqrt (K₂ : ℝ))) ≤
    (c₀ / 4) * (X : ℝ) / Real.log (X : ℝ) := by
  intro K₂ L_K₂ L_z
  let L_X := Real.log (X : ℝ)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hLX_pos : 0 < L_X := by dsimp [L_X]; linarith only [hLX_2B]
  have hK2_le_4WX : (K₂ : ℝ) ≤ 4 * (W : ℝ) * (X : ℝ) := by
    have hn : K₂ ≤ 4 * W * X := by dsimp only [K₂]; nlinarith only [hW2, hX100]
    calc (K₂ : ℝ) ≤ ((4 * W * X : ℕ) : ℝ) := by exact_mod_cast hn
      _ = 4 * (W : ℝ) * (X : ℝ) := by push_cast; ring
  have hlogK2_nn : 0 ≤ Real.log (K₂ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ K₂ by dsimp only [K₂]; nlinarith only [hW2, hX100]))
  have hLX_le_LK2 : L_X ≤ L_K₂ := by
    have h1 : L_X ≤ Real.log (K₂ : ℝ) :=
      Real.log_le_log hX_pos (by exact_mod_cast (show X ≤ K₂ by dsimp only [K₂]; nlinarith only [hW2, hX100]))
    dsimp [L_K₂]; linarith only [h1]
  have hLK2_le_2LX : L_K₂ ≤ 2 * L_X := by
    have h1 : Real.log (K₂ : ℝ) ≤ Real.log ((4 * W : ℕ) : ℝ) + L_X := by
      have h2 := Real.log_le_log (Nat.cast_pos.mpr (by dsimp [K₂]; omega))
        (show (K₂ : ℝ) ≤ ((4 * W : ℕ) : ℝ) * (X : ℝ) by push_cast; exact hK2_le_4WX)
      rwa [Real.log_mul (by positivity) (ne_of_gt hX_pos)] at h2
    dsimp [L_K₂, L_X] at *; linarith only [h1, hlog4W]
  have hhalf_logK2 : (1 / 2 : ℝ) * Real.log (K₂ : ℝ) ≤ L_K₂ := by
    dsimp [L_K₂]; linarith only [hlogK2_nn]
  have hD0_hi : (D_0 : ℝ) ≤ L_K₂ ^ (9 : ℕ) := by rw [hD0_eq]; exact Nat.floor_le (by positivity)
  have hD0_lo : (1 / 2 : ℝ) * L_K₂ ^ (9 : ℕ) ≤ (D_0 : ℝ) := by
    have h2 : (2 : ℝ) ^ (9 : ℕ) ≤ L_K₂ ^ (9 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith only [hLX_2B, hLX_le_LK2]) 9
    have hfl := Nat.lt_floor_add_one (L_K₂ ^ (9 : ℕ))
    rw [← hD0_eq] at hfl
    have h29 : (2 : ℝ) ≤ L_K₂ ^ (9 : ℕ) := le_trans (by norm_num) h2
    linarith only [hfl, h29]
  -- Piece 1 (`12000 * L_K₂^6 * (K₂ / D_0)`): `≤ (c₀ / 12) * X / L_X`
  have hPiece1 :
      (1 / 2 : ℝ) * Real.log (K₂ : ℝ) * (12000 * L_K₂ ^ (6 : ℕ) * ((K₂ : ℝ) / (D_0 : ℝ))) ≤
        (c₀ / 12) * (X : ℝ) / L_X := by
    have hLK2_pos : 0 < L_K₂ := lt_of_lt_of_le hLX_pos hLX_le_LK2
    have h1 : (1 / 2 : ℝ) * Real.log (K₂ : ℝ) * (12000 * L_K₂ ^ (6 : ℕ) * ((K₂ : ℝ) / (D_0 : ℝ))) ≤
        L_K₂ * (12000 * L_K₂ ^ (6 : ℕ) * ((K₂ : ℝ) / ((1 / 2 : ℝ) * L_K₂ ^ (9 : ℕ)))) := by
      refine mul_le_mul hhalf_logK2 ?_ (by positivity) (le_of_lt hLK2_pos)
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hD0_lo) (by positivity)
    have h2 : L_K₂ * (12000 * L_K₂ ^ (6 : ℕ) * ((K₂ : ℝ) / ((1 / 2 : ℝ) * L_K₂ ^ (9 : ℕ)))) =
        (24000 * (K₂ : ℝ)) / L_K₂ ^ (2 : ℕ) := by
      have : L_K₂ ≠ 0 := ne_of_gt hLK2_pos; field_simp; ring
    have h3 : (24000 * (K₂ : ℝ)) / L_K₂ ^ (2 : ℕ) ≤ (96000 * (W : ℝ) * (X : ℝ)) / L_X ^ (2 : ℕ) :=
      div_le_div₀ (by positivity) (by nlinarith only [hK2_le_4WX]) (pow_pos hLX_pos 2)
        (pow_le_pow_left₀ (le_of_lt hLX_pos) hLX_le_LK2 2)
    have h4 : (96000 * (W : ℝ) * (X : ℝ)) / L_X ^ (2 : ℕ) ≤ (c₀ / 12) * (X : ℝ) / L_X := by
      rw [div_le_div_iff₀ (pow_pos hLX_pos 2) hLX_pos]
      have hm : 96000 * (W : ℝ) ≤ (c₀ / 12) * L_X := by
        have h0 := (div_le_iff₀ hc₀_pos).mp hL_large; linarith only [h0]
      have hm2 := mul_le_mul_of_nonneg_right hm (mul_nonneg (le_of_lt hX_pos) (le_of_lt hLX_pos))
      linarith only [hm2, show ((c₀ / 12) * L_X) * ((X : ℝ) * L_X) = (c₀ / 12) * (X : ℝ) * L_X ^ (2 : ℕ) by ring,
        show (96000 * (W : ℝ)) * ((X : ℝ) * L_X) = (96000 * (W : ℝ) * (X : ℝ)) * L_X by ring]
    exact le_trans h1 (le_trans (le_of_eq h2) (le_trans h3 h4))
  -- Piece 2 (small-conductor BV `A = 35` term): `≤ (c₀ / 12) * X / L_X`
  have hPiece2 :
      (1 / 2 : ℝ) * Real.log (K₂ : ℝ) *
        (8 * (D_0 : ℝ) * L_K₂ ^ (5 : ℕ) * ((D_0 : ℝ) * C_BV * (K₂ : ℝ) / L_z ^ (35 : ℝ))) ≤
      (c₀ / 12) * (X : ℝ) / L_X := by
    have hLz35 : ((1 / 20 : ℝ) ^ (35 : ℕ)) * L_X ^ (35 : ℕ) ≤ L_z ^ (35 : ℝ) := by
      rw [show (35 : ℝ) = ((35 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hp := pow_le_pow_left₀ (by positivity) hlz_lo 35
      rwa [mul_pow] at hp
    have hnum_le :
        (1 / 2 : ℝ) * Real.log (K₂ : ℝ) * (8 * (D_0 : ℝ) * L_K₂ ^ (5 : ℕ) * ((D_0 : ℝ) * C_BV * (K₂ : ℝ))) ≤
          (64 * (2 : ℝ) ^ (23 : ℕ) * (W : ℝ) * C_BV) * (X : ℝ) * L_X ^ (24 : ℕ) := by
      have hD0_2L : (D_0 : ℝ) ≤ (2 * L_X) ^ (9 : ℕ) :=
        le_trans hD0_hi (pow_le_pow_left₀ (by positivity) hLK2_le_2LX 9)
      have hLK2_5 : L_K₂ ^ (5 : ℕ) ≤ (2 * L_X) ^ (5 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hLK2_le_2LX 5
      have hh_2L : (1 / 2 : ℝ) * Real.log (K₂ : ℝ) ≤ 2 * L_X := le_trans hhalf_logK2 hLK2_le_2LX
      calc (1 / 2 : ℝ) * Real.log (K₂ : ℝ) * (8 * (D_0 : ℝ) * L_K₂ ^ (5 : ℕ) * ((D_0 : ℝ) * C_BV * (K₂ : ℝ)))
          = ((1 / 2 : ℝ) * Real.log (K₂ : ℝ)) * (8 * ((D_0 : ℝ) * (D_0 : ℝ)) * L_K₂ ^ (5 : ℕ) * (C_BV * (K₂ : ℝ))) := by ring
        _ ≤ (2 * L_X) * (8 * (((2 * L_X) ^ (9 : ℕ)) * ((2 * L_X) ^ (9 : ℕ))) * ((2 * L_X) ^ (5 : ℕ)) *
              (C_BV * (4 * (W : ℝ) * (X : ℝ)))) := by
            refine mul_le_mul hh_2L ?_ (by positivity) (by positivity)
            refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hK2_le_4WX (le_of_lt hC_pos)) (by positivity) (by positivity)
            refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hD0_2L hD0_2L (Nat.cast_nonneg _) (by positivity)) (by norm_num))
              hLK2_5 (by positivity) (by positivity)
        _ = (64 * (2 : ℝ) ^ (23 : ℕ) * (W : ℝ) * C_BV) * (X : ℝ) * L_X ^ (24 : ℕ) := by ring
    let K_bv : ℝ := chenBVScaleConst * (W : ℝ) * C_BV
    have hKbv_nn : 0 ≤ K_bv := by
      have := chenBVScaleConst_pos; dsimp [K_bv]; positivity
    have hstep1 :
        (1 / 2 : ℝ) * Real.log (K₂ : ℝ) *
            (8 * (D_0 : ℝ) * L_K₂ ^ (5 : ℕ) * ((D_0 : ℝ) * C_BV * (K₂ : ℝ) / L_z ^ (35 : ℝ))) ≤
          (K_bv * (X : ℝ) * L_X ^ (24 : ℕ)) / L_X ^ (35 : ℕ) := by
      rw [mul_div_assoc', mul_div_assoc']
      have hd := div_le_div₀ (by positivity) hnum_le (by positivity) hLz35
      refine le_trans hd (le_of_eq ?_)
      dsimp [K_bv]; unfold chenBVScaleConst
      have : L_X ≠ 0 := ne_of_gt hLX_pos
      field_simp
    have hpow26_35 : L_X ^ (26 : ℕ) ≤ L_X ^ (35 : ℕ) :=
      pow_le_pow_right₀ (by linarith only [hLX_2B]) (by omega)
    have hstep2 : (K_bv * (X : ℝ) * L_X ^ (24 : ℕ)) / L_X ^ (35 : ℕ) ≤ (K_bv * (X : ℝ)) / L_X ^ (2 : ℕ) := by
      have heq : (K_bv * (X : ℝ)) / L_X ^ (2 : ℕ) = (K_bv * (X : ℝ) * L_X ^ (24 : ℕ)) / L_X ^ (26 : ℕ) := by
        have : L_X ≠ 0 := ne_of_gt hLX_pos; field_simp
      rw [heq]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hLX_pos 26) hpow26_35
    have hstep3 : (K_bv * (X : ℝ)) / L_X ^ (2 : ℕ) ≤ (c₀ / 12) * (X : ℝ) / L_X := by
      rw [div_le_div_iff₀ (pow_pos hLX_pos 2) hLX_pos]
      have hm : K_bv ≤ (c₀ / 12) * L_X := by
        have h0 := (div_le_iff₀ hc₀_pos).mp hL_small_bv
        linarith only [h0]
      have hm2 := mul_le_mul_of_nonneg_right hm (mul_nonneg (le_of_lt hX_pos) (le_of_lt hLX_pos))
      linarith only [hm2, show ((c₀ / 12) * L_X) * ((X : ℝ) * L_X) = (c₀ / 12) * (X : ℝ) * L_X ^ (2 : ℕ) by ring,
        show K_bv * ((X : ℝ) * L_X) = (K_bv * (X : ℝ)) * L_X by ring]
    exact le_trans hstep1 (le_trans hstep2 hstep3)
  -- Piece 3 (all four power-saving terms `≤ (c₀ / 12) * X / L_X`)!
  have hPiece3 :
      (1 / 2 : ℝ) * Real.log (K₂ : ℝ) *
        (((1 : ℝ) / (Nat.totient W : ℝ)) * ((K₂ : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ) / (z : ℝ)) +
          8 * (D_0 : ℝ) * L_K₂ ^ (5 : ℕ) * ((K₂ : ℝ) / (z : ℝ)) +
          12000 * L_K₂ ^ (6 : ℕ) *
            ((K₂ : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
              ((W * D : ℕ) : ℝ) * Real.sqrt (K₂ : ℝ))) ≤
      (c₀ / 12) * (X : ℝ) / L_X := by
    let X9997 : ℝ := (X : ℝ) ^ (9997 / 10000 : ℝ)
    have hW_le : (W : ℝ) ≤ (W : ℝ) * Real.sqrt (W : ℝ) := by
      have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
      have hs1 : (1 : ℝ) ≤ Real.sqrt (W : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hW1
      nlinarith only [hW1, hs1]
    have hKz : (K₂ : ℝ) / (z : ℝ) ≤ 8 * ((W : ℝ) * Real.sqrt (W : ℝ)) * X9997 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hz_half)]
      have hX_split : (X : ℝ) ≤ X9997 * (X : ℝ) ^ (9 / 100 : ℝ) := by
        calc (X : ℝ) = (X : ℝ) ^ ((91 / 100 : ℝ) + (9 / 100 : ℝ)) := by norm_num [Real.rpow_one]
          _ = (X : ℝ) ^ (91 / 100 : ℝ) * (X : ℝ) ^ (9 / 100 : ℝ) := Real.rpow_add hX_pos _ _
          _ ≤ X9997 * (X : ℝ) ^ (9 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
                (Real.rpow_nonneg (le_of_lt hX_pos) _)
      calc (K₂ : ℝ) ≤ 4 * (W : ℝ) * (X : ℝ) := hK2_le_4WX
        _ ≤ 4 * ((W : ℝ) * Real.sqrt (W : ℝ)) * (X9997 * (X : ℝ) ^ (9 / 100 : ℝ)) := by
            have := mul_le_mul hW_le hX_split (le_of_lt hX_pos) (by positivity)
            linarith only [this]
        _ = 8 * ((W : ℝ) * Real.sqrt (W : ℝ)) * X9997 * ((1 / 2 : ℝ) * (X : ℝ) ^ (9 / 100 : ℝ)) := by ring
        _ ≤ 8 * ((W : ℝ) * Real.sqrt (W : ℝ)) * X9997 * (z : ℝ) :=
            mul_le_mul_of_nonneg_left hz_half (by positivity)
    have hK_sqrtz : (K₂ : ℝ) * (1 / Real.sqrt (z : ℝ)) ≤ 8 * ((W : ℝ) * Real.sqrt (W : ℝ)) * X9997 := by
      have hsz : (1 / 2 : ℝ) * (X : ℝ) ^ (9 / 200 : ℝ) ≤ Real.sqrt (z : ℝ) := by
        have h1 : ((1 / 2 : ℝ) * (X : ℝ) ^ (9 / 200 : ℝ)) ^ (2 : ℕ) ≤ (z : ℝ) := by
          have hsq : ((1 / 2 : ℝ) * (X : ℝ) ^ (9 / 200 : ℝ)) ^ (2 : ℕ) =
              (1 / 4 : ℝ) * ((X : ℝ) ^ (9 / 200 : ℝ)) ^ (2 : ℕ) := by ring
          rw [hsq, ← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul (le_of_lt hX_pos),
            show (9 / 200 : ℝ) * ((2 : ℕ) : ℝ) = 9 / 100 by norm_num]
          have : 0 ≤ (X : ℝ) ^ (9 / 100 : ℝ) := Real.rpow_nonneg (le_of_lt hX_pos) _
          linarith only [hz_half, this]
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (9 / 200 : ℝ))]
        exact Real.sqrt_le_sqrt h1
      rw [mul_one_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hsz)]
      have hX_split : (X : ℝ) ≤ X9997 * (X : ℝ) ^ (9 / 200 : ℝ) := by
        calc (X : ℝ) = (X : ℝ) ^ ((191 / 200 : ℝ) + (9 / 200 : ℝ)) := by norm_num [Real.rpow_one]
          _ = (X : ℝ) ^ (191 / 200 : ℝ) * (X : ℝ) ^ (9 / 200 : ℝ) := Real.rpow_add hX_pos _ _
          _ ≤ X9997 * (X : ℝ) ^ (9 / 200 : ℝ) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
                (Real.rpow_nonneg (le_of_lt hX_pos) _)
      calc (K₂ : ℝ) ≤ 4 * (W : ℝ) * (X : ℝ) := hK2_le_4WX
        _ ≤ 4 * ((W : ℝ) * Real.sqrt (W : ℝ)) * (X9997 * (X : ℝ) ^ (9 / 200 : ℝ)) := by
            have := mul_le_mul hW_le hX_split (le_of_lt hX_pos) (by positivity)
            linarith only [this]
        _ = 8 * ((W : ℝ) * Real.sqrt (W : ℝ)) * X9997 * ((1 / 2 : ℝ) * (X : ℝ) ^ (9 / 200 : ℝ)) := by ring
        _ ≤ 8 * ((W : ℝ) * Real.sqrt (W : ℝ)) * X9997 * Real.sqrt (z : ℝ) :=
            mul_le_mul_of_nonneg_left hsz (by positivity)
    have hK_y : (K₂ : ℝ) * (1 / (y : ℝ)) ≤ 4 * ((W : ℝ) * Real.sqrt (W : ℝ)) * X9997 := by
      rw [mul_one_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hy_lo)]
      have hX_split : (X : ℝ) ≤ X9997 * (X : ℝ) ^ (1 / 3 : ℝ) := by
        calc (X : ℝ) = (X : ℝ) ^ ((2 / 3 : ℝ) + (1 / 3 : ℝ)) := by norm_num [Real.rpow_one]
          _ = (X : ℝ) ^ (2 / 3 : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_add hX_pos _ _
          _ ≤ X9997 * (X : ℝ) ^ (1 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
                (Real.rpow_nonneg (le_of_lt hX_pos) _)
      calc (K₂ : ℝ) ≤ 4 * (W : ℝ) * (X : ℝ) := hK2_le_4WX
        _ ≤ 4 * ((W : ℝ) * Real.sqrt (W : ℝ)) * (X9997 * (X : ℝ) ^ (1 / 3 : ℝ)) := by
            have := mul_le_mul hW_le hX_split (le_of_lt hX_pos) (by positivity)
            linarith only [this]
        _ = 4 * ((W : ℝ) * Real.sqrt (W : ℝ)) * X9997 * (X : ℝ) ^ (1 / 3 : ℝ) := by ring
        _ ≤ 4 * ((W : ℝ) * Real.sqrt (W : ℝ)) * X9997 * (y : ℝ) :=
            mul_le_mul_of_nonneg_left hy_lo (by positivity)
    have hWD_sqrtK2 : ((W * D : ℕ) : ℝ) * Real.sqrt (K₂ : ℝ) ≤ 2 * ((W : ℝ) * Real.sqrt (W : ℝ)) * X9997 := by
      have hsK2 : Real.sqrt (K₂ : ℝ) ≤ 2 * Real.sqrt (W : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
        calc Real.sqrt (K₂ : ℝ) ≤ Real.sqrt (4 * ((W : ℝ) * (X : ℝ))) :=
              Real.sqrt_le_sqrt (by linarith only [hK2_le_4WX])
          _ = 2 * Real.sqrt (W : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (Nat.cast_nonneg W),
                show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
                Real.sqrt_eq_rpow (X : ℝ), mul_assoc]
      rw [Nat.cast_mul]
      calc ((W : ℝ) * (D : ℝ)) * Real.sqrt (K₂ : ℝ)
          ≤ ((W : ℝ) * (X : ℝ) ^ (4997 / 10000 : ℝ)) * (2 * Real.sqrt (W : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hD_hi (Nat.cast_nonneg W)) hsK2
              (Real.sqrt_nonneg _) (by positivity)
        _ = 2 * ((W : ℝ) * Real.sqrt (W : ℝ)) * ((X : ℝ) ^ (4997 / 10000 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = 2 * ((W : ℝ) * Real.sqrt (W : ℝ)) * X9997 := by
            dsimp [X9997]; rw [← Real.rpow_add hX_pos]; congr 2; norm_num
    have h1D_nn : 0 ≤ 1 + Real.log (D : ℝ) := by
      by_cases hD0 : D = 0
      · subst hD0; simp
      · have hlr := Real.log_nonneg (by exact_mod_cast (Nat.pos_of_ne_zero hD0) : (1 : ℝ) ≤ (D : ℝ))
        linarith only [hlr]
    have h1D_le : 1 + Real.log (D : ℝ) ≤ L_K₂ := by
      by_cases hD0 : D = 0
      · subst hD0; simp; dsimp [L_K₂]; linarith only [hlogK2_nn]
      · have hDK2 : D ≤ K₂ := le_trans (Nat.le_mul_of_pos_left D (by omega))
          (le_trans hWD_K1 (by dsimp only [K₂]; nlinarith only [hW2, hX100]))
        exact add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)) (by exact_mod_cast hDK2))
    have hinv_totW : (1 : ℝ) / (Nat.totient W : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega)))).mpr
        (by exact_mod_cast Nat.totient_pos.mpr (by omega))
    have hLK2_ge1 : 1 ≤ L_K₂ := le_trans (by linarith only [hLX_2B]) hLX_le_LK2
    -- Combine the 3 inner power-saving brackets under `L_K₂ ^ 14`!
    have hinner_tot :
        ((1 : ℝ) / (Nat.totient W : ℝ)) * ((K₂ : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ) / (z : ℝ)) +
          8 * (D_0 : ℝ) * L_K₂ ^ (5 : ℕ) * ((K₂ : ℝ) / (z : ℝ)) +
          12000 * L_K₂ ^ (6 : ℕ) *
            ((K₂ : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
              ((W * D : ℕ) : ℝ) * Real.sqrt (K₂ : ℝ)) ≤
        (300000 * (W : ℝ) * Real.sqrt (W : ℝ)) * L_K₂ ^ (14 : ℕ) * X9997 := by
      have ha : ((1 : ℝ) / (Nat.totient W : ℝ)) * ((K₂ : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ) / (z : ℝ)) ≤
          8 * ((W : ℝ) * Real.sqrt (W : ℝ)) * L_K₂ ^ (14 : ℕ) * X9997 := by
        have h3_14 : (1 + Real.log (D : ℝ)) ^ (3 : ℕ) ≤ L_K₂ ^ (14 : ℕ) :=
          le_trans (pow_le_pow_left₀ h1D_nn h1D_le 3)
            (pow_le_pow_right₀ hLK2_ge1 (by omega))
        calc ((1 : ℝ) / (Nat.totient W : ℝ)) * ((K₂ : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ) / (z : ℝ))
            ≤ 1 * (((K₂ : ℝ) / (z : ℝ)) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ)) := by
              rw [mul_div_right_comm]
              exact mul_le_mul_of_nonneg_right hinv_totW
                (mul_nonneg (by positivity) (pow_nonneg h1D_nn 3))
          _ ≤ (8 * ((W : ℝ) * Real.sqrt (W : ℝ)) * X9997) * L_K₂ ^ (14 : ℕ) := by
              rw [one_mul]
              exact mul_le_mul hKz h3_14 (pow_nonneg h1D_nn 3) (by positivity)
          _ = 8 * ((W : ℝ) * Real.sqrt (W : ℝ)) * L_K₂ ^ (14 : ℕ) * X9997 := by ring
      have hb : 8 * (D_0 : ℝ) * L_K₂ ^ (5 : ℕ) * ((K₂ : ℝ) / (z : ℝ)) ≤
          64 * ((W : ℝ) * Real.sqrt (W : ℝ)) * L_K₂ ^ (14 : ℕ) * X9997 := by
        calc 8 * (D_0 : ℝ) * L_K₂ ^ (5 : ℕ) * ((K₂ : ℝ) / (z : ℝ))
            ≤ 8 * L_K₂ ^ (9 : ℕ) * L_K₂ ^ (5 : ℕ) * (8 * ((W : ℝ) * Real.sqrt (W : ℝ)) * X9997) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD0_hi (by norm_num)) (by positivity))
                hKz (by positivity) (by positivity)
          _ = 64 * ((W : ℝ) * Real.sqrt (W : ℝ)) * L_K₂ ^ (14 : ℕ) * X9997 := by ring
      have hc : 12000 * L_K₂ ^ (6 : ℕ) *
            ((K₂ : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) + ((W * D : ℕ) : ℝ) * Real.sqrt (K₂ : ℝ)) ≤
          (12000 * 14) * ((W : ℝ) * Real.sqrt (W : ℝ)) * L_K₂ ^ (14 : ℕ) * X9997 := by
        have h6_14 : L_K₂ ^ (6 : ℕ) ≤ L_K₂ ^ (14 : ℕ) := pow_le_pow_right₀ hLK2_ge1 (by omega)
        have hsum14 : (K₂ : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) + ((W * D : ℕ) : ℝ) * Real.sqrt (K₂ : ℝ) ≤
            14 * ((W : ℝ) * Real.sqrt (W : ℝ)) * X9997 := by
          rw [mul_add]; linarith only [hK_sqrtz, hK_y, hWD_sqrtK2]
        calc 12000 * L_K₂ ^ (6 : ℕ) * _
            ≤ (12000 * L_K₂ ^ (14 : ℕ)) * (14 * ((W : ℝ) * Real.sqrt (W : ℝ)) * X9997) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h6_14 (by norm_num)) hsum14 (by positivity) (by positivity)
          _ = (12000 * 14) * ((W : ℝ) * Real.sqrt (W : ℝ)) * L_K₂ ^ (14 : ℕ) * X9997 := by ring
      have hpos_base : 0 ≤ ((W : ℝ) * Real.sqrt (W : ℝ)) * L_K₂ ^ (14 : ℕ) * X9997 := by positivity
      linarith only [ha, hb, hc, hpos_base]
    -- Multiply by `(1 / 2) * Real.log K₂` and `L_X` (`≤ L_K₂^2 ≤ (2 * L_X)^2`), total `(2 * L_X)^16`!
    rw [le_div_iff₀ hLX_pos]
    have hL16 : L_X ^ (16 : ℕ) ≤ C_16 * (X : ℝ) ^ (1 / 10000 : ℝ) := by
      have h1 : L_X ^ (16 : ℕ) ≤ (1 + L_X) ^ (16 : ℕ) :=
        pow_le_pow_left₀ (le_of_lt hLX_pos) (by linarith only [hLX_pos]) 16
      have h2 := hC16_bound (X : ℝ) hX_ge1
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
      exact le_trans h1 h2
    have hLK2_15_LX : ((1 / 2 : ℝ) * Real.log (K₂ : ℝ)) * L_K₂ ^ (14 : ℕ) * L_X ≤ (2 : ℝ) ^ (16 : ℕ) * L_X ^ (16 : ℕ) := by
      calc ((1 / 2 : ℝ) * Real.log (K₂ : ℝ)) * L_K₂ ^ (14 : ℕ) * L_X
          ≤ (2 * L_X) * ((2 * L_X) ^ (14 : ℕ)) * (2 * L_X) := by
            refine mul_le_mul (mul_le_mul (le_trans hhalf_logK2 hLK2_le_2LX)
              (pow_le_pow_left₀ (by positivity) hLK2_le_2LX 14) (by positivity) (by positivity))
              (by linarith only [hLX_pos]) (le_of_lt hLX_pos) (by positivity)
        _ = (2 : ℝ) ^ (16 : ℕ) * L_X ^ (16 : ℕ) := by ring
    calc ((1 / 2 : ℝ) * Real.log (K₂ : ℝ) *
            (((1 : ℝ) / (Nat.totient W : ℝ)) * ((K₂ : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ) / (z : ℝ)) +
              8 * (D_0 : ℝ) * L_K₂ ^ (5 : ℕ) * ((K₂ : ℝ) / (z : ℝ)) +
              12000 * L_K₂ ^ (6 : ℕ) *
                ((K₂ : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
                  ((W * D : ℕ) : ℝ) * Real.sqrt (K₂ : ℝ)))) * L_X
        ≤ (((1 / 2 : ℝ) * Real.log (K₂ : ℝ)) *
            ((300000 * (W : ℝ) * Real.sqrt (W : ℝ)) * L_K₂ ^ (14 : ℕ) * X9997)) * L_X :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinner_tot
              (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ K₂ by dsimp [K₂]; omega)))))
            (le_of_lt hLX_pos)
      _ = (300000 * (W : ℝ) * Real.sqrt (W : ℝ)) * (((1 / 2 : ℝ) * Real.log (K₂ : ℝ)) * L_K₂ ^ (14 : ℕ) * L_X) * X9997 := by ring
      _ ≤ (300000 * (W : ℝ) * Real.sqrt (W : ℝ)) * ((2 : ℝ) ^ (16 : ℕ) * (C_16 * (X : ℝ) ^ (1 / 10000 : ℝ))) * X9997 := by
          have h1 := le_trans hLK2_15_LX (mul_le_mul_of_nonneg_left hL16 (by positivity))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ = ((2 : ℝ) ^ (16 : ℕ) * (300000 * (W : ℝ) * Real.sqrt (W : ℝ)) * C_16) *
            ((X : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (9997 / 10000 : ℝ)) := by dsimp [X9997]; ring
      _ = ((2 : ℝ) ^ (16 : ℕ) * (300000 * (W : ℝ) * Real.sqrt (W : ℝ)) * C_16) * (X : ℝ) ^ (9998 / 10000 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; congr 2; norm_num
      _ ≤ (c₀ / 12) * (X : ℝ) := by
          have hm := (div_le_iff₀ hc₀_pos).mp hX_pow_sw
          have hm2 := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (le_of_lt hX_pos) (9998 / 10000 : ℝ))
          have hpow1 : (X : ℝ) ^ (2 / 10000 : ℝ) * (X : ℝ) ^ (9998 / 10000 : ℝ) = (X : ℝ) := by
            rw [← Real.rpow_add hX_pos, show (2 / 10000 : ℝ) + 9998 / 10000 = 1 by norm_num, Real.rpow_one]
          have halg : ((X : ℝ) ^ (2 / 10000 : ℝ) * c₀) * (X : ℝ) ^ (9998 / 10000 : ℝ) =
              c₀ * ((X : ℝ) ^ (2 / 10000 : ℝ) * (X : ℝ) ^ (9998 / 10000 : ℝ)) := by ring
          rw [halg, hpow1] at hm2
          linarith only [hm2]
  linarith only [hPiece1, hPiece2, hPiece3,
    show (1 / 2 : ℝ) * Real.log (K₂ : ℝ) *
        (((1 : ℝ) / (Nat.totient W : ℝ)) * ((K₂ : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ) / (z : ℝ)) +
          8 * (D_0 : ℝ) * L_K₂ ^ (5 : ℕ) *
            ((K₂ : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K₂ : ℝ) / L_z ^ (35 : ℝ)) +
          12000 * L_K₂ ^ (6 : ℕ) *
            ((K₂ : ℝ) / (D_0 : ℝ) + (K₂ : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
              ((W * D : ℕ) : ℝ) * Real.sqrt (K₂ : ℝ))) =
      (1 / 2 : ℝ) * Real.log (K₂ : ℝ) * (12000 * L_K₂ ^ (6 : ℕ) * ((K₂ : ℝ) / (D_0 : ℝ))) +
      (1 / 2 : ℝ) * Real.log (K₂ : ℝ) *
        (8 * (D_0 : ℝ) * L_K₂ ^ (5 : ℕ) * ((D_0 : ℝ) * C_BV * (K₂ : ℝ) / L_z ^ (35 : ℝ))) +
      (1 / 2 : ℝ) * Real.log (K₂ : ℝ) *
        (((1 : ℝ) / (Nat.totient W : ℝ)) * ((K₂ : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ) / (z : ℝ)) +
          8 * (D_0 : ℝ) * L_K₂ ^ (5 : ℕ) * ((K₂ : ℝ) / (z : ℝ)) +
          12000 * L_K₂ ^ (6 : ℕ) *
            ((K₂ : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
              ((W * D : ℕ) : ℝ) * Real.sqrt (K₂ : ℝ))) by ring,
    show (c₀ / 12) * (X : ℝ) / L_X + (c₀ / 12) * (X : ℝ) / L_X + (c₀ / 12) * (X : ℝ) / L_X =
      (c₀ / 4) * (X : ℝ) / L_X by ring]

private lemma chen_P2_rosser_bv_error_le
    {W X D : ℕ} {B_BV C_BV C_B c₀ : ℝ}
    (hW2 : 2 ≤ W) (hX100 : 100 ≤ X)
    (hLX_2B : (2000000000 : ℝ) ≤ Real.log (X : ℝ))
    (hD_le : (D : ℝ) ≤ (X : ℝ) ^ (4997 / 10000 : ℝ))
    (hC_pos : 0 < C_BV) (hCB_pos : 0 < C_B)
    (hCB_bound : ∀ u : ℝ, 1 ≤ u → (1 + Real.log u) ^ B_BV ≤ C_B * u ^ (1 / 20000 : ℝ))
    (hBV35 : ∀ Y : ℝ, 2 ≤ Y →
      (∑ q ∈ Finset.Icc 1 (Nat.floor (Y ^ (1 / 2 : ℝ) / (1 + Real.log Y) ^ B_BV)),
        maxChebyshevThetaAPError Y q) ≤ C_BV * Y / (1 + Real.log Y) ^ (35 : ℝ))
    (hc₀_pos : 0 < c₀)
    (hKmod_X : (W : ℝ) * C_B * ((4 * W : ℕ) : ℝ) ^ (1 / 20000 : ℝ) ≤ (X : ℝ) ^ (5 / 20000 : ℝ))
    (hL_BV : Real.sqrt (48 * (W : ℝ) * C_BV / c₀) + 1 ≤ Real.log (X : ℝ)) :
    let Y₂ : ℝ := ((2 * W * X + (W - 1) : ℕ) : ℝ)
    let Y₁ : ℝ := ((W * X + (W - 1) - 1 : ℕ) : ℝ)
    (3 / 2 : ℝ) *
        (∑ M_mod ∈ Finset.Icc 1 (W * D),
          (maxChebyshevThetaAPError Y₂ M_mod + maxChebyshevThetaAPError Y₁ M_mod)) ≤
      (c₀ / 4) * (X : ℝ) / Real.log (X : ℝ) := by
  intro Y₂ Y₁
  let L_X : ℝ := Real.log (X : ℝ)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLX_pos : 0 < L_X := by dsimp [L_X]; linarith only [hLX_2B]
  have hBV_at_Y : ∀ Y : ℝ, (X : ℝ) ≤ Y → Y ≤ ((4 * W : ℕ) : ℝ) * (X : ℝ) →
      (∑ M_mod ∈ Finset.Icc 1 (W * D), maxChebyshevThetaAPError Y M_mod) ≤
        (4 * (W : ℝ) * C_BV) * (X : ℝ) / L_X ^ (3 : ℕ) := by
    intro Y hXY hY_hi
    have hY2 : (2 : ℝ) ≤ Y := le_trans (by exact_mod_cast (by omega : 2 ≤ X)) hXY
    have hY1 : (1 : ℝ) ≤ Y := le_trans (by norm_num) hY2
    have hlogB_pos : 0 < (1 + Real.log Y) ^ B_BV :=
      Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hY1)) _
    have hlogB_Y : (1 + Real.log Y) ^ B_BV ≤ C_B * ((4 * W : ℕ) : ℝ) ^ (1 / 20000 : ℝ) * (X : ℝ) ^ (1 / 20000 : ℝ) := by
      calc (1 + Real.log Y) ^ B_BV ≤ C_B * Y ^ (1 / 20000 : ℝ) := hCB_bound Y hY1
        _ ≤ C_B * (((4 * W : ℕ) : ℝ) * (X : ℝ)) ^ (1 / 20000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_trans zero_le_one hY1) hY_hi (by norm_num)) (le_of_lt hCB_pos)
        _ = C_B * ((4 * W : ℕ) : ℝ) ^ (1 / 20000 : ℝ) * (X : ℝ) ^ (1 / 20000 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (le_of_lt hX_pos)]; ring
    have hWD_prod : ((W * D : ℕ) : ℝ) * (1 + Real.log Y) ^ B_BV ≤ Y ^ (1 / 2 : ℝ) := by
      calc ((W * D : ℕ) : ℝ) * (1 + Real.log Y) ^ B_BV
          ≤ ((W : ℝ) * (X : ℝ) ^ (4997 / 10000 : ℝ)) *
              (C_B * ((4 * W : ℕ) : ℝ) ^ (1 / 20000 : ℝ) * (X : ℝ) ^ (1 / 20000 : ℝ)) := by
            rw [Nat.cast_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hD_le (Nat.cast_nonneg W)) hlogB_Y
              (le_of_lt hlogB_pos) (by positivity)
        _ = ((W : ℝ) * C_B * ((4 * W : ℕ) : ℝ) ^ (1 / 20000 : ℝ)) *
              ((X : ℝ) ^ (4997 / 10000 : ℝ) * (X : ℝ) ^ (1 / 20000 : ℝ)) := by ring
        _ ≤ (X : ℝ) ^ (5 / 20000 : ℝ) * ((X : ℝ) ^ (4997 / 10000 : ℝ) * (X : ℝ) ^ (1 / 20000 : ℝ)) :=
            mul_le_mul_of_nonneg_right hKmod_X (by positivity)
        _ = (X : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; congr 1; norm_num
        _ ≤ Y ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (le_of_lt hX_pos) hXY (by norm_num)
    have hfl : W * D ≤ Nat.floor (Y ^ (1 / 2 : ℝ) / (1 + Real.log Y) ^ B_BV) :=
      Nat.le_floor ((le_div_iff₀ hlogB_pos).mpr hWD_prod)
    have hsub : Finset.Icc 1 (W * D) ⊆ Finset.Icc 1 (Nat.floor (Y ^ (1 / 2 : ℝ) / (1 + Real.log Y) ^ B_BV)) :=
      fun q hq => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, le_trans (Finset.mem_Icc.mp hq).2 hfl⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => maxChebyshevThetaAPError_nonneg Y q)
    have h2 := hBV35 Y hY2
    have hLX_le_Y : L_X ≤ 1 + Real.log Y := by
      have : L_X ≤ Real.log Y := Real.log_le_log hX_pos hXY
      linarith only [this]
    have h3_35 : L_X ^ (3 : ℕ) ≤ (1 + Real.log Y) ^ (35 : ℝ) := by
      rw [show (35 : ℝ) = ((35 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact le_trans (pow_le_pow_left₀ (le_of_lt hLX_pos) hLX_le_Y 3)
        (pow_le_pow_right₀ (by linarith only [hLX_2B, hLX_le_Y]) (by omega))
    calc (∑ M_mod ∈ Finset.Icc 1 (W * D), maxChebyshevThetaAPError Y M_mod)
        ≤ C_BV * Y / (1 + Real.log Y) ^ (35 : ℝ) := le_trans h1 h2
      _ ≤ C_BV * (((4 * W : ℕ) : ℝ) * (X : ℝ)) / L_X ^ (3 : ℕ) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hY_hi (le_of_lt hC_pos))
            (pow_pos hLX_pos 3) h3_35
      _ = (4 * (W : ℝ) * C_BV) * (X : ℝ) / L_X ^ (3 : ℕ) := by push_cast; ring
  have hY₁_lo : (X : ℝ) ≤ Y₁ := by
    dsimp [Y₁]
    have h1 : X + 1 ≤ W * X := by nlinarith only [hW2, hX100]
    exact Nat.cast_le.mpr (by omega)
  have hY₁_hi : Y₁ ≤ ((4 * W : ℕ) : ℝ) * (X : ℝ) := by
    dsimp [Y₁]
    have h1 : W * X + (W - 1) - 1 ≤ W * X + W := by omega
    have h2 : W * X + W ≤ 4 * W * X := by nlinarith only [hW2, hX100]
    calc ((W * X + (W - 1) - 1 : ℕ) : ℝ) ≤ ((4 * W * X : ℕ) : ℝ) :=
          Nat.cast_le.mpr (le_trans h1 h2)
      _ = ((4 * W : ℕ) : ℝ) * (X : ℝ) := by push_cast; ring
  have hY₂_lo : (X : ℝ) ≤ Y₂ := by
    dsimp [Y₂]
    have h1 : X ≤ 2 * W * X := by nlinarith only [hW2, hX100]
    exact Nat.cast_le.mpr (le_trans h1 (Nat.le_add_right _ _))
  have hY₂_hi : Y₂ ≤ ((4 * W : ℕ) : ℝ) * (X : ℝ) := by
    dsimp [Y₂]
    have h1 : 2 * W * X + (W - 1) ≤ 2 * W * X + W := by omega
    have h2 : 2 * W * X + W ≤ 4 * W * X := by nlinarith only [hW2, hX100]
    calc ((2 * W * X + (W - 1) : ℕ) : ℝ) ≤ ((4 * W * X : ℕ) : ℝ) :=
          Nat.cast_le.mpr (le_trans h1 h2)
      _ = ((4 * W : ℕ) : ℝ) * (X : ℝ) := by push_cast; ring
  have he₂ := hBV_at_Y Y₂ hY₂_lo hY₂_hi
  have he₁ := hBV_at_Y Y₁ hY₁_lo hY₁_hi
  rw [Finset.sum_add_distrib]
  have htot12 :
      (3 / 2 : ℝ) *
          ((∑ M_mod ∈ Finset.Icc 1 (W * D), maxChebyshevThetaAPError Y₂ M_mod) +
           (∑ M_mod ∈ Finset.Icc 1 (W * D), maxChebyshevThetaAPError Y₁ M_mod)) ≤
        (12 * (W : ℝ) * C_BV) * (X : ℝ) / L_X ^ (3 : ℕ) := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add he₂ he₁) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith only [h1,
      show (3 / 2 : ℝ) * ((4 * (W : ℝ) * C_BV) * (X : ℝ) / L_X ^ (3 : ℕ) +
          (4 * (W : ℝ) * C_BV) * (X : ℝ) / L_X ^ (3 : ℕ)) =
        (12 * (W : ℝ) * C_BV) * (X : ℝ) / L_X ^ (3 : ℕ) by ring]
  have hsq_ge : 48 * (W : ℝ) * C_BV / c₀ ≤ L_X ^ (2 : ℕ) := by
    have h1 : Real.sqrt (48 * (W : ℝ) * C_BV / c₀) ≤ L_X := by linarith only [hL_BV]
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (div_nonneg (by positivity) (le_of_lt hc₀_pos))] at h2
  have h12 : 12 * (W : ℝ) * C_BV ≤ (c₀ / 4) * L_X ^ (2 : ℕ) := by
    have hm := (div_le_iff₀ hc₀_pos).mp hsq_ge; linarith only [hm]
  refine le_trans htot12 ?_
  rw [div_le_div_iff₀ (pow_pos hLX_pos 3) hLX_pos]
  have hm := mul_le_mul_of_nonneg_right h12 (mul_nonneg (le_of_lt hX_pos) (le_of_lt hLX_pos))
  linarith only [hm, show ((c₀ / 4) * L_X ^ (2 : ℕ)) * ((X : ℝ) * L_X) = (c₀ / 4) * (X : ℝ) * L_X ^ (3 : ℕ) by ring,
    show (12 * (W : ℝ) * C_BV) * ((X : ℝ) * L_X) = (12 * (W : ℝ) * C_BV) * (X : ℝ) * L_X by ring]

private lemma chen_P2_scale_log_and_mainTerm_bounds
    {w₀ W X : ℕ} {B_BV C_BV C_B9 : ℝ}
    (hw₀5 : 5 ≤ w₀)
    (hw₀_log : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ))
    (hW2 : 2 ≤ W) (hX100 : 100 ≤ X)
    (hB_nn : 0 ≤ B_BV) (hC_pos : 0 < C_BV) (hCB9_pos : 0 < C_B9)
    (hCB9_bound : ∀ u : ℝ, 1 ≤ u → (1 + Real.log u) ^ (B_BV + 9) ≤ C_B9 * u ^ (1 / 100 : ℝ))
    (hBV35 : ∀ Y : ℝ, 2 ≤ Y →
      (∑ q ∈ Finset.Icc 1 (Nat.floor (Y ^ (1 / 2 : ℝ) / (1 + Real.log Y) ^ B_BV)),
        maxChebyshevThetaAPError Y q) ≤ C_BV * Y / (1 + Real.log Y) ^ (35 : ℝ))
    (hLX_2B : (2000000000 : ℝ) ≤ Real.log (X : ℝ))
    (hL_4W : 100000 * Real.log ((4 * W : ℕ) : ℝ) + 100000 ≤ Real.log (X : ℝ))
    (hL_w0 : Real.log ((2 * w₀ + 2 : ℕ) : ℝ) / (9 / 100 : ℝ) ≤ Real.log (X : ℝ))
    (hL_4Wpow : Real.log ((4 * W : ℕ) : ℝ) / (1 / 100 : ℝ) ≤ Real.log (X : ℝ))
    (hL_D0fit : Real.log (4 * C_B9 * ((4 * W : ℕ) : ℝ) ^ (1 / 100 : ℝ) + 1) / (7 / 200 : ℝ) ≤ Real.log (X : ℝ))
    (hL_pnt : (600000000 * C_BV + 1) * 3 ≤ Real.log (X : ℝ)) :
    let D : ℕ := Nat.floor ((X : ℝ) ^ (4997 / 10000 : ℝ))
    let z : ℕ := Nat.floor ((X : ℝ) ^ (9 / 100 : ℝ))
    let z_sw : ℕ := Nat.floor ((X : ℝ) ^ (1665 / 10000 : ℝ))
    let y : ℕ := Nat.floor (((4 * W * X : ℕ) : ℝ) ^ (1 / 3 : ℝ)) + 1
    let K₁ : ℕ := W * X + W
    let K₂ : ℕ := 2 * W * X + W + 1
    let D_0 : ℕ := Nat.floor ((1 + Real.log (K₂ : ℝ)) ^ (9 : ℕ))
    let L : List ℕ := rosserPrimeList w₀ z
    let L_sw : List ℕ := rosserPrimeList w₀ z_sw
    w₀ ≤ z ∧
    (1 / 2 : ℝ) * (X : ℝ) ^ (9 / 100 : ℝ) ≤ (z : ℝ) ∧
    ((4 * W : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) ∧
    z < y ∧
    y ≤ D ∧
    (719920 / 8000000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z : ℝ) ∧
    Real.log (z : ℝ) ≤ (9 / 100 : ℝ) * Real.log (X : ℝ) ∧
    1 ≤ D_0 ∧
    D_0 ≤ Nat.floor ((z : ℝ) ^ (1 / 2 : ℝ) / (1 + Real.log (K₂ : ℝ)) ^ B_BV) ∧
    z_sw < W * X ∧
    D ≤ X ∧
    W * D ≤ K₁ ∧
    (995 / 1000 : ℝ) * rosserPrimeDensity L ≤ rosserListMainTerm false 3 D 1 L ∧
    (1 / 2 : ℝ) * (∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
        (1 / ((q : ℝ) - 1)) * rosserListMainTerm true 3 (D / q) 1 L) ≤
      (799 / 1000 : ℝ) * rosserPrimeDensity L ∧
    (1 / 2 : ℝ) * Real.log (K₂ : ℝ) *
        ((((1 : ℝ) / (Nat.totient W : ℝ)) * rosserListMainTerm true 3 D 1 L_sw) *
          (∑ n ∈ Finset.Ioc K₁ K₂, f_chen z y n)) ≤
      (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) *
        ((193 / 1000 : ℝ) * rosserPrimeDensity L) := by
  intro D z z_sw y K₁ K₂ D_0 L L_sw
  have hX1 : 1 ≤ X := le_trans (by decide) hX100
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  let L_X : ℝ := Real.log (X : ℝ)
  have hLX_pos : 0 < L_X := by dsimp [L_X]; linarith only [hLX_2B]
  have hexp_bound : ∀ {K δ : ℝ}, 0 < K → 0 < δ → Real.log K / δ ≤ L_X → K ≤ (X : ℝ) ^ δ := by
    intro K δ hK hδ hle
    have h1 : Real.log K ≤ Real.log (X : ℝ) * δ := (div_le_iff₀ hδ).mp hle
    conv_lhs => rw [← Real.exp_log hK]
    rw [Real.rpow_def_of_pos hX_pos]
    exact Real.exp_le_exp.mpr h1
  have hX9_ge : ((2 * w₀ + 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ (9 / 100 : ℝ) :=
    hexp_bound (by positivity) (by norm_num) hL_w0
  have hwz : w₀ ≤ z := by
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (9 / 100 : ℝ))
    have h1 : (w₀ : ℝ) < (z : ℝ) := by dsimp [z]; push_cast at hX9_ge; linarith only [hfl, hX9_ge]
    exact le_of_lt (Nat.cast_lt.mp h1)
  have hz_half : (1 / 2 : ℝ) * (X : ℝ) ^ (9 / 100 : ℝ) ≤ (z : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (9 / 100 : ℝ))
    have h2 : (2 : ℝ) ≤ (X : ℝ) ^ (9 / 100 : ℝ) :=
      le_trans (Nat.cast_le.mpr (by omega : 2 ≤ 2 * w₀ + 2)) hX9_ge
    dsimp [z]; linarith only [hfl, h2]
  have hzz : z ≤ z_sw :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
  have h4W_X100 : ((4 * W : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) :=
    hexp_bound (by positivity) (by norm_num) hL_4Wpow
  have hzy : z < y := by
    have h1 : (z : ℝ) ≤ (X : ℝ) ^ (9 / 100 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (X : ℝ) ^ (9 / 100 : ℝ) < (X : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < X)) (by norm_num)
    have h3 : (X : ℝ) ^ (1 / 3 : ℝ) ≤ (((4 * W * X : ℕ) : ℝ)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hX_pos) (Nat.cast_le.mpr (show X ≤ 4 * W * X by nlinarith only [hW2, hX100])) (by norm_num)
    have h4 : (((4 * W * X : ℕ) : ℝ)) ^ (1 / 3 : ℝ) < (y : ℝ) := by
      dsimp only [y]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    exact Nat.cast_lt.mp (lt_of_le_of_lt h1 (lt_trans h2 (lt_of_le_of_lt h3 h4)))
  have hyD : y ≤ D := by
    have h4WX_pow : ((4 * W * X : ℕ) : ℝ) ≤ (X : ℝ) ^ (101 / 100 : ℝ) := by
      calc ((4 * W * X : ℕ) : ℝ) = ((4 * W : ℕ) : ℝ) * (X : ℝ) := by push_cast; ring
        _ ≤ (X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h4W_X100 (le_of_lt hX_pos)
        _ = (X : ℝ) ^ (101 / 100 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 2; norm_num
    have hy_r : (y : ℝ) ≤ (X : ℝ) ^ (101 / 300 : ℝ) + 1 := by
      have h1 : ((Nat.floor (((4 * W * X : ℕ) : ℝ) ^ (1 / 3 : ℝ)) : ℕ) : ℝ) ≤
          ((X : ℝ) ^ (101 / 100 : ℝ)) ^ (1 / 3 : ℝ) :=
        le_trans (Nat.floor_le (by positivity)) (Real.rpow_le_rpow (by positivity) h4WX_pow (by norm_num))
      rw [← Real.rpow_mul (le_of_lt hX_pos), show (101 / 100 : ℝ) * (1 / 3) = 101 / 300 by norm_num] at h1
      dsimp only [y]; rw [Nat.cast_add, Nat.cast_one]; linarith only [h1]
    have hgap : (X : ℝ) ^ (101 / 300 : ℝ) + 2 < (X : ℝ) ^ (4997 / 10000 : ℝ) := by
      have hle1 : (X : ℝ) ^ (101 / 300 : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (4997 / 10000 : ℝ) := by
        have h2 : (2 : ℝ) ≤ (X : ℝ) ^ (9 / 100 : ℝ) :=
          le_trans (Nat.cast_le.mpr (by omega : 2 ≤ 2 * w₀ + 2)) hX9_ge
        have h2' : (2 : ℝ) ≤ (X : ℝ) ^ (4891 / 30000 : ℝ) :=
          le_trans h2 (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
        have hm := mul_le_mul_of_nonneg_right h2' (Real.rpow_nonneg (le_of_lt hX_pos) (101 / 300 : ℝ))
        rw [← Real.rpow_add hX_pos, show (4891 / 30000 : ℝ) + 101 / 300 = 4997 / 10000 by norm_num] at hm
        linarith only [hm]
      have hge6 : (6 : ℝ) ≤ (X : ℝ) ^ (4997 / 10000 : ℝ) :=
        le_trans (Nat.cast_le.mpr (by omega : 6 ≤ 2 * w₀ + 2))
          (le_trans hX9_ge (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)))
      linarith only [hle1, hge6]
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (4997 / 10000 : ℝ))
    have hlt : (y : ℝ) < ((D : ℕ) : ℝ) := by dsimp [D]; linarith only [hy_r, hgap, hfl]
    exact le_of_lt (Nat.cast_lt.mp hlt)
  have hD2 : 2 ≤ D := le_trans (by omega : 2 ≤ w₀) (le_trans hwz (le_trans (le_of_lt hzy) hyD))
  have hz_pos_n : 0 < z := lt_of_lt_of_le (by omega) hwz
  have hz_pos_r : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz_pos_n
  have hzsw_pos_r : (0 : ℝ) < (z_sw : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hz_pos_n hzz)
  have hy_pos_n : 0 < y := lt_trans hz_pos_n hzy
  have hy_pos_r : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy_pos_n
  have hlz_lo : (719920 / 8000000 : ℝ) * L_X ≤ Real.log (z : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hz_half
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hX_pos,
      show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]] at h1
    dsimp [L_X] at *; linarith only [h1, Real.log_two_lt_d9, hLX_2B]
  have hlz_hi : Real.log (z : ℝ) ≤ (9 / 100 : ℝ) * L_X := by
    have h1 := Real.log_le_log hz_pos_r (Nat.floor_le (by positivity) : (z : ℝ) ≤ _)
    rwa [Real.log_rpow hX_pos] at h1
  have hlz1_hi : Real.log ((z + 1 : ℕ) : ℝ) ≤ (90001 / 1000000 : ℝ) * L_X := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((z + 1 : ℕ) : ℝ)) hz_pos_r)
    rw [Real.log_div (by positivity) (ne_of_gt hz_pos_r)] at h1
    have h2 : ((z + 1 : ℕ) : ℝ) / (z : ℝ) - 1 ≤ 1 := by
      have hz_ne : (z : ℝ) ≠ 0 := ne_of_gt hz_pos_r
      have : ((z + 1 : ℕ) : ℝ) / (z : ℝ) - 1 = 1 / (z : ℝ) := by push_cast; field_simp; ring
      rw [this]; exact (div_le_one hz_pos_r).mpr (Nat.one_le_cast.mpr hz_pos_n)
    linarith only [h1, h2, hlz_hi, hLX_2B]
  have hlzsw_lo : (166499 / 1000000 : ℝ) * L_X ≤ Real.log (z_sw : ℝ) := by
    have hzsw_half : (1 / 2 : ℝ) * (X : ℝ) ^ (1665 / 10000 : ℝ) ≤ (z_sw : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (1665 / 10000 : ℝ))
      have h2 : (2 : ℝ) ≤ (X : ℝ) ^ (1665 / 10000 : ℝ) :=
        le_trans (Nat.cast_le.mpr (by omega : 2 ≤ 2 * w₀ + 2))
          (le_trans hX9_ge (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)))
      dsimp [z_sw]; linarith only [hfl, h2]
    have h1 := Real.log_le_log (by positivity) hzsw_half
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hX_pos,
      show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]] at h1
    dsimp [L_X] at *; linarith only [h1, Real.log_two_lt_d9, hLX_2B]
  have hlzsw_hi : Real.log (z_sw : ℝ) ≤ (1665 / 10000 : ℝ) * L_X := by
    have h1 := Real.log_le_log hzsw_pos_r (Nat.floor_le (by positivity) : (z_sw : ℝ) ≤ _)
    rwa [Real.log_rpow hX_pos] at h1
  have hlD_lo : (3997300 / 8000000 : ℝ) * L_X ≤ Real.log (D : ℝ) := by
    have hD_half : (1 / 2 : ℝ) * (X : ℝ) ^ (4997 / 10000 : ℝ) ≤ (D : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (4997 / 10000 : ℝ))
      have h2 : (2 : ℝ) ≤ (X : ℝ) ^ (4997 / 10000 : ℝ) :=
        le_trans (Nat.cast_le.mpr (by omega : 2 ≤ 2 * w₀ + 2))
          (le_trans hX9_ge (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)))
      dsimp [D]; linarith only [hfl, h2]
    have h1 := Real.log_le_log (by positivity) hD_half
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hX_pos,
      show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]] at h1
    dsimp [L_X] at *; linarith only [h1, Real.log_two_lt_d9, hLX_2B]
  have hly1_lo : (1 / 3 : ℝ) * L_X ≤ Real.log ((y - 1 : ℕ) : ℝ) := by
    have hym1_ge : (X : ℝ) ^ (1 / 3 : ℝ) ≤ ((y - 1 : ℕ) : ℝ) := by
      dsimp [y]
      have h8X : 8 * (X : ℝ) ≤ ((4 * W * X : ℕ) : ℝ) := by
        have hnat : 8 * X ≤ 4 * W * X := by nlinarith only [hW2, hX100]
        exact_mod_cast hnat
      have h2X : 2 * (X : ℝ) ^ (1 / 3 : ℝ) ≤ (((4 * W * X : ℕ) : ℝ)) ^ (1 / 3 : ℝ) := by
        calc 2 * (X : ℝ) ^ (1 / 3 : ℝ)
            = (8 : ℝ) ^ (1 / 3 : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) := by
              have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
              rw [h8, ← Real.rpow_natCast 2 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              norm_num
          _ = (8 * (X : ℝ)) ^ (1 / 3 : ℝ) := (Real.mul_rpow (by norm_num) (le_of_lt hX_pos)).symm
          _ ≤ (((4 * W * X : ℕ) : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h8X (by norm_num)
      have hfl := Nat.lt_floor_add_one ((((4 * W * X : ℕ) : ℝ)) ^ (1 / 3 : ℝ))
      have h1_X3 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
      linarith only [h2X, hfl, h1_X3]
    have hl := Real.log_le_log (by positivity) hym1_ge
    rwa [Real.log_rpow hX_pos] at hl
  have hy1_ge1 : 1 ≤ y - 1 := by
    have : 1 < y := lt_of_le_of_lt (le_trans (by omega : 1 ≤ w₀) hwz) hzy
    omega
  have hly_hi : Real.log (y : ℝ) ≤ (2667200 / 8000000 : ℝ) * L_X := by
    have hy1_pos : (0 : ℝ) < ((y - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hy1_ge1
    have hdiff : Real.log (y : ℝ) - Real.log ((y - 1 : ℕ) : ℝ) ≤ 1 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hy_pos_r hy1_pos)
      rw [Real.log_div (ne_of_gt hy_pos_r) (ne_of_gt hy1_pos)] at h1
      have h2 : (y : ℝ) / ((y - 1 : ℕ) : ℝ) - 1 ≤ 1 := by
        have hcast : (y : ℝ) = ((y - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (Nat.sub_add_cancel (le_of_lt (lt_of_le_of_lt (by omega : 1 ≤ y - 1) (Nat.sub_lt hy_pos_n zero_lt_one)))).symm
        have hne : ((y - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hy1_pos
        have heq : (y : ℝ) / ((y - 1 : ℕ) : ℝ) - 1 = 1 / ((y - 1 : ℕ) : ℝ) := by rw [hcast]; field_simp; ring
        rw [heq]; exact (div_le_one hy1_pos).mpr (Nat.one_le_cast.mpr hy1_ge1)
      linarith only [h1, h2]
    have hym1_hi : Real.log ((y - 1 : ℕ) : ℝ) ≤ (1 / 3 : ℝ) * (Real.log ((4 * W : ℕ) : ℝ) + L_X) := by
      dsimp only [y] at hy1_pos ⊢
      rw [Nat.add_sub_cancel] at hy1_pos ⊢
      have h1 : Real.log ((Nat.floor (((4 * W * X : ℕ) : ℝ) ^ (1 / 3 : ℝ)) : ℕ) : ℝ) ≤
          Real.log ((((4 * W * X : ℕ) : ℝ)) ^ (1 / 3 : ℝ)) :=
        Real.log_le_log hy1_pos (Nat.floor_le (by positivity))
      have h2 : Real.log ((((4 * W * X : ℕ) : ℝ)) ^ (1 / 3 : ℝ)) =
          (1 / 3 : ℝ) * (Real.log ((4 * W : ℕ) : ℝ) + L_X) := by
        rw [Real.log_rpow (by positivity),
          show ((4 * W * X : ℕ) : ℝ) = ((4 * W : ℕ) : ℝ) * (X : ℝ) by push_cast; ring,
          Real.log_mul (by positivity) (ne_of_gt hX_pos)]
      linarith only [h1, h2]
    linarith only [hdiff, hym1_hi, hL_4W, hLX_2B]
  have hK2_le_4WX_nat : K₂ ≤ 4 * W * X := by dsimp only [K₂]; nlinarith only [hW2, hX100]
  have hK2_ge1 : 1 ≤ K₂ := by dsimp only [K₂]; exact Nat.le_add_left 1 _
  have h1_add_logK2_pos : 0 < 1 + Real.log (K₂ : ℝ) := by
    have hlr := Real.log_nonneg (Nat.one_le_cast.mpr hK2_ge1)
    linarith only [hlr]
  have hLK2_hi : Real.log (K₂ : ℝ) ≤ (1 + 1 / 100000 : ℝ) * L_X := by
    have h1 : Real.log (K₂ : ℝ) ≤ Real.log ((4 * W : ℕ) : ℝ) + L_X := by
      have h2 := Real.log_le_log (Nat.cast_pos.mpr hK2_ge1) (Nat.cast_le.mpr hK2_le_4WX_nat)
      rwa [show ((4 * W * X : ℕ) : ℝ) = ((4 * W : ℕ) : ℝ) * (X : ℝ) by push_cast; ring,
        Real.log_mul (by positivity) (ne_of_gt hX_pos)] at h2
    linarith only [h1, hL_4W]
  have hD0_1 : 1 ≤ D_0 := by
    have h1 : (1 : ℝ) ≤ (1 + Real.log (K₂ : ℝ)) ^ (9 : ℕ) :=
      one_le_pow₀ (by have hlr := Real.log_nonneg (Nat.one_le_cast.mpr hK2_ge1); linarith only [hlr])
    exact Nat.le_floor (by simpa only [Nat.cast_one] using h1)
  have hD0_fit : D_0 ≤ Nat.floor ((z : ℝ) ^ (1 / 2 : ℝ) / (1 + Real.log (K₂ : ℝ)) ^ B_BV) := by
    have hden_pos : 0 < (1 + Real.log (K₂ : ℝ)) ^ B_BV :=
      Real.rpow_pos_of_pos h1_add_logK2_pos _
    refine Nat.le_floor ((le_div_iff₀ hden_pos).mpr ?_)
    have hD0_r : (D_0 : ℝ) ≤ (1 + Real.log (K₂ : ℝ)) ^ (9 : ℝ) := by
      rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact Nat.floor_le (by positivity)
    have hprod_B9 : (D_0 : ℝ) * (1 + Real.log (K₂ : ℝ)) ^ B_BV ≤
        C_B9 * ((4 * W : ℕ) : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) := by
      calc (D_0 : ℝ) * (1 + Real.log (K₂ : ℝ)) ^ B_BV
          ≤ (1 + Real.log (K₂ : ℝ)) ^ (9 : ℝ) * (1 + Real.log (K₂ : ℝ)) ^ B_BV :=
            mul_le_mul_of_nonneg_right hD0_r (le_of_lt hden_pos)
        _ = (1 + Real.log (K₂ : ℝ)) ^ (B_BV + 9) := by
            rw [← Real.rpow_add h1_add_logK2_pos, add_comm (9 : ℝ) B_BV]
        _ ≤ C_B9 * (K₂ : ℝ) ^ (1 / 100 : ℝ) :=
            hCB9_bound (K₂ : ℝ) (Nat.one_le_cast.mpr hK2_ge1)
        _ ≤ C_B9 * (((4 * W : ℕ) : ℝ) * (X : ℝ)) ^ (1 / 100 : ℝ) := by
            have hK2_le : (K₂ : ℝ) ≤ ((4 * W : ℕ) : ℝ) * (X : ℝ) := by
              calc (K₂ : ℝ) ≤ ((4 * W * X : ℕ) : ℝ) := Nat.cast_le.mpr hK2_le_4WX_nat
                _ = ((4 * W : ℕ) : ℝ) * (X : ℝ) := by push_cast; ring
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hK2_le (by norm_num))
              (le_of_lt hCB9_pos)
        _ = C_B9 * ((4 * W : ℕ) : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (le_of_lt hX_pos)]; ring
    have hK_7200 : 4 * C_B9 * ((4 * W : ℕ) : ℝ) ^ (1 / 100 : ℝ) ≤ (X : ℝ) ^ (7 / 200 : ℝ) := by
      have h1 := hexp_bound (by positivity) (by norm_num) hL_D0fit
      linarith only [h1]
    have hsz : (1 / 4 : ℝ) * (X : ℝ) ^ (9 / 200 : ℝ) ≤ (z : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : ((1 / 4 : ℝ) * (X : ℝ) ^ (9 / 200 : ℝ)) ^ (2 : ℕ) ≤ (z : ℝ) := by
        have h1 : ((1 / 4 : ℝ) * (X : ℝ) ^ (9 / 200 : ℝ)) ^ (2 : ℕ) =
            (1 / 16 : ℝ) * ((X : ℝ) ^ (9 / 200 : ℝ)) ^ (2 : ℕ) := by ring
        rw [h1, ← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul (le_of_lt hX_pos),
          show (9 / 200 : ℝ) * ((2 : ℕ) : ℝ) = 9 / 100 by norm_num]
        have : 0 ≤ (X : ℝ) ^ (9 / 100 : ℝ) := Real.rpow_nonneg (le_of_lt hX_pos) _
        linarith only [hz_half, this]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 4 : ℝ) * (X : ℝ) ^ (9 / 200 : ℝ))]
      exact Real.sqrt_le_sqrt hsq
    calc (D_0 : ℝ) * (1 + Real.log (K₂ : ℝ)) ^ B_BV
        ≤ (1 / 4 : ℝ) * (4 * C_B9 * ((4 * W : ℕ) : ℝ) ^ (1 / 100 : ℝ)) * (X : ℝ) ^ (1 / 100 : ℝ) := by
          linarith only [hprod_B9]
      _ ≤ (1 / 4 : ℝ) * (X : ℝ) ^ (7 / 200 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_7200 (by norm_num)) (by positivity)
      _ = (1 / 4 : ℝ) * ((X : ℝ) ^ (7 / 200 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ)) := by ring
      _ = (1 / 4 : ℝ) * (X : ℝ) ^ (9 / 200 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 2; norm_num
      _ ≤ (z : ℝ) ^ (1 / 2 : ℝ) := hsz
  have hPNT_y : ∀ M : ℕ, y ≤ M → M ≤ K₂ → maxChebyshevThetaAPError (M : ℝ) 1 ≤ (1 / 600000000 : ℝ) * (M : ℝ) := by
    intro M hyM hMK2
    have hM_ge2 : 2 ≤ M := le_trans (le_trans (by omega : 2 ≤ w₀) (le_trans hwz (le_of_lt hzy))) hyM
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM_ge2
    have h1_add_logM_ge1 : 1 ≤ 1 + Real.log (M : ℝ) := by
      have hlr := Real.log_nonneg (by linarith only [hM2] : (1 : ℝ) ≤ (M : ℝ))
      linarith only [hlr]
    have h1_mem : 1 ∈ Finset.Icc 1 (Nat.floor ((M : ℝ) ^ (1 / 2 : ℝ) / (1 + Real.log (M : ℝ)) ^ B_BV)) := by
      refine Finset.mem_Icc.mpr ⟨le_rfl, le_trans hD0_1 (le_trans hD0_fit (Nat.floor_mono ?_))⟩
      refine div_le_div₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (le_trans (le_of_lt hzy) hyM)) (by norm_num))
        (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one h1_add_logM_ge1) _)
        (Real.rpow_le_rpow (le_trans zero_le_one h1_add_logM_ge1)
          (add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two hM_ge2)) (Nat.cast_le.mpr hMK2))) hB_nn)
    have hsingle := Finset.single_le_sum (fun q _ => maxChebyshevThetaAPError_nonneg (M : ℝ) q) h1_mem
    have hbv := le_trans hsingle (hBV35 (M : ℝ) hM2)
    have h1_35 : 1 + Real.log (M : ℝ) ≤ (1 + Real.log (M : ℝ)) ^ (35 : ℝ) := by
      calc 1 + Real.log (M : ℝ) = (1 + Real.log (M : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 + Real.log (M : ℝ)) ^ (35 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1_add_logM_ge1 (by norm_num)
    have hly_le_M : (1 / 3 : ℝ) * L_X ≤ 1 + Real.log (M : ℝ) := by
      have h1 : Real.log ((y - 1 : ℕ) : ℝ) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hy1_ge1) (Nat.cast_le.mpr (le_trans (Nat.sub_le y 1) hyM))
      linarith only [hly1_lo, h1]
    calc maxChebyshevThetaAPError (M : ℝ) 1
        ≤ C_BV * (M : ℝ) / (1 + Real.log (M : ℝ)) ^ (35 : ℝ) := hbv
      _ ≤ C_BV * (M : ℝ) / ((1 / 3 : ℝ) * L_X) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (le_trans hly_le_M h1_35)
      _ ≤ (1 / 600000000 : ℝ) * (M : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have : C_BV ≤ (1 / 600000000 : ℝ) * ((1 / 3 : ℝ) * L_X) := by linarith only [hL_pnt]
          nlinarith only [this, show (0 : ℝ) ≤ (M : ℝ) by positivity]
  have hTall_le := chen_T_all_48panel_upper_bound hw₀_log hW2 hX1 hLX_2B hwz hzy
    hlz_lo hly1_lo hly_hi (le_trans hLK2_hi (by linarith only [hLX_pos])) hPNT_y
  have hz5_le_D : z ^ (5 : ℕ) ≤ D := by
    have hz_r : (z : ℝ) ≤ (X : ℝ) ^ (9 / 100 : ℝ) := Nat.floor_le (by positivity)
    have hz5_r : ((z ^ (5 : ℕ) : ℕ) : ℝ) ≤ (X : ℝ) ^ (45 / 100 : ℝ) := by
      rw [Nat.cast_pow]
      calc (z : ℝ) ^ (5 : ℕ) ≤ ((X : ℝ) ^ (9 / 100 : ℝ)) ^ (5 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_r 5
        _ = (X : ℝ) ^ (45 / 100 : ℝ) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul (le_of_lt hX_pos)]; congr 1; norm_num
    have hgap : (X : ℝ) ^ (45 / 100 : ℝ) + 1 < (X : ℝ) ^ (4997 / 10000 : ℝ) := by
      have h2 : (2 : ℝ) ≤ (X : ℝ) ^ (497 / 10000 : ℝ) := by
        have h9 : (4 : ℝ) ≤ (X : ℝ) ^ (9 / 100 : ℝ) :=
          le_trans (Nat.cast_le.mpr (by omega : 4 ≤ 2 * w₀ + 2)) hX9_ge
        have h45 : (2 : ℝ) ≤ (X : ℝ) ^ (9 / 200 : ℝ) := by
          have hs := Real.sqrt_le_sqrt h9
          rw [show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
            Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hX_pos), show (9 / 100 : ℝ) * (1 / 2) = 9 / 200 by norm_num] at hs
          exact hs
        exact le_trans h45 (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
      have hm := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (le_of_lt hX_pos) (45 / 100 : ℝ))
      rw [← Real.rpow_add hX_pos, show (497 / 10000 : ℝ) + 45 / 100 = 4997 / 10000 by norm_num] at hm
      have h4 : (4 : ℝ) ≤ (X : ℝ) ^ (4997 / 10000 : ℝ) :=
        le_trans (Nat.cast_le.mpr (by omega : 4 ≤ 2 * w₀ + 2))
          (le_trans hX9_ge (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)))
      linarith only [hm, h4]
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (4997 / 10000 : ℝ))
    have hlt : ((z ^ (5 : ℕ) : ℕ) : ℝ) < (D : ℝ) := by dsimp [D]; linarith only [hz5_r, hgap, hfl]
    exact le_of_lt (Nat.cast_lt.mp hlt)
  have hT1_lo : (995 / 1000 : ℝ) * rosserPrimeDensity L ≤ rosserListMainTerm false 3 D 1 L := by
    refine (rosser_B3_mainTerm_surplus_bounds hw₀_log).2.1 z D hD2 hz5_le_D ?_
    have hD_pos : 0 < (3997300 / 8000000 : ℝ) * L_X := by positivity
    calc Real.log (z : ℝ) / Real.log (D : ℝ)
        ≤ ((9 / 100 : ℝ) * L_X) / ((3997300 / 8000000 : ℝ) * L_X) :=
          div_le_div₀ (by positivity) hlz_hi hD_pos hlD_lo
      _ ≤ 181 / 1000 := by have : L_X ≠ 0 := ne_of_gt hLX_pos; field_simp; norm_num
  have hT2_hi :
      (1 / 2 : ℝ) * (∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
        (1 / ((q : ℝ) - 1)) * rosserListMainTerm true 3 (D / q) 1 L) ≤
      (799 / 1000 : ℝ) * rosserPrimeDensity L :=
    (rosser_B3_mainTerm_surplus_bounds hw₀_log).2.2 hLX_2B hwz (le_of_lt hzy) hlz_lo hlz_hi hly_hi hlD_lo
  have hT3_mt_hi := chen_P2_term3_mainTerm_le hw₀_log hW2 hX1 hD2 hLX_2B hwz hzz
    hlz_lo hlz1_hi hlzsw_lo hlzsw_hi hlD_lo hLK2_hi hTall_le
  have hzsw_WX : z_sw < W * X := by
    have h1 : (z_sw : ℝ) ≤ (X : ℝ) ^ (1665 / 10000 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (X : ℝ) ^ (1665 / 10000 : ℝ) < (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (Nat.one_lt_cast.mpr (lt_of_lt_of_le (by decide) hX100)) (by norm_num)
    rw [Real.rpow_one] at h2
    have h3 : (X : ℝ) ≤ ((W * X : ℕ) : ℝ) := Nat.cast_le.mpr (show X ≤ W * X by nlinarith only [hW2, hX100])
    exact Nat.cast_lt.mp (lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3))
  have hD_le_X : D ≤ X := by
    have h1 : (D : ℝ) ≤ (X : ℝ) ^ (4997 / 10000 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (X : ℝ) ^ (4997 / 10000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    rw [Real.rpow_one] at h2
    exact Nat.cast_le.mp (le_trans h1 h2)
  have hWD_K1 : W * D ≤ K₁ := by
    dsimp [K₁]; exact le_trans (Nat.mul_le_mul_left W hD_le_X) (Nat.le_add_right _ _)
  exact ⟨hwz, hz_half, h4W_X100, hzy, hyD, hlz_lo, hlz_hi, hD0_1, hD0_fit,
    hzsw_WX, hD_le_X, hWD_K1, hT1_lo, hT2_hi, hT3_mt_hi⟩

/-- **Chen's Theorem on Shifted Primes (`(p, P_2)`) Under `BombieriVinogradovTheorem` Alone (`θ = 1 / 2`)**:
Combining our degree-`3` combinatorial Rosser linear lower/upper sieves (`D = ⌊X^(4997 / 10000)⌋`,
`z = ⌊X^(9 / 100)⌋`, `z_sw = ⌊X^(1665 / 10000)⌋`), Chen's Buchstab–Möbius `P_2` switching inequality
(`y = ⌊(4 W X)^(1 / 3)⌋ + 1`), Type-II hyperbolic Large-Sieve + `BombieriVinogradovTheorem` progression
equidistribution (`D_0 = ⌊(1 + ln K₂)^9⌋`), and 80-panel / 48-panel `logRat3` Mertens certification
(`(995 - 799 - 193) / 1000 = +3 / 1000` positive main-term surplus) proves that
`BombieriVinogradovTheorem` (`θ = 1 / 2`, **zero** `θ > 1 / 2` hypotheses) implies infinitely many
primes `p` such that:
- `Squarefree (p + 2)`,
- `(p : ℝ) ^ (1 / 12 : ℝ) < ((p + 2).minFac : ℝ)`, and
- `primeOmega (p + 2) ≤ 2` (`(p, P_2)`). -/
theorem almostPrimeTwins_squarefree_P2_of_bombieriVinogradov
    (hBV : BombieriVinogradovTheorem) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      Squarefree (p + 2) ∧
      (p : ℝ) ^ (1 / 12 : ℝ) < ((p + 2).minFac : ℝ) ∧
      primeOmega (p + 2) ≤ 2 := by
  intro N
  obtain ⟨B_BV, hB_nn, C_BV, hC_pos, hBV35⟩ := hBV 35 (by norm_num : (0 : ℝ) < 35)
  obtain ⟨C_B, hCB_pos, hCB_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow hB_nn (by norm_num : (0 : ℝ) < 1 / 20000)
  obtain ⟨C_B9, hCB9_pos, hCB9_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow (by linarith only [hB_nn] : 0 ≤ B_BV + 9) (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨C_sq, hCsq_pos, hCsq_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow (B := (2 : ℝ)) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨C_16, hC16_pos, hC16_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow (B := (16 : ℝ)) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 10000)
  -- Fixed universal `w₀` (`ln w₀ ≥ 200000000`) and primorial `W = ∏_{2 ≤ p ≤ w₀, Prime p} p`
  obtain ⟨w₀, hw₀_eq⟩ : ∃ w₀ : ℕ, w₀ = max 5 (Nat.ceil (Real.exp (200000000 : ℝ))) := ⟨_, rfl⟩
  have hw₀5 : 5 ≤ w₀ := by rw [hw₀_eq]; exact le_max_left 5 _
  have hw₀_log : (200000000 : ℝ) ≤ Real.log (w₀ : ℝ) := by
    have he : Real.exp (200000000 : ℝ) ≤ (w₀ : ℝ) := by
      rw [hw₀_eq]; exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 5 _)
    have hl := Real.log_le_log (Real.exp_pos _) he
    rwa [Real.log_exp] at hl
  obtain ⟨W, hW_eq⟩ : ∃ W : ℕ, W = ∏ p ∈ (Finset.Icc 2 w₀).filter Nat.Prime, p := ⟨_, rfl⟩
  have h2W : 2 ∣ W := by
    rw [hW_eq]
    exact Finset.dvd_prod_of_mem (fun p => p)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩)
  have hW_pos : 1 ≤ W := by
    rw [hW_eq]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have hW2 : 2 ≤ W := Nat.le_of_dvd hW_pos h2W
  have hW_pr_w0 : ∀ p : ℕ, Nat.Prime p → p ∣ W → p ≤ w₀ := by
    intro p hp hd
    rw [hW_eq] at hd
    rcases (hp.prime.dvd_finset_prod_iff _).mp hd with ⟨q, hq_mem, hpq⟩
    rcases Finset.mem_filter.mp hq_mem with ⟨hq_icc, hq_pr⟩
    have heq := (hq_pr.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
    subst heq; exact (Finset.mem_Icc.mp hq_icc).2
  have hlogw0_pos : 0 < Real.log (w₀ : ℝ) := by linarith only [hw₀_log]
  obtain ⟨c₀, hc₀_eq⟩ : ∃ c₀ : ℝ,
      c₀ = (3 / 1000 : ℝ) * ((W : ℝ) / (W.totient : ℝ)) *
        Real.exp (-16 / Real.log (w₀ : ℝ)) * Real.log (w₀ : ℝ) := ⟨_, rfl⟩
  have hc₀_pos : 0 < c₀ := by
    rw [hc₀_eq]; have : 0 < W.totient := Nat.totient_pos.mpr hW_pos; positivity
  obtain ⟨K_bad_const, hKbad_eq⟩ : ∃ K : ℝ,
      K = (4 : ℝ) ^ (12 : ℕ) * (4 * C_sq) * (2 + 2 * Real.sqrt (W : ℝ)) := ⟨_, rfl⟩
  have hKbad_pos : 0 < K_bad_const := by rw [hKbad_eq]; positivity
  -- Choose scale `X ≥ max 100 N` satisfying all explicit threshold bounds simultaneously!
  obtain ⟨X, hX100, hXN, hX_bounds⟩ := chenP2_exists_nat_ge100_and_forall_le_log N
    [2000000000,
     100000 * Real.log ((4 * W : ℕ) : ℝ) + 100000,
     Real.log ((2 * w₀ + 2 : ℕ) : ℝ) / (9 / 100 : ℝ),
     Real.log ((4 * W : ℕ) : ℝ) / (1 / 100 : ℝ),
     Real.log ((W : ℝ) * C_B * ((4 * W : ℕ) : ℝ) ^ (1 / 20000 : ℝ) + 1) / (5 / 20000 : ℝ),
     Real.log (4 * C_B9 * ((4 * W : ℕ) : ℝ) ^ (1 / 100 : ℝ) + 1) / (7 / 200 : ℝ),
     Real.sqrt (48 * (W : ℝ) * C_BV / c₀) + 1,
     (600000000 * C_BV + 1) * 3,
     Real.log (4 * K_bad_const / c₀ + 1) / (2 / 25 : ℝ),
     12 * (96000 * (W : ℝ)) / c₀ + 1,
     12 * (chenBVScaleConst * (W : ℝ) * C_BV) / c₀ + 1,
     Real.log (12 * ((2 : ℝ) ^ (16 : ℕ) * (300000 * (W : ℝ) * Real.sqrt (W : ℝ)) * C_16) / c₀ + 1) / (2 / 10000 : ℝ),
     Real.log (2 * ((3 * W : ℕ) : ℝ) ^ (1 / 12 : ℝ) + 1) / (1 / 150 : ℝ)]
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  let L_X : ℝ := Real.log (X : ℝ)
  have hLX_2B : (2000000000 : ℝ) ≤ L_X := hX_bounds _ (by simp)
  have hL_4W : 100000 * Real.log ((4 * W : ℕ) : ℝ) + 100000 ≤ L_X := hX_bounds _ (by simp)
  have hL_w0 : Real.log ((2 * w₀ + 2 : ℕ) : ℝ) / (9 / 100 : ℝ) ≤ L_X := hX_bounds _ (by simp)
  have hL_4Wpow : Real.log ((4 * W : ℕ) : ℝ) / (1 / 100 : ℝ) ≤ L_X := hX_bounds _ (by simp)
  have hL_mod : Real.log ((W : ℝ) * C_B * ((4 * W : ℕ) : ℝ) ^ (1 / 20000 : ℝ) + 1) / (5 / 20000 : ℝ) ≤ L_X := hX_bounds _ (by simp)
  have hL_D0fit : Real.log (4 * C_B9 * ((4 * W : ℕ) : ℝ) ^ (1 / 100 : ℝ) + 1) / (7 / 200 : ℝ) ≤ L_X := hX_bounds _ (by simp)
  have hL_BV : Real.sqrt (48 * (W : ℝ) * C_BV / c₀) + 1 ≤ L_X := hX_bounds _ (by simp)
  have hL_pnt : (600000000 * C_BV + 1) * 3 ≤ L_X := hX_bounds _ (by simp)
  have hL_bad : Real.log (4 * K_bad_const / c₀ + 1) / (2 / 25 : ℝ) ≤ L_X := hX_bounds _ (by simp)
  have hL_large : 12 * (96000 * (W : ℝ)) / c₀ + 1 ≤ L_X := hX_bounds _ (by simp)
  have hL_small_bv : 12 * (chenBVScaleConst * (W : ℝ) * C_BV) / c₀ + 1 ≤ L_X := hX_bounds _ (by simp)
  have hL_pow_sw : Real.log (12 * ((2 : ℝ) ^ (16 : ℕ) * (300000 * (W : ℝ) * Real.sqrt (W : ℝ)) * C_16) / c₀ + 1) / (2 / 10000 : ℝ) ≤ L_X := hX_bounds _ (by simp)
  have hL_rough : Real.log (2 * ((3 * W : ℕ) : ℝ) ^ (1 / 12 : ℝ) + 1) / (1 / 150 : ℝ) ≤ L_X := hX_bounds _ (by simp)
  clear hX_bounds
  have hexp_bound : ∀ {K δ : ℝ}, 0 < K → 0 < δ → Real.log K / δ ≤ L_X → K ≤ (X : ℝ) ^ δ := by
    intro K δ hK hδ hle
    have h1 : Real.log K ≤ Real.log (X : ℝ) * δ := (div_le_iff₀ hδ).mp hle
    conv_lhs => rw [← Real.exp_log hK]
    rw [Real.rpow_def_of_pos hX_pos]
    exact Real.exp_le_exp.mpr h1
  -- Parameters: `D, z, z_sw, y, K₁, K₂, D_0`
  let D : ℕ := Nat.floor ((X : ℝ) ^ (4997 / 10000 : ℝ))
  let z : ℕ := Nat.floor ((X : ℝ) ^ (9 / 100 : ℝ))
  let z_sw : ℕ := Nat.floor ((X : ℝ) ^ (1665 / 10000 : ℝ))
  let y : ℕ := Nat.floor (((4 * W * X : ℕ) : ℝ) ^ (1 / 3 : ℝ)) + 1
  let K₁ : ℕ := W * X + W
  let K₂ : ℕ := 2 * W * X + W + 1
  let D_0 : ℕ := Nat.floor ((1 + Real.log (K₂ : ℝ)) ^ (9 : ℕ))
  let L : List ℕ := rosserPrimeList w₀ z
  let L_sw : List ℕ := rosserPrimeList w₀ z_sw
  -- Unpack all parameter, logarithm, and main-term bounds from `chen_P2_scale_log_and_mainTerm_bounds`!
  have hLX_pos : 0 < L_X := by linarith only [hLX_2B]
  rcases chen_P2_scale_log_and_mainTerm_bounds hw₀5 hw₀_log hW2 hX100 hB_nn hC_pos hCB9_pos hCB9_bound hBV35
      hLX_2B hL_4W hL_w0 hL_4Wpow hL_D0fit hL_pnt with
    ⟨hwz, hz_half, h4W_X100, hzy, hyD, hlz_lo, hlz_hi, hD0_1, hD0_fit,
      hzsw_WX, hD_le_X, hWD_K1, hT1_lo, hT2_hi, hT3_mt_hi⟩
  -- Switched progression upper bound (`chen_switched_sieve_progression_upper_bound`)!
  rcases rosserErrAtDepth_rosserPrimeList_eq_sum w₀ z_sw 3 1 with ⟨_, hpw_sw, hmem_sw, _, _⟩
  have hcop_W_Lsw : ∀ p ∈ L_sw, Nat.Coprime W p := by
    intro p hp
    rcases hmem_sw p hp with ⟨hp_gt, _, hp_pr⟩
    exact (hp_pr.coprime_iff_not_dvd.mpr fun hd => not_lt_of_ge (hW_pr_w0 p hp_pr hd) hp_gt).symm
  have hX1 : 1 ≤ X := le_trans (by decide) hX100
  have hz2 : 2 ≤ z := le_trans (by decide : 2 ≤ 5) (le_trans hw₀5 hwz)
  have hD1 : 1 ≤ D := le_trans (by decide : 1 ≤ 2) (le_trans hz2 (le_trans (le_of_lt hzy) hyD))
  have hswitched := chen_switched_sieve_progression_upper_bound
    (z := z) (z_sw := z_sw) (y := y) (W := W) (X := X) (D := D) (D_0 := D_0) (L_sw := L_sw)
    hz2 hzy hW2 h2W (fun p hp hd => le_trans (hW_pr_w0 p hp hd) hwz)
    hpw_sw (fun p hp => (hmem_sw p hp).2.2) hcop_W_Lsw (fun p hp => (hmem_sw p hp).2.1)
    hX1 hzsw_WX hD1 hWD_K1
    (le_trans hyD (le_trans hD_le_X (by nlinarith only [hW2, hX100])))
    hD0_1 hB_nn hC_pos hBV35 hD0_fit
  -- Bound the switched progression error by `≤ (c₀ / 4) * X / L_X`!
  have hy_lo_X3 : (X : ℝ) ^ (1 / 3 : ℝ) ≤ (y : ℝ) := by
    have h1 : (X : ℝ) ^ (1 / 3 : ℝ) ≤ (((4 * W * X : ℕ) : ℝ)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hX_pos) (Nat.cast_le.mpr (show X ≤ 4 * W * X by nlinarith only [hW2, hX100])) (by norm_num)
    have h2 : (((4 * W * X : ℕ) : ℝ)) ^ (1 / 3 : ℝ) < (y : ℝ) := by
      dsimp [y]; push_cast; exact Nat.lt_floor_add_one _
    linarith only [h1, h2]
  have hX_pow_sw :
      12 * ((2 : ℝ) ^ (16 : ℕ) * (300000 * (W : ℝ) * Real.sqrt (W : ℝ)) * C_16) / c₀ ≤
        (X : ℝ) ^ (2 / 10000 : ℝ) := by
    have h1 := hexp_bound (by positivity) (by norm_num) hL_pow_sw
    linarith only [h1]
  have hlog4W_le : 1 + Real.log ((4 * W : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
    have h0 : 0 ≤ Real.log ((4 * W : ℕ) : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ 4 * W))
    dsimp only [L_X] at hL_4W
    linarith only [hL_4W, h0]
  have hsw_err := chen_P2_switched_error_le hW2 hX100 hLX_2B
    hlog4W_le
    (Nat.floor_le (Real.rpow_nonneg (le_of_lt hX_pos) (4997 / 10000 : ℝ))) hWD_K1 hz_half
    (by dsimp only [L_X] at hlz_lo hLX_pos; linarith only [hlz_lo, hLX_pos]) hy_lo_X3 rfl
    hC_pos hC16_pos hC16_bound hc₀_pos
    (by dsimp only [L_X] at hL_large; linarith only [hL_large])
    (by dsimp only [L_X] at hL_small_bv; linarith only [hL_small_bv]) hX_pow_sw
  -- Bound the Term 1 & Term 2 Rosser progression error by `≤ (c₀ / 4) * X / L_X`!
  let Y₂ : ℝ := ((2 * W * X + (W - 1) : ℕ) : ℝ)
  let Y₁ : ℝ := ((W * X + (W - 1) - 1 : ℕ) : ℝ)
  have hKmod_X : (W : ℝ) * C_B * ((4 * W : ℕ) : ℝ) ^ (1 / 20000 : ℝ) ≤ (X : ℝ) ^ (5 / 20000 : ℝ) := by
    have h1 := hexp_bound (by positivity) (by norm_num) hL_mod; linarith only [h1]
  have hBV_err_le :
      (3 / 2 : ℝ) *
          (∑ M_mod ∈ Finset.Icc 1 (W * D),
            (maxChebyshevThetaAPError Y₂ M_mod + maxChebyshevThetaAPError Y₁ M_mod)) ≤
        (c₀ / 4) * (X : ℝ) / L_X :=
    chen_P2_rosser_bv_error_le hW2 hX100 hLX_2B (Nat.floor_le (by positivity))
      hC_pos hCB_pos hCB_bound hBV35 hc₀_pos hKmod_X hL_BV
  -- Assemble net main-term gap `≥ c₀ * X / L_X` and combine with `chen_P2_injective_wTrick_lower_transfer`!
  have hVL_lo := (rosserPrimeDensity_filter_le_ratio_and_pos (w := w₀) (z := z) hw₀5 hwz).2.1
  change Real.exp (-16 / Real.log (w₀ : ℝ)) * (Real.log (w₀ : ℝ) / Real.log (z : ℝ)) ≤ rosserPrimeDensity L at hVL_lo
  have hmain_gap :
      c₀ * (X : ℝ) / L_X ≤
        (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
          (rosserListMainTerm false 3 D 1 L -
            (1 / 2 : ℝ) * (∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
              ((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 3 (D / q) 1 L) -
            (193 / 1000 : ℝ) * rosserPrimeDensity L) := by
    have hdiff_mt : (3 / 1000 : ℝ) * rosserPrimeDensity L ≤
        rosserListMainTerm false 3 D 1 L -
          (1 / 2 : ℝ) * (∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
            ((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 3 (D / q) 1 L) -
          (193 / 1000 : ℝ) * rosserPrimeDensity L := by
      linarith only [hT1_lo, hT2_hi]
    have hVL_LX : Real.exp (-16 / Real.log (w₀ : ℝ)) * (Real.log (w₀ : ℝ) / L_X) ≤ rosserPrimeDensity L :=
      le_trans
        (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (le_of_lt hlogw0_pos) (by linarith only [hlz_lo, hLX_pos])
            (by linarith only [hlz_hi, hLX_pos]))
          (le_of_lt (Real.exp_pos _)))
        hVL_lo
    have hWX : ((W : ℝ) / (W.totient : ℝ)) * (X : ℝ) ≤ ((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ) := by
      rw [mul_comm ((W : ℝ) / _), mul_div_assoc', ← mul_comm (W : ℝ)]
      have hcast : (W : ℝ) * (X : ℝ) ≤ ((W * X + 1 : ℕ) : ℝ) := by
        have h1 : (((W * X : ℕ) : ℝ)) ≤ ((W * X + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ (W * X))
        rwa [Nat.cast_mul] at h1
      exact div_le_div_of_nonneg_right hcast (Nat.cast_nonneg _)
    calc c₀ * (X : ℝ) / L_X
        = (((W : ℝ) / (W.totient : ℝ)) * (X : ℝ)) *
            ((3 / 1000 : ℝ) * (Real.exp (-16 / Real.log (w₀ : ℝ)) * (Real.log (w₀ : ℝ) / L_X))) := by
          rw [hc₀_eq]; ring
      _ ≤ (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * ((3 / 1000 : ℝ) * rosserPrimeDensity L) :=
          mul_le_mul hWX (mul_le_mul_of_nonneg_left hVL_LX (by norm_num)) (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiff_mt (by positivity)
  rcases chen_P2_injective_wTrick_lower_transfer hw₀5 hW_eq hX1 hwz hzy hyD with
    ⟨hpt_not_rough, hpt_rough, htransfer_lo⟩
  let mPrimeLog : ℕ → ℝ := fun m =>
    if Nat.Prime (W * m + (W - 1)) then Real.log ((W * m + (W - 1) : ℕ) : ℝ) else 0
  let wt_chen : ℕ → ℝ := fun m =>
    (rosserListSieveSum false 3 D 1 L (W * m + W + 1) -
      (1 / 2 : ℝ) * ∑ q ∈ (Finset.Ioo z y).filter Nat.Prime,
        (if q ∣ (W * m + W + 1) then rosserListSieveSum true 3 (D / q) 1 L (W * m + W + 1) else 0) -
      (1 / 2 : ℝ) * f_chen z y (W * m + W + 1)) * mPrimeLog m
  have hhalf_sw := mul_le_mul_of_nonneg_left hswitched (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hsum_all_lo : (c₀ / 2) * (X : ℝ) / L_X ≤ ∑ m ∈ Finset.Icc X (2 * X), wt_chen m := by
    have hsplit_sw :
        (1 / 2 : ℝ) * (Real.log (K₂ : ℝ) *
          ((((1 : ℝ) / (Nat.totient W : ℝ)) * rosserListMainTerm true 3 D 1 L_sw) *
              (∑ n ∈ Finset.Ioc K₁ K₂, f_chen z y n) +
            ((1 : ℝ) / (Nat.totient W : ℝ)) *
              ((K₂ : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ) / (z : ℝ)) +
            8 * (D_0 : ℝ) * (1 + Real.log (K₂ : ℝ)) ^ (5 : ℕ) *
              ((K₂ : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K₂ : ℝ) / (1 + Real.log (z : ℝ)) ^ (35 : ℝ)) +
            12000 * (1 + Real.log (K₂ : ℝ)) ^ (6 : ℕ) *
              ((K₂ : ℝ) / (D_0 : ℝ) + (K₂ : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
                ((W * D : ℕ) : ℝ) * Real.sqrt (K₂ : ℝ)))) =
        (1 / 2 : ℝ) * Real.log (K₂ : ℝ) *
          ((((1 : ℝ) / (Nat.totient W : ℝ)) * rosserListMainTerm true 3 D 1 L_sw) *
            (∑ n ∈ Finset.Ioc K₁ K₂, f_chen z y n)) +
        (1 / 2 : ℝ) * Real.log (K₂ : ℝ) *
          (((1 : ℝ) / (Nat.totient W : ℝ)) *
              ((K₂ : ℝ) * (1 + Real.log (D : ℝ)) ^ (3 : ℕ) / (z : ℝ)) +
            8 * (D_0 : ℝ) * (1 + Real.log (K₂ : ℝ)) ^ (5 : ℕ) *
              ((K₂ : ℝ) / (z : ℝ) + (D_0 : ℝ) * C_BV * (K₂ : ℝ) / (1 + Real.log (z : ℝ)) ^ (35 : ℝ)) +
            12000 * (1 + Real.log (K₂ : ℝ)) ^ (6 : ℕ) *
              ((K₂ : ℝ) / (D_0 : ℝ) + (K₂ : ℝ) * (1 / Real.sqrt (z : ℝ) + 1 / (y : ℝ)) +
                ((W * D : ℕ) : ℝ) * Real.sqrt (K₂ : ℝ))) := by ring
    have hc_alg : c₀ * (X : ℝ) / L_X - (c₀ / 4) * (X : ℝ) / L_X - (c₀ / 4) * (X : ℝ) / L_X =
        (c₀ / 2) * (X : ℝ) / L_X := by ring
    have hmt_alg :
        (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
          (rosserListMainTerm false 3 D 1 L -
            (1 / 2 : ℝ) * (∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
              ((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 3 (D / q) 1 L)) -
          (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * ((193 / 1000 : ℝ) * rosserPrimeDensity L) =
        (((W * X + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
          (rosserListMainTerm false 3 D 1 L -
            (1 / 2 : ℝ) * (∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
              ((1 : ℝ) / ((q : ℝ) - 1)) * rosserListMainTerm true 3 (D / q) 1 L) -
            (193 / 1000 : ℝ) * rosserPrimeDensity L) := by ring
    dsimp only [L_X, D, z, z_sw, y, K₁, K₂, D_0, L, L_sw, Y₂, Y₁, mPrimeLog, wt_chen] at *
    linarith only [htransfer_lo, hmain_gap, hBV_err_le, hhalf_sw, hsplit_sw, hT3_mt_hi, hsw_err, hc_alg, hmt_alg]
  -- Prune non-squarefree `z`-rough shifted neighbors (`BadSq`)!
  let BadSq := (Finset.Icc X (2 * X)).filter
    (fun m => z < (W * m + W + 1).minFac ∧ ¬ Squarefree (W * m + W + 1))
  have hBadSq_lt : (∑ m ∈ BadSq, wt_chen m) < (c₀ / 4) * (X : ℝ) / L_X := by
    have hlog3W : Real.log ((3 * W : ℕ) : ℝ) ≤ L_X := by
      have h1 : Real.log ((3 * W : ℕ) : ℝ) ≤ Real.log ((4 * W : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.mul_le_mul_right W (by decide)))
      have h0 : 0 ≤ Real.log ((4 * W : ℕ) : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ 4 * W))
      linarith only [h1, h0, hL_4W]
    have h4W_17 : ((4 * W : ℕ) : ℝ) ≤ (X : ℝ) ^ (17 / 100 : ℝ) :=
      le_trans h4W_X100 (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
    have hX_bad : 4 * K_bad_const / c₀ + 1 ≤ (X : ℝ) ^ (2 / 25 : ℝ) :=
      hexp_bound (by positivity) (by norm_num) hL_bad
    exact chen_P2_badSq_sum_lt hw₀5 hW_eq hW2 hX100 hLX_2B hlog3W h4W_17 rfl hwz hz_half
      hCsq_pos hCsq_bound hc₀_pos hKbad_eq hX_bad (fun m hm => (hpt_rough m hm).2)
  -- Extract `m ∈ Good` with `0 < wt_chen m`!
  let Good := (Finset.Icc X (2 * X)).filter (fun m => m ∉ BadSq)
  have hGood_pos : 0 < ∑ m ∈ Good, wt_chen m := by
    have hBad_eq : BadSq = (Finset.Icc X (2 * X)).filter (fun m => m ∈ BadSq) := by
      ext m; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
    have hsplit : (∑ m ∈ Finset.Icc X (2 * X), wt_chen m) = (∑ m ∈ BadSq, wt_chen m) + (∑ m ∈ Good, wt_chen m) := by
      conv_rhs => enter [1]; rw [hBad_eq]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc X (2 * X)) (fun m => m ∈ BadSq) wt_chen).symm
    have hc_pos : 0 < (c₀ / 4) * (X : ℝ) / L_X := by positivity
    have h24 : (c₀ / 2) * (X : ℝ) / L_X = 2 * ((c₀ / 4) * (X : ℝ) / L_X) := by ring
    linarith only [hsum_all_lo, hsplit, hBadSq_lt, hc_pos, h24]
  obtain ⟨m, hm_good, hm_wt_pos⟩ : ∃ m ∈ Good, 0 < wt_chen m := by
    by_contra hall; push_neg at hall
    exact lt_irrefl (0 : ℝ) (lt_of_lt_of_le hGood_pos (Finset.sum_nonpos hall))
  rcases Finset.mem_filter.mp hm_good with ⟨hm_icc, hm_not_bad⟩
  rcases Finset.mem_Icc.mp hm_icc with ⟨hm_lo, hm_hi⟩
  let p : ℕ := W * m + (W - 1)
  have hp2_eq : p + 2 = W * m + W + 1 := by dsimp [p]; omega
  have hp_ge_N : N ≤ p := by dsimp only [p]; nlinarith only [hXN, hm_lo, hW2]
  have hp_pr : Nat.Prime p := by
    by_contra hnot
    have h0 : mPrimeLog m = 0 := if_neg hnot
    dsimp [wt_chen] at hm_wt_pos; rw [h0, mul_zero] at hm_wt_pos
    exact lt_irrefl _ hm_wt_pos
  have hz_lt_minFac : z < (p + 2).minFac := by
    rw [hp2_eq]; by_contra hle; push_neg at hle
    exact not_lt_of_ge (hpt_not_rough m hle) hm_wt_pos
  have hp2_sf : Squarefree (p + 2) := by
    rw [hp2_eq]; by_contra hnot_sf
    exact hm_not_bad (Finset.mem_filter.mpr ⟨hm_icc, hp2_eq ▸ hz_lt_minFac, hnot_sf⟩)
  -- Upgrade `z < (p + 2).minFac` to `(p : ℝ) ^ (1 / 12) < ((p + 2).minFac : ℝ)` (`1 / 12 + 1 / 150 = 9 / 100`)!
  have hp_rough : (p : ℝ) ^ (1 / 12 : ℝ) < ((p + 2).minFac : ℝ) := by
    have hp_le_3WX : (p : ℝ) ≤ ((3 * W : ℕ) : ℝ) * (X : ℝ) := by
      have hWm1 : W - 1 ≤ W := Nat.sub_le W 1
      have hn : p ≤ (3 * W) * X := by dsimp only [p]; nlinarith only [hm_hi, hW2, hX100, hWm1]
      calc (p : ℝ) ≤ (((3 * W) * X : ℕ) : ℝ) := by exact_mod_cast hn
        _ = ((3 * W : ℕ) : ℝ) * (X : ℝ) := by push_cast; ring
    have hKr_X : 2 * ((3 * W : ℕ) : ℝ) ^ (1 / 12 : ℝ) + 1 ≤ (X : ℝ) ^ (1 / 150 : ℝ) :=
      hexp_bound (by positivity) (by norm_num) hL_rough
    have h3W_lt : ((3 * W : ℕ) : ℝ) ^ (1 / 12 : ℝ) < (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 150 : ℝ) := by
      linarith only [hKr_X]
    calc (p : ℝ) ^ (1 / 12 : ℝ)
        ≤ (((3 * W : ℕ) : ℝ) * (X : ℝ)) ^ (1 / 12 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg p) hp_le_3WX (by norm_num)
      _ = ((3 * W : ℕ) : ℝ) ^ (1 / 12 : ℝ) * (X : ℝ) ^ (1 / 12 : ℝ) :=
          Real.mul_rpow (by positivity) (le_of_lt hX_pos)
      _ < ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 150 : ℝ)) * (X : ℝ) ^ (1 / 12 : ℝ) :=
          mul_lt_mul_of_pos_right h3W_lt (Real.rpow_pos_of_pos hX_pos _)
      _ = (1 / 2 : ℝ) * ((X : ℝ) ^ (1 / 150 : ℝ) * (X : ℝ) ^ (1 / 12 : ℝ)) := by ring
      _ = (1 / 2 : ℝ) * (X : ℝ) ^ (9 / 100 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; congr 2; norm_num
      _ ≤ (z : ℝ) := hz_half
      _ < ((p + 2).minFac : ℝ) := by exact_mod_cast hz_lt_minFac
  -- Deduce `primeOmega (p + 2) ≤ 2` directly from `chen_buchstab_mobius_P2_lower_bound`!
  have hp2_omega2 : primeOmega (p + 2) ≤ 2 := by
    by_contra hgt2
    have hp2_lt_y3 : p + 2 < y ^ 3 := by
      have hp2_le_4WX : p + 2 ≤ 4 * W * X := by rw [hp2_eq]; nlinarith only [hm_hi, hW2, hX100]
      have hfl : (((4 * W * X : ℕ) : ℝ)) ^ (1 / 3 : ℝ) < (y : ℝ) := by
        dsimp [y]; push_cast; exact Nat.lt_floor_add_one _
      have hp3 : ((4 * W * X : ℕ) : ℝ) < ((y ^ 3 : ℕ) : ℝ) := by
        have h1 := pow_lt_pow_left₀ hfl (by positivity) (by omega : 3 ≠ 0)
        rw [← Real.rpow_natCast ((((4 * W * X : ℕ) : ℝ)) ^ _),
          ← Real.rpow_mul (by positivity), show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num,
          Real.rpow_one, ← Nat.cast_pow] at h1
        exact h1
      exact lt_of_le_of_lt hp2_le_4WX (Nat.cast_lt.mp hp3)
    have hchen := chen_buchstab_mobius_P2_lower_bound (n := p + 2) (z := z) (y := y)
      (Nat.le_add_left 2 p) hp2_sf hz_lt_minFac hp2_lt_y3
    rw [if_neg hgt2] at hchen
    have hwt_hi := (hpt_rough m (hp2_eq ▸ hz_lt_minFac)).1
    rw [← hp2_eq] at hwt_hi
    change wt_chen m ≤
      (1 - (1 / 2 : ℝ) *
          ((((Finset.Ioo z y).filter (fun q => Nat.Prime q ∧ q ∣ (p + 2))).card : ℕ) : ℝ) -
        (1 / 2 : ℝ) *
          (if ∃ q₁ q₂ q₃ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ Nat.Prime q₃ ∧
              z < q₁ ∧ q₁ < y ∧ y ≤ q₂ ∧ q₂ < q₃ ∧ p + 2 = q₁ * q₂ * q₃
            then (1 : ℝ) else 0)) * mPrimeLog m at hwt_hi
    have hmPL_nn : 0 ≤ mPrimeLog m := by
      dsimp [mPrimeLog]; rw [if_pos hp_pr]; exact Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
    have hnonpos : wt_chen m ≤ 0 := le_trans hwt_hi (mul_nonpos_of_nonpos_of_nonneg hchen hmPL_nn)
    linarith only [hm_wt_pos, hnonpos]
  exact ⟨p, hp_ge_N, hp_pr, hp2_sf, hp_rough, hp2_omega2⟩

/-- **Squarefree `(p, P_2)` Twins Directly from `MellendijkBombieriVinogradov` (`Challenge.bombieri_vinogradov`)**:
With zero `θ > 1 / 2` hypotheses, `MellendijkBombieriVinogradov` alone yields infinitely many primes `p`
with `Squarefree (p + 2)`, `(p : ℝ) ^ (1 / 12 : ℝ) < ((p + 2).minFac : ℝ)`, and `primeOmega (p + 2) ≤ 2`. -/
theorem almostPrimeTwins_squarefree_P2_of_mellendijkBombieriVinogradov
    (hMBV : MellendijkBombieriVinogradov) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      Squarefree (p + 2) ∧
      (p : ℝ) ^ (1 / 12 : ℝ) < ((p + 2).minFac : ℝ) ∧
      primeOmega (p + 2) ≤ 2 :=
  almostPrimeTwins_squarefree_P2_of_bombieriVinogradov
    (bombieriVinogradov_of_mellendijk_chebyPsi hMBV)

/-- **Squarefree `(p, P_2)` Twins Directly from `SiegelWalfiszTheorem` Alone**:
Chaining `siegelWalfisz_implies_mellendijk_and_bombieriVinogradov` with
`almostPrimeTwins_squarefree_P2_of_bombieriVinogradov` upgrades `SiegelWalfiszTheorem` all the way to
**Chen's full squarefree `(p, P_2)` theorem** (previously requiring `ElliottHalberstamConjecture`)
with zero `θ > 1 / 2` hypotheses! -/
theorem almostPrimeTwins_squarefree_P2_of_siegelWalfisz
    (hSW : SiegelWalfiszTheorem) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      Squarefree (p + 2) ∧
      (p : ℝ) ^ (1 / 12 : ℝ) < ((p + 2).minFac : ℝ) ∧
      primeOmega (p + 2) ≤ 2 :=
  almostPrimeTwins_squarefree_P2_of_bombieriVinogradov
    (siegelWalfisz_implies_mellendijk_and_bombieriVinogradov hSW).2

/-- **Strict `√(p + 2)`-Separated Two-Curve `(n - 1) f(n)` Shtuka Graph Collapse Under `SiegelWalfiszTheorem`**:
Under `SiegelWalfiszTheorem` alone (`θ = 1 / 2`, **zero** `θ > 1 / 2` hypotheses), every `Ω(p + 2) ≥ 3`
branch and every non-squarefree branch disappears completely: there exist infinitely many primes `p`
(`(p - 1) f(p) = ln p`, `placeCancelH p 0 p = 0`) with `Squarefree (p + 2)`,
`(p : ℝ) ^ (1 / 12 : ℝ) < ((p + 2).minFac : ℝ)`, and two-sided `√(p + 2)` Möbius locking
`1 + √(p + 2) · ((1 + μ(p + 2)) / 2) ≤ (p + 1) f(p + 2) / ln(p + 2) ≤ 1 + (p + 2) · ((1 + μ(p + 2)) / 2)`
such that `p + 2` lies on **exclusively one of two curves**:
1. **Bottom Twin-Prime Curve (`Ω(p + 2) = 1`, `μ(p + 2) = -1`)**: `TwinPrimePair p`,
   `(p + 1) f(p + 2) = ln(p + 2)`, and `placeCancelH (p + 2) 0 (p + 2) = 0`; **or**
2. **First Semiprime Parity Curve (`Ω(p + 2) = 2`, `μ(p + 2) = +1`)**: `p + 2 = q₁ * q₂`
   (`p^(1 / 12) < q₁ < q₂` primes), strict Jensen–Bernoulli `√(p + 2)` jump
   `(1 + √(p + 2)) ln(p + 2) < (p + 1) f(p + 2)`, two-sided factor pinch
   `(q₁ + 1) ln(p + 2) < (p + 1) f(p + 2) < (q₂ + 1) ln(p + 2)`, and opposite-sign adelic place
   cancellation `(placeCancelH q₂ 0 (p + 2)).re < 0 < (placeCancelH q₁ 0 (p + 2)).re`. -/
theorem strict_twoCurve_shtukaGraph_P2_collapse_of_siegelWalfisz
    (hSW : SiegelWalfiszTheorem) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ Squarefree (p + 2) ∧
      (p : ℝ) ^ (1 / 12 : ℝ) < ((p + 2).minFac : ℝ) ∧
      primeOmega (p + 2) ≤ 2 ∧
      ((p - 1 : ℕ) : ℝ) * shtukaOrdinalf p = Real.log (p : ℝ) ∧
      placeCancelH p 0 (p : ℚ) = 0 ∧
      1 + Real.sqrt ((p + 2 : ℕ) : ℝ) * ((1 + ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) / 2) ≤
        (((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)) / Real.log ((p + 2 : ℕ) : ℝ) ∧
      (((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2)) / Real.log ((p + 2 : ℕ) : ℝ) ≤
        1 + ((p + 2 : ℕ) : ℝ) * ((1 + ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ)) / 2) ∧
      ((TwinPrimePair p ∧ primeOmega (p + 2) = 1 ∧
          ArithmeticFunction.moebius (p + 2) = -1 ∧
          ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) = Real.log ((p + 2 : ℕ) : ℝ) ∧
          placeCancelH (p + 2) 0 ((p + 2 : ℕ) : ℚ) = 0) ∨
        (¬ Nat.Prime (p + 2) ∧ primeOmega (p + 2) = 2 ∧
          ArithmeticFunction.moebius (p + 2) = 1 ∧
          (1 + Real.sqrt ((p + 2 : ℕ) : ℝ)) * Real.log ((p + 2 : ℕ) : ℝ) <
            ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) ∧
          ∃ q₁ q₂ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧
            (p : ℝ) ^ (1 / 12 : ℝ) < (q₁ : ℝ) ∧ q₁ < q₂ ∧
            q₁ = (p + 2).minFac ∧ p + 2 = q₁ * q₂ ∧
            ((q₁ + 1 : ℕ) : ℝ) * Real.log ((p + 2 : ℕ) : ℝ) <
              ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) ∧
            ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) <
              ((q₂ + 1 : ℕ) : ℝ) * Real.log ((p + 2 : ℕ) : ℝ) ∧
            (placeCancelH q₂ 0 ((p + 2 : ℕ) : ℚ)).re < 0 ∧
            0 < (placeCancelH q₁ 0 ((p + 2 : ℕ) : ℚ)).re)) := by
  intro N
  obtain ⟨p, hpN, hp_pr, hp2_sf, hp_rough, hp_omega2⟩ :=
    almostPrimeTwins_squarefree_P2_of_siegelWalfisz hSW N
  have hp_rail : ((p - 1 : ℕ) : ℝ) * shtukaOrdinalf p = Real.log (p : ℝ) := by
    rw [shtukaOrdinalf_prime hp_pr]; unfold primeWeight
    rw [Nat.cast_sub hp_pr.one_le, Nat.cast_one]
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      linarith
    field_simp
  have hp_H0 : placeCancelH p 0 (p : ℚ) = 0 := by
    have h := placeCancelH_annihilation_and_semiprime_signFlip.2.1 hp_pr.one_le
    rw [hp_rail, sub_self, Complex.ofReal_zero] at h
    exact neg_eq_zero.mp h
  rcases shtukaOrdinalf_roughnessFree_sqrt_mobius_locking hp_pr hp2_sf hp_omega2 with
    ⟨hlock_lo, hlock_hi, hlock_strict⟩
  refine ⟨p, hpN, hp_pr, hp2_sf, hp_rough, hp_omega2, hp_rail, hp_H0, hlock_lo, hlock_hi, ?_⟩
  by_cases hp2_pr : Nat.Prime (p + 2)
  · left
    have hp2_rail : ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) = Real.log ((p + 2 : ℕ) : ℝ) := by
      rw [shtukaOrdinalf_prime hp2_pr]; unfold primeWeight
      have hsub : ((p + 2 : ℕ) : ℝ) - 1 = ((p + 1 : ℕ) : ℝ) := by push_cast; ring
      have hp1_ne : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hsub]; field_simp
    have hp2_H0 : placeCancelH (p + 2) 0 ((p + 2 : ℕ) : ℚ) = 0 := by
      have h := placeCancelH_annihilation_and_semiprime_signFlip.2.1 (by omega : 1 ≤ p + 2)
      rw [show p + 2 - 1 = p + 1 by omega, hp2_rail, sub_self, Complex.ofReal_zero] at h
      exact neg_eq_zero.mp h
    exact ⟨⟨hp_pr, hp2_pr⟩, primeOmega_prime hp2_pr, ArithmeticFunction.moebius_apply_prime hp2_pr,
      hp2_rail, hp2_H0⟩
  · right
    obtain ⟨q₁, q₂, hq₁, hq₂, hlt, hq₁_min, hp2_eq⟩ :=
      squarefree_semiprime_factorization (by omega : 2 ≤ p + 2) hp2_sf hp2_pr hp_omega2
    have homega_eq2 : primeOmega (p + 2) = 2 := by
      rw [hp2_eq, primeOmega_mul hq₁.ne_zero hq₂.ne_zero, primeOmega_prime hq₁, primeOmega_prime hq₂]
    have hcop : Nat.Coprime q₁ q₂ :=
      (hq₂.coprime_iff_not_dvd.mpr fun hd => not_lt_of_ge (Nat.le_of_dvd hq₁.pos hd) hlt).symm
    have hmu1 : ArithmeticFunction.moebius (p + 2) = 1 := by
      rw [hp2_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hq₁, ArithmeticFunction.moebius_apply_prime hq₂]
      norm_num
    have hlog_pos : 0 < Real.log ((p + 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < p + 2))
    have hsqrt_jump :
        (1 + Real.sqrt ((p + 2 : ℕ) : ℝ)) * Real.log ((p + 2 : ℕ) : ℝ) <
          ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) :=
      (lt_div_iff₀ hlog_pos).mp (hlock_strict hp2_pr).1
    rcases strict_semiprime_pred_mul_shtukaOrdinalf_pinch hq₁ hq₂ hlt with ⟨hpinch_lo, hpinch_hi⟩
    rw [← hp2_eq, show ((p + 2 : ℕ) : ℝ) - 1 = ((p + 1 : ℕ) : ℝ) by push_cast; ring] at hpinch_lo hpinch_hi
    rcases placeCancelH_annihilation_and_semiprime_signFlip.2.2 hq₁ hq₂ hlt with ⟨hH_neg, hH_pos⟩
    rw [← hp2_eq] at hH_neg hH_pos
    exact ⟨hp2_pr, homega_eq2, hmu1, hsqrt_jump, q₁, q₂, hq₁, hq₂, hq₁_min.symm ▸ hp_rough,
      hlt, hq₁_min, hp2_eq, hpinch_lo, hpinch_hi, hH_neg, hH_pos⟩

/-- **Deduction of `TwinPrimeConjecture` from `SiegelWalfiszTheorem` + Two-Curve `√(p + 2)` Shtuka Separator**:
Because `SiegelWalfiszTheorem` alone collapses `p + 2` onto the bottom twin-prime rail `ln(p + 2)` or
strictly above `(1 + √(p + 2)) ln(p + 2)`, any eventual separator bound
`(p + 1) f(p + 2) ≤ (1 + √(p + 2)) ln(p + 2)` on rough squarefree `P_2` shifted primes forces
`Nat.Prime (p + 2)` and implies `TwinPrimeConjecture` with **zero** `θ > 1 / 2` hypotheses. -/
theorem twinPrimeConjecture_of_siegelWalfisz_and_twoCurve_separator
    (hSW : SiegelWalfiszTheorem)
    (hSep : ∃ N₀ : ℕ, ∀ p : ℕ, N₀ ≤ p → Nat.Prime p →
      Squarefree (p + 2) →
      (p : ℝ) ^ (1 / 12 : ℝ) < ((p + 2).minFac : ℝ) →
      primeOmega (p + 2) ≤ 2 →
      ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) ≤
        (1 + Real.sqrt ((p + 2 : ℕ) : ℝ)) * Real.log ((p + 2 : ℕ) : ℝ)) :
    TwinPrimeConjecture := by
  intro N
  rcases hSep with ⟨N₀, hS⟩
  obtain ⟨p, hp_ge, hp_pr, hp2_sf, hp_rough, hp_omega2⟩ :=
    almostPrimeTwins_squarefree_P2_of_siegelWalfisz hSW (max N N₀)
  have hle := hS p (le_trans (le_max_right N N₀) hp_ge) hp_pr hp2_sf hp_rough hp_omega2
  have hp2_pr : Nat.Prime (p + 2) := by
    by_contra hnot
    have hlog_pos : 0 < Real.log ((p + 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < p + 2))
    have hgt := (lt_div_iff₀ hlog_pos).mp
      ((shtukaOrdinalf_roughnessFree_sqrt_mobius_locking hp_pr hp2_sf hp_omega2).2.2 hnot).1
    linarith only [hle, hgt]
  exact ⟨p, le_trans (le_max_left N N₀) hp_ge, ⟨hp_pr, hp2_pr⟩⟩

/-- **Upgraded Deduction of `TwinPrimeConjecture` from `SiegelWalfiszTheorem` + One-Sided Shifted
Chen–Möbius Constraint (`μ(p + 2) < 1` on Rough Squarefree `P_2`)**:
Eliminates `ElliottHalberstamConjecture` completely from
`twinPrimeConjecture_of_elliottHalberstam_and_chenMobius_constraint`, proving both at `(p : ℝ) ^ (1 / 12)`
roughness and at `(p : ℝ) ^ (1 / 100)` roughness that `SiegelWalfiszTheorem` + eventual `μ(p + 2) < 1`
on rough squarefree `P_2` shifted neighbors implies `TwinPrimeConjecture`. -/
theorem twinPrimeConjecture_of_siegelWalfisz_and_chenMobius_constraint
    (hSW : SiegelWalfiszTheorem) :
    ((∃ N₀ : ℕ, ∀ p : ℕ, N₀ ≤ p → Nat.Prime p →
        Squarefree (p + 2) →
        (p : ℝ) ^ (1 / 12 : ℝ) < ((p + 2).minFac : ℝ) →
        primeOmega (p + 2) ≤ 2 →
        ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ) < 1) →
      TwinPrimeConjecture) ∧
    ((∃ N₀ : ℕ, ∀ p : ℕ, N₀ ≤ p → Nat.Prime p →
        Squarefree (p + 2) →
        (p : ℝ) ^ (1 / 100 : ℝ) < ((p + 2).minFac : ℝ) →
        primeOmega (p + 2) ≤ 2 →
        ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ) < 1) →
      TwinPrimeConjecture) := by
  have h12 :
      (∃ N₀ : ℕ, ∀ p : ℕ, N₀ ≤ p → Nat.Prime p →
        Squarefree (p + 2) →
        (p : ℝ) ^ (1 / 12 : ℝ) < ((p + 2).minFac : ℝ) →
        primeOmega (p + 2) ≤ 2 →
        ((ArithmeticFunction.moebius (p + 2) : ℤ) : ℝ) < 1) →
      TwinPrimeConjecture := by
    rintro ⟨N₀, hCM⟩ N
    obtain ⟨p, hp_ge, hp_pr, hp2_sf, hp_rough, hp_omega2⟩ :=
      almostPrimeTwins_squarefree_P2_of_siegelWalfisz hSW (max N N₀)
    have hmu_lt1 := hCM p (le_trans (le_max_right N N₀) hp_ge) hp_pr hp2_sf hp_rough hp_omega2
    rcases mobius_dichotomy_on_squarefree_P2 (by omega : 2 ≤ p + 2) hp2_sf hp_omega2 with ⟨hmu_eq, _, _, _⟩
    rw [hmu_eq] at hmu_lt1
    have hp2_pr : Nat.Prime (p + 2) := by
      by_contra hnot; rw [if_neg hnot] at hmu_lt1; linarith only [hmu_lt1]
    exact ⟨p, le_trans (le_max_left N N₀) hp_ge, ⟨hp_pr, hp2_pr⟩⟩
  refine ⟨h12, fun ⟨N₀, hCM100⟩ => h12 ⟨N₀, fun p hpN hp_pr hp2_sf hp_rough12 hp_om2 => ?_⟩⟩
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.one_le
  exact hCM100 p hpN hp_pr hp2_sf
    (lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)) hp_rough12) hp_om2

end

end F1.ThetaLinkModel
