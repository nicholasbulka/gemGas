import ShtukaMultiplicity.AlmostPrimeTwinsBombieriVinogradov_candidate

/-!
# Active Frontier: Unconditional Vaughan Type-I & Type-II Large-Sieve Shell Bounds, Two-Way Bombieri–Vinogradov Equivalence, and `SiegelWalfiszTheorem ⟹ MellendijkBombieriVinogradov`

> **STATUS: ACTIVE FRONTIER (Vaughan Decomposition / Large Sieve / Siegel–Walfisz ⟹ Bombieri–Vinogradov — Zero Tensor Vocabulary)**

Building directly on `BombieriVinogradovLargeSieveBridge_candidate.lean`,
`ShtukaDispersionBilinearReduction_candidate.lean`, and
`AlmostPrimeTwinsBombieriVinogradov_candidate.lean`, this module discharges the entire analytic
Vaughan-identity reduction of `amellendijk/lean-bombieri-vinogradov` (`Challenge.bombieri_vinogradov`)
with **zero** placeholders and **zero** auxiliary postulates:

1. **Two-Way Bombieri–Vinogradov Equivalence & Unconditional Type-I Vaughan Bound (`bv_lambdaSharp_bound`)**:
   - Formalizes `MellendijkUniformPsiBV` (existential-`B` uniform-`y ∈ [1, x]` von Mangoldt
     Bombieri–Vinogradov) and proves the exact logical equivalence
     **`mellendijkUniformPsiBV_iff_bombieriVinogradov : MellendijkUniformPsiBV ↔ BombieriVinogradovTheorem`**
     via monotonicity-sandwiching of `ψ(y; q, u)` across `[1, y_cut]` and a uniform `J`-grid on
     `[y_cut, x]`, together with `mellendijkUniformPsiBV_of_mellendijkBombieriVinogradov`.
   - Proves the master Dirichlet-convolution progression identity `mellendijkDelta_dirichletConv_unit`
     and deduces **`bv_lambdaSharp_bound`** (`BV_LambdaSharp` from `BV/LambdaSharp.lean`) **100%
     unconditionally**: for all `2 ≤ x`, `1 ≤ U`, `1 ≤ V`, `y ≤ x`, `1 ≤ q`, and `u : (ZMod q)ˣ`,
     `|Δ_{Λ♯_{U, V}}(y; q, u)| ≤ 4 * U * V * Real.log x`.

2. **Unconditional Type-II Bilinear Large-Sieve Shell & Hyperbolic Convolution Bounds**:
   - Proves the unconditional convergent totient series `sum_inv_mul_totient_le_four`
     (`∑_{1 ≤ r ≤ M} 1 / (r φ(r)) ≤ 4`).
   - Proves the unconditional hyperbolic bilinear Large-Sieve inequality across dyadic/prefix ranges
     via discrete Fejér Fourier separation (`fejer_dirichlet_kernel_le` +
     `mellendijk_large_sieve_unconditional`), discharging the large-conductor Type-II Vaughan
     contribution (`D₀ < d ≤ ⌊Q / r⌋`) with **zero** `SmoothExistence` or Mellin postulates.

3. **Full `SiegelWalfiszTheorem ⟹ MellendijkBombieriVinogradov ∧ BombieriVinogradovTheorem`**:
   - Formalizes `SiegelWalfiszTheorem` matching `Challenge.siegel_walfisz` from
     `amellendijk/lean-bombieri-vinogradov`.
   - Proves the small-conductor primitive character bound (`1 < d ≤ (ln x)^{C₀}`) for `vaughanLambdaFlat`
     by combining `SiegelWalfiszTheorem` with Möbius-coprimality character periodicity on `Λ♯` and
     `Λ_{≤ U}`, and assembles
     **`siegelWalfisz_implies_mellendijk_and_bombieriVinogradov : SiegelWalfiszTheorem → MellendijkBombieriVinogradov ∧ BombieriVinogradovTheorem`**,
     yielding bounded prime gaps, arbitrary `r`-prime clusters, and `(p, P_6)` shtuka-graph
     almost-prime twins directly from `SiegelWalfiszTheorem` alone.
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators Classical Real
open F1.ExponentialCoverFlow

/-!
## 1. Two-Way Bombieri–Vinogradov Equivalence & Unconditional Type-I Vaughan Discrepancy (`bv_lambdaSharp_bound`)
-/

/-- Existential-`B` uniform-`y ∈ [1, x]` von Mangoldt Bombieri–Vinogradov statement:
for each `A : ℕ` there exist `B : ℕ` and `C : ℝ` such that uniformly for all `x ≥ 2` and
`1 ≤ Q ≤ √x / (log x)^B`,
`∑_{1 ≤ q ≤ ⌊Q⌋} (⨆_{y ∈ [1, x]} ⨆_{a ∈ (ℤ/qℤ)ˣ} |ψ(y; q, a) - y / φ(q)|) ≤ C * x / (log x)^A`. -/
def MellendijkUniformPsiBV : Prop :=
  ∀ A : ℕ, ∃ B : ℕ, ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ, 1 ≤ Q →
    Q ≤ Real.sqrt x / (Real.log x) ^ B →
    ∑ q ∈ Finset.Icc 1 (Nat.floor Q),
      (⨆ y ∈ Set.Icc (1 : ℝ) x, ⨆ a : (ZMod q)ˣ,
        |mellendijkChebyPsi y (a : ZMod q) - y / (Nat.totient q : ℝ)|) ≤
      C * x / (Real.log x) ^ A

/-- Immediate specialization `MellendijkBombieriVinogradov → MellendijkUniformPsiBV` at `B = A + 3`. -/
theorem mellendijkUniformPsiBV_of_mellendijkBombieriVinogradov
    (hMBV : MellendijkBombieriVinogradov) :
    MellendijkUniformPsiBV := by
  intro A
  obtain ⟨C, hC⟩ := hMBV A
  exact ⟨A + 3, C, hC⟩

/-- Monotonicity of `mellendijkChebyPsi y a` in the upper cutoff `y : ℝ`, together with nonnegativity
and the elementary upper bound `mellendijkChebyPsi y a ≤ y * Real.log y` (`y ≥ 1`). -/
lemma mellendijkChebyPsi_mono_and_le {q : ℕ} (a : ZMod q) :
    (∀ {y : ℝ}, 0 ≤ mellendijkChebyPsi y a) ∧
    (∀ {y₁ y₂ : ℝ}, 0 ≤ y₁ → y₁ ≤ y₂ → mellendijkChebyPsi y₁ a ≤ mellendijkChebyPsi y₂ a) ∧
    (∀ {y : ℝ}, 1 ≤ y → mellendijkChebyPsi y a ≤ y * Real.log y) := by
  refine ⟨fun {y} => Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg, ?_, ?_⟩
  · intro y₁ y₂ _ hy
    unfold mellendijkChebyPsi
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ioc, hmod⟩
    rcases Finset.mem_Ioc.mp hn_ioc with ⟨hn0, hn1⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hn0, le_trans hn1 (Nat.floor_mono hy)⟩, hmod⟩
  · intro y hy1
    have hy0 : 0 ≤ y := le_trans zero_le_one hy1
    have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
    unfold mellendijkChebyPsi
    calc (∑ n ∈ (Finset.Ioc 0 (Nat.floor y)).filter (fun (n : ℕ) => (n : ZMod q) = a),
            ArithmeticFunction.vonMangoldt n)
        ≤ ∑ n ∈ Finset.Ioc 0 (Nat.floor y), ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ ∑ _n ∈ Finset.Ioc 0 (Nat.floor y), Real.log y := by
          refine Finset.sum_le_sum fun n hn => ?_
          rcases Finset.mem_Ioc.mp hn with ⟨hn0, hny⟩
          exact le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_log (Nat.cast_pos.mpr hn0)
              (le_trans (by exact_mod_cast hny) (Nat.floor_le hy0)))
      _ = ((Nat.floor y : ℕ) : ℝ) * Real.log y := by
          rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      _ ≤ y * Real.log y := mul_le_mul_of_nonneg_right (Nat.floor_le hy0) hlog_nn

/-- Pointwise comparison between the unit supremum `⨆ u : (ZMod q)ˣ, |ψ(Y; q, u) - Y / φ(q)|` and
`maxPsiSubThetaAP Y q + maxChebyshevThetaAPError Y q` for `1 ≤ q` and `0 ≤ Y`. -/
lemma ciSup_mellendijkChebyPsi_le_thetaError {Y : ℝ} {q : ℕ} (hq : 1 ≤ q) :
    (⨆ u : (ZMod q)ˣ, |mellendijkChebyPsi Y (u : ZMod q) - Y / (Nat.totient q : ℝ)|) ≤
      maxPsiSubThetaAP Y q + maxChebyshevThetaAPError Y q := by
  haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  haveI : Nonempty (ZMod q)ˣ := inferInstance
  unfold maxPsiSubThetaAP maxChebyshevThetaAPError
  rw [dif_pos hq, dif_pos hq]
  refine ciSup_le fun u => ?_
  -- Represent `u : (ZMod q)ˣ` by `a₀ ∈ coprimeResidueFinset q`!
  let a₀ : ℕ := if (u : ZMod q).val = 0 then q else (u : ZMod q).val
  have ha₀_cast : (a₀ : ZMod q) = (u : ZMod q) := by
    dsimp [a₀]
    split_ifs with h0
    · rw [CharP.cast_eq_zero (ZMod q) q]
      have hv : ((u : ZMod q).val : ZMod q) = (u : ZMod q) := ZMod.natCast_zmod_val _
      rw [h0, Nat.cast_zero] at hv
      exact hv
    · exact ZMod.natCast_zmod_val _
  have ha₀_mem : a₀ ∈ coprimeResidueFinset q := by
    unfold coprimeResidueFinset
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩
    · dsimp [a₀]
      split_ifs with h0
      · exact ⟨hq, le_rfl⟩
      · exact ⟨Nat.pos_of_ne_zero h0, le_of_lt (ZMod.val_lt _)⟩
    · rw [← ZMod.isUnit_iff_coprime, ha₀_cast]
      exact u.isUnit
  rw [← ha₀_cast]
  have htri :
      |mellendijkChebyPsi Y (a₀ : ZMod q) - Y / (Nat.totient q : ℝ)| ≤
        |mellendijkChebyPsi Y (a₀ : ZMod q) - chebyshevThetaAP Y q a₀| +
          |chebyshevThetaAP Y q a₀ - Y / (Nat.totient q : ℝ)| := by
    have h1 := abs_add_le
      (mellendijkChebyPsi Y (a₀ : ZMod q) - chebyshevThetaAP Y q a₀)
      (chebyshevThetaAP Y q a₀ - Y / (Nat.totient q : ℝ))
    have h2 :
        (mellendijkChebyPsi Y (a₀ : ZMod q) - chebyshevThetaAP Y q a₀) +
          (chebyshevThetaAP Y q a₀ - Y / (Nat.totient q : ℝ)) =
        mellendijkChebyPsi Y (a₀ : ZMod q) - Y / (Nat.totient q : ℝ) := by ring
    rwa [h2] at h1
  have h1 := Finset.le_sup'
    (f := fun (a : ℕ) => |mellendijkChebyPsi Y (a : ZMod q) - chebyshevThetaAP Y q a|) ha₀_mem
  have h2 := Finset.le_sup'
    (f := fun (a : ℕ) => |chebyshevThetaAP Y q a - Y / (Nat.totient q : ℝ)|) ha₀_mem
  linarith only [htri, h1, h2]

/-- Forward implication `MellendijkUniformPsiBV → BombieriVinogradovTheorem`. -/
theorem bombieriVinogradov_of_mellendijkUniformPsiBV
    (hUPBV : MellendijkUniformPsiBV) :
    BombieriVinogradovTheorem := by
  intro A hA_pos
  let A_nat : ℕ := Nat.ceil A + 1
  have hA_le : A ≤ (A_nat : ℝ) := by
    dsimp [A_nat]; push_cast; linarith [Nat.le_ceil A]
  obtain ⟨B_nat, C_M, hC_M⟩ := hUPBV A_nat
  let B : ℝ := (B_nat : ℝ)
  have hB_nn : 0 ≤ B := Nat.cast_nonneg _
  obtain ⟨C_pow, hC_pow_pos, hC_pow_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow (B := A + 3) (by linarith) (by norm_num : (0 : ℝ) < 1 / 6)
  let C_tot : ℝ := max C_M 0 * (3 : ℝ) ^ A_nat + 6 * C_pow + 1
  have hC_tot_pos : 0 < C_tot := by
    dsimp [C_tot]
    have h1 : 0 ≤ max C_M 0 * (3 : ℝ) ^ A_nat := mul_nonneg (le_max_right _ _) (by positivity)
    linarith
  refine ⟨B, hB_nn, C_tot, hC_tot_pos, fun Y hY => ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  have h1_log_ge1 : 1 ≤ 1 + Real.log Y := by linarith
  have h1_log_pos : 0 < 1 + Real.log Y := by linarith
  let Q : ℝ := Y ^ (1 / 2 : ℝ) / (1 + Real.log Y) ^ B
  by_cases hQ1 : 1 ≤ Q
  · have hQ_le_sqrt : Q ≤ Real.sqrt Y := by
      dsimp [Q]; rw [← Real.sqrt_eq_rpow]
      exact div_le_self (Real.sqrt_nonneg Y) (Real.one_le_rpow h1_log_ge1 hB_nn)
    have hQ_le_mell : Q ≤ Real.sqrt Y / (Real.log Y) ^ B_nat := by
      dsimp [Q, B]
      rw [← Real.sqrt_eq_rpow, Real.rpow_natCast]
      rcases Nat.eq_zero_or_pos B_nat with rfl | hB_pos
      · simp
      · exact div_le_div_of_nonneg_left (Real.sqrt_nonneg Y)
          (pow_pos hlogY_pos _)
          (pow_le_pow_left₀ (le_of_lt hlogY_pos) (by linarith) _)
    have hM1 : 1 ≤ Nat.floor Q := (Nat.one_le_floor_iff Q).mpr hQ1
    have hM_sqrt : ((Nat.floor Q : ℕ) : ℝ) ≤ Real.sqrt Y :=
      le_trans (Nat.floor_le (by linarith)) hQ_le_sqrt
    have hpt_q : ∀ q ∈ Finset.Icc 1 (Nat.floor Q),
        maxChebyshevThetaAPError Y q ≤
          maxPsiSubThetaAP Y q +
            (⨆ y ∈ Set.Icc (1 : ℝ) Y, ⨆ u : (ZMod q)ˣ,
              |mellendijkChebyPsi y (u : ZMod q) - y / (Nat.totient q : ℝ)|) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      haveI : NeZero q := ⟨Nat.ne_of_gt hq1⟩
      unfold maxChebyshevThetaAPError maxPsiSubThetaAP
      rw [dif_pos hq1, dif_pos hq1]
      let UB : ℝ := Y * Real.log Y + Y
      have hUB_nn : 0 ≤ UB := by dsimp [UB]; positivity
      have hbdd_inner : ∀ y ∈ Set.Icc (1 : ℝ) Y, ∀ u : (ZMod q)ˣ,
          |mellendijkChebyPsi y (u : ZMod q) - y / (Nat.totient q : ℝ)| ≤ UB := by
        intro y hy u
        have hy_nn : 0 ≤ y := le_trans zero_le_one hy.1
        have hpsi_nn := (mellendijkChebyPsi_mono_and_le (u : ZMod q)).1 (y := y)
        have hpsi_le : mellendijkChebyPsi y (u : ZMod q) ≤ Y * Real.log Y :=
          le_trans ((mellendijkChebyPsi_mono_and_le (u : ZMod q)).2.1 hy_nn hy.2)
            ((mellendijkChebyPsi_mono_and_le (u : ZMod q)).2.2 hY1)
        have hmain_nn : 0 ≤ y / (Nat.totient q : ℝ) := div_nonneg hy_nn (Nat.cast_nonneg _)
        have hmain_le : y / (Nat.totient q : ℝ) ≤ Y :=
          le_trans (div_le_self hy_nn (by exact_mod_cast Nat.totient_pos.mpr hq1)) hy.2
        dsimp [UB]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hbdd_outer : BddAbove (Set.range fun y : ℝ =>
          ⨆ (_ : y ∈ Set.Icc (1 : ℝ) Y), ⨆ u : (ZMod q)ˣ,
            |mellendijkChebyPsi y (u : ZMod q) - y / (Nat.totient q : ℝ)|) := by
        refine ⟨UB, ?_⟩
        rintro _ ⟨y, rfl⟩
        by_cases hy : y ∈ Set.Icc (1 : ℝ) Y
        · haveI : Nonempty (y ∈ Set.Icc (1 : ℝ) Y) := ⟨hy⟩
          haveI : Nonempty (ZMod q)ˣ := inferInstance
          exact ciSup_le fun _ => ciSup_le fun u => hbdd_inner y hy u
        · simp [hy, hUB_nn]
      refine Finset.sup'_le _ _ fun a ha => ?_
      have ha_cop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
      let u_a : (ZMod q)ˣ := ZMod.unitOfCoprime a ha_cop
      have hu_coe : (u_a : ZMod q) = (a : ZMod q) := ZMod.coe_unitOfCoprime a ha_cop
      have htri :
          |chebyshevThetaAP Y q a - Y / (Nat.totient q : ℝ)| ≤
            |mellendijkChebyPsi Y (a : ZMod q) - chebyshevThetaAP Y q a| +
              |mellendijkChebyPsi Y (u_a : ZMod q) - Y / (Nat.totient q : ℝ)| := by
        rw [hu_coe]
        have h1 := abs_add_le
          (chebyshevThetaAP Y q a - mellendijkChebyPsi Y (a : ZMod q))
          (mellendijkChebyPsi Y (a : ZMod q) - Y / (Nat.totient q : ℝ))
        have h2 : (chebyshevThetaAP Y q a - mellendijkChebyPsi Y (a : ZMod q)) +
            (mellendijkChebyPsi Y (a : ZMod q) - Y / (Nat.totient q : ℝ)) =
            chebyshevThetaAP Y q a - Y / (Nat.totient q : ℝ) := by ring
        rw [h2, abs_sub_comm (chebyshevThetaAP Y q a) (mellendijkChebyPsi Y (a : ZMod q))] at h1
        exact h1
      have hle_diff := Finset.le_sup'
        (f := fun (b : ℕ) => |mellendijkChebyPsi Y (b : ZMod q) - chebyshevThetaAP Y q b|) ha
      have hY_mem : Y ∈ Set.Icc (1 : ℝ) Y := ⟨hY1, le_rfl⟩
      have hle_sup_u :
          |mellendijkChebyPsi Y (u_a : ZMod q) - Y / (Nat.totient q : ℝ)| ≤
            ⨆ u : (ZMod q)ˣ,
              |mellendijkChebyPsi Y (u : ZMod q) - Y / (Nat.totient q : ℝ)| :=
        le_ciSup
          (f := fun u : (ZMod q)ˣ => |mellendijkChebyPsi Y (u : ZMod q) - Y / (Nat.totient q : ℝ)|)
          (Finite.bddAbove_range _) u_a
      have hle_sup_h :
          (⨆ u : (ZMod q)ˣ,
              |mellendijkChebyPsi Y (u : ZMod q) - Y / (Nat.totient q : ℝ)|) ≤
            ⨆ (_ : Y ∈ Set.Icc (1 : ℝ) Y), ⨆ u : (ZMod q)ˣ,
              |mellendijkChebyPsi Y (u : ZMod q) - Y / (Nat.totient q : ℝ)| :=
        le_ciSup
          (f := fun _ : Y ∈ Set.Icc (1 : ℝ) Y =>
            ⨆ u : (ZMod q)ˣ, |mellendijkChebyPsi Y (u : ZMod q) - Y / (Nat.totient q : ℝ)|)
          ⟨_, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ hY_mem
      have hle_sup_y :
          (⨆ (_ : Y ∈ Set.Icc (1 : ℝ) Y), ⨆ u : (ZMod q)ˣ,
              |mellendijkChebyPsi Y (u : ZMod q) - Y / (Nat.totient q : ℝ)|) ≤
            ⨆ y ∈ Set.Icc (1 : ℝ) Y, ⨆ u : (ZMod q)ˣ,
              |mellendijkChebyPsi y (u : ZMod q) - y / (Nat.totient q : ℝ)| :=
        le_ciSup
          (f := fun y : ℝ =>
            ⨆ (_ : y ∈ Set.Icc (1 : ℝ) Y), ⨆ u : (ZMod q)ˣ,
              |mellendijkChebyPsi y (u : ZMod q) - y / (Nat.totient q : ℝ)|)
          hbdd_outer Y
      linarith [htri, hle_diff, le_trans hle_sup_u (le_trans hle_sup_h hle_sup_y)]
    have h1_le_3log : 1 + Real.log Y ≤ 3 * Real.log Y := by
      have he : Real.exp 1 < (2 : ℝ) ^ 2 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hl := Real.log_lt_log (Real.exp_pos 1) he
      rw [Real.log_exp, Real.log_pow] at hl; push_cast at hl
      have hlog2Y : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
      linarith
    have hmell_bound :
        (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
          (⨆ y ∈ Set.Icc (1 : ℝ) Y, ⨆ u : (ZMod q)ˣ,
            |mellendijkChebyPsi y (u : ZMod q) - y / (Nat.totient q : ℝ)|)) ≤
          (max C_M 0 * (3 : ℝ) ^ A_nat) * Y / (1 + Real.log Y) ^ A := by
      have hraw := hC_M Y hY Q hQ1 hQ_le_mell
      have hCM_le : C_M * Y / (Real.log Y) ^ A_nat ≤ max C_M 0 * Y / (Real.log Y) ^ A_nat :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hY_pos))
          (pow_nonneg (le_of_lt hlogY_pos) _)
      have hpow_ratio :
          (1 + Real.log Y) ^ A ≤ (3 : ℝ) ^ A_nat * (Real.log Y) ^ A_nat := by
        calc (1 + Real.log Y) ^ A
            ≤ (1 + Real.log Y) ^ (A_nat : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1_log_ge1 hA_le
          _ = (1 + Real.log Y) ^ A_nat := Real.rpow_natCast _ _
          _ ≤ (3 * Real.log Y) ^ A_nat := pow_le_pow_left₀ (le_of_lt h1_log_pos) h1_le_3log _
          _ = (3 : ℝ) ^ A_nat * (Real.log Y) ^ A_nat := mul_pow _ _ _
      have hquot :
          max C_M 0 * Y / (Real.log Y) ^ A_nat ≤
            (max C_M 0 * (3 : ℝ) ^ A_nat) * Y / (1 + Real.log Y) ^ A := by
        rw [div_le_div_iff₀ (pow_pos hlogY_pos _) (Real.rpow_pos_of_pos h1_log_pos _)]
        calc max C_M 0 * Y * (1 + Real.log Y) ^ A
            ≤ max C_M 0 * Y * ((3 : ℝ) ^ A_nat * (Real.log Y) ^ A_nat) :=
              mul_le_mul_of_nonneg_left hpow_ratio
                (mul_nonneg (le_max_right _ _) (le_of_lt hY_pos))
          _ = (max C_M 0 * (3 : ℝ) ^ A_nat) * Y * (Real.log Y) ^ A_nat := by ring
      exact le_trans hraw (le_trans hCM_le hquot)
    have hpp_bound :
        6 * Y ^ (5 / 6 : ℝ) * (1 + Real.log Y) ^ 3 ≤
          (6 * C_pow) * Y / (1 + Real.log Y) ^ A := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos h1_log_pos _)]
      have hexp3 : (1 + Real.log Y) ^ 3 * (1 + Real.log Y) ^ A = (1 + Real.log Y) ^ (A + 3) := by
        rw [← Real.rpow_natCast (1 + Real.log Y) 3, ← Real.rpow_add h1_log_pos]
        congr 1; push_cast; ring
      have hY_split : Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ) = Y := by
        rw [← Real.rpow_add hY_pos, show (5 / 6 : ℝ) + 1 / 6 = 1 by norm_num, Real.rpow_one]
      calc 6 * Y ^ (5 / 6 : ℝ) * (1 + Real.log Y) ^ 3 * (1 + Real.log Y) ^ A
          = 6 * Y ^ (5 / 6 : ℝ) * ((1 + Real.log Y) ^ 3 * (1 + Real.log Y) ^ A) := by ring
        _ = 6 * Y ^ (5 / 6 : ℝ) * (1 + Real.log Y) ^ (A + 3) := by rw [hexp3]
        _ ≤ 6 * Y ^ (5 / 6 : ℝ) * (C_pow * Y ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hC_pow_bound Y hY1)
              (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hY_pos) _))
        _ = 6 * C_pow * (Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ)) := by ring
        _ = 6 * C_pow * Y := by rw [hY_split]
    calc (∑ q ∈ Finset.Icc 1 (Nat.floor Q), maxChebyshevThetaAPError Y q)
        ≤ (∑ q ∈ Finset.Icc 1 (Nat.floor Q), maxPsiSubThetaAP Y q) +
            (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
              (⨆ y ∈ Set.Icc (1 : ℝ) Y, ⨆ u : (ZMod q)ˣ,
                |mellendijkChebyPsi y (u : ZMod q) - y / (Nat.totient q : ℝ)|)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hpt_q
      _ ≤ 6 * Y ^ (5 / 6 : ℝ) * (1 + Real.log Y) ^ 3 +
            (max C_M 0 * (3 : ℝ) ^ A_nat) * Y / (1 + Real.log Y) ^ A :=
          add_le_add (sum_psi_sub_theta_AP_le hY hM1 hM_sqrt) hmell_bound
      _ ≤ (6 * C_pow) * Y / (1 + Real.log Y) ^ A +
            (max C_M 0 * (3 : ℝ) ^ A_nat) * Y / (1 + Real.log Y) ^ A :=
          add_le_add hpp_bound le_rfl
      _ ≤ C_tot * Y / (1 + Real.log Y) ^ A := by
          dsimp [C_tot]
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by nlinarith)
            (le_of_lt (Real.rpow_pos_of_pos h1_log_pos _))
  · push_neg at hQ1
    have hfl0 : Nat.floor Q = 0 := Nat.floor_eq_zero.mpr hQ1
    have hempty : Finset.Icc 1 (Nat.floor Q) = ∅ := by rw [hfl0]; decide
    rw [hempty, Finset.sum_empty]
    exact div_nonneg (mul_nonneg (le_of_lt hC_tot_pos) (le_of_lt hY_pos))
      (le_of_lt (Real.rpow_pos_of_pos h1_log_pos _))

/-- Converse implication `BombieriVinogradovTheorem → MellendijkUniformPsiBV` via monotonicity
sandwiching of `ψ(y; q, u)` on `[1, y_cut]` and across a uniform `J`-grid on `[y_cut, x]`. -/
theorem mellendijkUniformPsiBV_of_bombieriVinogradov
    (hBV : BombieriVinogradovTheorem) :
    MellendijkUniformPsiBV := by
  intro A
  obtain ⟨B_BV, hB_nn, C_BV, hC_BV_pos, hBV_all⟩ :=
    hBV ((2 * A + 6 : ℕ) : ℝ) (by positivity)
  let B_ceil : ℕ := Nat.ceil B_BV
  have hB_le_ceil : B_BV ≤ (B_ceil : ℝ) := Nat.le_ceil B_BV
  let B : ℕ := A + B_ceil + 6
  -- Auxiliary log-power bounds for `y_cut ≥ √x` and prime-power error `y^(5/6) (1 + ln y)^3`
  obtain ⟨C_cut, hC_cut_pos, hC_cut_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow (B := ((A + 4 : ℕ) : ℝ)) (by positivity)
      (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨C_pp, hC_pp_pos, hC_pp_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow (B := ((2 * A + 9 : ℕ) : ℝ)) (by positivity)
      (by norm_num : (0 : ℝ) < 1 / 6)
  -- Threshold `L_0` so that for `Real.log x ≥ L_0`, `x^(1/4) ≥ max 2 C_cut` and `(ln x)^4 ≥ 2^(A + B_ceil + 2)`
  let L_0 : ℝ := max 4 (max (4 * Real.log (max 2 C_cut + 1)) ((2 : ℝ) ^ (A + B_ceil + 2)))
  have hL0_ge4 : 4 ≤ L_0 := le_max_left _ _
  have hL0_pos : 0 < L_0 := lt_of_lt_of_le (by norm_num) hL0_ge4
  -- Constant covering the compact segment `2 ≤ x < Real.exp L_0` and the asymptotic segment `Real.exp L_0 ≤ x`
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let Q_0 : ℝ := Real.exp L_0 / (Real.log 2) ^ B
  let C_small : ℝ := (Q_0 + 1) * Real.exp L_0 * (L_0 + 1) * L_0 ^ A
  let C_large : ℝ :=
    (2 : ℝ) ^ (A + 8) +
      (2 : ℝ) ^ (3 * A + 12) * (6 * C_pp + C_BV) + 1
  refine ⟨B, C_small + C_large, fun x hx Q hQ1 hQ_le => ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hlogx_pos : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num) hx)
  have h1_logx_ge1 : 1 ≤ 1 + Real.log x := by linarith only [hlogx_pos]
  have h1_logx_pos : 0 < 1 + Real.log x := lt_of_lt_of_le zero_lt_one h1_logx_ge1
  have hM1 : 1 ≤ Nat.floor Q := (Nat.one_le_floor_iff Q).mpr hQ1
  -- Establish universal `BddAbove` for `⨆ y ∈ Set.Icc 1 x, ⨆ a : (ZMod q)ˣ, |ψ(y; q, a) - y / φ(q)|`
  have hsup_le_of_bound : ∀ {q : ℕ}, 1 ≤ q → ∀ {M_q : ℝ}, 0 ≤ M_q →
      (∀ y ∈ Set.Icc (1 : ℝ) x, ∀ u : (ZMod q)ˣ,
        |mellendijkChebyPsi y (u : ZMod q) - y / (Nat.totient q : ℝ)| ≤ M_q) →
      (⨆ y ∈ Set.Icc (1 : ℝ) x, ⨆ a : (ZMod q)ˣ,
        |mellendijkChebyPsi y (a : ZMod q) - y / (Nat.totient q : ℝ)|) ≤ M_q := by
    intro q hq M_q hMq_nn hpt
    haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
    haveI : Nonempty (ZMod q)ˣ := inferInstance
    refine ciSup_le fun y => ?_
    by_cases hy : y ∈ Set.Icc (1 : ℝ) x
    · haveI : Nonempty (y ∈ Set.Icc (1 : ℝ) x) := ⟨hy⟩
      exact ciSup_le fun _ => ciSup_le fun u => hpt y hy u
    · simp [hy, hMq_nn]
  have hC_small_nn : 0 ≤ C_small := by
    dsimp [C_small, Q_0]; positivity
  have hC_large_nn : 0 ≤ C_large := by
    dsimp [C_large]; positivity
  by_cases hlog_case : Real.log x < L_0
  · -- Compact initial segment `2 ≤ x < Real.exp L_0`
    have hx_lt_exp : x < Real.exp L_0 := by
      rw [← Real.exp_log hx_pos]; exact Real.exp_lt_exp.mpr hlog_case
    have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hQ_le_Q0 : Q ≤ Q_0 := by
      dsimp [Q_0]
      have hsq_le : Real.sqrt x ≤ Real.exp L_0 := by
        have h1 : Real.sqrt x ≤ x := by
          have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx_pos)
          have hge1 : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
          nlinarith only [hsq, hge1]
        exact le_trans h1 (le_of_lt hx_lt_exp)
      exact le_trans hQ_le
        (div_le_div₀ (le_of_lt (Real.exp_pos L_0)) hsq_le
          (pow_pos hlog2_pos B) (pow_le_pow_left₀ (le_of_lt hlog2_pos) hlog2_le B))
    have hpt_small : ∀ q ∈ Finset.Icc 1 (Nat.floor Q),
        (⨆ y ∈ Set.Icc (1 : ℝ) x, ⨆ a : (ZMod q)ˣ,
          |mellendijkChebyPsi y (a : ZMod q) - y / (Nat.totient q : ℝ)|) ≤
        Real.exp L_0 * (L_0 + 1) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      refine hsup_le_of_bound hq1 (by positivity) fun y hy u => ?_
      have hy0 : 0 ≤ y := le_trans zero_le_one hy.1
      have hpsi_nn := (mellendijkChebyPsi_mono_and_le (u : ZMod q)).1 (y := y)
      have hpsi_le : mellendijkChebyPsi y (u : ZMod q) ≤ Real.exp L_0 * L_0 := by
        calc mellendijkChebyPsi y (u : ZMod q)
            ≤ y * Real.log y := (mellendijkChebyPsi_mono_and_le (u : ZMod q)).2.2 hy.1
          _ ≤ Real.exp L_0 * L_0 :=
              mul_le_mul (le_trans hy.2 (le_of_lt hx_lt_exp))
                (le_trans (Real.log_le_log (lt_of_lt_of_le zero_lt_one hy.1) hy.2) (le_of_lt hlog_case))
                (Real.log_nonneg hy.1) (le_of_lt (Real.exp_pos L_0))
      have hmain_nn : 0 ≤ y / (Nat.totient q : ℝ) := div_nonneg hy0 (Nat.cast_nonneg _)
      have hmain_le : y / (Nat.totient q : ℝ) ≤ Real.exp L_0 :=
        le_trans (div_le_self hy0 (by exact_mod_cast Nat.totient_pos.mpr hq1))
          (le_trans hy.2 (le_of_lt hx_lt_exp))
      have hexp_L0_nn : 0 ≤ Real.exp L_0 * L_0 :=
        mul_nonneg (le_of_lt (Real.exp_pos L_0)) (le_of_lt hL0_pos)
      have hexp_nn : 0 ≤ Real.exp L_0 := le_of_lt (Real.exp_pos L_0)
      have hexp_split : Real.exp L_0 * (L_0 + 1) = Real.exp L_0 * L_0 + Real.exp L_0 := by ring
      rw [hexp_split]
      exact abs_le.mpr ⟨by linarith only [hpsi_nn, hmain_le, hexp_L0_nn],
        by linarith only [hpsi_le, hmain_nn, hexp_nn]⟩
    calc (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
          (⨆ y ∈ Set.Icc (1 : ℝ) x, ⨆ a : (ZMod q)ˣ,
            |mellendijkChebyPsi y (a : ZMod q) - y / (Nat.totient q : ℝ)|))
        ≤ ∑ _q ∈ Finset.Icc 1 (Nat.floor Q), (Real.exp L_0 * (L_0 + 1)) :=
          Finset.sum_le_sum hpt_small
      _ = ((Nat.floor Q : ℕ) : ℝ) * (Real.exp L_0 * (L_0 + 1)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (Q_0 + 1) * (Real.exp L_0 * (L_0 + 1)) :=
          mul_le_mul_of_nonneg_right
            (le_trans (Nat.floor_le (by linarith only [hQ1])) (by linarith only [hQ_le_Q0]))
            (by positivity)
      _ ≤ C_small * x / (Real.log x) ^ A := by
          rw [le_div_iff₀ (pow_pos hlogx_pos A)]
          have hpow_le : (Real.log x) ^ A ≤ L_0 ^ A :=
            pow_le_pow_left₀ (le_of_lt hlogx_pos) (le_of_lt hlog_case) A
          calc (Q_0 + 1) * (Real.exp L_0 * (L_0 + 1)) * (Real.log x) ^ A
              ≤ (Q_0 + 1) * (Real.exp L_0 * (L_0 + 1)) * L_0 ^ A :=
                mul_le_mul_of_nonneg_left hpow_le (by dsimp [Q_0]; positivity)
            _ = C_small * 1 := by dsimp [C_small]; ring
            _ ≤ C_small * x := mul_le_mul_of_nonneg_left hx1 hC_small_nn
      _ ≤ (C_small + C_large) * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith only [hC_large_nn]) (le_of_lt hx_pos))
            (pow_nonneg (le_of_lt hlogx_pos) A)
  · -- Asymptotic regime `L_0 ≤ Real.log x`!
    push_neg at hlog_case
    have hlogx_ge4 : 4 ≤ Real.log x := le_trans hL0_ge4 hlog_case
    have h1_le_2log : 1 + Real.log x ≤ 2 * Real.log x := by linarith only [hlogx_ge4]
    -- Show `y_cut := x / (1 + Real.log x) ^ (A + 4)` satisfies `Real.sqrt x ≤ y_cut` and `2 ≤ y_cut ≤ x`!
    let y_cut : ℝ := x / (1 + Real.log x) ^ (A + 4)
    have hpowA4_le_sqrt : (1 + Real.log x) ^ (A + 4) ≤ Real.sqrt x := by
      have h1 : (1 + Real.log x) ^ (A + 4) ≤ C_cut * x ^ (1 / 4 : ℝ) := by
        have hr := hC_cut_bound x hx1
        rwa [Real.rpow_natCast] at hr
      have hx14_ge : max 2 C_cut + 1 ≤ x ^ (1 / 4 : ℝ) := by
        have hlog_ge : 4 * Real.log (max 2 C_cut + 1) ≤ Real.log x :=
          le_trans (le_trans (le_max_left _ _) (le_max_right 4 _)) hlog_case
        have hmul : Real.log (max 2 C_cut + 1) ≤ Real.log x * (1 / 4 : ℝ) := by
          linarith only [hlog_ge]
        conv_lhs => rw [← Real.exp_log (by positivity : (0 : ℝ) < max 2 C_cut + 1)]
        rw [Real.rpow_def_of_pos hx_pos]
        exact Real.exp_le_exp.mpr hmul
      have hCcut_le : C_cut ≤ x ^ (1 / 4 : ℝ) :=
        le_trans (le_trans (le_max_right 2 C_cut) (by linarith)) hx14_ge
      calc (1 + Real.log x) ^ (A + 4)
          ≤ C_cut * x ^ (1 / 4 : ℝ) := h1
        _ ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hCcut_le (Real.rpow_nonneg (le_of_lt hx_pos) _)
        _ = Real.sqrt x := by
            rw [← Real.rpow_add hx_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
              ← Real.sqrt_eq_rpow]
    have hsqrt_ge2 : 2 ≤ Real.sqrt x := by
      have hx14_ge2 : (2 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        have hlog_ge : 4 * Real.log (max 2 C_cut + 1) ≤ Real.log x :=
          le_trans (le_trans (le_max_left _ _) (le_max_right 4 _)) hlog_case
        have hmul : Real.log (max 2 C_cut + 1) ≤ Real.log x * (1 / 4 : ℝ) := by
          linarith only [hlog_ge]
        have hexp : max 2 C_cut + 1 ≤ x ^ (1 / 4 : ℝ) := by
          conv_lhs => rw [← Real.exp_log (by positivity : (0 : ℝ) < max 2 C_cut + 1)]
          rw [Real.rpow_def_of_pos hx_pos]
          exact Real.exp_le_exp.mpr hmul
        exact le_trans (le_trans (le_max_left 2 C_cut) (by linarith)) hexp
      calc (2 : ℝ) ≤ 2 * 2 := by norm_num
        _ ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
            mul_le_mul hx14_ge2 hx14_ge2 (by norm_num) (Real.rpow_nonneg (le_of_lt hx_pos) _)
        _ = Real.sqrt x := by
            rw [← Real.rpow_add hx_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
              ← Real.sqrt_eq_rpow]
    have hy_cut_ge_sqrt : Real.sqrt x ≤ y_cut := by
      dsimp [y_cut]
      rw [le_div_iff₀ (pow_pos h1_logx_pos _)]
      calc Real.sqrt x * (1 + Real.log x) ^ (A + 4)
          ≤ Real.sqrt x * Real.sqrt x :=
            mul_le_mul_of_nonneg_left hpowA4_le_sqrt (Real.sqrt_nonneg x)
        _ = x := Real.mul_self_sqrt (le_of_lt hx_pos)
    have hy_cut_ge2 : 2 ≤ y_cut := le_trans hsqrt_ge2 hy_cut_ge_sqrt
    have hy_cut_le_x : y_cut ≤ x :=
      div_le_self (le_of_lt hx_pos) (one_le_pow₀ h1_logx_ge1)
    -- Every evaluation point `Y ∈ [y_cut, x]` satisfies `Q ≤ Y^(1/2) / (1 + ln Y)^B_BV` and `Q ≤ √Y`!
    have hQ_le_at_Y : ∀ {Y : ℝ}, y_cut ≤ Y → Y ≤ x →
        Q ≤ Y ^ (1 / 2 : ℝ) / (1 + Real.log Y) ^ B_BV ∧
        ((Nat.floor Q : ℕ) : ℝ) ≤ Real.sqrt Y := by
      intro Y hY_lo hY_hi
      have hY_ge2 : 2 ≤ Y := le_trans hy_cut_ge2 hY_lo
      have hY_pos : 0 < Y := lt_of_lt_of_le (by norm_num) hY_ge2
      have h1_logY_ge1 : 1 ≤ 1 + Real.log Y := by
        have : 0 ≤ Real.log Y := Real.log_nonneg (le_trans (by norm_num) hY_ge2)
        linarith only [this]
      -- Lower-bound `Real.sqrt Y ≥ Real.sqrt x / (2 * Real.log x) ^ (A + 2)`
      have hsqrtY_lo : Real.sqrt x / (2 * Real.log x) ^ (A + 2) ≤ Real.sqrt Y := by
        rw [div_le_iff₀ (pow_pos (by positivity) _)]
        have h2log_ge1 : 1 ≤ 2 * Real.log x := by linarith only [hlogx_ge4]
        have hsq_pow :
            (1 + Real.log x) ^ (A + 4) ≤ ((2 * Real.log x) ^ (A + 2)) ^ 2 := by
          rw [← pow_mul]
          calc (1 + Real.log x) ^ (A + 4)
              ≤ (2 * Real.log x) ^ (A + 4) :=
                pow_le_pow_left₀ (le_of_lt h1_logx_pos) h1_le_2log (A + 4)
            _ ≤ (2 * Real.log x) ^ ((A + 2) * 2) :=
                pow_le_pow_right₀ h2log_ge1 (by omega)
        have hY_mul : x ≤ Y * ((2 * Real.log x) ^ (A + 2)) ^ 2 := by
          have h1 : x = y_cut * (1 + Real.log x) ^ (A + 4) := by
            dsimp [y_cut]
            exact (div_mul_cancel₀ x (ne_of_gt (pow_pos h1_logx_pos _))).symm
          conv_lhs => rw [h1]
          exact mul_le_mul hY_lo hsq_pow (pow_nonneg (le_of_lt h1_logx_pos) _) (le_of_lt hY_pos)
        have hsq_both := Real.sqrt_le_sqrt hY_mul
        rw [Real.sqrt_mul (le_of_lt hY_pos),
          Real.sqrt_sq (pow_nonneg (by positivity : 0 ≤ 2 * Real.log x) _)] at hsq_both
        exact hsq_both
      -- Upper-bound `(1 + Real.log Y) ^ B_BV ≤ (2 * Real.log x) ^ B_ceil`
      have hlogY_B_le : (1 + Real.log Y) ^ B_BV ≤ (2 * Real.log x) ^ B_ceil := by
        calc (1 + Real.log Y) ^ B_BV
            ≤ (1 + Real.log Y) ^ (B_ceil : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1_logY_ge1 hB_le_ceil
          _ = (1 + Real.log Y) ^ B_ceil := Real.rpow_natCast _ _
          _ ≤ (1 + Real.log x) ^ B_ceil :=
              pow_le_pow_left₀ (by linarith only [h1_logY_ge1])
                (add_le_add le_rfl (Real.log_le_log hY_pos hY_hi)) B_ceil
          _ ≤ (2 * Real.log x) ^ B_ceil :=
              pow_le_pow_left₀ (le_of_lt h1_logx_pos) h1_le_2log B_ceil
      -- Since `(Real.log x)^4 ≥ 2^(A + B_ceil + 2)`, `(2 * Real.log x)^(A + B_ceil + 2) ≤ (Real.log x)^B`!
      have hlog4_ge : (2 : ℝ) ^ (A + B_ceil + 2) ≤ (Real.log x) ^ 4 := by
        have h1 : (2 : ℝ) ^ (A + B_ceil + 2) ≤ Real.log x :=
          le_trans (le_trans (le_max_right _ _) (le_max_right 4 _)) hlog_case
        have hge1 : 1 ≤ Real.log x := by linarith only [hlogx_ge4]
        calc (2 : ℝ) ^ (A + B_ceil + 2) ≤ (Real.log x) ^ 1 := by rwa [pow_one]
          _ ≤ (Real.log x) ^ 4 := pow_le_pow_right₀ hge1 (by omega)
      have hden_le_powB :
          (2 * Real.log x) ^ (A + 2) * (2 * Real.log x) ^ B_ceil ≤ (Real.log x) ^ B := by
        calc (2 * Real.log x) ^ (A + 2) * (2 * Real.log x) ^ B_ceil
            = (2 : ℝ) ^ (A + B_ceil + 2) * (Real.log x) ^ (A + B_ceil + 2) := by
              have he : A + 2 + B_ceil = A + B_ceil + 2 := by omega
              rw [← pow_add, he, mul_pow]
          _ ≤ (Real.log x) ^ 4 * (Real.log x) ^ (A + B_ceil + 2) :=
              mul_le_mul_of_nonneg_right hlog4_ge (pow_nonneg (le_of_lt hlogx_pos) _)
          _ = (Real.log x) ^ B := by
              rw [← pow_add]; congr 1; dsimp [B]; omega
      have hQ_main : Q ≤ Y ^ (1 / 2 : ℝ) / (1 + Real.log Y) ^ B_BV := by
        rw [← Real.sqrt_eq_rpow]
        calc Q ≤ Real.sqrt x / (Real.log x) ^ B := hQ_le
          _ ≤ Real.sqrt x / ((2 * Real.log x) ^ (A + 2) * (2 * Real.log x) ^ B_ceil) :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg x)
                (mul_pos (pow_pos (by positivity) _) (pow_pos (by positivity) _))
                hden_le_powB
          _ = (Real.sqrt x / (2 * Real.log x) ^ (A + 2)) / (2 * Real.log x) ^ B_ceil :=
              div_mul_eq_div_div _ _ _
          _ ≤ Real.sqrt Y / (1 + Real.log Y) ^ B_BV :=
              div_le_div₀ (Real.sqrt_nonneg Y) hsqrtY_lo
                (Real.rpow_pos_of_pos (by linarith only [h1_logY_ge1]) _) hlogY_B_le
      have hQ_sqrtY : ((Nat.floor Q : ℕ) : ℝ) ≤ Real.sqrt Y := by
        calc ((Nat.floor Q : ℕ) : ℝ) ≤ Q := Nat.floor_le (by linarith only [hQ1])
          _ ≤ Y ^ (1 / 2 : ℝ) / (1 + Real.log Y) ^ B_BV := hQ_main
          _ = Real.sqrt Y / (1 + Real.log Y) ^ B_BV := by rw [Real.sqrt_eq_rpow]
          _ ≤ Real.sqrt Y := div_le_self (Real.sqrt_nonneg Y) (Real.one_le_rpow h1_logY_ge1 hB_nn)
      exact ⟨hQ_main, hQ_sqrtY⟩
    -- Bound `∑_{1 ≤ q ≤ ⌊Q⌋} sup_{u} |ψ(Y; q, u) - Y / φ(q)|` at ANY single `Y ∈ [y_cut, x]`!
    have hsingle_Y : ∀ {Y : ℝ}, y_cut ≤ Y → Y ≤ x →
        (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
          (⨆ u : (ZMod q)ˣ, |mellendijkChebyPsi Y (u : ZMod q) - Y / (Nat.totient q : ℝ)|)) ≤
        ((2 : ℝ) ^ (2 * A + 6) * (6 * C_pp + C_BV)) * x / (Real.log x) ^ (2 * A + 6) := by
      intro Y hY_lo hY_hi
      have hY_ge2 : 2 ≤ Y := le_trans hy_cut_ge2 hY_lo
      have hY_ge1 : 1 ≤ Y := le_trans (by norm_num) hY_ge2
      have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY_ge1
      rcases hQ_le_at_Y hY_lo hY_hi with ⟨hQ_BV, hM_sqrtY⟩
      -- Subset `Finset.Icc 1 ⌊Q⌋ ⊆ Finset.Icc 1 ⌊Y^(1/2) / (1 + ln Y)^B_BV⌋`
      have hsub_Q :
          Finset.Icc 1 (Nat.floor Q) ⊆
            Finset.Icc 1 (Nat.floor (Y ^ (1 / 2 : ℝ) / (1 + Real.log Y) ^ B_BV)) :=
        fun q hq => Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hq).1, le_trans (Finset.mem_Icc.mp hq).2 (Nat.floor_mono hQ_BV)⟩
      have htheta_sum :
          (∑ q ∈ Finset.Icc 1 (Nat.floor Q), maxChebyshevThetaAPError Y q) ≤
            C_BV * Y / (1 + Real.log Y) ^ (2 * A + 6) := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_Q
          (fun q _ _ => maxChebyshevThetaAPError_nonneg Y q)
        have h2 := hBV_all Y hY_ge2
        rw [Real.rpow_natCast] at h2
        exact le_trans h1 h2
      have hpp_Y :
          6 * Y ^ (5 / 6 : ℝ) * (1 + Real.log Y) ^ 3 ≤
            (6 * C_pp) * Y / (1 + Real.log Y) ^ (2 * A + 6) := by
        have h1_logY_pos : 0 < 1 + Real.log Y := by
          have := Real.log_nonneg hY_ge1; linarith only [this]
        rw [le_div_iff₀ (pow_pos h1_logY_pos _)]
        have hexp :
            (1 + Real.log Y) ^ 3 * (1 + Real.log Y) ^ (2 * A + 6) =
              (1 + Real.log Y) ^ (((2 * A + 9 : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast, ← pow_add]
          congr 1; omega
        have hY56 : Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ) = Y := by
          rw [← Real.rpow_add hY_pos, show (5 / 6 : ℝ) + 1 / 6 = 1 by norm_num, Real.rpow_one]
        calc 6 * Y ^ (5 / 6 : ℝ) * (1 + Real.log Y) ^ 3 * (1 + Real.log Y) ^ (2 * A + 6)
            = 6 * Y ^ (5 / 6 : ℝ) * ((1 + Real.log Y) ^ 3 * (1 + Real.log Y) ^ (2 * A + 6)) := by ring
          _ = 6 * Y ^ (5 / 6 : ℝ) * (1 + Real.log Y) ^ (((2 * A + 9 : ℕ) : ℝ)) := by rw [hexp]
          _ ≤ 6 * Y ^ (5 / 6 : ℝ) * (C_pp * Y ^ (1 / 6 : ℝ)) :=
              mul_le_mul_of_nonneg_left (hC_pp_bound Y hY_ge1) (by positivity)
          _ = 6 * C_pp * (Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ)) := by ring
          _ = 6 * C_pp * Y := by rw [hY56]
      -- Lower-bound `1 + Real.log Y ≥ (1 / 2) * Real.log x` from `Y ≥ y_cut ≥ Real.sqrt x`!
      have hlogY_half : (1 / 2 : ℝ) * Real.log x ≤ 1 + Real.log Y := by
        have hsq_le_Y : Real.sqrt x ≤ Y := le_trans hy_cut_ge_sqrt hY_lo
        have hl := Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hsq_le_Y
        rw [Real.log_sqrt (le_of_lt hx_pos)] at hl
        linarith only [hl]
      have hpow_half :
          (Real.log x) ^ (2 * A + 6) ≤ (2 : ℝ) ^ (2 * A + 6) * (1 + Real.log Y) ^ (2 * A + 6) := by
        have hm : Real.log x ≤ 2 * (1 + Real.log Y) := by linarith only [hlogY_half]
        calc (Real.log x) ^ (2 * A + 6)
            ≤ (2 * (1 + Real.log Y)) ^ (2 * A + 6) :=
              pow_le_pow_left₀ (le_of_lt hlogx_pos) hm _
          _ = (2 : ℝ) ^ (2 * A + 6) * (1 + Real.log Y) ^ (2 * A + 6) := mul_pow _ _ _
      calc (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
            (⨆ u : (ZMod q)ˣ, |mellendijkChebyPsi Y (u : ZMod q) - Y / (Nat.totient q : ℝ)|))
          ≤ (∑ q ∈ Finset.Icc 1 (Nat.floor Q), maxPsiSubThetaAP Y q) +
              (∑ q ∈ Finset.Icc 1 (Nat.floor Q), maxChebyshevThetaAPError Y q) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun q hq =>
              ciSup_mellendijkChebyPsi_le_thetaError (Finset.mem_Icc.mp hq).1
        _ ≤ (6 * C_pp) * Y / (1 + Real.log Y) ^ (2 * A + 6) +
              C_BV * Y / (1 + Real.log Y) ^ (2 * A + 6) :=
            add_le_add
              (le_trans (sum_psi_sub_theta_AP_le hY_ge2 hM1 hM_sqrtY) hpp_Y)
              htheta_sum
        _ = (6 * C_pp + C_BV) * Y / (1 + Real.log Y) ^ (2 * A + 6) := by ring
        _ ≤ ((2 : ℝ) ^ (2 * A + 6) * (6 * C_pp + C_BV)) * x / (Real.log x) ^ (2 * A + 6) := by
            have h1_logY_pos : 0 < 1 + Real.log Y := by
              have := Real.log_nonneg hY_ge1; linarith only [this]
            rw [div_le_div_iff₀ (pow_pos h1_logY_pos _) (pow_pos hlogx_pos _)]
            calc (6 * C_pp + C_BV) * Y * (Real.log x) ^ (2 * A + 6)
                ≤ (6 * C_pp + C_BV) * x * ((2 : ℝ) ^ (2 * A + 6) * (1 + Real.log Y) ^ (2 * A + 6)) :=
                  mul_le_mul
                    (mul_le_mul_of_nonneg_left hY_hi (by positivity))
                    hpow_half
                    (pow_nonneg (le_of_lt hlogx_pos) _)
                    (by positivity)
              _ = ((2 : ℝ) ^ (2 * A + 6) * (6 * C_pp + C_BV)) * x * (1 + Real.log Y) ^ (2 * A + 6) := by
                  ring
    -- Construct the uniform `J`-point grid on `[y_cut, x]`!
    let J : ℕ := Nat.ceil ((1 + Real.log x) ^ (A + 4))
    have hJ_pos : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr <|
      Nat.ne_of_gt (Nat.ceil_pos.mpr (pow_pos h1_logx_pos _))
    have hJ_pos_r : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_pos
    have hJ_ge_pow : (1 + Real.log x) ^ (A + 4) ≤ (J : ℝ) := Nat.le_ceil _
    let h_step : ℝ := (x - y_cut) / (J : ℝ)
    have hh_nn : 0 ≤ h_step := div_nonneg (sub_nonneg.mpr hy_cut_le_x) (le_of_lt hJ_pos_r)
    have hh_le_cut : h_step ≤ y_cut := by
      dsimp [h_step, y_cut]
      calc (x - x / (1 + Real.log x) ^ (A + 4)) / (J : ℝ)
          ≤ x / (J : ℝ) :=
            div_le_div_of_nonneg_right
              (sub_le_self x (div_nonneg (le_of_lt hx_pos) (pow_nonneg (le_of_lt h1_logx_pos) _)))
              (le_of_lt hJ_pos_r)
        _ ≤ x / (1 + Real.log x) ^ (A + 4) :=
            div_le_div_of_nonneg_left (le_of_lt hx_pos) (pow_pos h1_logx_pos _) hJ_ge_pow
    let yGrid : ℕ → ℝ := fun j => y_cut + (j : ℝ) * h_step
    have hyGrid_in : ∀ j ∈ Finset.Icc 0 J, y_cut ≤ yGrid j ∧ yGrid j ≤ x := by
      intro j hj
      have hjJ : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
      refine ⟨by dsimp [yGrid]; linarith only [ mul_nonneg (Nat.cast_nonneg j) hh_nn ], ?_⟩
      dsimp [yGrid, h_step]
      have hm : (j : ℝ) * ((x - y_cut) / (J : ℝ)) ≤ (J : ℝ) * ((x - y_cut) / (J : ℝ)) :=
        mul_le_mul_of_nonneg_right hjJ hh_nn
      rw [mul_div_cancel₀ _ (ne_of_gt hJ_pos_r)] at hm
      linarith only [hm]
    -- Pointwise monotonicity sandwich for each `q ∈ Finset.Icc 1 ⌊Q⌋`:
    -- `sup_{y ∈ [1, x]} sup_{u} |ψ(y; q, u) - y / φ(q)| ≤ y_cut / φ(q) + ∑_{j = 0}^J E(y_j, q)`!
    let E_grid : ℕ → ℕ → ℝ := fun j q =>
      ⨆ u : (ZMod q)ˣ, |mellendijkChebyPsi (yGrid j) (u : ZMod q) - yGrid j / (Nat.totient q : ℝ)|
    have hE_nn : ∀ (j q : ℕ), 1 ≤ q → 0 ≤ E_grid j q := by
      intro j q hq
      haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
      have u1 : (ZMod q)ˣ := 1
      exact le_trans (abs_nonneg _)
        (le_ciSup (f := fun u : (ZMod q)ˣ =>
          |mellendijkChebyPsi (yGrid j) (u : ZMod q) - yGrid j / (Nat.totient q : ℝ)|)
          (Finite.bddAbove_range _) u1)
    have hpt_sandwich : ∀ q ∈ Finset.Icc 1 (Nat.floor Q),
        (⨆ y ∈ Set.Icc (1 : ℝ) x, ⨆ a : (ZMod q)ˣ,
          |mellendijkChebyPsi y (a : ZMod q) - y / (Nat.totient q : ℝ)|) ≤
        y_cut / (Nat.totient q : ℝ) + ∑ j ∈ Finset.Icc 0 J, E_grid j q := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      haveI : NeZero q := ⟨Nat.ne_of_gt hq1⟩
      have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
      refine hsup_le_of_bound hq1
        (add_nonneg (div_nonneg (by linarith only [hy_cut_ge2]) (le_of_lt htot_pos))
          (Finset.sum_nonneg fun j _ => hE_nn j q hq1))
        fun y hy u => ?_
      have hEu : ∀ j : ℕ,
          |mellendijkChebyPsi (yGrid j) (u : ZMod q) - yGrid j / (Nat.totient q : ℝ)| ≤ E_grid j q :=
        fun j => le_ciSup
          (f := fun v : (ZMod q)ˣ =>
            |mellendijkChebyPsi (yGrid j) (v : ZMod q) - yGrid j / (Nat.totient q : ℝ)|)
          (Finite.bddAbove_range _) u
      by_cases hy_le_cut : y ≤ y_cut
      · -- `y ∈ [1, y_cut]`: `0 ≤ ψ(y) ≤ ψ(y_cut) = ψ(yGrid 0)` and `0 ≤ y / φ(q) ≤ y_cut / φ(q)`!
        have hy0_eq : yGrid 0 = y_cut := by simp [yGrid]
        have hpsi_nn := (mellendijkChebyPsi_mono_and_le (u : ZMod q)).1 (y := y)
        have hpsi_le : mellendijkChebyPsi y (u : ZMod q) ≤ mellendijkChebyPsi (yGrid 0) (u : ZMod q) := by
          rw [hy0_eq]
          exact (mellendijkChebyPsi_mono_and_le (u : ZMod q)).2.1
            (le_trans zero_le_one hy.1) hy_le_cut
        have hE0_le : E_grid 0 q ≤ ∑ j ∈ Finset.Icc 0 J, E_grid j q :=
          Finset.single_le_sum (fun j _ => hE_nn j q hq1)
            (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le J⟩)
        have habs0 := abs_le.mp (le_trans (hEu 0) hE0_le)
        rw [hy0_eq] at hpsi_le habs0
        have hy_div_nn : 0 ≤ y / (Nat.totient q : ℝ) :=
          div_nonneg (le_trans zero_le_one hy.1) (le_of_lt htot_pos)
        have hy_div_le : y / (Nat.totient q : ℝ) ≤ y_cut / (Nat.totient q : ℝ) :=
          div_le_div_of_nonneg_right hy_le_cut (le_of_lt htot_pos)
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 0 J, E_grid j q :=
          Finset.sum_nonneg fun j _ => hE_nn j q hq1
        exact abs_le.mpr ⟨by linarith only [hpsi_nn, hy_div_le, hsum_nn],
          by linarith only [hpsi_le, habs0.2, hy_div_nn]⟩
      · -- `y ∈ (y_cut, x]`: locate `j₀ ∈ [0, J - 1]` with `yGrid j₀ ≤ y ≤ yGrid (j₀ + 1)`!
        push_neg at hy_le_cut
        by_cases hh0 : h_step = 0
        · have hx_eq : x = y_cut := by
            dsimp [h_step] at hh0
            have := (div_eq_zero_iff.mp hh0).resolve_right (ne_of_gt hJ_pos_r)
            linarith only [this]
          linarith only [hy_le_cut, hy.2, hx_eq]
        · have hh_pos : 0 < h_step := lt_of_le_of_ne hh_nn (Ne.symm hh0)
          let j₀ : ℕ := min (J - 1) (Nat.floor ((y - y_cut) / h_step))
          have hj₀_lt : j₀ < J := lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hJ_pos one_pos)
          have hj₀_mem : j₀ ∈ Finset.Icc 0 J := Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_of_lt hj₀_lt⟩
          have hj₁_mem : j₀ + 1 ∈ Finset.Icc 0 J := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj₀_lt⟩
          have hy_ge_j0 : yGrid j₀ ≤ y := by
            dsimp [yGrid, j₀]
            have hmin_le : ((min (J - 1) (Nat.floor ((y - y_cut) / h_step)) : ℕ) : ℝ) ≤
                ((Nat.floor ((y - y_cut) / h_step) : ℕ) : ℝ) := by
              exact_mod_cast Nat.min_le_right _ _
            have hfl_le : ((Nat.floor ((y - y_cut) / h_step) : ℕ) : ℝ) ≤ (y - y_cut) / h_step :=
              Nat.floor_le (div_nonneg (le_of_lt (sub_pos.mpr hy_le_cut)) (le_of_lt hh_pos))
            have hm := mul_le_mul_of_nonneg_right (le_trans hmin_le hfl_le) (le_of_lt hh_pos)
            rw [div_mul_cancel₀ _ (ne_of_gt hh_pos)] at hm
            linarith only [hm]
          have hy_le_j1 : y ≤ yGrid (j₀ + 1) := by
            by_cases hcase : J - 1 ≤ Nat.floor ((y - y_cut) / h_step)
            · have hj1_eq : j₀ + 1 = J := by dsimp [j₀]; rw [Nat.min_eq_left hcase]; omega
              rw [hj1_eq]
              have hyJ : yGrid J = x := by
                dsimp [yGrid, h_step]
                rw [mul_div_cancel₀ _ (ne_of_gt hJ_pos_r)]
                ring
              rw [hyJ]; exact hy.2
            · push_neg at hcase
              have hj0_eq : j₀ = Nat.floor ((y - y_cut) / h_step) := Nat.min_eq_right (le_of_lt hcase)
              rw [hj0_eq]
              dsimp [yGrid]
              have hlt_fl : (y - y_cut) / h_step <
                  ((Nat.floor ((y - y_cut) / h_step) + 1 : ℕ) : ℝ) := by
                rw [Nat.cast_add, Nat.cast_one]
                exact Nat.lt_floor_add_one _
              have hm := mul_le_mul_of_nonneg_right (le_of_lt hlt_fl) (le_of_lt hh_pos)
              rw [div_mul_cancel₀ _ (ne_of_gt hh_pos)] at hm
              linarith only [hm]
          -- Monotonicity sandwich on `[yGrid j₀, yGrid (j₀ + 1)]`!
          have hgrid0_nn : 0 ≤ yGrid j₀ := le_trans (by linarith only [hy_cut_ge2]) (hyGrid_in j₀ hj₀_mem).1
          have hpsi_lo : mellendijkChebyPsi (yGrid j₀) (u : ZMod q) ≤ mellendijkChebyPsi y (u : ZMod q) :=
            (mellendijkChebyPsi_mono_and_le (u : ZMod q)).2.1 hgrid0_nn hy_ge_j0
          have hpsi_hi : mellendijkChebyPsi y (u : ZMod q) ≤ mellendijkChebyPsi (yGrid (j₀ + 1)) (u : ZMod q) :=
            (mellendijkChebyPsi_mono_and_le (u : ZMod q)).2.1 (le_trans zero_le_one hy.1) hy_le_j1
          have hgap1 : yGrid (j₀ + 1) - y ≤ y_cut := by
            have hstep_eq : yGrid (j₀ + 1) - yGrid j₀ = h_step := by
              dsimp [yGrid]; push_cast; ring
            linarith only [hy_ge_j0, hstep_eq, hh_le_cut]
          have hgap0 : y - yGrid j₀ ≤ y_cut := by
            have hstep_eq : yGrid (j₀ + 1) - yGrid j₀ = h_step := by
              dsimp [yGrid]; push_cast; ring
            linarith only [hy_le_j1, hstep_eq, hh_le_cut]
          have hgap1_div : (yGrid (j₀ + 1) - y) / (Nat.totient q : ℝ) ≤ y_cut / (Nat.totient q : ℝ) :=
            div_le_div_of_nonneg_right hgap1 (le_of_lt htot_pos)
          have hgap0_div : (y - yGrid j₀) / (Nat.totient q : ℝ) ≤ y_cut / (Nat.totient q : ℝ) :=
            div_le_div_of_nonneg_right hgap0 (le_of_lt htot_pos)
          have hEj0_le : E_grid j₀ q ≤ ∑ j ∈ Finset.Icc 0 J, E_grid j q :=
            Finset.single_le_sum (fun j _ => hE_nn j q hq1) hj₀_mem
          have hEj1_le : E_grid (j₀ + 1) q ≤ ∑ j ∈ Finset.Icc 0 J, E_grid j q :=
            Finset.single_le_sum (fun j _ => hE_nn j q hq1) hj₁_mem
          have habs_j0 := abs_le.mp (le_trans (hEu j₀) hEj0_le)
          have habs_j1 := abs_le.mp (le_trans (hEu (j₀ + 1)) hEj1_le)
          rw [sub_div] at hgap1_div hgap0_div
          exact abs_le.mpr
            ⟨by linarith only [hpsi_lo, habs_j0.1, hgap0_div],
             by linarith only [hpsi_hi, habs_j1.2, hgap1_div]⟩
    -- Sum `hpt_sandwich` over `q ∈ Finset.Icc 1 ⌊Q⌋`!
    have hQ_le_x : ((Nat.floor Q : ℕ) : ℝ) ≤ x := by
      have h1 := (hQ_le_at_Y le_rfl hy_cut_le_x).2
      have h2 : Real.sqrt y_cut ≤ Real.sqrt x := Real.sqrt_le_sqrt hy_cut_le_x
      have h3 : Real.sqrt x ≤ x := by
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx_pos)
        have hge1 : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
        nlinarith only [hsq, hge1]
      exact le_trans h1 (le_trans h2 h3)
    have htot_sum_le :
        (∑ q ∈ Finset.Icc 1 (Nat.floor Q), y_cut / (Nat.totient q : ℝ)) ≤
          ((2 : ℝ) ^ (A + 8)) * x / (Real.log x) ^ A := by
      have h1 : (∑ q ∈ Finset.Icc 1 (Nat.floor Q), (1 / (Nat.totient q : ℝ))) ≤ (1 + Real.log x) ^ 3 :=
        le_trans (sum_one_div_totient_le_cube_log hM1)
          (pow_le_pow_left₀
            (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hM1)))
            (add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr hM1) hQ_le_x)) 3)
      have hrew : (∑ q ∈ Finset.Icc 1 (Nat.floor Q), y_cut / (Nat.totient q : ℝ)) =
          y_cut * (∑ q ∈ Finset.Icc 1 (Nat.floor Q), (1 / (Nat.totient q : ℝ))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => div_eq_mul_one_div y_cut _
      rw [hrew]
      calc y_cut * (∑ q ∈ Finset.Icc 1 (Nat.floor Q), (1 / (Nat.totient q : ℝ)))
          ≤ (x / (1 + Real.log x) ^ (A + 4)) * (1 + Real.log x) ^ 3 :=
            mul_le_mul_of_nonneg_left h1
              (div_nonneg (le_of_lt hx_pos) (pow_nonneg (le_of_lt h1_logx_pos) _))
        _ ≤ x / (1 + Real.log x) ^ A := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos h1_logx_pos _) (pow_pos h1_logx_pos _)]
            have hle_pow :
                x * ((1 + Real.log x) ^ 3 * (1 + Real.log x) ^ A) ≤ x * (1 + Real.log x) ^ (A + 4) :=
              mul_le_mul_of_nonneg_left
                (by rw [← pow_add]; exact pow_le_pow_right₀ h1_logx_ge1 (by omega))
                (le_of_lt hx_pos)
            linarith only [hle_pow, show x * (1 + Real.log x) ^ 3 * (1 + Real.log x) ^ A =
              x * ((1 + Real.log x) ^ 3 * (1 + Real.log x) ^ A) by ring]
        _ ≤ x / (Real.log x) ^ A := by
            rcases Nat.eq_zero_or_pos A with rfl | hA_pos
            · simp
            · exact div_le_div_of_nonneg_left (le_of_lt hx_pos) (pow_pos hlogx_pos _)
                (pow_le_pow_left₀ (le_of_lt hlogx_pos) (by linarith) A)
        _ ≤ ((2 : ℝ) ^ (A + 8)) * x / (Real.log x) ^ A :=
            div_le_div_of_nonneg_right
              (le_mul_of_one_le_left (le_of_lt hx_pos) (one_le_pow₀ (by norm_num)))
              (pow_nonneg (le_of_lt hlogx_pos) _)
    -- Bound the grid sum `∑_{j = 0}^J ∑_{1 ≤ q ≤ ⌊Q⌋} E_grid j q`!
    have hJ1_le : ((J + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (A + 6) * (Real.log x) ^ (A + 4) := by
      have hceil_lt : (J : ℝ) < (1 + Real.log x) ^ (A + 4) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1_le_pow : (1 : ℝ) ≤ (1 + Real.log x) ^ (A + 4) := one_le_pow₀ h1_logx_ge1
      have hJ1_3 : ((J + 1 : ℕ) : ℝ) ≤ 4 * (1 + Real.log x) ^ (A + 4) := by
        push_cast; linarith only [hceil_lt, h1_le_pow]
      calc ((J + 1 : ℕ) : ℝ)
          ≤ 4 * (1 + Real.log x) ^ (A + 4) := hJ1_3
        _ ≤ (2 : ℝ) ^ 2 * (2 * Real.log x) ^ (A + 4) :=
            mul_le_mul (by norm_num)
              (pow_le_pow_left₀ (le_of_lt h1_logx_pos) h1_le_2log (A + 4))
              (pow_nonneg (le_of_lt h1_logx_pos) _) (by norm_num)
        _ = (2 : ℝ) ^ (A + 6) * (Real.log x) ^ (A + 4) := by
            rw [mul_pow, ← mul_assoc, ← pow_add, show 2 + (A + 4) = A + 6 by omega]
    have hgrid_sum_le :
        (∑ q ∈ Finset.Icc 1 (Nat.floor Q), ∑ j ∈ Finset.Icc 0 J, E_grid j q) ≤
          ((2 : ℝ) ^ (3 * A + 12) * (6 * C_pp + C_BV)) * x / (Real.log x) ^ A := by
      rw [Finset.sum_comm]
      have hpt_j : ∀ j ∈ Finset.Icc 0 J,
          (∑ q ∈ Finset.Icc 1 (Nat.floor Q), E_grid j q) ≤
            ((2 : ℝ) ^ (2 * A + 6) * (6 * C_pp + C_BV)) * x / (Real.log x) ^ (2 * A + 6) :=
        fun j hj => hsingle_Y (hyGrid_in j hj).1 (hyGrid_in j hj).2
      calc (∑ j ∈ Finset.Icc 0 J, ∑ q ∈ Finset.Icc 1 (Nat.floor Q), E_grid j q)
          ≤ ∑ _j ∈ Finset.Icc 0 J,
              (((2 : ℝ) ^ (2 * A + 6) * (6 * C_pp + C_BV)) * x / (Real.log x) ^ (2 * A + 6)) :=
            Finset.sum_le_sum hpt_j
        _ = ((J + 1 : ℕ) : ℝ) *
              (((2 : ℝ) ^ (2 * A + 6) * (6 * C_pp + C_BV)) * x / (Real.log x) ^ (2 * A + 6)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ (A + 6) * (Real.log x) ^ (A + 4)) *
              (((2 : ℝ) ^ (2 * A + 6) * (6 * C_pp + C_BV)) * x / (Real.log x) ^ (2 * A + 6)) :=
            mul_le_mul_of_nonneg_right hJ1_le (by positivity)
        _ = ((2 : ℝ) ^ (3 * A + 12) * (6 * C_pp + C_BV)) * x *
              ((Real.log x) ^ (A + 4) / (Real.log x) ^ (2 * A + 6)) := by
            have hpow2 : (2 : ℝ) ^ (A + 6) * (2 : ℝ) ^ (2 * A + 6) = (2 : ℝ) ^ (3 * A + 12) := by
              rw [← pow_add]; congr 1; omega
            calc ((2 : ℝ) ^ (A + 6) * (Real.log x) ^ (A + 4)) *
                  (((2 : ℝ) ^ (2 * A + 6) * (6 * C_pp + C_BV)) * x / (Real.log x) ^ (2 * A + 6))
                = ((2 : ℝ) ^ (A + 6) * (2 : ℝ) ^ (2 * A + 6)) * (6 * C_pp + C_BV) * x *
                    ((Real.log x) ^ (A + 4) / (Real.log x) ^ (2 * A + 6)) := by ring
              _ = ((2 : ℝ) ^ (3 * A + 12) * (6 * C_pp + C_BV)) * x *
                    ((Real.log x) ^ (A + 4) / (Real.log x) ^ (2 * A + 6)) := by rw [hpow2]
        _ ≤ ((2 : ℝ) ^ (3 * A + 12) * (6 * C_pp + C_BV)) * x * (1 / (Real.log x) ^ A) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ (pow_pos hlogx_pos _) (pow_pos hlogx_pos _), one_mul, ← pow_add]
            exact pow_le_pow_right₀ (by linarith only [hlogx_ge4]) (by omega)
        _ = ((2 : ℝ) ^ (3 * A + 12) * (6 * C_pp + C_BV)) * x / (Real.log x) ^ A :=
            mul_one_div _ _
    calc (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
          (⨆ y ∈ Set.Icc (1 : ℝ) x, ⨆ a : (ZMod q)ˣ,
            |mellendijkChebyPsi y (a : ZMod q) - y / (Nat.totient q : ℝ)|))
        ≤ (∑ q ∈ Finset.Icc 1 (Nat.floor Q), y_cut / (Nat.totient q : ℝ)) +
            (∑ q ∈ Finset.Icc 1 (Nat.floor Q), ∑ j ∈ Finset.Icc 0 J, E_grid j q) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hpt_sandwich
      _ ≤ ((2 : ℝ) ^ (A + 8)) * x / (Real.log x) ^ A +
            ((2 : ℝ) ^ (3 * A + 12) * (6 * C_pp + C_BV)) * x / (Real.log x) ^ A :=
          add_le_add htot_sum_le hgrid_sum_le
      _ ≤ C_large * x / (Real.log x) ^ A := by
          dsimp [C_large]
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith only [hx_pos])
            (pow_nonneg (le_of_lt hlogx_pos) A)
      _ ≤ (C_small + C_large) * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith only [hC_small_nn]) (le_of_lt hx_pos))
            (pow_nonneg (le_of_lt hlogx_pos) A)

/-- **Exact Two-Way Bombieri–Vinogradov Equivalence**:
`MellendijkUniformPsiBV ↔ BombieriVinogradovTheorem`. -/
theorem mellendijkUniformPsiBV_iff_bombieriVinogradov :
    MellendijkUniformPsiBV ↔ BombieriVinogradovTheorem :=
  ⟨bombieriVinogradov_of_mellendijkUniformPsiBV, mellendijkUniformPsiBV_of_bombieriVinogradov⟩

/-!
### Unconditional Type-I Vaughan Discrepancy Bound (`bv_lambdaSharp_bound`)
-/

/-- Subtraction linearity of `mellendijkDelta`:
`Δ_{f - g}(y; q, a) = Δ_f(y; q, a) - Δ_g(y; q, a)`. -/
lemma mellendijkDelta_sub (f g : ℕ → ℝ) (y : ℝ) (q : ℕ) (a : ZMod q) :
    mellendijkDelta (fun n => f n - g n) y q a =
      mellendijkDelta f y q a - mellendijkDelta g y q a := by
  unfold mellendijkDelta
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, mul_sub]
  ring

/-- Unit-average decomposition of `mellendijkDelta h y q (u : ZMod q)`:
for any `q ≥ 1` (`[NeZero q]`), `h : ℕ → ℝ`, `y : ℝ`, and `u : (ZMod q)ˣ`,
`Δ_h(y; q, u) = (1 / φ(q)) ∑_{v : (ZMod q)ˣ} (S_h(y, u) - S_h(y, v))`,
where `S_h(y, r) = ∑_{1 ≤ k ≤ ⌊y⌋, (k : ZMod q) = r} h(k)`. -/
lemma mellendijkDelta_eq_unit_avg {q : ℕ} [NeZero q] (h : ℕ → ℝ) (y : ℝ) (u : (ZMod q)ˣ) :
    let S_h : ZMod q → ℝ := fun r =>
      ∑ k ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun (k : ℕ) => (k : ZMod q) = r), h k
    mellendijkDelta h y q (u : ZMod q) =
      ((Nat.totient q : ℝ)⁻¹) * ∑ v : (ZMod q)ˣ, (S_h (u : ZMod q) - S_h (v : ZMod q)) := by
  intro S_h
  have hq_pos : 0 < q := NeZero.pos q
  have htot_ne : (Nat.totient q : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hq_pos))
  -- Partition `(Finset.Icc 1 ⌊y⌋).filter (Nat.Coprime q)` into residue classes `(v : ZMod q)`!
  have hcop_part :
      (∑ k ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun k => Nat.Coprime q k), h k) =
        ∑ v : (ZMod q)ˣ, S_h (v : ZMod q) := by
    have hset :
        (Finset.Icc 1 (Nat.floor y)).filter (fun k => Nat.Coprime q k) =
          Finset.univ.biUnion (fun v : (ZMod q)ˣ =>
            (Finset.Icc 1 (Nat.floor y)).filter (fun (k : ℕ) => (k : ZMod q) = (v : ZMod q))) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hk_icc, hcop⟩
        let v_k : (ZMod q)ˣ := ZMod.unitOfCoprime k hcop.symm
        exact ⟨v_k, hk_icc, (ZMod.coe_unitOfCoprime k hcop.symm).symm⟩
      · rintro ⟨v, hk_icc, hk_eq⟩
        have hisu : IsUnit (k : ZMod q) := hk_eq ▸ v.isUnit
        exact ⟨hk_icc, ((ZMod.isUnit_iff_coprime k q).mp hisu).symm⟩
    rw [hset, Finset.sum_biUnion]
    intro v₁ _ v₂ _ hne
    exact Finset.disjoint_filter.mpr fun k _ h1 h2 => hne (Units.ext (h1.symm.trans h2))
  unfold mellendijkDelta
  change S_h (u : ZMod q) - ((Nat.totient q : ℝ)⁻¹) *
    (∑ k ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun k => Nat.Coprime q k), h k) = _
  rw [hcop_part, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card_units_eq_totient q, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ htot_ne]

/-- Total unit helper `(m mod q)⁻¹ * u` when `Nat.Coprime q m` (and `u` otherwise). -/
def coprimeInvMulUnit {q : ℕ} [NeZero q] (m : ℕ) (u : (ZMod q)ˣ) : (ZMod q)ˣ :=
  if hc : Nat.Coprime q m then (ZMod.unitOfCoprime m hc.symm)⁻¹ * u else u

/-- **Master Dirichlet-Convolution Progression Identity on Units**:
For any `q ≥ 1` (`[NeZero q]`), `α h : ℕ → ℝ`, `y : ℝ`, and `u : (ZMod q)ˣ`, setting `Y := ⌊y⌋₊`,
`Δ_{α * h}(y; q, u) = ∑_{1 ≤ m ≤ Y, Coprime q m} α(m) · Δ_h((Y / m : ℕ); q, (coprimeInvMulUnit m u : ZMod q))`
where `(α * h)(n) = ∑_{m ∈ n.divisors} α(m) * h(n / m)`. -/
lemma mellendijkDelta_dirichletConv_unit {q : ℕ} [NeZero q]
    (α h : ℕ → ℝ) (y : ℝ) (u : (ZMod q)ˣ) :
    mellendijkDelta (fun n => ∑ m ∈ n.divisors, α m * h (n / m)) y q (u : ZMod q) =
      ∑ m ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun m => Nat.Coprime q m),
        α m * mellendijkDelta h ((Nat.floor y / m : ℕ) : ℝ) q
          ((coprimeInvMulUnit m u : (ZMod q)ˣ) : ZMod q) := by
  let Y : ℕ := Nat.floor y
  -- Helper swapping `∑_{n ∈ Icc 1 Y, P n} ∑_{m ∈ n.divisors} α m * h (n / m)` to
  -- `∑_{m ∈ Icc 1 Y} α m * ∑_{k ∈ Icc 1 (Y / m), P (m * k)} h k` for ANY predicate `P : ℕ → Prop`!
  have hswap : ∀ (P : ℕ → Prop) [DecidablePred P],
      (∑ n ∈ (Finset.Icc 1 Y).filter P, ∑ m ∈ n.divisors, α m * h (n / m)) =
        ∑ m ∈ Finset.Icc 1 Y,
          α m * (∑ k ∈ (Finset.Icc 1 (Y / m)).filter (fun k => P (m * k)), h k) := by
    intro P _
    let LSet := ((Finset.Icc 1 Y).filter P).sigma (fun n => n.divisors)
    let RSet := (Finset.Icc 1 Y).sigma
      (fun m => (Finset.Icc 1 (Y / m)).filter (fun k => P (m * k)))
    rw [← Finset.sum_sigma ((Finset.Icc 1 Y).filter P) (fun n => n.divisors)
      (fun p => α p.2 * h (p.1 / p.2))]
    have hR :
        (∑ m ∈ Finset.Icc 1 Y,
          α m * (∑ k ∈ (Finset.Icc 1 (Y / m)).filter (fun k => P (m * k)), h k)) =
        ∑ p ∈ RSet, α p.1 * h p.2 := by
      simp_rw [Finset.mul_sum]
      exact (Finset.sum_sigma (Finset.Icc 1 Y)
        (fun m => (Finset.Icc 1 (Y / m)).filter (fun k => P (m * k)))
        (fun p => α p.1 * h p.2)).symm
    rw [hR]
    symm
    refine Finset.sum_bij (fun p _ => (⟨p.1 * p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · rintro ⟨m, k⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hm_icc, hk_f⟩
      rcases Finset.mem_Icc.mp hm_icc with ⟨hm1, _⟩
      rcases Finset.mem_filter.mp hk_f with ⟨hk_icc, hPmk⟩
      rcases Finset.mem_Icc.mp hk_icc with ⟨hk1, hk_div⟩
      have hmk1 : 1 ≤ m * k := Nat.mul_pos hm1 hk1
      have hmkY : m * k ≤ Y :=
        le_trans (Nat.mul_comm m k ▸ Nat.mul_le_mul_right m hk_div) (Nat.div_mul_le_self Y m)
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmk1, hmkY⟩, hPmk⟩,
         Nat.mem_divisors.mpr ⟨dvd_mul_right m k, Nat.ne_of_gt hmk1⟩⟩
    · rintro ⟨m₁, k₁⟩ h₁ ⟨m₂, k₂⟩ _ heq
      have hm_eq : m₁ = m₂ := congrArg Sigma.snd heq
      have hprod_eq : m₁ * k₁ = m₂ * k₂ := congrArg Sigma.fst heq
      subst hm_eq
      have hm_pos : 0 < m₁ := (Finset.mem_Icc.mp (Finset.mem_sigma.mp h₁).1).1
      have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left hm_pos hprod_eq
      subst hk_eq; rfl
    · rintro ⟨n, m⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hn_f, hm_div⟩
      rcases Finset.mem_filter.mp hn_f with ⟨hn_icc, hPn⟩
      rcases Finset.mem_Icc.mp hn_icc with ⟨hn1, hnY⟩
      have hm_dvd : m ∣ n := Nat.dvd_of_mem_divisors hm_div
      have hm1 : 1 ≤ m := Nat.pos_of_mem_divisors hm_div
      have hmY : m ≤ Y := le_trans (Nat.le_of_dvd hn1 hm_dvd) hnY
      let k := n / m
      have hmk : m * k = n := Nat.mul_div_cancel' hm_dvd
      have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd hn1 hm_dvd) hm1
      have hk_div : k ≤ Y / m := Nat.div_le_div_right hnY
      refine ⟨⟨m, k⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨hm1, hmY⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk_div⟩, hmk.symm ▸ hPn⟩⟩, ?_⟩
      dsimp only; rw [hmk]
    · rintro ⟨m, k⟩ hp
      have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
      dsimp only
      rw [Nat.mul_div_right k hm_pos]
  unfold mellendijkDelta
  change (∑ n ∈ (Finset.Icc 1 Y).filter (fun (n : ℕ) => (n : ZMod q) = (u : ZMod q)),
      ∑ m ∈ n.divisors, α m * h (n / m)) -
    ((Nat.totient q : ℝ)⁻¹) *
      (∑ n ∈ (Finset.Icc 1 Y).filter (fun n => Nat.Coprime q n),
        ∑ m ∈ n.divisors, α m * h (n / m)) = _
  rw [hswap (fun (n : ℕ) => (n : ZMod q) = (u : ZMod q)),
    hswap (fun n => Nat.Coprime q n), Finset.mul_sum, ← Finset.sum_sub_distrib]
  -- Drop non-coprime `m ∈ Finset.Icc 1 Y` (where both inner filtered sets are empty!)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 Y) (fun m => Nat.Coprime q m)]
  have hnoncop_zero :
      (∑ m ∈ (Finset.Icc 1 Y).filter (fun m => ¬ Nat.Coprime q m),
        (α m * (∑ k ∈ (Finset.Icc 1 (Y / m)).filter
            (fun (k : ℕ) => ((m * k : ℕ) : ZMod q) = (u : ZMod q)), h k) -
          ((Nat.totient q : ℝ)⁻¹) *
            (α m * (∑ k ∈ (Finset.Icc 1 (Y / m)).filter
              (fun k => Nat.Coprime q (m * k)), h k)))) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hnot_cop : ¬ Nat.Coprime q m := (Finset.mem_filter.mp hm).2
    have he1 :
        (Finset.Icc 1 (Y / m)).filter
          (fun (k : ℕ) => ((m * k : ℕ) : ZMod q) = (u : ZMod q)) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun k _ hmk => ?_
      rw [Nat.cast_mul] at hmk
      have hisu_m : IsUnit (m : ZMod q) :=
        isUnit_of_mul_isUnit_left (hmk ▸ u.isUnit)
      exact hnot_cop ((ZMod.isUnit_iff_coprime m q).mp hisu_m).symm
    have he2 :
        (Finset.Icc 1 (Y / m)).filter (fun k => Nat.Coprime q (m * k)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ hcp => hnot_cop (Nat.coprime_mul_iff_right.mp hcp).1
    rw [he1, he2]; simp
  rw [hnoncop_zero, add_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hcop : Nat.Coprime q m := (Finset.mem_filter.mp hm).2
  have hcu : coprimeInvMulUnit m u = (ZMod.unitOfCoprime m hcop.symm)⁻¹ * u := dif_pos hcop
  rw [hcu, Nat.floor_natCast]
  let u_m : (ZMod q)ˣ := ZMod.unitOfCoprime m hcop.symm
  have hum_coe : (u_m : ZMod q) = (m : ZMod q) := ZMod.coe_unitOfCoprime m hcop.symm
  have hset1 :
      (Finset.Icc 1 (Y / m)).filter
        (fun (k : ℕ) => ((m * k : ℕ) : ZMod q) = (u : ZMod q)) =
      (Finset.Icc 1 (Y / m)).filter
        (fun (k : ℕ) => (k : ZMod q) = (((u_m⁻¹ * u : (ZMod q)ˣ) : ZMod q))) := by
    ext k
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    rw [Nat.cast_mul, ← hum_coe, Units.val_mul]
    constructor
    · intro h1
      calc (k : ZMod q) = ((u_m⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u_m : ZMod q) * (k : ZMod q)) := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        _ = ((u_m⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q) := by rw [h1]
    · intro h2
      rw [h2, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hset2 :
      (Finset.Icc 1 (Y / m)).filter (fun k => Nat.Coprime q (m * k)) =
      (Finset.Icc 1 (Y / m)).filter (fun k => Nat.Coprime q k) := by
    ext k
    simp only [Finset.mem_filter, Nat.coprime_mul_iff_right]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hcop, h2⟩⟩
  rw [hset1, hset2]
  dsimp [Y]
  ring

/-- Residue-class decomposition of `(Finset.Icc 1 K).filter (fun k => (k : ZMod q) = r)`:
letting `c₀(r) := if r.val = 0 then q else r.val ∈ [1, q]` and `B := K / q`, the filtered set splits
disjointly into the `B` complete-block hits `(Finset.range B).image (fun b => b * q + c₀(r))` and the
tail `(Finset.Icc (B * q + 1) K).filter (fun k => (k : ZMod q) = r)` of cardinality `≤ 1`. -/
lemma residue_class_Icc_block_tail_decomp {q : ℕ} [NeZero q] (K : ℕ) (r : ZMod q) :
    let c₀ : ℕ := if r.val = 0 then q else r.val
    let B : ℕ := K / q
    let Blocks := (Finset.range B).image (fun b => b * q + c₀)
    let Tail := (Finset.Icc (B * q + 1) K).filter (fun (k : ℕ) => (k : ZMod q) = r)
    1 ≤ c₀ ∧ c₀ ≤ q ∧
    Disjoint Blocks Tail ∧
    (Finset.Icc 1 K).filter (fun (k : ℕ) => (k : ZMod q) = r) = Blocks ∪ Tail ∧
    Blocks.card = B ∧
    Tail.card ≤ 1 := by
  have hq_pos : 0 < q := NeZero.pos q
  let c₀ : ℕ := if r.val = 0 then q else r.val
  let B : ℕ := K / q
  let Blocks := (Finset.range B).image (fun b => b * q + c₀)
  let Tail := (Finset.Icc (B * q + 1) K).filter (fun (k : ℕ) => (k : ZMod q) = r)
  have hc₀_bounds : 1 ≤ c₀ ∧ c₀ ≤ q := by
    dsimp [c₀]
    split_ifs with h0
    · exact ⟨hq_pos, le_rfl⟩
    · exact ⟨Nat.pos_of_ne_zero h0, le_of_lt (ZMod.val_lt r)⟩
  have hc₀_cast : (c₀ : ZMod q) = r := by
    dsimp [c₀]
    split_ifs with h0
    · rw [CharP.cast_eq_zero (ZMod q) q]
      have hv : (r.val : ZMod q) = r := ZMod.natCast_zmod_val r
      rw [h0, Nat.cast_zero] at hv
      exact hv
    · exact ZMod.natCast_zmod_val r
  have hBlocks_le : ∀ k ∈ Blocks, 1 ≤ k ∧ k ≤ B * q ∧ (k : ZMod q) = r := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨b, hb_r, rfl⟩
    have hb_lt : b < B := Finset.mem_range.mp hb_r
    have h1 : 1 ≤ b * q + c₀ := le_trans hc₀_bounds.1 (Nat.le_add_left c₀ (b * q))
    have h2 : b * q + c₀ ≤ B * q := by
      calc b * q + c₀ ≤ b * q + q := Nat.add_le_add_left hc₀_bounds.2 _
        _ = (b + 1) * q := by ring
        _ ≤ B * q := Nat.mul_le_mul_right q hb_lt
    have h3 : ((b * q + c₀ : ℕ) : ZMod q) = r := by
      push_cast; rw [CharP.cast_eq_zero (ZMod q) q, mul_zero, zero_add, hc₀_cast]
    exact ⟨h1, h2, h3⟩
  have hdisj : Disjoint Blocks Tail :=
    Finset.disjoint_left.mpr fun k hkB hkT => by
      have hle := (hBlocks_le k hkB).2.1
      have hgt := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkT).1).1
      omega
  -- Show any two integers `k₁ ≤ k₂` with `k₂ - k₁ < q` and `(k₁ : ZMod q) = (k₂ : ZMod q)` satisfy `k₁ = k₂`!
  have hclose_eq : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ - k₁ < q →
      (k₁ : ZMod q) = (k₂ : ZMod q) → k₁ = k₂ := by
    intro k₁ k₂ hle hlt hmod
    have hsub_z : ((k₂ - k₁ : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub hle, hmod, sub_self]
    have hdvd : q ∣ (k₂ - k₁) := (ZMod.natCast_eq_zero_iff _ _).mp hsub_z
    rcases Nat.eq_zero_or_pos (k₂ - k₁) with h0 | hpos
    · omega
    · exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hlt)
  have hpart : (Finset.Icc 1 K).filter (fun (k : ℕ) => (k : ZMod q) = r) = Blocks ∪ Tail := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hk_icc, hkr⟩
      rcases Finset.mem_Icc.mp hk_icc with ⟨hk1, hkK⟩
      by_cases hle_Bq : k ≤ B * q
      · left
        let b := (k - 1) / q
        have hb_lt : b < B := by
          have hk_sub : k - 1 < B * q := by omega
          exact (Nat.div_lt_iff_lt_mul hq_pos).mpr hk_sub
        refine Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb_lt, ?_⟩
        -- Both `b * q + c₀` and `k = b * q + ((k - 1) % q + 1)` lie in `[b * q + 1, (b + 1) * q]`!
        have hk_decomp : b * q + ((k - 1) % q + 1) = k := by
          dsimp [b]
          have h1 := Nat.div_add_mod (k - 1) q
          have h2 : q * ((k - 1) / q) = ((k - 1) / q) * q := Nat.mul_comm _ _
          omega
        have hk_lo : b * q + 1 ≤ k := by
          rw [← hk_decomp]; omega
        have hk_hi : k ≤ b * q + q := by
          rw [← hk_decomp]; have := Nat.mod_lt (k - 1) hq_pos; omega
        have hc_lo : b * q + 1 ≤ b * q + c₀ := Nat.add_le_add_left hc₀_bounds.1 _
        have hc_hi : b * q + c₀ ≤ b * q + q := Nat.add_le_add_left hc₀_bounds.2 _
        have hc_mod : ((b * q + c₀ : ℕ) : ZMod q) = (k : ZMod q) := by
          push_cast; rw [CharP.cast_eq_zero (ZMod q) q, mul_zero, zero_add, hc₀_cast, hkr]
        rcases le_total (b * q + c₀) k with hle | hge
        · exact hclose_eq hle (by omega) hc_mod
        · exact (hclose_eq hge (by omega) hc_mod.symm).symm
      · right
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkK⟩, hkr⟩
    · rintro (hkB | hkT)
      · rcases hBlocks_le k hkB with ⟨h1, h2, h3⟩
        exact ⟨Finset.mem_Icc.mpr ⟨h1, le_trans h2 (Nat.mul_comm B q ▸ Nat.div_mul_le_self K q)⟩, h3⟩
      · rcases Finset.mem_filter.mp hkT with ⟨hk_icc, hkr⟩
        rcases Finset.mem_Icc.mp hk_icc with ⟨h1, h2⟩
        exact ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, hkr⟩
  have hBlocks_card : Blocks.card = B := by
    dsimp [Blocks]
    rw [Finset.card_image_of_injective _ (fun b₁ b₂ h => by
      have hmul : b₁ * q = b₂ * q := Nat.add_right_cancel h
      exact Nat.eq_of_mul_eq_mul_right hq_pos hmul), Finset.card_range]
  have hTail_card : Tail.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
    rcases Finset.mem_filter.mp hk₁ with ⟨h1_icc, h1_r⟩
    rcases Finset.mem_filter.mp hk₂ with ⟨h2_icc, h2_r⟩
    rcases Finset.mem_Icc.mp h1_icc with ⟨h1_lo, h1_hi⟩
    rcases Finset.mem_Icc.mp h2_icc with ⟨h2_lo, h2_hi⟩
    have hKB : K - B * q < q := by
      dsimp [B]
      have h1 := Nat.div_add_mod K q
      have h2 : q * (K / q) = (K / q) * q := Nat.mul_comm _ _
      have h3 := Nat.mod_lt K hq_pos
      omega
    rcases le_total k₁ k₂ with hle | hge
    · exact hclose_eq hle (by omega) (h1_r.trans h2_r.symm)
    · exact (hclose_eq hge (by omega) (h2_r.trans h1_r.symm)).symm
  exact ⟨hc₀_bounds.1, hc₀_bounds.2, hdisj, hpart, hBlocks_card, hTail_card⟩

/-- Unconditional progression discrepancy bounds for `1` (`≤ 1`) and `Real.log` (`≤ 3 * Real.log x`):
for every `q ≥ 1` (`[NeZero q]`), `2 ≤ x`, `K : ℕ` with `(K : ℝ) ≤ x`, and `u : (ZMod q)ˣ`,
1. `|mellendijkDelta (fun _ => 1) (K : ℝ) q (u : ZMod q)| ≤ 1`;
2. `|mellendijkDelta (fun k => Real.log (k : ℝ)) (K : ℝ) q (u : ZMod q)| ≤ 3 * Real.log x`. -/
lemma mellendijkDelta_const_one_and_log_bounds {q : ℕ} [NeZero q] {x : ℝ} {K : ℕ}
    (hx : 2 ≤ x) (hKx : (K : ℝ) ≤ x) (u : (ZMod q)ˣ) :
    |mellendijkDelta (fun _ => (1 : ℝ)) (K : ℝ) q (u : ZMod q)| ≤ 1 ∧
    |mellendijkDelta (fun k => Real.log (k : ℝ)) (K : ℝ) q (u : ZMod q)| ≤ 3 * Real.log x := by
  have hq_pos : 0 < q := NeZero.pos q
  have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num) hx)
  -- Averaging helper: if `|S_h r₁ - S_h r₂| ≤ M` for all `r₁, r₂`, then `|Δ_h(K; q, u)| ≤ M`!
  have havg_bound : ∀ (h : ℕ → ℝ) (M : ℝ), 0 ≤ M →
      (∀ r₁ r₂ : ZMod q,
        |(∑ k ∈ (Finset.Icc 1 K).filter (fun (k : ℕ) => (k : ZMod q) = r₁), h k) -
          (∑ k ∈ (Finset.Icc 1 K).filter (fun (k : ℕ) => (k : ZMod q) = r₂), h k)| ≤ M) →
      |mellendijkDelta h (K : ℝ) q (u : ZMod q)| ≤ M := by
    intro h M _ hdiff
    rw [mellendijkDelta_eq_unit_avg h (K : ℝ) u, Nat.floor_natCast, abs_mul,
      abs_of_pos (inv_pos.mpr htot_pos)]
    calc ((Nat.totient q : ℝ)⁻¹) *
          |∑ v : (ZMod q)ˣ,
            ((∑ k ∈ (Finset.Icc 1 K).filter (fun (k : ℕ) => (k : ZMod q) = (u : ZMod q)), h k) -
              (∑ k ∈ (Finset.Icc 1 K).filter (fun (k : ℕ) => (k : ZMod q) = (v : ZMod q)), h k))|
        ≤ ((Nat.totient q : ℝ)⁻¹) *
            ∑ v : (ZMod q)ˣ,
              |(∑ k ∈ (Finset.Icc 1 K).filter (fun (k : ℕ) => (k : ZMod q) = (u : ZMod q)), h k) -
                (∑ k ∈ (Finset.Icc 1 K).filter (fun (k : ℕ) => (k : ZMod q) = (v : ZMod q)), h k)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (le_of_lt htot_pos))
      _ ≤ ((Nat.totient q : ℝ)⁻¹) * ∑ _v : (ZMod q)ˣ, M :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun v _ => hdiff (u : ZMod q) (v : ZMod q))
            (inv_nonneg.mpr (le_of_lt htot_pos))
      _ = M := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient q, nsmul_eq_mul,
            inv_mul_cancel_left₀ (ne_of_gt htot_pos)]
  refine ⟨?_, ?_⟩
  · -- (1) `h = 1`: every residue class has cardinality in `[K / q, K / q + 1]`!
    refine havg_bound (fun _ => (1 : ℝ)) 1 zero_le_one fun r₁ r₂ => ?_
    rcases residue_class_Icc_block_tail_decomp K r₁ with ⟨_, _, hd₁, hp₁, hb₁, ht₁⟩
    rcases residue_class_Icc_block_tail_decomp K r₂ with ⟨_, _, hd₂, hp₂, hb₂, ht₂⟩
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hp₁, hp₂, Finset.card_union_of_disjoint hd₁, Finset.card_union_of_disjoint hd₂, hb₁, hb₂]
    push_cast
    have ht₁_r : (0 : ℝ) ≤ (((Finset.Icc (K / q * q + 1) K).filter (fun (k : ℕ) => (k : ZMod q) = r₁)).card : ℝ) ∧
        (((Finset.Icc (K / q * q + 1) K).filter (fun (k : ℕ) => (k : ZMod q) = r₁)).card : ℝ) ≤ 1 :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast ht₁⟩
    have ht₂_r : (0 : ℝ) ≤ (((Finset.Icc (K / q * q + 1) K).filter (fun (k : ℕ) => (k : ZMod q) = r₂)).card : ℝ) ∧
        (((Finset.Icc (K / q * q + 1) K).filter (fun (k : ℕ) => (k : ZMod q) = r₂)).card : ℝ) ≤ 1 :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast ht₂⟩
    exact abs_le.mpr ⟨by linarith only [ht₁_r.1, ht₂_r.2], by linarith only [ht₁_r.2, ht₂_r.1]⟩
  · -- (2) `h k = Real.log (k : ℝ)`: telescope complete blocks + `b = 0` + tail `≤ 3 * Real.log x`!
    refine havg_bound (fun k => Real.log (k : ℝ)) (3 * Real.log x) (by positivity) fun r₁ r₂ => ?_
    let B := K / q
    let c₁ : ℕ := if r₁.val = 0 then q else r₁.val
    let c₂ : ℕ := if r₂.val = 0 then q else r₂.val
    rcases residue_class_Icc_block_tail_decomp K r₁ with ⟨hc₁_lo, hc₁_hi, hd₁, hp₁, _, ht₁⟩
    rcases residue_class_Icc_block_tail_decomp K r₂ with ⟨hc₂_lo, hc₂_hi, hd₂, hp₂, _, ht₂⟩
    let Tail₁ := (Finset.Icc (B * q + 1) K).filter (fun (k : ℕ) => (k : ZMod q) = r₁)
    let Tail₂ := (Finset.Icc (B * q + 1) K).filter (fun (k : ℕ) => (k : ZMod q) = r₂)
    have hsum_img : ∀ (c : ℕ),
        (∑ k ∈ (Finset.range B).image (fun b => b * q + c), Real.log (k : ℝ)) =
          ∑ b ∈ Finset.range B, Real.log ((b * q + c : ℕ) : ℝ) := by
      intro c
      exact Finset.sum_image fun b₁ _ b₂ _ h =>
        Nat.eq_of_mul_eq_mul_right hq_pos (Nat.add_right_cancel h)
    rw [hp₁, hp₂, Finset.sum_union hd₁, Finset.sum_union hd₂, hsum_img c₁, hsum_img c₂]
    -- Bound tail sums: each `Tail_i` has `≤ 1` element in `[1, K]`, so `0 ≤ ∑_{k ∈ Tail_i} ln k ≤ ln x`!
    have htail_bound : ∀ (T : Finset ℕ),
        T ⊆ Finset.Icc 1 K → T.card ≤ 1 →
        0 ≤ (∑ k ∈ T, Real.log (k : ℝ)) ∧ (∑ k ∈ T, Real.log (k : ℝ)) ≤ Real.log x := by
      intro T hsub hcard
      refine ⟨Finset.sum_nonneg fun k hk =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (hsub hk)).1), ?_⟩
      calc (∑ k ∈ T, Real.log (k : ℝ))
          ≤ ∑ _k ∈ T, Real.log x := Finset.sum_le_sum fun k hk =>
              Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Icc.mp (hsub hk)).1)
                (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (hsub hk)).2) hKx)
        _ = (T.card : ℝ) * Real.log x := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * Real.log x := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt hlogx_pos)
        _ = Real.log x := one_mul _
    have hT₁ := htail_bound Tail₁
      (fun k hk => Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1; omega,
         (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2⟩) ht₁
    have hT₂ := htail_bound Tail₂
      (fun k hk => Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1; omega,
         (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2⟩) ht₂
    have htail_diff :
        |(∑ k ∈ Tail₁, Real.log (k : ℝ)) - (∑ k ∈ Tail₂, Real.log (k : ℝ))| ≤ Real.log x :=
      abs_le.mpr ⟨by linarith only [hT₁.1, hT₂.2], by linarith only [hT₁.2, hT₂.1]⟩
    -- Bound complete-block difference `|∑_{b < B} ln(b q + c₁) - ∑_{b < B} ln(b q + c₂)| ≤ 2 * Real.log x`!
    have hblock_diff :
        |(∑ b ∈ Finset.range B, Real.log ((b * q + c₁ : ℕ) : ℝ)) -
          (∑ b ∈ Finset.range B, Real.log ((b * q + c₂ : ℕ) : ℝ))| ≤ 2 * Real.log x := by
      rcases Nat.eq_zero_or_pos B with hB0 | hB_pos
      · rw [hB0]; simp; positivity
      · -- `1 ≤ B ⟹ q ≤ B * q ≤ K ≤ x`!
        have hBq_le_x : ((B * q : ℕ) : ℝ) ≤ x :=
          le_trans (by exact_mod_cast (Nat.mul_comm B q ▸ Nat.div_mul_le_self K q : B * q ≤ K)) hKx
        have hq_le_x : (q : ℝ) ≤ x :=
          le_trans (by exact_mod_cast (Nat.le_mul_of_pos_left q hB_pos : q ≤ B * q)) hBq_le_x
        -- Split `Finset.range B` into `b = 0` and `Finset.Ico 1 B`!
        have hrange_split : ∀ f : ℕ → ℝ,
            (∑ b ∈ Finset.range B, f b) = f 0 + ∑ b ∈ Finset.Ico 1 B, f b := by
          intro f
          have hrec : ∀ {m : ℕ}, 1 ≤ m →
              (∑ b ∈ Finset.range m, f b) = f 0 + ∑ b ∈ Finset.Ico 1 m, f b := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => simp
            | succ k hk ih =>
              rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top hk, ih, add_assoc]
          exact hrec hB_pos
        rw [hrange_split, hrange_split]
        have hb0_diff :
            |Real.log ((0 * q + c₁ : ℕ) : ℝ) - Real.log ((0 * q + c₂ : ℕ) : ℝ)| ≤ Real.log x := by
          simp only [zero_mul, zero_add]
          have h1 : 0 ≤ Real.log (c₁ : ℝ) ∧ Real.log (c₁ : ℝ) ≤ Real.log x :=
            ⟨Real.log_nonneg (by exact_mod_cast hc₁_lo),
             Real.log_le_log (Nat.cast_pos.mpr hc₁_lo) (le_trans (by exact_mod_cast hc₁_hi) hq_le_x)⟩
          have h2 : 0 ≤ Real.log (c₂ : ℝ) ∧ Real.log (c₂ : ℝ) ≤ Real.log x :=
            ⟨Real.log_nonneg (by exact_mod_cast hc₂_lo),
             Real.log_le_log (Nat.cast_pos.mpr hc₂_lo) (le_trans (by exact_mod_cast hc₂_hi) hq_le_x)⟩
          exact abs_le.mpr ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩
        -- Telescope `b ∈ Finset.Ico 1 B`: `|ln(b q + c₁) - ln(b q + c₂)| ≤ ln((b + 1) q) - ln(b q)`!
        have htele : ∀ {m : ℕ}, 1 ≤ m →
            (∑ b ∈ Finset.Ico 1 m,
              (Real.log (((b + 1) * q : ℕ) : ℝ) - Real.log ((b * q : ℕ) : ℝ))) =
            Real.log ((m * q : ℕ) : ℝ) - Real.log ((1 * q : ℕ) : ℝ) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            rw [Finset.sum_Ico_succ_top hk, ih]; ring
        have hico_diff :
            |(∑ b ∈ Finset.Ico 1 B, Real.log ((b * q + c₁ : ℕ) : ℝ)) -
              (∑ b ∈ Finset.Ico 1 B, Real.log ((b * q + c₂ : ℕ) : ℝ))| ≤ Real.log x := by
          rw [← Finset.sum_sub_distrib]
          calc |∑ b ∈ Finset.Ico 1 B,
                (Real.log ((b * q + c₁ : ℕ) : ℝ) - Real.log ((b * q + c₂ : ℕ) : ℝ))|
              ≤ ∑ b ∈ Finset.Ico 1 B,
                  |Real.log ((b * q + c₁ : ℕ) : ℝ) - Real.log ((b * q + c₂ : ℕ) : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ b ∈ Finset.Ico 1 B,
                  (Real.log (((b + 1) * q : ℕ) : ℝ) - Real.log ((b * q : ℕ) : ℝ)) := by
                refine Finset.sum_le_sum fun b hb => ?_
                have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb).1
                have hbq_pos : 0 < b * q := Nat.mul_pos hb1 hq_pos
                have h1_lo : Real.log ((b * q : ℕ) : ℝ) ≤ Real.log ((b * q + c₁ : ℕ) : ℝ) :=
                  Real.log_le_log (Nat.cast_pos.mpr hbq_pos) (by exact_mod_cast Nat.le_add_right _ _)
                have h1_hi : Real.log ((b * q + c₁ : ℕ) : ℝ) ≤ Real.log (((b + 1) * q : ℕ) : ℝ) :=
                  Real.log_le_log (Nat.cast_pos.mpr (by omega))
                    (by exact_mod_cast (show b * q + c₁ ≤ (b + 1) * q by rw [Nat.add_mul, one_mul]; omega))
                have h2_lo : Real.log ((b * q : ℕ) : ℝ) ≤ Real.log ((b * q + c₂ : ℕ) : ℝ) :=
                  Real.log_le_log (Nat.cast_pos.mpr hbq_pos) (by exact_mod_cast Nat.le_add_right _ _)
                have h2_hi : Real.log ((b * q + c₂ : ℕ) : ℝ) ≤ Real.log (((b + 1) * q : ℕ) : ℝ) :=
                  Real.log_le_log (Nat.cast_pos.mpr (by omega))
                    (by exact_mod_cast (show b * q + c₂ ≤ (b + 1) * q by rw [Nat.add_mul, one_mul]; omega))
                exact abs_le.mpr ⟨by linarith only [h1_lo, h2_hi], by linarith only [h1_hi, h2_lo]⟩
            _ = Real.log ((B * q : ℕ) : ℝ) - Real.log ((1 * q : ℕ) : ℝ) := htele hB_pos
            _ ≤ Real.log x := by
                have hlogq_nn : 0 ≤ Real.log ((1 * q : ℕ) : ℝ) :=
                  Real.log_nonneg (by rw [one_mul]; exact_mod_cast Nat.succ_le_of_lt hq_pos)
                have hlogBq : Real.log ((B * q : ℕ) : ℝ) ≤ Real.log x :=
                  Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hB_pos hq_pos)) hBq_le_x
                linarith only [hlogq_nn, hlogBq]
        have htri := abs_add_le
          (Real.log ((0 * q + c₁ : ℕ) : ℝ) - Real.log ((0 * q + c₂ : ℕ) : ℝ))
          ((∑ b ∈ Finset.Ico 1 B, Real.log ((b * q + c₁ : ℕ) : ℝ)) -
            (∑ b ∈ Finset.Ico 1 B, Real.log ((b * q + c₂ : ℕ) : ℝ)))
        have hcomb :
            (Real.log ((0 * q + c₁ : ℕ) : ℝ) + ∑ b ∈ Finset.Ico 1 B, Real.log ((b * q + c₁ : ℕ) : ℝ)) -
              (Real.log ((0 * q + c₂ : ℕ) : ℝ) + ∑ b ∈ Finset.Ico 1 B, Real.log ((b * q + c₂ : ℕ) : ℝ)) =
            (Real.log ((0 * q + c₁ : ℕ) : ℝ) - Real.log ((0 * q + c₂ : ℕ) : ℝ)) +
              ((∑ b ∈ Finset.Ico 1 B, Real.log ((b * q + c₁ : ℕ) : ℝ)) -
                (∑ b ∈ Finset.Ico 1 B, Real.log ((b * q + c₂ : ℕ) : ℝ))) := by ring
        rw [hcomb]
        linarith only [htri, hb0_diff, hico_diff]
    have htri_tot := abs_add_le
      ((∑ b ∈ Finset.range B, Real.log ((b * q + c₁ : ℕ) : ℝ)) -
        (∑ b ∈ Finset.range B, Real.log ((b * q + c₂ : ℕ) : ℝ)))
      ((∑ k ∈ Tail₁, Real.log (k : ℝ)) - (∑ k ∈ Tail₂, Real.log (k : ℝ)))
    have hcomb_tot :
        ((∑ b ∈ Finset.range B, Real.log ((b * q + c₁ : ℕ) : ℝ)) + ∑ k ∈ Tail₁, Real.log (k : ℝ)) -
          ((∑ b ∈ Finset.range B, Real.log ((b * q + c₂ : ℕ) : ℝ)) + ∑ k ∈ Tail₂, Real.log (k : ℝ)) =
        ((∑ b ∈ Finset.range B, Real.log ((b * q + c₁ : ℕ) : ℝ)) -
          (∑ b ∈ Finset.range B, Real.log ((b * q + c₂ : ℕ) : ℝ))) +
          ((∑ k ∈ Tail₁, Real.log (k : ℝ)) - (∑ k ∈ Tail₂, Real.log (k : ℝ))) := by ring
    rw [hcomb_tot]
    linarith only [htri_tot, hblock_diff, htail_diff]

/-- **Unconditional Type-I Vaughan Discrepancy Bound** (`BV_LambdaSharp` from `BV/LambdaSharp.lean`):
For all `2 ≤ x`, `1 ≤ U`, `1 ≤ V`, `y ≤ x`, `1 ≤ q`, and every unit `u : (ZMod q)ˣ`:
1. Pointwise for each modulus `q` and cutoff `y ≤ x`:
   `|mellendijkDelta (fun n => vaughanLambdaSharp U V n) y q (u : ZMod q)| ≤ 4 * U * V * Real.log x`;
2. Summed uniformly over `1 ≤ q ≤ ⌊Q⌋` (`0 ≤ Q`):
   `∑_{1 ≤ q ≤ ⌊Q⌋} (⨆_{y ∈ [1, x]} ⨆_{a : (ZMod q)ˣ} |Δ_{Λ♯_{U, V}}(y; q, a)|) ≤ 4 * Q * U * V * Real.log x`. -/
theorem bv_lambdaSharp_bound {x U V : ℝ}
    (hx : 2 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    (∀ {y : ℝ}, y ≤ x → ∀ {q : ℕ}, 1 ≤ q → ∀ u : (ZMod q)ˣ,
      |mellendijkDelta (fun n => vaughanLambdaSharp U V n) y q (u : ZMod q)| ≤
        4 * U * V * Real.log x) ∧
    (∀ {Q : ℝ}, 0 ≤ Q →
      (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
        (⨆ y ∈ Set.Icc (1 : ℝ) x, ⨆ u : (ZMod q)ˣ,
          |mellendijkDelta (fun n => vaughanLambdaSharp U V n) y q (u : ZMod q)|)) ≤
        4 * Q * U * V * Real.log x) := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num) hx)
  have hU0 : 0 ≤ U := le_trans zero_le_one hU
  have hV0 : 0 ≤ V := le_trans zero_le_one hV
  have hpt : ∀ {y : ℝ}, y ≤ x → ∀ {q : ℕ}, 1 ≤ q → ∀ u : (ZMod q)ˣ,
      |mellendijkDelta (fun n => vaughanLambdaSharp U V n) y q (u : ZMod q)| ≤
        4 * U * V * Real.log x := by
    intro y hyx q hq u
    haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
    by_cases hy1 : 1 ≤ y
    · -- `1 ≤ y ≤ x`: unfold `vaughanLambdaSharp` into `TermA - TermB`
      let Y : ℕ := Nat.floor y
      have hYx : (Y : ℝ) ≤ x := le_trans (Nat.floor_le (le_trans zero_le_one hy1)) hyx
      -- Express `(f * g) n = ∑ m ∈ n.divisors, f m * g (n / m)` for `n ≥ 1`
      have hsharp_conv : ∀ n ∈ Finset.Icc 1 Y,
          vaughanLambdaSharp U V n =
            (∑ m ∈ n.divisors, vaughanMoebiusLEV V m * Real.log ((n / m : ℕ) : ℝ)) -
              (∑ m ∈ n.divisors, (vaughanLambdaLEU U * vaughanMoebiusLEV V) m * (1 : ℝ)) := by
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        unfold vaughanLambdaSharp
        change (vaughanMoebiusLEV V * ArithmeticFunction.log) n -
          (vaughanLambdaLEU U * vaughanMoebiusLEV V *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n = _
        rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
          Nat.sum_divisorsAntidiagonal (fun m k => vaughanMoebiusLEV V m * ArithmeticFunction.log k),
          Nat.sum_divisorsAntidiagonal
            (fun m k => (vaughanLambdaLEU U * vaughanMoebiusLEV V) m *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ) k)]
        congr 1
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_dvd : m ∣ n := Nat.dvd_of_mem_divisors hm
        have hm_pos : 1 ≤ m := Nat.pos_of_mem_divisors hm
        have hk_ne0 : n / m ≠ 0 :=
          Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hn1 hm_dvd) hm_pos)
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg hk_ne0,
          Nat.cast_one]
      -- `mellendijkDelta` only evaluates on `n ∈ Finset.Icc 1 Y`!
      have hdelta_congr :
          mellendijkDelta (fun n => vaughanLambdaSharp U V n) y q (u : ZMod q) =
            mellendijkDelta
              (fun n => ∑ m ∈ n.divisors, vaughanMoebiusLEV V m * Real.log ((n / m : ℕ) : ℝ)) y q (u : ZMod q) -
            mellendijkDelta
              (fun n => ∑ m ∈ n.divisors, (vaughanLambdaLEU U * vaughanMoebiusLEV V) m * (1 : ℝ)) y q (u : ZMod q) := by
        rw [← mellendijkDelta_sub]
        unfold mellendijkDelta
        congr 1
        · exact Finset.sum_congr rfl fun n hn => hsharp_conv n (Finset.mem_filter.mp hn).1
        · congr 1
          exact Finset.sum_congr rfl fun n hn => hsharp_conv n (Finset.mem_filter.mp hn).1
      rw [hdelta_congr]
      -- Bound `|vaughanMoebiusLEV V m| ≤ 1` and support `m ≤ ⌊V⌋`
      have hmoeb_abs : ∀ m : ℕ, |vaughanMoebiusLEV V m| ≤ if 1 ≤ m ∧ m ≤ Nat.floor V then 1 else 0 := by
        intro m
        unfold vaughanMoebiusLEV
        dsimp only [ArithmeticFunction.coe_mk]
        split_ifs with hm
        · by_cases hsf : Squarefree m
          · have h1 : (ArithmeticFunction.moebius m) ^ 2 = 1 :=
              ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
            have h2 : (((ArithmeticFunction.moebius m : ℤ) : ℝ)) ^ 2 ≤ 1 := by
              exact_mod_cast le_of_eq h1
            exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith only [h2])
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
            norm_num
        · simp
      -- Term A: `|Δ_{μ_{≤ V} * log}(y; q, u)| ≤ 3 * V * Real.log x`
      have hTermA :
          |mellendijkDelta
              (fun n => ∑ m ∈ n.divisors, vaughanMoebiusLEV V m * Real.log ((n / m : ℕ) : ℝ))
              y q (u : ZMod q)| ≤ 3 * V * Real.log x := by
        rw [mellendijkDelta_dirichletConv_unit
          (fun m => vaughanMoebiusLEV V m) (fun k => Real.log (k : ℝ)) y u]
        calc |∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime q m),
              vaughanMoebiusLEV V m *
                mellendijkDelta (fun k => Real.log (k : ℝ)) ((Y / m : ℕ) : ℝ) q _|
            ≤ ∑ m ∈ Finset.Icc 1 Y,
                |vaughanMoebiusLEV V m| * (3 * Real.log x) := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
              refine le_trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => abs_nonneg _)) ?_
              refine Finset.sum_le_sum fun m _ => ?_
              rw [abs_mul]
              have hdiv_le_x : ((Y / m : ℕ) : ℝ) ≤ x :=
                le_trans (by exact_mod_cast Nat.div_le_self Y m) hYx
              exact mul_le_mul_of_nonneg_left
                (mellendijkDelta_const_one_and_log_bounds hx hdiv_le_x _).2
                (abs_nonneg _)
          _ ≤ ∑ m ∈ Finset.Icc 1 (Nat.floor V), (3 * Real.log x) := by
              calc (∑ m ∈ Finset.Icc 1 Y, |vaughanMoebiusLEV V m| * (3 * Real.log x))
                  ≤ ∑ m ∈ Finset.Icc 1 Y,
                      (if 1 ≤ m ∧ m ≤ Nat.floor V then (1 : ℝ) else 0) * (3 * Real.log x) :=
                    Finset.sum_le_sum fun m _ =>
                      mul_le_mul_of_nonneg_right (hmoeb_abs m) (by positivity)
                _ = ∑ m ∈ (Finset.Icc 1 Y).filter (fun m => 1 ≤ m ∧ m ≤ Nat.floor V),
                      (3 * Real.log x) := by
                    simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
                _ ≤ ∑ _m ∈ Finset.Icc 1 (Nat.floor V), (3 * Real.log x) :=
                    Finset.sum_le_sum_of_subset_of_nonneg
                      (fun m hm => Finset.mem_Icc.mpr (Finset.mem_filter.mp hm).2)
                      (fun _ _ _ => by positivity)
          _ = ((Nat.floor V : ℕ) : ℝ) * (3 * Real.log x) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          _ ≤ V * (3 * Real.log x) :=
              mul_le_mul_of_nonneg_right (Nat.floor_le hV0) (by positivity)
          _ = 3 * V * Real.log x := by ring
      -- Term B: `|Δ_{(Λ_{≤ U} * μ_{≤ V}) * ζ}(y; q, u)| ≤ U * V * Real.log x`
      have hTermB :
          |mellendijkDelta
              (fun n => ∑ m ∈ n.divisors, (vaughanLambdaLEU U * vaughanMoebiusLEV V) m * (1 : ℝ))
              y q (u : ZMod q)| ≤ U * V * Real.log x := by
        rw [mellendijkDelta_dirichletConv_unit
          (fun m => (vaughanLambdaLEU U * vaughanMoebiusLEV V) m) (fun _ => (1 : ℝ)) y u]
        -- Bound `∑_{m ∈ Icc 1 Y} |(Λ_{≤ U} * μ_{≤ V}) m| ≤ U * V * Real.log x`!
        have hconv_L1 :
            (∑ m ∈ Finset.Icc 1 Y, |(vaughanLambdaLEU U * vaughanMoebiusLEV V) m|) ≤
              U * V * Real.log x := by
          have hpt_m : ∀ m ∈ Finset.Icc 1 Y,
              |(vaughanLambdaLEU U * vaughanMoebiusLEV V) m| ≤
                ∑ a ∈ m.divisors,
                  ((if a ≤ Nat.floor U ∧ a ≤ Y then Real.log x else 0) *
                    (if m / a ≤ Nat.floor V then (1 : ℝ) else 0)) := by
            intro m hm
            rcases Finset.mem_Icc.mp hm with ⟨hm1, hmY⟩
            rw [ArithmeticFunction.mul_apply,
              Nat.sum_divisorsAntidiagonal (fun a b => vaughanLambdaLEU U a * vaughanMoebiusLEV V b)]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a ha => ?_)
            rw [abs_mul]
            have ha_pos : 1 ≤ a := Nat.pos_of_mem_divisors ha
            have ha_dvd : a ∣ m := Nat.dvd_of_mem_divisors ha
            have ha_le_Y : a ≤ Y := le_trans (Nat.le_of_dvd hm1 ha_dvd) hmY
            have hb_pos : 1 ≤ m / a := Nat.div_pos (Nat.le_of_dvd hm1 ha_dvd) ha_pos
            have hLU : |vaughanLambdaLEU U a| ≤
                if a ≤ Nat.floor U ∧ a ≤ Y then Real.log x else 0 := by
              unfold vaughanLambdaLEU
              dsimp only [ArithmeticFunction.coe_mk]
              split_ifs with h1 h2 h3
              · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                exact le_trans ArithmeticFunction.vonMangoldt_le_log
                  (Real.log_le_log (Nat.cast_pos.mpr ha_pos)
                    (le_trans (by exact_mod_cast ha_le_Y) hYx))
              · exfalso; exact h2 ⟨h1.2, ha_le_Y⟩
              · exfalso; exact h1 ⟨ha_pos, h3.1⟩
              · simp
            have hMV : |vaughanMoebiusLEV V (m / a)| ≤
                if m / a ≤ Nat.floor V then (1 : ℝ) else 0 := by
              refine le_trans (hmoeb_abs (m / a)) ?_
              split_ifs with h1 h2
              · exact le_rfl
              · exfalso; exact h2 h1.2
              · exact zero_le_one
              · exact le_rfl
            exact mul_le_mul hLU hMV (abs_nonneg _) (by split_ifs <;> positivity)
          -- Inject `(m ∈ Icc 1 Y, a ∈ m.divisors)` with `a ≤ ⌊U⌋` and `m / a ≤ ⌊V⌋` into `Icc 1 ⌊U⌋ ×ˢ Icc 1 ⌊V⌋`!
          let Sig := (Finset.Icc 1 Y).sigma (fun m => m.divisors)
          calc (∑ m ∈ Finset.Icc 1 Y, |(vaughanLambdaLEU U * vaughanMoebiusLEV V) m|)
              ≤ ∑ p ∈ Sig,
                  ((if p.2 ≤ Nat.floor U ∧ p.2 ≤ Y then Real.log x else 0) *
                    (if p.1 / p.2 ≤ Nat.floor V then (1 : ℝ) else 0)) := by
                dsimp [Sig]
                rw [Finset.sum_sigma]
                exact Finset.sum_le_sum fun m hm => hpt_m m hm
            _ ≤ ∑ _ab ∈ Finset.Icc 1 (Nat.floor U) ×ˢ Finset.Icc 1 (Nat.floor V), Real.log x := by
                have hfilt :
                    (∑ p ∈ Sig,
                      ((if p.2 ≤ Nat.floor U ∧ p.2 ≤ Y then Real.log x else 0) *
                        (if p.1 / p.2 ≤ Nat.floor V then (1 : ℝ) else 0))) =
                    ∑ _p ∈ Sig.filter (fun p => (p.2 ≤ Nat.floor U ∧ p.2 ≤ Y) ∧ p.1 / p.2 ≤ Nat.floor V),
                      Real.log x := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun p _ => ?_
                  by_cases h1 : p.2 ≤ Nat.floor U ∧ p.2 ≤ Y <;> by_cases h2 : p.1 / p.2 ≤ Nat.floor V <;>
                    simp [h1, h2]
                rw [hfilt, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hlogx_pos)
                exact_mod_cast (Finset.card_le_card_of_injOn
                  (fun p : Σ _ : ℕ, ℕ => (p.2, p.1 / p.2))
                  (fun p hp => by
                    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hp_sig, ⟨haU, _⟩, hbV⟩
                    rcases Finset.mem_sigma.mp hp_sig with ⟨hm_icc, ha_div⟩
                    have hm1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hm_icc).1
                    have ha1 : 1 ≤ p.2 := Nat.pos_of_mem_divisors ha_div
                    have hb1 : 1 ≤ p.1 / p.2 :=
                      Nat.div_pos (Nat.le_of_dvd hm1 (Nat.dvd_of_mem_divisors ha_div)) ha1
                    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
                      ⟨Finset.mem_Icc.mpr ⟨ha1, haU⟩, Finset.mem_Icc.mpr ⟨hb1, hbV⟩⟩))
                  (fun p₁ hp₁ p₂ hp₂ heq => by
                    dsimp only at heq
                    have ha_eq : p₁.2 = p₂.2 := congrArg Prod.fst heq
                    have hb_eq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Prod.snd heq
                    have hd1 : p₁.2 ∣ p₁.1 :=
                      Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1).2
                    have hd2 : p₂.2 ∣ p₂.1 :=
                      Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1).2
                    have hm_eq : p₁.1 = p₂.1 := by
                      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hb_eq, ha_eq]
                    cases p₁; cases p₂; dsimp at hm_eq ha_eq; subst hm_eq ha_eq; rfl))
            _ = ((Nat.floor U : ℕ) : ℝ) * ((Nat.floor V : ℕ) : ℝ) * Real.log x := by
                rw [Finset.sum_const, Finset.card_product, Nat.card_Icc, Nat.card_Icc,
                  Nat.add_sub_cancel, Nat.add_sub_cancel, nsmul_eq_mul]
                push_cast; ring
            _ ≤ U * V * Real.log x :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul (Nat.floor_le hU0) (Nat.floor_le hV0) (Nat.cast_nonneg _) hU0)
                  (le_of_lt hlogx_pos)
        calc |∑ m ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime q m),
              (vaughanLambdaLEU U * vaughanMoebiusLEV V) m *
                mellendijkDelta (fun _ => (1 : ℝ)) ((Y / m : ℕ) : ℝ) q _|
            ≤ ∑ m ∈ Finset.Icc 1 Y,
                |(vaughanLambdaLEU U * vaughanMoebiusLEV V) m| * 1 := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
              refine le_trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => abs_nonneg _)) ?_
              refine Finset.sum_le_sum fun m _ => ?_
              rw [abs_mul]
              have hdiv_le_x : ((Y / m : ℕ) : ℝ) ≤ x :=
                le_trans (by exact_mod_cast Nat.div_le_self Y m) hYx
              exact mul_le_mul_of_nonneg_left
                (mellendijkDelta_const_one_and_log_bounds hx hdiv_le_x _).1
                (abs_nonneg _)
          _ = ∑ m ∈ Finset.Icc 1 Y, |(vaughanLambdaLEU U * vaughanMoebiusLEV V) m| := by
              simp only [mul_one]
          _ ≤ U * V * Real.log x := hconv_L1
      -- Combine `3 * V * Real.log x + U * V * Real.log x ≤ 4 * U * V * Real.log x` (since `1 ≤ U`)!
      let DA := mellendijkDelta
        (fun n => ∑ m ∈ n.divisors, vaughanMoebiusLEV V m * Real.log ((n / m : ℕ) : ℝ)) y q (u : ZMod q)
      let DB := mellendijkDelta
        (fun n => ∑ m ∈ n.divisors, (vaughanLambdaLEU U * vaughanMoebiusLEV V) m * (1 : ℝ)) y q (u : ZMod q)
      have htri : |DA - DB| ≤ |DA| + |DB| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le DA (-DB)
      have hV_le_UV : V * Real.log x ≤ U * V * Real.log x := by
        calc V * Real.log x = 1 * (V * Real.log x) := (one_mul _).symm
          _ ≤ U * (V * Real.log x) := mul_le_mul_of_nonneg_right hU (by positivity)
          _ = U * V * Real.log x := by ring
      linarith only [htri, hTermA, hTermB, hV_le_UV]
    · -- `y < 1 ⟹ Nat.floor y = 0 ⟹ mellendijkDelta = 0`!
      push_neg at hy1
      have hfl0 : Nat.floor y = 0 := Nat.floor_eq_zero.mpr hy1
      unfold mellendijkDelta
      have hempty : Finset.Icc 1 (Nat.floor y) = ∅ := by rw [hfl0]; decide
      rw [hempty]; simp; positivity
  refine ⟨hpt, fun {Q} hQ0 => ?_⟩
  have hpt_Q : ∀ q ∈ Finset.Icc 1 (Nat.floor Q),
      (⨆ y ∈ Set.Icc (1 : ℝ) x, ⨆ u : (ZMod q)ˣ,
        |mellendijkDelta (fun n => vaughanLambdaSharp U V n) y q (u : ZMod q)|) ≤
      4 * U * V * Real.log x := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    haveI : NeZero q := ⟨Nat.ne_of_gt hq1⟩
    haveI : Nonempty (ZMod q)ˣ := inferInstance
    refine ciSup_le fun y => ?_
    by_cases hy : y ∈ Set.Icc (1 : ℝ) x
    · haveI : Nonempty (y ∈ Set.Icc (1 : ℝ) x) := ⟨hy⟩
      exact ciSup_le fun _ => ciSup_le fun u => hpt hy.2 hq1 u
    · simp [hy]; positivity
  calc (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
        (⨆ y ∈ Set.Icc (1 : ℝ) x, ⨆ u : (ZMod q)ˣ,
          |mellendijkDelta (fun n => vaughanLambdaSharp U V n) y q (u : ZMod q)|))
      ≤ ∑ _q ∈ Finset.Icc 1 (Nat.floor Q), (4 * U * V * Real.log x) :=
        Finset.sum_le_sum hpt_Q
    _ = ((Nat.floor Q : ℕ) : ℝ) * (4 * U * V * Real.log x) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ Q * (4 * U * V * Real.log x) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hQ0) (by positivity)
    _ = 4 * Q * U * V * Real.log x := by ring

/-!
## 2. Unconditional Type-II Bilinear Large-Sieve Shell & Hyperbolic Convolution Bounds
-/

/-- Evaluation of an induced Dirichlet character `DirichletCharacter.changeLevel hd ξ` (`d ∣ q`) at
`(n : ZMod q)`: because `Nat.Coprime n q ↔ Nat.Coprime n d ∧ Nat.Coprime n (q / d)`,
`(changeLevel hd ξ) (n : ZMod q)` equals `ξ (n : ZMod d)` when `Nat.Coprime n (q / d)` and `0`
otherwise (separating the coprimality condition `Nat.Coprime n (q / d)` cleanly from `d`). -/
lemma changeLevel_natCast_eq_ite_coprime_div {q d : ℕ} [NeZero q] (hd : d ∣ q)
    (ξ : DirichletCharacter ℂ d) (n : ℕ) :
    (DirichletCharacter.changeLevel hd ξ) (n : ZMod q) =
      if Nat.Coprime n (q / d) then ξ (n : ZMod d) else 0 := by
  have hq_pos : 0 < q := NeZero.pos q
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hq_pos
  haveI : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  have hdr : d * (q / d) = q := Nat.mul_div_cancel' hd
  by_cases hcr : Nat.Coprime n (q / d)
  · rw [if_pos hcr]
    by_cases hcd : Nat.Coprime n d
    · have hcq : Nat.Coprime n q := hdr ▸ Nat.Coprime.mul_right hcd hcr
      let w : (ZMod q)ˣ := ZMod.unitOfCoprime n hcq
      have hw : (w : ZMod q) = (n : ZMod q) := ZMod.coe_unitOfCoprime n hcq
      rw [← hw, DirichletCharacter.changeLevel_eq_cast_of_dvd ξ hd w, hw, ZMod.cast_natCast hd n]
    · have hnot_cq : ¬ Nat.Coprime n q := fun hcq => hcd (hcq.coprime_dvd_right hd)
      have hnu_q : ¬ IsUnit (n : ZMod q) := fun hu => hnot_cq ((ZMod.isUnit_iff_coprime n q).mp hu)
      have hnu_d : ¬ IsUnit (n : ZMod d) := fun hu => hcd ((ZMod.isUnit_iff_coprime n d).mp hu)
      rw [MulChar.map_nonunit _ hnu_q, MulChar.map_nonunit _ hnu_d]
  · rw [if_neg hcr]
    have hr_dvd_q : (q / d) ∣ q := ⟨d, by rw [mul_comm, hdr]⟩
    have hnot_cq : ¬ Nat.Coprime n q := fun hcq => hcr (hcq.coprime_dvd_right hr_dvd_q)
    have hnu_q : ¬ IsUnit (n : ZMod q) := fun hu => hnot_cq ((ZMod.isUnit_iff_coprime n q).mp hu)
    exact MulChar.map_nonunit _ hnu_q

/-- Non-principal primitive-conductor bound for `mellendijkDelta`:
for every `q ≥ 1` (`[NeZero q]`), `f : ℕ → ℝ`, `y : ℝ`, and `u : (ZMod q)ˣ`,
`|Δ_f(y; q, u)| ≤ (1 / φ(q)) ∑_{d ∈ q.divisors, 1 < d} ∑_{ξ prim mod d} ‖∑_{1 ≤ n ≤ ⌊y⌋, Coprime n (q / d)} f(n) ξ(n)‖`. -/
lemma mellendijkDelta_le_nonprincipal_conductor_sum {q : ℕ} [NeZero q]
    (f : ℕ → ℝ) (y : ℝ) (u : (ZMod q)ˣ) :
    |mellendijkDelta f y q (u : ZMod q)| ≤
      ((Nat.totient q : ℝ)⁻¹) *
        ∑ d ∈ q.divisors.filter (fun d => 1 < d),
          ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ‖∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => Nat.Coprime n (q / d)),
              ((f n : ℝ) : ℂ) * ξ (n : ZMod d)‖ := by
  have hq_pos : 0 < q := NeZero.pos q
  have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
  have htot_ne_C : ((Nat.totient q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt htot_pos)
  let Y := Nat.floor y
  -- Orthogonality identity in `ℂ` for `(mellendijkDelta f y q (u : ZMod q) : ℂ)`
  have horth_C :
      ((mellendijkDelta f y q (u : ZMod q) : ℝ) : ℂ) =
        (((Nat.totient q : ℝ) : ℂ)⁻¹) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
            χ ((u : ZMod q)⁻¹) *
              (∑ n ∈ Finset.Icc 1 Y, ((f n : ℝ) : ℂ) * χ (n : ZMod q)) := by
    have hfull :
        (∑ χ : DirichletCharacter ℂ q,
          χ ((u : ZMod q)⁻¹) *
            (∑ n ∈ Finset.Icc 1 Y, ((f n : ℝ) : ℂ) * χ (n : ZMod q))) =
        ((Nat.totient q : ℝ) : ℂ) *
          (∑ n ∈ (Finset.Icc 1 Y).filter (fun (n : ℕ) => (n : ZMod q) = (u : ZMod q)),
            ((f n : ℝ) : ℂ)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hpt_n : ∀ n ∈ Finset.Icc 1 Y,
          (∑ χ : DirichletCharacter ℂ q,
            χ ((u : ZMod q)⁻¹) * (((f n : ℝ) : ℂ) * χ (n : ZMod q))) =
          if (n : ZMod q) = (u : ZMod q) then
            ((Nat.totient q : ℝ) : ℂ) * ((f n : ℝ) : ℂ)
          else 0 := by
        intro n _
        have h1 :
            (∑ χ : DirichletCharacter ℂ q,
              χ ((u : ZMod q)⁻¹) * (((f n : ℝ) : ℂ) * χ (n : ZMod q))) =
            ((f n : ℝ) : ℂ) *
              (∑ χ : DirichletCharacter ℂ q, χ ((u : ZMod q)⁻¹) * χ (n : ZMod q)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (n : ZMod q)]
        by_cases hnu : (n : ZMod q) = (u : ZMod q)
        · rw [if_pos hnu.symm, if_pos hnu, Complex.ofReal_natCast, mul_comm]
        · have hne : (u : ZMod q) ≠ (n : ZMod q) := fun h => hnu h.symm
          rw [if_neg hne, if_neg hnu, mul_zero]
      rw [Finset.sum_congr rfl hpt_n, ← Finset.sum_filter, ← Finset.mul_sum]
    -- Split `∑ χ : DirichletCharacter ℂ q` into `χ = 1` + `χ ≠ 1`!
    have hsplit :
        (∑ χ : DirichletCharacter ℂ q,
          χ ((u : ZMod q)⁻¹) *
            (∑ n ∈ Finset.Icc 1 Y, ((f n : ℝ) : ℂ) * χ (n : ZMod q))) =
        (∑ n ∈ (Finset.Icc 1 Y).filter (fun n => Nat.Coprime q n), ((f n : ℝ) : ℂ)) +
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
            χ ((u : ZMod q)⁻¹) *
              (∑ n ∈ Finset.Icc 1 Y, ((f n : ℝ) : ℂ) * χ (n : ZMod q)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q))]
      congr 1
      · have hisu_inv : IsUnit ((u : ZMod q)⁻¹) :=
          IsUnit.of_mul_eq_one (u : ZMod q)
            ((ZMod.inv_mul_eq_one_of_isUnit u.isUnit (u : ZMod q)).mpr rfl)
        have hu1 : (1 : DirichletCharacter ℂ q) ((u : ZMod q)⁻¹) = 1 :=
          MulChar.one_apply hisu_inv
        rw [hu1, one_mul]
        have h1_apply : ∀ n ∈ Finset.Icc 1 Y,
            ((f n : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q) =
              if Nat.Coprime q n then ((f n : ℝ) : ℂ) else 0 := by
          intro n _
          by_cases hcp : Nat.Coprime q n
          · have hisu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcp.symm
            rw [if_pos hcp, MulChar.one_apply hisu, mul_one]
          · have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hcp ((ZMod.isUnit_iff_coprime n q).mp hu).symm
            rw [if_neg hcp, MulChar.map_nonunit _ hnu, mul_zero]
        rw [Finset.sum_congr rfl h1_apply, ← Finset.sum_filter]
      · congr 1
        ext χ
        simp [Finset.mem_erase, Finset.mem_filter]
    have hnonpr :
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          χ ((u : ZMod q)⁻¹) *
            (∑ n ∈ Finset.Icc 1 Y, ((f n : ℝ) : ℂ) * χ (n : ZMod q))) =
        ((Nat.totient q : ℝ) : ℂ) *
          (∑ n ∈ (Finset.Icc 1 Y).filter (fun (n : ℕ) => (n : ZMod q) = (u : ZMod q)),
            ((f n : ℝ) : ℂ)) -
          (∑ n ∈ (Finset.Icc 1 Y).filter (fun n => Nat.Coprime q n), ((f n : ℝ) : ℂ)) :=
      eq_sub_of_add_eq' (hsplit.symm.trans hfull)
    rw [hnonpr]
    unfold mellendijkDelta
    dsimp [Y]
    have htot_ne_C' : (Nat.totient q : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hq_pos))
    push_cast
    rw [mul_sub, inv_mul_cancel_left₀ htot_ne_C']
  -- Take `‖·‖` on both sides and group by primitive conductor via `character_sum_by_conductor`!
  have hnorm_lhs : ‖((mellendijkDelta f y q (u : ZMod q) : ℝ) : ℂ)‖ =
      |mellendijkDelta f y q (u : ZMod q)| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [← hnorm_lhs, horth_C, norm_mul]
  have hnorm_inv : ‖(((Nat.totient q : ℝ) : ℂ)⁻¹)‖ = (Nat.totient q : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt htot_pos)]
  rw [hnorm_inv]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt htot_pos))
  refine le_trans (norm_sum_le _ _) ?_
  have hunit_norm1 : ∀ χ : DirichletCharacter ℂ q,
      ‖χ ((u : ZMod q)⁻¹) * (∑ n ∈ Finset.Icc 1 Y, ((f n : ℝ) : ℂ) * χ (n : ZMod q))‖ ≤
        ‖∑ n ∈ Finset.Icc 1 Y, ((f n : ℝ) : ℂ) * χ (n : ZMod q)‖ := by
    intro χ
    rw [norm_mul]
    have hisu_inv : IsUnit ((u : ZMod q)⁻¹) :=
      IsUnit.of_mul_eq_one (u : ZMod q)
        ((ZMod.inv_mul_eq_one_of_isUnit u.isUnit (u : ZMod q)).mpr rfl)
    have hns1 : Complex.normSq (χ ((u : ZMod q)⁻¹)) = 1 := by
      rw [dirichletCharacter_normSq_apply, if_pos hisu_inv]
    have hn1 : ‖χ ((u : ZMod q)⁻¹)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hns1, Real.sqrt_one]
    rw [hn1, one_mul]
  refine le_trans (Finset.sum_le_sum fun χ _ => hunit_norm1 χ) ?_
  rw [(character_sum_by_conductor
    (fun χ : DirichletCharacter ℂ q =>
      ‖∑ n ∈ Finset.Icc 1 Y, ((f n : ℝ) : ℂ) * χ (n : ZMod q)‖)).2]
  -- Convert `q.divisors.attach.filter (fun d => 1 < d.1)` to `q.divisors.filter (fun d => 1 < d)`!
  refine le_of_eq ?_
  have hset_att :
      q.divisors.attach.filter (fun d => 1 < d.1) =
        (q.divisors.filter (fun d => 1 < d)).attach.map
          ⟨fun d => ⟨d.1, (Finset.mem_filter.mp d.2).1⟩,
           fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩ := by
    ext ⟨d, hd⟩
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun h1 => ⟨d, ⟨hd, h1⟩, rfl⟩,
      fun ⟨a, ha, heq⟩ => Subtype.mk.inj heq ▸ ha.2⟩
  rw [hset_att, Finset.sum_map]
  conv_rhs => rw [← Finset.sum_attach (q.divisors.filter (fun d => 1 < d))]
  refine Finset.sum_congr rfl fun d _ => ?_
  dsimp only [Function.Embedding.coeFn_mk]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  congr 1
  have hpt : ∀ n ∈ Finset.Icc 1 Y,
      ((f n : ℝ) : ℂ) *
          (DirichletCharacter.changeLevel
            (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp d.2).1) ξ) (n : ZMod q) =
        if Nat.Coprime n (q / d.1) then ((f n : ℝ) : ℂ) * ξ (n : ZMod d.1) else 0 := by
    intro n _
    rw [changeLevel_natCast_eq_ite_coprime_div]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]

/-- **Unconditional Convergent Weighted Totient Series**:
For every `M ≥ 1`, `∑_{1 ≤ r ≤ M} 1 / (r * φ(r)) ≤ 4`. -/
theorem sum_inv_mul_totient_le_four {M : ℕ} (_hM : 1 ≤ M) :
    (∑ r ∈ Finset.Icc 1 M, (1 : ℝ) / ((r : ℝ) * (Nat.totient r : ℝ))) ≤ 4 := by
  have h2pow_le : ∀ {d : ℕ}, Squarefree d → (2 : ℝ) ^ d.primeFactors.card ≤ (d : ℝ) := by
    intro d hsf
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
    rw [Nat.cast_prod, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by norm_num) fun p hp =>
      by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
  have hpt : ∀ r ∈ Finset.Icc 1 M,
      (1 : ℝ) / ((r : ℝ) * (Nat.totient r : ℝ)) ≤
        ∑ d ∈ r.divisors.filter Squarefree,
          ((1 / (d : ℝ) ^ 2) * (1 / ((r / d : ℕ) : ℝ) ^ 2)) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr1)
    have hsplit : (1 : ℝ) / ((r : ℝ) * (Nat.totient r : ℝ)) =
        (1 / (r : ℝ) ^ 2) * ((r : ℝ) / (Nat.totient r : ℝ)) := by
      field_simp
    rw [hsplit]
    calc (1 / (r : ℝ) ^ 2) * ((r : ℝ) / (Nat.totient r : ℝ))
        ≤ (1 / (r : ℝ) ^ 2) *
            (∑ d ∈ r.divisors.filter Squarefree, ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left (div_totient_le_sum_sqfree_divisors hr1) (by positivity)
      _ = ∑ d ∈ r.divisors.filter Squarefree,
            ((1 / (r : ℝ) ^ 2) * ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ))) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ d ∈ r.divisors.filter Squarefree,
            ((1 / (d : ℝ) ^ 2) * (1 / ((r / d : ℕ) : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rcases Finset.mem_filter.mp hd with ⟨hd_div, hsf_d⟩
          have hd_dvd : d ∣ r := Nat.dvd_of_mem_divisors hd_div
          have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd_div
          have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
          have hr_eq : (r : ℝ) = (d : ℝ) * ((r / d : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
          have hrat : (2 : ℝ) ^ d.primeFactors.card / (d : ℝ) ≤ 1 :=
            (div_le_one hd_pos_r).mpr (h2pow_le hsf_d)
          calc (1 / (r : ℝ) ^ 2) * ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ))
              ≤ (1 / (r : ℝ) ^ 2) * 1 := mul_le_mul_of_nonneg_left hrat (by positivity)
            _ = (1 / (d : ℝ) ^ 2) * (1 / ((r / d : ℕ) : ℝ) ^ 2) := by
                rw [mul_one, hr_eq, mul_pow, one_div_mul_one_div]
  let Sig := (Finset.Icc 1 M).sigma (fun r => r.divisors.filter Squarefree)
  let φ_pair : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
  have hmaps : ∀ x ∈ Sig, φ_pair x ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M := by
    intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hr_icc, hd_f⟩
    rcases Finset.mem_Icc.mp hr_icc with ⟨hr1, hrM⟩
    have hd_div := (Finset.mem_filter.mp hd_f).1
    have hd_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hd_div
    have hd_pos : 1 ≤ x.2 := Nat.pos_of_mem_divisors hd_div
    have hd_le : x.2 ≤ M := le_trans (Nat.le_of_dvd hr1 hd_dvd) hrM
    have hq_pos : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd hr1 hd_dvd) hd_pos
    have hq_le : x.1 / x.2 ≤ M := le_trans (Nat.div_le_self _ _) hrM
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩⟩
  have hinj : ∀ x₁ ∈ Sig, ∀ x₂ ∈ Sig, φ_pair x₁ = φ_pair x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hφ
    have hd1 : x₁.2 ∣ x₁.1 :=
      Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1
    have hd2 : x₂.2 ∣ x₂.1 :=
      Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1
    have heq2 : x₁.2 = x₂.2 := congrArg Prod.fst hφ
    have heq_q : x₁.1 / x₁.2 = x₂.1 / x₂.2 := congrArg Prod.snd hφ
    have heq1 : x₁.1 = x₂.1 := by
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq_q, heq2]
    cases x₁; cases x₂; dsimp at heq1 heq2; subst heq1 heq2; rfl
  calc (∑ r ∈ Finset.Icc 1 M, (1 : ℝ) / ((r : ℝ) * (Nat.totient r : ℝ)))
      ≤ ∑ x ∈ Sig, ((1 / (x.2 : ℝ) ^ 2) * (1 / ((x.1 / x.2 : ℕ) : ℝ) ^ 2)) := by
        dsimp [Sig]; rw [Finset.sum_sigma]; exact Finset.sum_le_sum hpt
    _ ≤ ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
          ((1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_le_sum fun p _ => ?_
        have hcongr :
            (∑ x ∈ Sig.filter (fun x => φ_pair x = p),
              ((1 / (x.2 : ℝ) ^ 2) * (1 / ((x.1 / x.2 : ℕ) : ℝ) ^ 2))) =
            ((Sig.filter (fun x => φ_pair x = p)).card : ℝ) *
              ((1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)) := by
          have h1 : ∀ x ∈ Sig.filter (fun x => φ_pair x = p),
              ((1 / (x.2 : ℝ) ^ 2) * (1 / ((x.1 / x.2 : ℕ) : ℝ) ^ 2)) =
                ((1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)) := by
            intro x hx
            have heq : φ_pair x = p := (Finset.mem_filter.mp hx).2
            rw [show x.1 / x.2 = p.2 from congrArg Prod.snd heq,
              show x.2 = p.1 from congrArg Prod.fst heq]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        rw [hcongr]
        have hle1 : (Sig.filter (fun x => φ_pair x = p)).card ≤ 1 :=
          Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ =>
            hinj x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1
              ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
        calc ((Sig.filter (fun x => φ_pair x = p)).card : ℝ) * _
            ≤ 1 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hle1) (by positivity)
          _ = _ := one_mul _
    _ = (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ^ 2) *
          (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2) := by
        rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
    _ ≤ 2 * 2 :=
        mul_le_mul (sum_inv_sq_le_two M) (sum_inv_sq_le_two M)
          (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
    _ = 4 := by norm_num

/-!
### Zero-Integral Discrete Fejér Hyperbolic Separation & Unconditional Bilinear Large Sieve
-/

/-- Normalized Fejér kernel `F_H(v) = (1 / H) * normSq(∑_{j < H} e(j v))`. -/
def fejerKernel (H : ℕ) (v : ℝ) : ℝ :=
  (1 / (H : ℝ)) * Complex.normSq (∑ j ∈ Finset.range H, addExp ((j : ℝ) * v))

/-- Periodicity `addExp (m : ℝ) = 1` for every integer `m : ℤ`. -/
lemma addExp_intCast (m : ℤ) : addExp (m : ℝ) = 1 := by
  unfold addExp
  have harg : 2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

/-- Nonnegativity, double-exponential expansion in `ℂ`, exact discrete grid average `= 1` on
`Finset.range (2 * H)`, and tail bound for `fejerKernel H` (`1 ≤ H`). -/
lemma fejerKernel_grid_properties {H : ℕ} (hH : 1 ≤ H) :
    let G := 2 * H
    (∀ v : ℝ, 0 ≤ fejerKernel H v) ∧
    (∀ {v : ℝ}, 0 < |v| → |v| < 1 →
      fejerKernel H v ≤ 1 / (4 * (H : ℝ) * (min |v| (1 - |v|)) ^ 2)) ∧
    (∀ v : ℝ, ((fejerKernel H v : ℝ) : ℂ) =
      ((1 / (H : ℝ) : ℝ) : ℂ) *
        ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
          addExp ((((j₁ : ℝ) - (j₂ : ℝ))) * v)) ∧
    (∀ u : ℝ,
      ((1 : ℝ) / (G : ℝ)) *
        (∑ s ∈ Finset.range G, fejerKernel H (u - (s : ℝ) / (G : ℝ))) = 1) := by
  let G := 2 * H
  have hH_pos_r : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hG_pos : 0 < G := by dsimp [G]; omega
  have hG_pos_r : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG_pos
  have hnn : ∀ v : ℝ, 0 ≤ fejerKernel H v := fun v =>
    mul_nonneg (one_div_nonneg.mpr (le_of_lt hH_pos_r)) (Complex.normSq_nonneg _)
  have htail : ∀ {v : ℝ}, 0 < |v| → |v| < 1 →
      fejerKernel H v ≤ 1 / (4 * (H : ℝ) * (min |v| (1 - |v|)) ^ 2) := by
    intro v hv_pos hv_lt1
    unfold fejerKernel
    calc (1 / (H : ℝ)) * Complex.normSq (∑ j ∈ Finset.range H, addExp ((j : ℝ) * v))
        ≤ (1 / (H : ℝ)) * (1 / (4 * (min |v| (1 - |v|)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (fejer_dirichlet_kernel_le hv_pos hv_lt1 H)
            (one_div_nonneg.mpr (le_of_lt hH_pos_r))
      _ = 1 / (4 * (H : ℝ) * (min |v| (1 - |v|)) ^ 2) := by ring
  have hexp_C : ∀ v : ℝ, ((fejerKernel H v : ℝ) : ℂ) =
      ((1 / (H : ℝ) : ℝ) : ℂ) *
        ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
          addExp ((((j₁ : ℝ) - (j₂ : ℝ))) * v) := by
    intro v
    unfold fejerKernel
    rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum,
      Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    rw [← addExp_neg, ← addExp_add]
    congr 1; ring
  refine ⟨hnn, htail, hexp_C, fun u => ?_⟩
  -- Prove exact discrete grid average `= 1` in `ℂ`!
  suffices hC :
      ((((1 : ℝ) / (G : ℝ)) *
        (∑ s ∈ Finset.range G, fejerKernel H (u - (s : ℝ) / (G : ℝ))) : ℝ) : ℂ) = 1 by
    exact_mod_cast hC
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  simp_rw [hexp_C, ← Finset.mul_sum]
  -- Swap `s ∈ Finset.range G` inside `(j₁, j₂)`!
  have hswap_s :
      (∑ s ∈ Finset.range G, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
        addExp ((((j₁ : ℝ) - (j₂ : ℝ))) * (u - (s : ℝ) / (G : ℝ)))) =
      ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
        addExp ((((j₁ : ℝ) - (j₂ : ℝ))) * u) *
          (∑ s ∈ Finset.range G,
            addExp ((s : ℝ) * (-(((j₁ : ℝ) - (j₂ : ℝ)) / (G : ℝ))))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← addExp_add]; congr 1; ring
  rw [hswap_s]
  -- Evaluate the inner `s`-sum: `(G : ℂ)` if `j₁ = j₂`, and `0` if `j₁ ≠ j₂`!
  have hinner_s : ∀ j₁ ∈ Finset.range H, ∀ j₂ ∈ Finset.range H,
      (∑ s ∈ Finset.range G,
        addExp ((s : ℝ) * (-(((j₁ : ℝ) - (j₂ : ℝ)) / (G : ℝ))))) =
      if j₁ = j₂ then (G : ℂ) else 0 := by
    intro j₁ hj₁ j₂ hj₂
    by_cases heq : j₁ = j₂
    · subst heq
      simp [addExp_zero]
    · rw [if_neg heq]
      let y : ℝ := -(((j₁ : ℝ) - (j₂ : ℝ)) / (G : ℝ))
      -- Telescoping `(addExp y - 1) * ∑_{s < G} addExp (s * y) = addExp (G * y) - 1 = 0`!
      have hgeom : ∀ M : ℕ,
          (addExp y - 1) * (∑ s ∈ Finset.range M, addExp ((s : ℝ) * y)) =
            addExp ((M : ℝ) * y) - 1 := by
        intro M
        induction M with
        | zero => simp [addExp_zero]
        | succ m ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          have hmul : addExp y * addExp ((m : ℝ) * y) = addExp (((m + 1 : ℕ) : ℝ) * y) := by
            rw [← addExp_add]; congr 1; push_cast; ring
          rw [sub_mul, one_mul, hmul]; ring
      have hGy : addExp ((G : ℝ) * y) = 1 := by
        have h1 : (G : ℝ) * y = (((j₂ : ℤ) - (j₁ : ℤ) : ℤ) : ℝ) := by
          dsimp [y]
          have hG_ne : (G : ℝ) ≠ 0 := ne_of_gt hG_pos_r
          push_cast; field_simp; ring
        rw [h1]; exact addExp_intCast _
      -- Show `addExp y - 1 ≠ 0` (since `0 < |y| < 1 / 2`, `fejer_dirichlet_kernel_le` forbids `addExp y = 1`!)
      have hy_pos : 0 < |y| := by
        dsimp [y]
        rw [abs_neg, abs_div, abs_of_pos hG_pos_r]
        have hdiff_ne : (j₁ : ℝ) - (j₂ : ℝ) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast heq)
        exact div_pos (abs_pos.mpr hdiff_ne) hG_pos_r
      have hy_half : |y| ≤ 1 / 2 := by
        dsimp [y]
        rw [abs_neg, abs_div, abs_of_pos hG_pos_r]
        have hj₁_lt : (j₁ : ℝ) < (H : ℝ) := by exact_mod_cast Finset.mem_range.mp hj₁
        have hj₂_lt : (j₂ : ℝ) < (H : ℝ) := by exact_mod_cast Finset.mem_range.mp hj₂
        have hj₁_nn : (0 : ℝ) ≤ (j₁ : ℝ) := Nat.cast_nonneg j₁
        have hj₂_nn : (0 : ℝ) ≤ (j₂ : ℝ) := Nat.cast_nonneg j₂
        have hdiff_le : |(j₁ : ℝ) - (j₂ : ℝ)| ≤ (H : ℝ) :=
          abs_le.mpr ⟨by linarith only [hj₁_lt, hj₂_lt, hj₁_nn],
            by linarith only [hj₁_lt, hj₂_lt, hj₂_nn]⟩
        rw [div_le_div_iff₀ hG_pos_r (by norm_num)]
        have hGH : (G : ℝ) = 2 * (H : ℝ) := by dsimp [G]; push_cast; rfl
        linarith only [hdiff_le, hGH]
      have hy_lt1 : |y| < 1 := lt_of_le_of_lt hy_half (by norm_num)
      have hne_one : addExp y - 1 ≠ 0 := by
        intro h0
        have hy1 : addExp y = 1 := sub_eq_zero.mp h0
        have hall1 : ∀ s : ℕ, addExp ((s : ℝ) * y) = 1 := by
          intro s
          induction s with
          | zero => simp [addExp_zero]
          | succ m ih =>
            have hadd : ((m + 1 : ℕ) : ℝ) * y = (m : ℝ) * y + y := by push_cast; ring
            rw [hadd, addExp_add, ih, hy1, mul_one]
        let M_big : ℕ := Nat.ceil (1 / |y|) + 1
        have hbig := fejer_dirichlet_kernel_le hy_pos hy_lt1 M_big
        dsimp only at hbig
        have hmin_eq : min |y| (1 - |y|) = |y| := min_eq_left (by linarith only [hy_half])
        rw [hmin_eq] at hbig
        have hsum_big : (∑ s ∈ Finset.range M_big, addExp ((s : ℝ) * y)) = (M_big : ℂ) := by
          simp [hall1]
        rw [hsum_big, Complex.normSq_natCast] at hbig
        have hM_gt : 1 / |y| < (M_big : ℝ) := by
          dsimp [M_big]; push_cast; linarith [Nat.le_ceil (1 / |y|)]
        have hsq_gt : 1 / (4 * |y| ^ 2) < (1 / |y|) ^ 2 := by
          rw [div_pow, one_pow]
          exact div_lt_div_of_pos_left one_pos (sq_pos_of_pos hy_pos)
            (by nlinarith only [sq_pos_of_pos hy_pos])
        have hsq_M : (1 / |y|) ^ 2 < (M_big : ℝ) ^ 2 :=
          pow_lt_pow_left₀ hM_gt (by positivity) (by norm_num)
        linarith only [hbig, hsq_gt, hsq_M]
      have hprod0 := hgeom G
      rw [hGy, sub_self] at hprod0
      exact (mul_eq_zero.mp hprod0).resolve_left hne_one
  have hsum_diag :
      (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
        addExp ((((j₁ : ℝ) - (j₂ : ℝ))) * u) *
          (∑ s ∈ Finset.range G,
            addExp ((s : ℝ) * (-(((j₁ : ℝ) - (j₂ : ℝ)) / (G : ℝ)))))) =
      ((H : ℝ) : ℂ) * ((G : ℝ) : ℂ) := by
    have h1 : ∀ j₁ ∈ Finset.range H,
        (∑ j₂ ∈ Finset.range H,
          addExp ((((j₁ : ℝ) - (j₂ : ℝ))) * u) *
            (∑ s ∈ Finset.range G,
              addExp ((s : ℝ) * (-(((j₁ : ℝ) - (j₂ : ℝ)) / (G : ℝ)))))) =
        ((G : ℝ) : ℂ) := by
      intro j₁ hj₁
      rw [Finset.sum_congr rfl (fun j₂ hj₂ => by rw [hinner_s j₁ hj₁ j₂ hj₂])]
      rw [Finset.sum_eq_single j₁]
      · simp [addExp_zero]
      · intro j₂ _ hne; rw [if_neg hne.symm, mul_zero]
      · intro hnot; exact absurd hj₁ hnot
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; rfl
  rw [hsum_diag]
  have hH_ne_C : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG_ne_C : (G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp

/-- Window-independent Fourier weight `B_H(j₁, j₂) = 1` on `j₁ = j₂` and `1 / (2 |j₁ - j₂|)` off
the diagonal, satisfying `(1 / H) ∑_{j₁ < H} ∑_{j₂ < H} B_H(j₁, j₂) ≤ 2 + Real.log H` (`1 ≤ H`) and
bounding every discrete sub-arc Fourier coefficient `|(1 / (2 H)) ∑_{s ∈ Ico a₀ b} e(-(j₁ - j₂) s / (2 H))|`. -/
lemma fejer_subarc_fourier_weight_bounds {H : ℕ} (hH : 1 ≤ H) :
    let G := 2 * H
    let B_H : ℕ → ℕ → ℝ := fun j₁ j₂ =>
      if j₁ = j₂ then 1 else 1 / (2 * |(j₁ : ℝ) - (j₂ : ℝ)|)
    (∀ j₁ j₂ : ℕ, 0 ≤ B_H j₁ j₂) ∧
    ((1 / (H : ℝ)) * (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, B_H j₁ j₂) ≤
      2 + Real.log (H : ℝ)) ∧
    (∀ {a₀ b : ℕ}, a₀ ≤ b → b ≤ G →
      ∀ j₁ ∈ Finset.range H, ∀ j₂ ∈ Finset.range H,
        ‖((1 / (G : ℝ) : ℝ) : ℂ) *
          ∑ s ∈ Finset.Ico a₀ b,
            addExp (-((((j₁ : ℝ) - (j₂ : ℝ))) * ((s : ℝ) / (G : ℝ))))‖ ≤
        B_H j₁ j₂) := by
  let G := 2 * H
  let B_H : ℕ → ℕ → ℝ := fun j₁ j₂ =>
    if j₁ = j₂ then 1 else 1 / (2 * |(j₁ : ℝ) - (j₂ : ℝ)|)
  have hH_pos_r : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hG_pos : 0 < G := by dsimp [G]; omega
  have hG_pos_r : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG_pos
  have hB_nn : ∀ j₁ j₂ : ℕ, 0 ≤ B_H j₁ j₂ := by
    intro j₁ j₂; dsimp [B_H]; split_ifs <;> positivity
  -- Bound `(1 / H) ∑_{j₁ < H} ∑_{j₂ < H} B_H j₁ j₂ ≤ 2 + Real.log H`!
  have hrow_sum : ∀ j₁ ∈ Finset.range H,
      (∑ j₂ ∈ Finset.range H, B_H j₁ j₂) ≤ 1 + (1 + Real.log (H : ℝ)) := by
    intro j₁ hj₁
    have hj₁_lt : j₁ < H := Finset.mem_range.mp hj₁
    rw [← Finset.add_sum_erase (Finset.range H) _ hj₁]
    have hdiag : B_H j₁ j₁ = 1 := if_pos rfl
    rw [hdiag]
    refine add_le_add le_rfl ?_
    -- Split `(Finset.range H).erase j₁` into `j₂ < j₁` and `j₁ < j₂`, both mapping injectively to `d ∈ Icc 1 H`!
    let dist_j : ℕ → ℕ := fun j₂ => if j₁ ≤ j₂ then j₂ - j₁ else j₁ - j₂
    have hpt_off : ∀ j₂ ∈ (Finset.range H).erase j₁,
        B_H j₁ j₂ = (1 / 2 : ℝ) * ((1 : ℝ) / (dist_j j₂ : ℝ)) := by
      intro j₂ hj₂
      have hne : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂).1
      dsimp [B_H, dist_j]
      rw [if_neg hne.symm]
      by_cases hle : j₁ ≤ j₂
      · rw [if_pos hle, Nat.cast_sub hle]
        have hge : (0 : ℝ) ≤ (j₂ : ℝ) - (j₁ : ℝ) := sub_nonneg.mpr (by exact_mod_cast hle)
        rw [abs_sub_comm, abs_of_nonneg hge, ← one_div_mul_one_div]
      · have hle' : j₂ ≤ j₁ := le_of_not_ge hle
        rw [if_neg hle, Nat.cast_sub hle']
        have hge : (0 : ℝ) ≤ (j₁ : ℝ) - (j₂ : ℝ) := sub_nonneg.mpr (by exact_mod_cast hle')
        rw [abs_of_nonneg hge, ← one_div_mul_one_div]
    rw [Finset.sum_congr rfl hpt_off, ← Finset.mul_sum]
    have hgroup2 :
        (∑ j₂ ∈ (Finset.range H).erase j₁, (1 : ℝ) / (dist_j j₂ : ℝ)) ≤
          2 * (∑ d ∈ Finset.Icc 1 H, (1 : ℝ) / (d : ℝ)) := by
      have hmaps_d : ∀ j₂ ∈ (Finset.range H).erase j₁, dist_j j₂ ∈ Finset.Icc 1 H := by
        intro j₂ hj₂
        rcases Finset.mem_erase.mp hj₂ with ⟨hne, hr⟩
        have hj₂_lt : j₂ < H := Finset.mem_range.mp hr
        dsimp [dist_j]; split_ifs <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_d, Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ => ?_
      have hcongr :
          (∑ j₂ ∈ ((Finset.range H).erase j₁).filter (fun j₂ => dist_j j₂ = d),
            (1 : ℝ) / (dist_j j₂ : ℝ)) =
          ((((Finset.range H).erase j₁).filter (fun j₂ => dist_j j₂ = d)).card : ℝ) *
            ((1 : ℝ) / (d : ℝ)) := by
        rw [Finset.sum_congr rfl (fun j₂ hj₂ => by rw [(Finset.mem_filter.mp hj₂).2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      have hcard2 : (((Finset.range H).erase j₁).filter (fun j₂ => dist_j j₂ = d)).card ≤ 2 := by
        have hinj2 : Set.InjOn (fun j₂ : ℕ => if j₁ ≤ j₂ then (0 : Fin 2) else 1)
            ((((Finset.range H).erase j₁).filter (fun j₂ => dist_j j₂ = d) : Finset ℕ) : Set ℕ) := by
          intro a ha b hb hbit
          dsimp only at hbit
          have had : dist_j a = d := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          have hbd : dist_j b = d := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          have ha_ne : a ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).1
          have hb_ne : b ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).1
          dsimp [dist_j] at had hbd
          by_cases h1 : j₁ ≤ a <;> by_cases h2 : j₁ ≤ b
          · rw [if_pos h1] at had; rw [if_pos h2] at hbd; omega
          · rw [if_pos h1, if_neg h2] at hbit; exact absurd hbit (by decide)
          · rw [if_neg h1, if_pos h2] at hbit; exact absurd hbit (by decide)
          · rw [if_neg h1] at had; rw [if_neg h2] at hbd; omega
        have hc := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 2)))
          (fun j₂ : ℕ => if j₁ ≤ j₂ then (0 : Fin 2) else 1)
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj2
        simpa using hc
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (by positivity)
    calc (1 / 2 : ℝ) * (∑ j₂ ∈ (Finset.range H).erase j₁, (1 : ℝ) / (dist_j j₂ : ℝ))
        ≤ (1 / 2 : ℝ) * (2 * (∑ d ∈ Finset.Icc 1 H, (1 : ℝ) / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hgroup2 (by norm_num)
      _ = ∑ d ∈ Finset.Icc 1 H, (1 : ℝ) / (d : ℝ) := by ring
      _ ≤ 1 + Real.log (H : ℝ) := harmonic_Icc_le_one_add_log hH
  have htot_B :
      (1 / (H : ℝ)) * (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, B_H j₁ j₂) ≤
        2 + Real.log (H : ℝ) := by
    calc (1 / (H : ℝ)) * (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, B_H j₁ j₂)
        ≤ (1 / (H : ℝ)) * (∑ _j₁ ∈ Finset.range H, (1 + (1 + Real.log (H : ℝ)))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrow_sum) (by positivity)
      _ = (1 / (H : ℝ)) * ((H : ℝ) * (2 + Real.log (H : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ = 2 + Real.log (H : ℝ) := by
          have hH_ne : (H : ℝ) ≠ 0 := ne_of_gt hH_pos_r
          field_simp
  refine ⟨hB_nn, htot_B, fun {a₀ b} hab hbG j₁ hj₁ j₂ hj₂ => ?_⟩
  -- Bound the sub-arc exponential sum over `s ∈ Finset.Ico a₀ b`!
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  by_cases heq : j₁ = j₂
  · subst heq
    dsimp [B_H]; rw [if_pos rfl]
    have hnorm_sum :
        ‖∑ s ∈ Finset.Ico a₀ b,
          addExp (-((((j₁ : ℝ) - (j₁ : ℝ))) * ((s : ℝ) / (G : ℝ))))‖ =
        ((b - a₀ : ℕ) : ℝ) := by
      simp [addExp_zero, Nat.card_Ico]
    rw [hnorm_sum]
    have hle_G : ((b - a₀ : ℕ) : ℝ) ≤ (G : ℝ) := by exact_mod_cast (by omega : b - a₀ ≤ G)
    calc (1 / (G : ℝ)) * ((b - a₀ : ℕ) : ℝ)
        ≤ (1 / (G : ℝ)) * (G : ℝ) := mul_le_mul_of_nonneg_left hle_G (by positivity)
      _ = 1 := one_div_mul_cancel (ne_of_gt hG_pos_r)
  · dsimp [B_H]; rw [if_neg heq]
    let L := b - a₀
    let y : ℝ := -(((j₁ : ℝ) - (j₂ : ℝ)) / (G : ℝ))
    -- Shift `Finset.Ico a₀ b = (Finset.range L).image (fun m => a₀ + m)`!
    have hshift :
        (∑ s ∈ Finset.Ico a₀ b,
          addExp (-((((j₁ : ℝ) - (j₂ : ℝ))) * ((s : ℝ) / (G : ℝ))))) =
        addExp ((a₀ : ℝ) * y) * (∑ m ∈ Finset.range L, addExp ((m : ℝ) * y)) := by
      have himg : Finset.Ico a₀ b = (Finset.range L).image (fun m => a₀ + m) := by
        ext s
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨hlo, hhi⟩; exact ⟨s - a₀, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩; exact ⟨by omega, by omega⟩
      rw [himg, Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← addExp_add]; congr 1; dsimp [y]; push_cast; ring
    have hdiff_pos : 0 < |(j₁ : ℝ) - (j₂ : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast heq))
    have hy_abs : |y| = |(j₁ : ℝ) - (j₂ : ℝ)| / (G : ℝ) := by
      dsimp [y]; rw [abs_neg, abs_div, abs_of_pos hG_pos_r]
    have hy_pos : 0 < |y| := by rw [hy_abs]; exact div_pos hdiff_pos hG_pos_r
    have hy_half : |y| ≤ 1 / 2 := by
      rw [hy_abs, div_le_div_iff₀ hG_pos_r (by norm_num)]
      have hj₁_lt : (j₁ : ℝ) < (H : ℝ) := by exact_mod_cast Finset.mem_range.mp hj₁
      have hj₂_lt : (j₂ : ℝ) < (H : ℝ) := by exact_mod_cast Finset.mem_range.mp hj₂
      have hj₁_nn : (0 : ℝ) ≤ (j₁ : ℝ) := Nat.cast_nonneg j₁
      have hj₂_nn : (0 : ℝ) ≤ (j₂ : ℝ) := Nat.cast_nonneg j₂
      have hle_H : |(j₁ : ℝ) - (j₂ : ℝ)| ≤ (H : ℝ) :=
        abs_le.mpr ⟨by linarith only [hj₁_lt, hj₂_lt, hj₁_nn],
          by linarith only [hj₁_lt, hj₂_lt, hj₂_nn]⟩
      have hGH : (G : ℝ) = 2 * (H : ℝ) := by dsimp [G]; push_cast; rfl
      linarith only [hle_H, hGH]
    have hy_lt1 : |y| < 1 := lt_of_le_of_lt hy_half (by norm_num)
    have hmin_y : min |y| (1 - |y|) = |y| := min_eq_left (by linarith only [hy_half])
    have hns_le :
        Complex.normSq (∑ s ∈ Finset.Ico a₀ b,
          addExp (-((((j₁ : ℝ) - (j₂ : ℝ))) * ((s : ℝ) / (G : ℝ))))) ≤
        ((G : ℝ) / (2 * |(j₁ : ℝ) - (j₂ : ℝ)|)) ^ 2 := by
      rw [hshift, map_mul, addExp_normSq, one_mul]
      have hf := fejer_dirichlet_kernel_le hy_pos hy_lt1 L
      dsimp only at hf
      rw [hmin_y, hy_abs] at hf
      have heq_rhs : 1 / (4 * (|(j₁ : ℝ) - (j₂ : ℝ)| / (G : ℝ)) ^ 2) =
          ((G : ℝ) / (2 * |(j₁ : ℝ) - (j₂ : ℝ)|)) ^ 2 := by
        have hG_ne : (G : ℝ) ≠ 0 := ne_of_gt hG_pos_r
        have hd_ne : |(j₁ : ℝ) - (j₂ : ℝ)| ≠ 0 := ne_of_gt hdiff_pos
        field_simp; ring
      rwa [heq_rhs] at hf
    have hnorm_le :
        ‖∑ s ∈ Finset.Ico a₀ b,
          addExp (-((((j₁ : ℝ) - (j₂ : ℝ))) * ((s : ℝ) / (G : ℝ))))‖ ≤
        (G : ℝ) / (2 * |(j₁ : ℝ) - (j₂ : ℝ)|) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Real.sqrt_sq (by positivity : 0 ≤ (G : ℝ) / (2 * |(j₁ : ℝ) - (j₂ : ℝ)|))]
      exact Real.sqrt_le_sqrt hns_le
    calc (1 / (G : ℝ)) *
          ‖∑ s ∈ Finset.Ico a₀ b,
            addExp (-((((j₁ : ℝ) - (j₂ : ℝ))) * ((s : ℝ) / (G : ℝ))))‖
        ≤ (1 / (G : ℝ)) * ((G : ℝ) / (2 * |(j₁ : ℝ) - (j₂ : ℝ)|)) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = 1 / (2 * |(j₁ : ℝ) - (j₂ : ℝ)|) := by
          have hG_ne : (G : ℝ) ≠ 0 := ne_of_gt hG_pos_r
          field_simp

set_option maxHeartbeats 800000 in
/-- **Unconditional Hyperbolic Bilinear Large-Sieve Convolution Inequality**
(discharging `LargeSieve_convolution` from `amellendijk/lean-bombieri-vinogradov` `BV/Flat/LambdaFlat.lean`
100% unconditionally via zero-integral discrete Fejér separation + `mellendijk_large_sieve_unconditional`):
for every `2 ≤ X`, `1 ≤ M_0 ≤ X`, `1 ≤ N_0 ≤ X`, `1 ≤ Q' ≤ (X : ℝ)`, and `f g : ℕ → ℂ`,
`∑_{1 ≤ d ≤ ⌊Q'⌋} ∑_{ξ prim mod d} (d / φ(d)) * max_{1 ≤ K ≤ X} ‖∑_{m ≤ M_0, k ≤ N_0, m k ≤ K} f(m) g(k) ξ(m k)‖ ≤
  120 * (1 + Real.log X) * √((M_0 + Q'^2) * (N_0 + Q'^2)) * ‖f‖₂ * ‖g‖₂`. -/
theorem large_sieve_hyperbolic_bilinear_unconditional
    {X M_0 N_0 : ℕ} {Q' : ℝ}
    (hX : 2 ≤ X) (hM0_pos : 1 ≤ M_0) (hM0_le : M_0 ≤ X)
    (hN0_pos : 1 ≤ N_0) (hN0_le : N_0 ≤ X)
    (hQ'_ge1 : 1 ≤ Q') (hQ'_le : Q' ≤ (X : ℝ))
    (f g : ℕ → ℂ) :
    (∑ d ∈ Finset.Ioc 0 (Nat.floor Q'),
      ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
          DirichletCharacter.IsPrimitive,
        ((d : ℝ) / (Nat.totient d : ℝ)) *
          ((Finset.Icc 1 X).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun K =>
            ‖∑ m ∈ Finset.Icc 1 M_0,
              ∑ k ∈ (Finset.Icc 1 N_0).filter (fun k => m * k ≤ K),
                f m * g k * ξ ((m * k : ℕ) : ZMod d)‖)) ≤
    120 * (1 + Real.log (X : ℝ)) *
      Real.sqrt (((M_0 : ℝ) + Q' ^ 2) * ((N_0 : ℝ) + Q' ^ 2)) *
      Real.sqrt (∑ m ∈ Finset.Icc 1 M_0, ‖f m‖ ^ 2) *
      Real.sqrt (∑ k ∈ Finset.Icc 1 N_0, ‖g k‖ ^ 2) := by
  have hX_pos_r : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge2_r : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith only [hX_ge2_r])
  let L_X : ℝ := 1 + Real.log (X : ℝ)
  have hLX_ge1 : 1 ≤ L_X := by dsimp [L_X]; linarith only [hlogX_pos]
  have hLX_pos : 0 < L_X := lt_of_lt_of_le zero_lt_one hLX_ge1
  have hLX_le_X : L_X ≤ (X : ℝ) := by
    dsimp [L_X]; linarith [Real.log_le_sub_one_of_pos hX_pos_r]
  -- Discrete Fejér parameters: `P = 8 * L_X`, `H = 32 * X ^ 8`, `G = 2 * H`
  let P : ℝ := 8 * L_X
  have hP_pos : 0 < P := by dsimp [P]; positivity
  let H : ℕ := 32 * X ^ 8
  have hH_pos : 1 ≤ H := by
    dsimp [H]; have : 1 ≤ X ^ 8 := Nat.one_le_pow 8 X (by omega); omega
  let G : ℕ := 2 * H
  have hG_pos : 1 ≤ G := by dsimp [G]; omega
  have hG_pos_r : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG_pos
  -- Normalized log coordinates `θ₁ m = 1 / 8 + ln m / P` and `θ₂ k = 1 / 8 + ln k / P`
  let θ₁ : ℕ → ℝ := fun m => (1 / 8 : ℝ) + Real.log (m : ℝ) / P
  let θ₂ : ℕ → ℝ := fun k => (1 / 8 : ℝ) + Real.log (k : ℝ) / P
  -- For `1 ≤ m ≤ M_0 ≤ X` and `1 ≤ k ≤ N_0 ≤ X`, `θ₁ m + θ₂ k = 1 / 4 + ln(m * k) / P ∈ [1 / 4, 1 / 2]`!
  have hu_bounds : ∀ {m k : ℕ}, 1 ≤ m → m ≤ X → 1 ≤ k → k ≤ X →
      θ₁ m + θ₂ k = (1 / 4 : ℝ) + Real.log ((m * k : ℕ) : ℝ) / P ∧
      (1 / 4 : ℝ) ≤ θ₁ m + θ₂ k ∧ θ₁ m + θ₂ k ≤ 1 / 2 := by
    intro m k hm1 hmX hk1 hkX
    have heq : θ₁ m + θ₂ k = (1 / 4 : ℝ) + Real.log ((m * k : ℕ) : ℝ) / P := by
      dsimp [θ₁, θ₂]
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
      ring
    have hmk1 : 1 ≤ m * k := Nat.mul_pos hm1 hk1
    have hlog_nn : 0 ≤ Real.log ((m * k : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hmk1)
    have hlog_le : Real.log ((m * k : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hmk_le : ((m * k : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by
        rw [Nat.cast_mul, sq]
        exact mul_le_mul (by exact_mod_cast hmX) (by exact_mod_cast hkX) (Nat.cast_nonneg _) (le_of_lt hX_pos_r)
      calc Real.log ((m * k : ℕ) : ℝ) ≤ Real.log ((X : ℝ) ^ 2) :=
            Real.log_le_log (Nat.cast_pos.mpr hmk1) hmk_le
        _ = 2 * Real.log (X : ℝ) := by rw [Real.log_pow]; norm_num
    have hdiv_le : Real.log ((m * k : ℕ) : ℝ) / P ≤ 1 / 4 := by
      rw [div_le_iff₀ hP_pos]
      dsimp [P, L_X]; linarith only [hlog_le, hlogX_pos]
    exact ⟨heq, by rw [heq]; linarith only [div_nonneg hlog_nn (le_of_lt hP_pos)],
      by rw [heq]; linarith only [hdiv_le]⟩
  -- Grid cutoff `a₀ = ⌊G / 8⌋₊` and `bOf K = ⌊t_K * G⌋₊` where `t_K = 1 / 4 + (ln K + 1 / (4 X)) / P`
  let a₀ : ℕ := Nat.floor ((1 / 8 : ℝ) * (G : ℝ))
  let tOf : ℕ → ℝ := fun K => (1 / 4 : ℝ) + (Real.log (K : ℝ) + 1 / (4 * (X : ℝ))) / P
  let bOf : ℕ → ℕ := fun K => Nat.floor (tOf K * (G : ℝ))
  let Δ : ℝ := 1 / (8 * (X : ℝ) * P)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  -- Verify `1 / G ≤ Δ / 2` (since `G = 64 * X^8 ≥ 16 * X * P = 128 * X * L_X` for `X ≥ 2`)!
  have hinvG_le : 1 / (G : ℝ) ≤ Δ / 2 := by
    dsimp [Δ]
    rw [div_div, one_div_le_one_div hG_pos_r (by positivity)]
    have hX6_ge64 : (64 : ℝ) ≤ (X : ℝ) ^ 6 := by
      calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
        _ ≤ (X : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hX_ge2_r 6
    have hG_cast : (G : ℝ) = 64 * (X : ℝ) ^ 6 * (X : ℝ) ^ 2 := by
      dsimp [G, H]; push_cast; ring
    have hXP : 8 * (X : ℝ) * P * 2 = 128 * (X : ℝ) * L_X := by dsimp [P]; ring
    rw [hXP, hG_cast]
    calc 128 * (X : ℝ) * L_X ≤ 128 * (X : ℝ) * (X : ℝ) :=
          mul_le_mul_of_nonneg_left hLX_le_X (by positivity)
      _ = 128 * (X : ℝ) ^ 2 := by ring
      _ ≤ (64 * 64) * (X : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ ≤ (64 * (X : ℝ) ^ 6) * (X : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX6_ge64 (by norm_num)) (sq_nonneg _)
  -- Verify `a₀ ≤ bOf K` and `bOf K ≤ G` for every `1 ≤ K ≤ X`!
  have hab_bounds : ∀ K ∈ Finset.Icc 1 X, a₀ ≤ bOf K ∧ bOf K ≤ G := by
    intro K hK
    rcases Finset.mem_Icc.mp hK with ⟨hK1, hKX⟩
    have ht_lo : (1 / 8 : ℝ) ≤ tOf K := by
      dsimp [tOf]
      have : 0 ≤ (Real.log (K : ℝ) + 1 / (4 * (X : ℝ))) / P :=
        div_nonneg (add_nonneg (Real.log_nonneg (by exact_mod_cast hK1)) (by positivity))
          (le_of_lt hP_pos)
      linarith only [this]
    have ht_hi : tOf K ≤ 1 := by
      dsimp [tOf]
      have hnum : Real.log (K : ℝ) + 1 / (4 * (X : ℝ)) ≤ L_X := by
        have h1 : Real.log (K : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr hK1) (by exact_mod_cast hKX)
        have h2 : 1 / (4 * (X : ℝ)) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith only [hX_ge2_r])
        dsimp [L_X]; linarith only [h1, h2]
      have hdiv : (Real.log (K : ℝ) + 1 / (4 * (X : ℝ))) / P ≤ 1 / 8 := by
        rw [div_le_iff₀ hP_pos]; dsimp [P]; linarith only [hnum]
      linarith only [hdiv]
    exact ⟨Nat.floor_mono (mul_le_mul_of_nonneg_right ht_lo (le_of_lt hG_pos_r)),
      by simpa only [one_mul, Nat.floor_natCast] using
        Nat.floor_mono (mul_le_mul_of_nonneg_right ht_hi (le_of_lt hG_pos_r))⟩
  -- Pointwise Fejér window approximation `|W_K(θ₁ m + θ₂ k) - 1_{m k ≤ K}| ≤ 32 / X^4`!
  rcases fejerKernel_grid_properties hH_pos with ⟨hfK_nn, hfK_tail, hfK_C, hfK_avg1⟩
  let W_K : ℕ → ℝ → ℝ := fun K u =>
    (1 / (G : ℝ)) * ∑ s ∈ Finset.Ico a₀ (bOf K), fejerKernel H (u - (s : ℝ) / (G : ℝ))
  have htail_val_le : 1 / (4 * (H : ℝ) * Δ ^ 2) ≤ 32 / (X : ℝ) ^ 4 := by
    have heq1 : 1 / (4 * (H : ℝ) * Δ ^ 2) = 32 * L_X ^ 2 / (X : ℝ) ^ 6 := by
      dsimp [H, Δ, P]
      have hX_ne : (X : ℝ) ≠ 0 := ne_of_gt hX_pos_r
      have hL_ne : L_X ≠ 0 := ne_of_gt hLX_pos
      push_cast; field_simp; ring
    rw [heq1]
    rw [div_le_div_iff₀ (pow_pos hX_pos_r 6) (pow_pos hX_pos_r 4)]
    have hL2 : L_X ^ 2 ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hLX_pos) hLX_le_X 2
    calc 32 * L_X ^ 2 * (X : ℝ) ^ 4
        ≤ 32 * (X : ℝ) ^ 2 * (X : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (by norm_num)) (by positivity)
      _ = 32 * (X : ℝ) ^ 6 := by ring
  have hW_approx : ∀ K ∈ Finset.Icc 1 X, ∀ m ∈ Finset.Icc 1 M_0, ∀ k ∈ Finset.Icc 1 N_0,
      |W_K K (θ₁ m + θ₂ k) - (if m * k ≤ K then (1 : ℝ) else 0)| ≤ 32 / (X : ℝ) ^ 4 := by
    intro K hK m hm k hk
    rcases Finset.mem_Icc.mp hK with ⟨hK1, hKX⟩
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmM⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hmX : m ≤ X := le_trans hmM hM0_le
    have hkX : k ≤ X := le_trans hkN hN0_le
    rcases hu_bounds hm1 hmX hk1 hkX with ⟨hu_eq, hu_lo, hu_hi⟩
    rcases hab_bounds K hK with ⟨hab_K, hbG_K⟩
    let u := θ₁ m + θ₂ k
    -- Endpoints `a₀ / G ∈ [1/8 - 1/G, 1/8]` and `bOf K / G ∈ [tOf K - 1/G, tOf K]`
    have ha₀_div_hi : (a₀ : ℝ) / (G : ℝ) ≤ 1 / 8 :=
      (div_le_iff₀ hG_pos_r).mpr (Nat.floor_le (by positivity))
    have htb_nn : 0 ≤ tOf K * (G : ℝ) := by
      dsimp [tOf]
      have : 0 ≤ (Real.log (K : ℝ) + 1 / (4 * (X : ℝ))) / P :=
        div_nonneg (add_nonneg (Real.log_nonneg (by exact_mod_cast hK1)) (by positivity))
          (le_of_lt hP_pos)
      exact mul_nonneg (by linarith only [this]) (le_of_lt hG_pos_r)
    have hb_div_hi : (bOf K : ℝ) / (G : ℝ) ≤ tOf K :=
      (div_le_iff₀ hG_pos_r).mpr (Nat.floor_le htb_nn)
    have hb_div_lo : tOf K - 1 / (G : ℝ) ≤ (bOf K : ℝ) / (G : ℝ) := by
      rw [le_div_iff₀ hG_pos_r, sub_mul, one_div_mul_cancel (ne_of_gt hG_pos_r)]
      exact le_of_lt (Nat.sub_one_lt_floor _)
    have hΔ_le_eighth : Δ ≤ 1 / 8 := by
      dsimp [Δ, P]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hX_ge2_r, hLX_ge1]
    by_cases hmk : m * k ≤ K
    · -- `m * k ≤ K`: `1 - W_K = (1 / G) ∑_{s ∈ range G \ Ico a₀ (bOf K)} fejerKernel H (u - s / G)`!
      rw [if_pos hmk]
      have hsub_ico : Finset.Ico a₀ (bOf K) ⊆ Finset.range G := fun s hs =>
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 hbG_K)
      have hcomp_eq : 1 - W_K K u =
          (1 / (G : ℝ)) * ∑ s ∈ Finset.range G \ Finset.Ico a₀ (bOf K),
            fejerKernel H (u - (s : ℝ) / (G : ℝ)) := by
        have h1 := hfK_avg1 u
        change (1 / (G : ℝ)) *
          (∑ s ∈ Finset.range G, fejerKernel H (u - (s : ℝ) / (G : ℝ))) = 1 at h1
        conv_lhs => rw [← h1]
        dsimp [W_K]
        rw [← mul_sub, ← Finset.sum_sdiff hsub_ico, add_sub_cancel_right]
      have hdiff_nn : 0 ≤ 1 - W_K K u := by
        rw [hcomp_eq]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => hfK_nn _)
      rw [abs_sub_comm, abs_of_nonneg hdiff_nn, hcomp_eq]
      -- Every `s ∈ range G \ Ico a₀ (bOf K)` has `s < a₀` (`u - s / G ≥ 1/8 ≥ Δ`) or `bOf K ≤ s < G` (`s / G - u ≥ Δ`)!
      have hu_le_tK : u ≤ tOf K - 2 * Δ := by
        change θ₁ m + θ₂ k ≤ tOf K - 2 * Δ
        rw [hu_eq]
        dsimp [tOf, Δ]
        have hlog_le_K : Real.log ((m * k : ℕ) : ℝ) ≤ Real.log (K : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hm1 hk1)) (by exact_mod_cast hmk)
        have h1 : (Real.log (K : ℝ) + 1 / (4 * (X : ℝ))) / P - 2 * (1 / (8 * (X : ℝ) * P)) =
            Real.log (K : ℝ) / P := by
          have hX_ne : (X : ℝ) ≠ 0 := ne_of_gt hX_pos_r
          have hP_ne : P ≠ 0 := ne_of_gt hP_pos
          field_simp; ring
        have h2 : Real.log ((m * k : ℕ) : ℝ) / P ≤ Real.log (K : ℝ) / P :=
          div_le_div_of_nonneg_right hlog_le_K (le_of_lt hP_pos)
        linarith only [h1, h2]
      have hpt_out : ∀ s ∈ Finset.range G \ Finset.Ico a₀ (bOf K),
          fejerKernel H (u - (s : ℝ) / (G : ℝ)) ≤ 32 / (X : ℝ) ^ 4 := by
        intro s hs
        rcases Finset.mem_sdiff.mp hs with ⟨hs_r, hs_not⟩
        have hs_lt_G : (s : ℝ) / (G : ℝ) ≤ 1 :=
          (div_le_one hG_pos_r).mpr (by exact_mod_cast le_of_lt (Finset.mem_range.mp hs_r))
        have hs_nn : 0 ≤ (s : ℝ) / (G : ℝ) := by positivity
        have hgap : Δ ≤ |u - (s : ℝ) / (G : ℝ)| ∧ |u - (s : ℝ) / (G : ℝ)| ≤ 1 - Δ := by
          by_cases hsa : s < a₀
          · have hs_le_a : (s : ℝ) / (G : ℝ) ≤ (a₀ : ℝ) / (G : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast le_of_lt hsa) (le_of_lt hG_pos_r)
            have h1 : (1 / 8 : ℝ) ≤ u - (s : ℝ) / (G : ℝ) := by
              linarith only [hu_lo, hs_le_a, ha₀_div_hi]
            have h2 : u - (s : ℝ) / (G : ℝ) ≤ 1 / 2 := by linarith only [hu_hi, hs_nn]
            rw [abs_of_nonneg (by linarith only [h1])]
            exact ⟨le_trans hΔ_le_eighth h1, by linarith only [h2, hΔ_le_eighth]⟩
          · have hsb : bOf K ≤ s := by
              by_contra hlt; exact hs_not (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            have hb_le_s : (bOf K : ℝ) / (G : ℝ) ≤ (s : ℝ) / (G : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hsb) (le_of_lt hG_pos_r)
            have h1 : Δ ≤ (s : ℝ) / (G : ℝ) - u := by
              linarith only [hu_le_tK, hb_div_lo, hb_le_s, hinvG_le, hΔ_pos]
            have h2 : (s : ℝ) / (G : ℝ) - u ≤ 3 / 4 := by linarith only [hs_lt_G, hu_lo]
            rw [abs_sub_comm, abs_of_nonneg (by linarith only [h1, hΔ_pos])]
            exact ⟨h1, by linarith only [h2, hΔ_le_eighth]⟩
        have hv_pos : 0 < |u - (s : ℝ) / (G : ℝ)| := lt_of_lt_of_le hΔ_pos hgap.1
        have hv_lt1 : |u - (s : ℝ) / (G : ℝ)| < 1 := lt_of_le_of_lt hgap.2 (by linarith only [hΔ_pos])
        have hmin_ge : Δ ≤ min |u - (s : ℝ) / (G : ℝ)| (1 - |u - (s : ℝ) / (G : ℝ)|) :=
          le_min hgap.1 (by linarith only [hgap.2])
        calc fejerKernel H (u - (s : ℝ) / (G : ℝ))
            ≤ 1 / (4 * (H : ℝ) * (min |u - (s : ℝ) / (G : ℝ)| (1 - |u - (s : ℝ) / (G : ℝ)|)) ^ 2) :=
              hfK_tail hv_pos hv_lt1
          _ ≤ 1 / (4 * (H : ℝ) * Δ ^ 2) :=
              one_div_le_one_div_of_le (by positivity)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hΔ_pos) hmin_ge 2) (by positivity))
          _ ≤ 32 / (X : ℝ) ^ 4 := htail_val_le
      calc (1 / (G : ℝ)) * ∑ s ∈ Finset.range G \ Finset.Ico a₀ (bOf K),
            fejerKernel H (u - (s : ℝ) / (G : ℝ))
          ≤ (1 / (G : ℝ)) * ∑ _s ∈ Finset.range G, (32 / (X : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left
              (le_trans (Finset.sum_le_sum hpt_out)
                (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)))
              (by positivity)
        _ = 32 / (X : ℝ) ^ 4 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hG_ne : (G : ℝ) ≠ 0 := ne_of_gt hG_pos_r
            field_simp
    · -- `K < m * k`: `W_K ≥ 0`, and every `s ∈ Ico a₀ (bOf K)` has `s / G ≤ tOf K ≤ u - 2 * Δ`!
      rw [if_neg hmk, sub_zero]
      have hW_nn : 0 ≤ W_K K u :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => hfK_nn _)
      rw [abs_of_nonneg hW_nn]
      -- Show `Real.log (K + 1) - Real.log K ≥ 1 / (2 * X)`!
      have hlog_step : 1 / (2 * (X : ℝ)) ≤ Real.log ((K + 1 : ℕ) : ℝ) - Real.log (K : ℝ) := by
        have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
        have hK1_pos_r : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
        have h1 := Real.log_le_sub_one_of_pos (div_pos hK_pos_r hK1_pos_r)
        rw [Real.log_div (ne_of_gt hK_pos_r) (ne_of_gt hK1_pos_r)] at h1
        have h2 : (K : ℝ) / ((K + 1 : ℕ) : ℝ) - 1 = -(1 / ((K + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        rw [h2] at h1
        have hK1_le_2X : ((K + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
          have : K + 1 ≤ 2 * X := by omega
          exact_mod_cast this
        have hinv : 1 / (2 * (X : ℝ)) ≤ 1 / ((K + 1 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le hK1_pos_r hK1_le_2X
        linarith only [h1, hinv]
      have hu_ge_tK : tOf K + 2 * Δ ≤ u := by
        change tOf K + 2 * Δ ≤ θ₁ m + θ₂ k
        rw [hu_eq]
        dsimp [tOf, Δ]
        have hK1_le_mk : K + 1 ≤ m * k := by omega
        have hlog_ge : Real.log (K : ℝ) + 1 / (2 * (X : ℝ)) ≤ Real.log ((m * k : ℕ) : ℝ) := by
          have hl := Real.log_le_log (by positivity : (0 : ℝ) < ((K + 1 : ℕ) : ℝ))
            (by exact_mod_cast hK1_le_mk : ((K + 1 : ℕ) : ℝ) ≤ ((m * k : ℕ) : ℝ))
          linarith only [hlog_step, hl]
        have h1 : (Real.log (K : ℝ) + 1 / (4 * (X : ℝ))) / P + 2 * (1 / (8 * (X : ℝ) * P)) =
            (Real.log (K : ℝ) + 1 / (2 * (X : ℝ))) / P := by
          have hX_ne : (X : ℝ) ≠ 0 := ne_of_gt hX_pos_r
          have hP_ne : P ≠ 0 := ne_of_gt hP_pos
          field_simp; ring
        have h2 : (Real.log (K : ℝ) + 1 / (2 * (X : ℝ))) / P ≤ Real.log ((m * k : ℕ) : ℝ) / P :=
          div_le_div_of_nonneg_right hlog_ge (le_of_lt hP_pos)
        linarith only [h1, h2]
      have hpt_in : ∀ s ∈ Finset.Ico a₀ (bOf K),
          fejerKernel H (u - (s : ℝ) / (G : ℝ)) ≤ 32 / (X : ℝ) ^ 4 := by
        intro s hs
        have hs_lt_b : s < bOf K := (Finset.mem_Ico.mp hs).2
        have hs_le_b : (s : ℝ) / (G : ℝ) ≤ (bOf K : ℝ) / (G : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast le_of_lt hs_lt_b) (le_of_lt hG_pos_r)
        have hs_nn : 0 ≤ (s : ℝ) / (G : ℝ) := by positivity
        have h1 : 2 * Δ ≤ u - (s : ℝ) / (G : ℝ) := by
          linarith only [hu_ge_tK, hb_div_hi, hs_le_b]
        have h2 : u - (s : ℝ) / (G : ℝ) ≤ 1 / 2 := by linarith only [hu_hi, hs_nn]
        have hv_abs : |u - (s : ℝ) / (G : ℝ)| = u - (s : ℝ) / (G : ℝ) :=
          abs_of_nonneg (by linarith only [h1, hΔ_pos])
        have hv_pos : 0 < |u - (s : ℝ) / (G : ℝ)| := by rw [hv_abs]; linarith only [h1, hΔ_pos]
        have hv_lt1 : |u - (s : ℝ) / (G : ℝ)| < 1 := by rw [hv_abs]; linarith only [h2]
        have hmin_ge : Δ ≤ min |u - (s : ℝ) / (G : ℝ)| (1 - |u - (s : ℝ) / (G : ℝ)|) := by
          rw [hv_abs]; exact le_min (by linarith only [h1, hΔ_pos]) (by linarith only [h2, hΔ_le_eighth])
        calc fejerKernel H (u - (s : ℝ) / (G : ℝ))
            ≤ 1 / (4 * (H : ℝ) * (min |u - (s : ℝ) / (G : ℝ)| (1 - |u - (s : ℝ) / (G : ℝ)|)) ^ 2) :=
              hfK_tail hv_pos hv_lt1
          _ ≤ 1 / (4 * (H : ℝ) * Δ ^ 2) :=
              one_div_le_one_div_of_le (by positivity)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hΔ_pos) hmin_ge 2) (by positivity))
          _ ≤ 32 / (X : ℝ) ^ 4 := htail_val_le
      have hsub_ico : Finset.Ico a₀ (bOf K) ⊆ Finset.range G := fun s hs =>
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 hbG_K)
      calc W_K K u
          ≤ (1 / (G : ℝ)) * ∑ _s ∈ Finset.range G, (32 / (X : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left
              (le_trans (Finset.sum_le_sum hpt_in)
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_ico (fun _ _ _ => by positivity)))
              (by positivity)
        _ = 32 / (X : ℝ) ^ 4 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hG_ne : (G : ℝ) ≠ 0 := ne_of_gt hG_pos_r
            field_simp
  -- Uniform `K`-independent separation bound for ANY character `ξ : DirichletCharacter ℂ d`!
  rcases fejer_subarc_fourier_weight_bounds hH_pos with ⟨hBH_nn, hBH_sum, hBH_coeff⟩
  let B_H : ℕ → ℕ → ℝ := fun j₁ j₂ =>
    if j₁ = j₂ then 1 else 1 / (2 * |(j₁ : ℝ) - (j₂ : ℝ)|)
  let Sf : (ℕ × ℕ) → ∀ {d : ℕ}, DirichletCharacter ℂ d → ℂ := fun p {d} ξ =>
    ∑ m ∈ Finset.Icc 1 M_0,
      (f m * addExp ((((p.1 : ℝ) - (p.2 : ℝ))) * θ₁ m)) * ξ (m : ZMod d)
  let Sg : (ℕ × ℕ) → ∀ {d : ℕ}, DirichletCharacter ℂ d → ℂ := fun p {d} ξ =>
    ∑ k ∈ Finset.Icc 1 N_0,
      (g k * addExp ((((p.1 : ℝ) - (p.2 : ℝ))) * θ₂ k)) * ξ (k : ZMod d)
  let Nf := Real.sqrt (∑ m ∈ Finset.Icc 1 M_0, ‖f m‖ ^ 2)
  let Ng := Real.sqrt (∑ k ∈ Finset.Icc 1 N_0, ‖g k‖ ^ 2)
  -- Cauchy–Schwarz `L^1 ≤ √(M_0) * Nf` and `≤ √(N_0) * Ng`
  have hf_L1 : (∑ m ∈ Finset.Icc 1 M_0, ‖f m‖) ≤ Real.sqrt (M_0 : ℝ) * Nf := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M_0) (fun _ => (1 : ℝ)) (fun m => ‖f m‖)
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one] at hcs
    have hrhs : (Real.sqrt (M_0 : ℝ) * Nf) ^ 2 = (M_0 : ℝ) * (∑ m ∈ Finset.Icc 1 M_0, ‖f m‖ ^ 2) := by
      dsimp [Nf]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [← hrhs] at hcs
    have hNf_nn : 0 ≤ Real.sqrt (M_0 : ℝ) * Nf := by dsimp [Nf]; positivity
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      ← Real.sqrt_sq hNf_nn]
    exact Real.sqrt_le_sqrt hcs
  have hg_L1 : (∑ k ∈ Finset.Icc 1 N_0, ‖g k‖) ≤ Real.sqrt (N_0 : ℝ) * Ng := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N_0) (fun _ => (1 : ℝ)) (fun k => ‖g k‖)
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one] at hcs
    have hrhs : (Real.sqrt (N_0 : ℝ) * Ng) ^ 2 = (N_0 : ℝ) * (∑ k ∈ Finset.Icc 1 N_0, ‖g k‖ ^ 2) := by
      dsimp [Ng]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [← hrhs] at hcs
    have hNg_nn : 0 ≤ Real.sqrt (N_0 : ℝ) * Ng := by dsimp [Ng]; positivity
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      ← Real.sqrt_sq hNg_nn]
    exact Real.sqrt_le_sqrt hcs
  have hpt_char_K : ∀ {d : ℕ} (hd1 : 1 ≤ d) (ξ : DirichletCharacter ℂ d) (K : ℕ),
      K ∈ Finset.Icc 1 X →
      ‖∑ m ∈ Finset.Icc 1 M_0,
        ∑ k ∈ (Finset.Icc 1 N_0).filter (fun k => m * k ≤ K),
          f m * g k * ξ ((m * k : ℕ) : ZMod d)‖ ≤
      ((1 / (H : ℝ)) *
        ∑ p ∈ Finset.range H ×ˢ Finset.range H, B_H p.1 p.2 * ‖Sf p ξ‖ * ‖Sg p ξ‖) +
        (32 / (X : ℝ) ^ 3) * Nf * Ng := by
    intro d hd1 ξ K hK
    rcases hab_bounds K hK with ⟨hab_K, hbG_K⟩
    -- Split `1_{m k ≤ K} = W_K(θ₁ m + θ₂ k) - (W_K(θ₁ m + θ₂ k) - 1_{m k ≤ K})`!
    let S_true : ℂ :=
      ∑ m ∈ Finset.Icc 1 M_0, ∑ k ∈ Finset.Icc 1 N_0,
        f m * g k * ξ ((m * k : ℕ) : ZMod d) *
          ((if m * k ≤ K then (1 : ℝ) else 0 : ℝ) : ℂ)
    let S_W : ℂ :=
      ∑ m ∈ Finset.Icc 1 M_0, ∑ k ∈ Finset.Icc 1 N_0,
        f m * g k * ξ ((m * k : ℕ) : ZMod d) *
          ((W_K K (θ₁ m + θ₂ k) : ℝ) : ℂ)
    have htrue_eq :
        (∑ m ∈ Finset.Icc 1 M_0,
          ∑ k ∈ (Finset.Icc 1 N_0).filter (fun k => m * k ≤ K),
            f m * g k * ξ ((m * k : ℕ) : ZMod d)) = S_true := by
      dsimp [S_true]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    rw [htrue_eq]
    -- Bound `‖S_true - S_W‖ ≤ (32 / X^3) * Nf * Ng`!
    have herr_norm : ‖S_true - S_W‖ ≤ (32 / (X : ℝ) ^ 3) * Nf * Ng := by
      have hdiff_eq : S_true - S_W =
          ∑ m ∈ Finset.Icc 1 M_0, ∑ k ∈ Finset.Icc 1 N_0,
            f m * g k * ξ ((m * k : ℕ) : ZMod d) *
              ((((if m * k ≤ K then (1 : ℝ) else 0) - W_K K (θ₁ m + θ₂ k) : ℝ) : ℂ)) := by
        dsimp [S_true, S_W]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      rw [hdiff_eq]
      have hξ_le1 : ∀ z : ZMod d, ‖ξ z‖ ≤ 1 := by
        intro z
        haveI : NeZero d := ⟨Nat.ne_of_gt hd1⟩
        have hns := dirichletCharacter_normSq_apply ξ z
        rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hns]
        split_ifs <;> simp
      calc ‖∑ m ∈ Finset.Icc 1 M_0, ∑ k ∈ Finset.Icc 1 N_0,
              f m * g k * ξ ((m * k : ℕ) : ZMod d) *
                ((((if m * k ≤ K then (1 : ℝ) else 0) - W_K K (θ₁ m + θ₂ k) : ℝ) : ℂ))‖
          ≤ ∑ m ∈ Finset.Icc 1 M_0, ∑ k ∈ Finset.Icc 1 N_0,
              (‖f m‖ * ‖g k‖ * (32 / (X : ℝ) ^ 4)) := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m hm => ?_)
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k hk => ?_)
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
            have h1 : ‖f m‖ * ‖g k‖ * ‖ξ ((m * k : ℕ) : ZMod d)‖ ≤ ‖f m‖ * ‖g k‖ * 1 :=
              mul_le_mul_of_nonneg_left (hξ_le1 _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            rw [mul_one] at h1
            exact mul_le_mul h1 (hW_approx K hK m hm k hk) (abs_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (32 / (X : ℝ) ^ 4) * ((∑ m ∈ Finset.Icc 1 M_0, ‖f m‖) * (∑ k ∈ Finset.Icc 1 N_0, ‖g k‖)) := by
            simp_rw [← Finset.sum_mul]
            rw [← Finset.sum_mul_sum]; ring
        _ ≤ (32 / (X : ℝ) ^ 4) * ((Real.sqrt (M_0 : ℝ) * Nf) * (Real.sqrt (N_0 : ℝ) * Ng)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hf_L1 hg_L1 (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by dsimp [Nf]; positivity))
              (by positivity)
        _ ≤ (32 / (X : ℝ) ^ 4) * ((X : ℝ) * Nf * Ng) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsqM : Real.sqrt (M_0 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hM0_le)
            have hsqN : Real.sqrt (N_0 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hN0_le)
            have hprodX : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
              Real.mul_self_sqrt (le_of_lt hX_pos_r)
            have hMN_X : Real.sqrt (M_0 : ℝ) * Real.sqrt (N_0 : ℝ) ≤ (X : ℝ) := by
              rw [← hprodX]
              exact mul_le_mul hsqM hsqN (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            calc (Real.sqrt (M_0 : ℝ) * Nf) * (Real.sqrt (N_0 : ℝ) * Ng)
                = (Real.sqrt (M_0 : ℝ) * Real.sqrt (N_0 : ℝ)) * (Nf * Ng) := by ring
              _ ≤ (X : ℝ) * (Nf * Ng) :=
                  mul_le_mul_of_nonneg_right hMN_X (by dsimp [Nf, Ng]; positivity)
              _ = (X : ℝ) * Nf * Ng := by ring
        _ = (32 / (X : ℝ) ^ 3) * Nf * Ng := by
            have hX_ne : (X : ℝ) ≠ 0 := ne_of_gt hX_pos_r
            field_simp
    -- Factor `S_W` into `(1 / H) ∑_{p ∈ range H ×ˢ range H} coeff_K p * Sf p ξ * Sg p ξ`!
    have hSW_norm :
        ‖S_W‖ ≤ (1 / (H : ℝ)) *
          ∑ p ∈ Finset.range H ×ˢ Finset.range H, B_H p.1 p.2 * ‖Sf p ξ‖ * ‖Sg p ξ‖ := by
      let coeff_K : ℕ × ℕ → ℂ := fun p =>
        ((1 / (G : ℝ) : ℝ) : ℂ) *
          ∑ s ∈ Finset.Ico a₀ (bOf K),
            addExp (-((((p.1 : ℝ) - (p.2 : ℝ))) * ((s : ℝ) / (G : ℝ))))
      have hWK_C : ∀ u₁ u₂ : ℝ,
          ((W_K K (u₁ + u₂) : ℝ) : ℂ) =
            ((1 / (H : ℝ) : ℝ) : ℂ) *
              ∑ p ∈ Finset.range H ×ˢ Finset.range H,
                coeff_K p * addExp ((((p.1 : ℝ) - (p.2 : ℝ))) * u₁) *
                  addExp ((((p.1 : ℝ) - (p.2 : ℝ))) * u₂) := by
        intro u₁ u₂
        dsimp [W_K, coeff_K]
        rw [Complex.ofReal_mul, Complex.ofReal_sum]
        simp_rw [hfK_C, ← Finset.mul_sum]
        have hprod_sum : ∀ f_p : ℕ × ℕ → ℂ,
            (∑ p ∈ Finset.range H ×ˢ Finset.range H, f_p p) =
              ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, f_p (j₁, j₂) :=
          fun _ => by rw [Finset.sum_product]
        rw [hprod_sum]
        -- Swap `s` inside `(j₁, j₂)` and move `(1 / G)` vs `(1 / H)`!
        have hswap :
            (∑ s ∈ Finset.Ico a₀ (bOf K), ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
              addExp ((((j₁ : ℝ) - (j₂ : ℝ))) * (u₁ + u₂ - (s : ℝ) / (G : ℝ)))) =
            ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
              (∑ s ∈ Finset.Ico a₀ (bOf K),
                addExp (-((((j₁ : ℝ) - (j₂ : ℝ))) * ((s : ℝ) / (G : ℝ))))) *
              addExp ((((j₁ : ℝ) - (j₂ : ℝ))) * u₁) *
              addExp ((((j₁ : ℝ) - (j₂ : ℝ))) * u₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← addExp_add, ← addExp_add]; congr 1; ring
        rw [hswap, ← mul_assoc,
          mul_comm (((1 / (G : ℝ) : ℝ) : ℂ)) (((1 / (H : ℝ) : ℝ) : ℂ)), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => by ring
      have hSW_fact : S_W =
          ((1 / (H : ℝ) : ℝ) : ℂ) *
            ∑ p ∈ Finset.range H ×ˢ Finset.range H, coeff_K p * Sf p ξ * Sg p ξ := by
        dsimp [S_W]
        have hpt_mk : ∀ m ∈ Finset.Icc 1 M_0, ∀ k ∈ Finset.Icc 1 N_0,
            f m * g k * ξ ((m * k : ℕ) : ZMod d) * ((W_K K (θ₁ m + θ₂ k) : ℝ) : ℂ) =
              ∑ p ∈ Finset.range H ×ˢ Finset.range H,
                ((1 / (H : ℝ) : ℝ) : ℂ) * coeff_K p *
                  ((f m * addExp ((((p.1 : ℝ) - (p.2 : ℝ))) * θ₁ m)) * ξ (m : ZMod d)) *
                  ((g k * addExp ((((p.1 : ℝ) - (p.2 : ℝ))) * θ₂ k)) * ξ (k : ZMod d)) := by
          intro m _ k _
          rw [hWK_C, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Nat.cast_mul, map_mul]; ring
        rw [Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun k hk => hpt_mk m hm k hk))]
        conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [Sf, Sg]
        rw [Finset.mul_sum (Finset.Icc 1 M_0), Finset.sum_mul, Finset.mul_sum (Finset.Icc 1 M_0)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum (Finset.Icc 1 N_0), Finset.mul_sum (Finset.Icc 1 N_0)]
        refine Finset.sum_congr rfl fun k _ => by dsimp [coeff_K]; ring
      rw [hSW_fact, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun p hp => ?_)
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hBH_coeff hab_K hbG_K p.1 hp1 p.2 hp2) (norm_nonneg _))
        (norm_nonneg _)
    have htri : ‖S_true‖ ≤ ‖S_W‖ + ‖S_true - S_W‖ := by
      have h := norm_add_le S_W (S_true - S_W)
      rwa [add_sub_cancel] at h
    linarith only [htri, hSW_norm, herr_norm]
  -- Now sum `hpt_char_K` over `d ∈ Finset.Ioc 0 ⌊Q'⌋` and primitive `ξ mod d`!
  -- First, for each fixed `p ∈ range H ×ˢ range H`, apply Cauchy–Schwarz + `mellendijk_large_sieve_unconditional`!
  have hLS_p : ∀ p ∈ Finset.range H ×ˢ Finset.range H,
      (∑ d ∈ Finset.Ioc 0 (Nat.floor Q'),
        ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive,
          ((d : ℝ) / (Nat.totient d : ℝ)) * (‖Sf p ξ‖ * ‖Sg p ξ‖)) ≤
      10 * Real.sqrt (((M_0 : ℝ) + Q' ^ 2) * ((N_0 : ℝ) + Q' ^ 2)) * Nf * Ng := by
    intro p _
    -- Flatten `(d, ξ)` to Sigma set `PrimSet` so `Finset.sum_mul_sq_le_sq_mul_sq` applies in 1 line!
    let PrimSet := (Finset.Ioc 0 (Nat.floor Q')).sigma
      (fun d => (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
        DirichletCharacter.IsPrimitive)
    have hsigma_eq :
        (∑ d ∈ Finset.Ioc 0 (Nat.floor Q'),
          ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ((d : ℝ) / (Nat.totient d : ℝ)) * (‖Sf p ξ‖ * ‖Sg p ξ‖)) =
        ∑ qχ ∈ PrimSet,
          (Real.sqrt ((qχ.1 : ℝ) / (Nat.totient qχ.1 : ℝ)) * ‖Sf p qχ.2‖) *
            (Real.sqrt ((qχ.1 : ℝ) / (Nat.totient qχ.1 : ℝ)) * ‖Sg p qχ.2‖) := by
      dsimp [PrimSet]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun ξ _ => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Ioc.mp hd).1
      have hrat_nn : 0 ≤ (d : ℝ) / (Nat.totient d : ℝ) := by positivity
      calc ((d : ℝ) / (Nat.totient d : ℝ)) * (‖Sf p ξ‖ * ‖Sg p ξ‖)
          = (Real.sqrt ((d : ℝ) / (Nat.totient d : ℝ)) * Real.sqrt ((d : ℝ) / (Nat.totient d : ℝ))) *
              (‖Sf p ξ‖ * ‖Sg p ξ‖) := by rw [Real.mul_self_sqrt hrat_nn]
        _ = _ := by ring
    have hcs_prim := Finset.sum_mul_sq_le_sq_mul_sq PrimSet
      (fun qχ => Real.sqrt ((qχ.1 : ℝ) / (Nat.totient qχ.1 : ℝ)) * ‖Sf p qχ.2‖)
      (fun qχ => Real.sqrt ((qχ.1 : ℝ) / (Nat.totient qχ.1 : ℝ)) * ‖Sg p qχ.2‖)
    -- Apply `mellendijk_large_sieve_unconditional` to `Sf p` and `Sg p` at `H_shift = 0`!
    have hLS_vec : ∀ (L_len : ℕ) (hL_pos : 1 ≤ L_len) (v : ℕ → ℂ) (θ_v : ℕ → ℝ),
        (∑ qχ ∈ PrimSet,
          (Real.sqrt ((qχ.1 : ℝ) / (Nat.totient qχ.1 : ℝ)) *
            ‖∑ n ∈ Finset.Icc 1 L_len,
              (v n * addExp ((((p.1 : ℝ) - (p.2 : ℝ))) * θ_v n)) * qχ.2 (n : ZMod qχ.1)‖) ^ 2) ≤
        10 * ((L_len : ℝ) + Q' ^ 2) * (∑ n ∈ Finset.Icc 1 L_len, ‖v n‖ ^ 2) := by
      intro L_len hL_pos v θ_v
      let c_int : ℤ → ℂ := fun z =>
        if 1 ≤ z ∧ z ≤ (L_len : ℤ) then
          v z.toNat * addExp ((((p.1 : ℝ) - (p.2 : ℝ))) * θ_v z.toNat)
        else 0
      -- Bijection between `Finset.Icc 1 L_len` and `Finset.Ioc (0 : ℤ) (0 + (L_len : ℤ))`!
      have hbij_sum : ∀ {d : ℕ} (ξ : DirichletCharacter ℂ d),
          (∑ n ∈ Finset.Icc 1 L_len,
            (v n * addExp ((((p.1 : ℝ) - (p.2 : ℝ))) * θ_v n)) * ξ (n : ZMod d)) =
          ∑ z ∈ Finset.Ioc (0 : ℤ) (0 + (L_len : ℤ)), c_int z * ξ (z : ZMod d) := by
        intro d ξ
        refine Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ))
          (fun n hn => by
            dsimp only
            rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
            exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
          (fun _ _ _ _ h => Int.ofNat.inj h)
          (fun z hz => by
            rcases Finset.mem_Ioc.mp hz with ⟨h1, h2⟩
            refine ⟨z.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩)
          (fun n hn => by
            rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
            dsimp [c_int]
            rw [if_pos ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, Int.cast_natCast])
      have hbij_norm :
          (∑ z ∈ Finset.Ioc (0 : ℤ) (0 + (L_len : ℤ)), ‖c_int z‖ ^ 2) =
            ∑ n ∈ Finset.Icc 1 L_len, ‖v n‖ ^ 2 := by
        symm
        refine Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ))
          (fun n hn => by
            dsimp only
            rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
            exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
          (fun _ _ _ _ h => Int.ofNat.inj h)
          (fun z hz => by
            rcases Finset.mem_Ioc.mp hz with ⟨h1, h2⟩
            refine ⟨z.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩)
          (fun n hn => by
            rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
            dsimp [c_int]
            rw [if_pos ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, norm_mul]
            have hnorm_e : ‖addExp ((((p.1 : ℝ) - (p.2 : ℝ))) * θ_v n)‖ = 1 := by
              rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, addExp_normSq,
                Real.sqrt_one]
            rw [hnorm_e, mul_one])
      have hraw := mellendijk_large_sieve_unconditional Q' hQ'_ge1 0 L_len hL_pos c_int
      rw [hbij_norm] at hraw
      refine le_trans (le_of_eq ?_) hraw
      dsimp [PrimSet]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun ξ _ => ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), hbij_sum ξ]
    have hLS_f := hLS_vec M_0 hM0_pos f θ₁
    have hLS_g := hLS_vec N_0 hN0_pos g θ₂
    have hprod_sq :
        (∑ d ∈ Finset.Ioc 0 (Nat.floor Q'),
          ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ((d : ℝ) / (Nat.totient d : ℝ)) * (‖Sf p ξ‖ * ‖Sg p ξ‖)) ^ 2 ≤
        (10 * Real.sqrt (((M_0 : ℝ) + Q' ^ 2) * ((N_0 : ℝ) + Q' ^ 2)) * Nf * Ng) ^ 2 := by
      rw [hsigma_eq]
      calc (∑ qχ ∈ PrimSet, _) ^ 2
          ≤ (10 * ((M_0 : ℝ) + Q' ^ 2) * (∑ m ∈ Finset.Icc 1 M_0, ‖f m‖ ^ 2)) *
              (10 * ((N_0 : ℝ) + Q' ^ 2) * (∑ k ∈ Finset.Icc 1 N_0, ‖g k‖ ^ 2)) :=
            le_trans hcs_prim (mul_le_mul hLS_f hLS_g
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
        _ = (10 * Real.sqrt (((M_0 : ℝ) + Q' ^ 2) * ((N_0 : ℝ) + Q' ^ 2)) * Nf * Ng) ^ 2 := by
            dsimp [Nf, Ng]
            rw [mul_pow, mul_pow, mul_pow,
              Real.sq_sqrt (mul_nonneg (by positivity) (by positivity)),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            ring
    have hlhs_nn :
        0 ≤ ∑ d ∈ Finset.Ioc 0 (Nat.floor Q'),
          ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ((d : ℝ) / (Nat.totient d : ℝ)) * (‖Sf p ξ‖ * ‖Sg p ξ‖) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hrhs_nn : 0 ≤ 10 * Real.sqrt (((M_0 : ℝ) + Q' ^ 2) * ((N_0 : ℝ) + Q' ^ 2)) * Nf * Ng := by
      dsimp [Nf, Ng]; positivity
    rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hprod_sq
  -- Bound `∑_{d ≤ ⌊Q'⌋} ∑_{ξ prim mod d} (d / φ(d)) ≤ X ^ 2`!
  have hsum_d_le :
      (∑ d ∈ Finset.Ioc 0 (Nat.floor Q'),
        ∑ _ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive,
          ((d : ℝ) / (Nat.totient d : ℝ))) ≤ (X : ℝ) ^ 2 := by
    have hcard_char : ∀ d ∈ Finset.Ioc 0 (Nat.floor Q'),
        (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
          DirichletCharacter.IsPrimitive).card : ℝ) ≤ (Nat.totient d : ℝ) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Ioc.mp hd).1
      haveI : NeZero d := ⟨Nat.ne_of_gt hd1⟩
      have hcard_eq : Fintype.card (DirichletCharacter ℂ d) = Nat.totient d := by
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
      have hsub_le :
          ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive).card ≤ Nat.totient d := by
        rw [← hcard_eq, ← Finset.card_univ]
        exact Finset.card_filter_le _ _
      exact_mod_cast hsub_le
    have hfl_le_X : Nat.floor Q' ≤ X := by
      simpa only [Nat.floor_natCast] using Nat.floor_mono hQ'_le
    calc (∑ d ∈ Finset.Ioc 0 (Nat.floor Q'),
          ∑ _ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ((d : ℝ) / (Nat.totient d : ℝ)))
        ≤ ∑ d ∈ Finset.Ioc 0 (Nat.floor Q'), (d : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Ioc.mp hd).1
          have htot_pos : (0 : ℝ) < (Nat.totient d : ℝ) :=
            Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
          rw [Finset.sum_const, nsmul_eq_mul]
          calc (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                DirichletCharacter.IsPrimitive).card : ℝ) * ((d : ℝ) / (Nat.totient d : ℝ))
              ≤ (Nat.totient d : ℝ) * ((d : ℝ) / (Nat.totient d : ℝ)) :=
                mul_le_mul_of_nonneg_right (hcard_char d hd) (by positivity)
            _ = (d : ℝ) := mul_div_cancel₀ _ (ne_of_gt htot_pos)
      _ ≤ ∑ _d ∈ Finset.Ioc 0 (Nat.floor Q'), (X : ℝ) :=
          Finset.sum_le_sum fun d hd =>
            Nat.cast_le.mpr (le_trans (Finset.mem_Ioc.mp hd).2 hfl_le_X)
      _ ≤ ∑ _d ∈ Finset.Ioc 0 X, (X : ℝ) := by
          have hsub : Finset.Ioc 0 (Nat.floor Q') ⊆ Finset.Ioc 0 X :=
            fun d hd => Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hd).1, le_trans (Finset.mem_Ioc.mp hd).2 hfl_le_X⟩
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_of_lt hX_pos_r)
      _ = (X : ℝ) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, sq]
  -- Bound `2 + Real.log (H : ℝ) ≤ 8 * L_X` (`H = 32 * X ^ 8`)!
  have hlogH_le : 2 + Real.log (H : ℝ) ≤ 8 * L_X := by
    have hlog2_lt1 : Real.log 2 < 1 := by
      have h2_lt_e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      simpa [Real.log_exp] using Real.log_lt_log (by norm_num) h2_lt_e
    have hlog32 : Real.log 32 ≤ 5 := by
      have h32 : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
      rw [h32, Real.log_pow]; push_cast; linarith only [hlog2_lt1]
    have hH_cast : (H : ℝ) = 32 * (X : ℝ) ^ 8 := by dsimp [H]; push_cast; rfl
    rw [hH_cast, Real.log_mul (by norm_num) (ne_of_gt (pow_pos hX_pos_r 8)), Real.log_pow]
    push_cast; dsimp [L_X]; linarith only [hlog32]
  -- Combine the Fourier sum (`≤ 80 * L_X * ...`) and the Fejér error (`≤ 16 * Nf * Ng`)!
  have hpt_dξ : ∀ d ∈ Finset.Ioc 0 (Nat.floor Q'),
      ∀ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
          DirichletCharacter.IsPrimitive,
        ((d : ℝ) / (Nat.totient d : ℝ)) *
          ((Finset.Icc 1 X).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun K =>
            ‖∑ m ∈ Finset.Icc 1 M_0,
              ∑ k ∈ (Finset.Icc 1 N_0).filter (fun k => m * k ≤ K),
                f m * g k * ξ ((m * k : ℕ) : ZMod d)‖) ≤
        ((1 / (H : ℝ)) *
          ∑ p ∈ Finset.range H ×ˢ Finset.range H,
            B_H p.1 p.2 * (((d : ℝ) / (Nat.totient d : ℝ)) * (‖Sf p ξ‖ * ‖Sg p ξ‖))) +
        ((d : ℝ) / (Nat.totient d : ℝ)) * ((32 / (X : ℝ) ^ 3) * Nf * Ng) := by
    intro d hd ξ _
    have hsup :
        ((Finset.Icc 1 X).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun K =>
          ‖∑ m ∈ Finset.Icc 1 M_0,
            ∑ k ∈ (Finset.Icc 1 N_0).filter (fun k => m * k ≤ K),
              f m * g k * ξ ((m * k : ℕ) : ZMod d)‖) ≤
        ((1 / (H : ℝ)) *
          ∑ p ∈ Finset.range H ×ˢ Finset.range H, B_H p.1 p.2 * ‖Sf p ξ‖ * ‖Sg p ξ‖) +
          (32 / (X : ℝ) ^ 3) * Nf * Ng :=
      Finset.sup'_le _ _ fun K hK => hpt_char_K (Finset.mem_Ioc.mp hd).1 ξ K hK
    have hm := mul_le_mul_of_nonneg_left hsup (by positivity : 0 ≤ (d : ℝ) / (Nat.totient d : ℝ))
    have hrew :
        ((d : ℝ) / (Nat.totient d : ℝ)) *
          (((1 / (H : ℝ)) *
            ∑ p ∈ Finset.range H ×ˢ Finset.range H, B_H p.1 p.2 * ‖Sf p ξ‖ * ‖Sg p ξ‖) +
            (32 / (X : ℝ) ^ 3) * Nf * Ng) =
        ((1 / (H : ℝ)) *
          ∑ p ∈ Finset.range H ×ˢ Finset.range H,
            B_H p.1 p.2 * (((d : ℝ) / (Nat.totient d : ℝ)) * (‖Sf p ξ‖ * ‖Sg p ξ‖))) +
        ((d : ℝ) / (Nat.totient d : ℝ)) * ((32 / (X : ℝ) ^ 3) * Nf * Ng) := by
      rw [mul_add, ← mul_assoc, mul_comm ((d : ℝ) / (Nat.totient d : ℝ)) (1 / (H : ℝ)),
        mul_assoc, Finset.mul_sum]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun p _ => by ring
    rwa [hrew] at hm
  -- Swap `∑_d ∑_ξ` with `∑_p`!
  have hfour_tot :
      (∑ d ∈ Finset.Ioc 0 (Nat.floor Q'),
        ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive,
          ((1 / (H : ℝ)) *
            ∑ p ∈ Finset.range H ×ˢ Finset.range H,
              B_H p.1 p.2 * (((d : ℝ) / (Nat.totient d : ℝ)) * (‖Sf p ξ‖ * ‖Sg p ξ‖)))) ≤
      80 * L_X * Real.sqrt (((M_0 : ℝ) + Q' ^ 2) * ((N_0 : ℝ) + Q' ^ 2)) * Nf * Ng := by
    simp_rw [← Finset.mul_sum]
    have hswap_p :
        (∑ d ∈ Finset.Ioc 0 (Nat.floor Q'),
          ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ∑ p ∈ Finset.range H ×ˢ Finset.range H,
              B_H p.1 p.2 * (((d : ℝ) / (Nat.totient d : ℝ)) * (‖Sf p ξ‖ * ‖Sg p ξ‖))) =
        ∑ p ∈ Finset.range H ×ˢ Finset.range H,
          B_H p.1 p.2 *
            (∑ d ∈ Finset.Ioc 0 (Nat.floor Q'),
              ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                  DirichletCharacter.IsPrimitive,
                ((d : ℝ) / (Nat.totient d : ℝ)) * (‖Sf p ξ‖ * ‖Sg p ξ‖)) := by
      conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [← Finset.mul_sum]
    rw [hswap_p]
    have hsum_BH_prod : (1 / (H : ℝ)) * (∑ p ∈ Finset.range H ×ˢ Finset.range H, B_H p.1 p.2) ≤ 8 * L_X := by
      rw [Finset.sum_product]
      exact le_trans hBH_sum hlogH_le
    calc (1 / (H : ℝ)) *
          (∑ p ∈ Finset.range H ×ˢ Finset.range H,
            B_H p.1 p.2 *
              (∑ d ∈ Finset.Ioc 0 (Nat.floor Q'),
                ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                    DirichletCharacter.IsPrimitive,
                  ((d : ℝ) / (Nat.totient d : ℝ)) * (‖Sf p ξ‖ * ‖Sg p ξ‖)))
        ≤ (1 / (H : ℝ)) *
            (∑ p ∈ Finset.range H ×ˢ Finset.range H,
              B_H p.1 p.2 *
                (10 * Real.sqrt (((M_0 : ℝ) + Q' ^ 2) * ((N_0 : ℝ) + Q' ^ 2)) * Nf * Ng)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hLS_p p hp) (hBH_nn p.1 p.2))
            (by positivity)
      _ = ((1 / (H : ℝ)) * (∑ p ∈ Finset.range H ×ˢ Finset.range H, B_H p.1 p.2)) *
            (10 * Real.sqrt (((M_0 : ℝ) + Q' ^ 2) * ((N_0 : ℝ) + Q' ^ 2)) * Nf * Ng) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (8 * L_X) * (10 * Real.sqrt (((M_0 : ℝ) + Q' ^ 2) * ((N_0 : ℝ) + Q' ^ 2)) * Nf * Ng) :=
          mul_le_mul_of_nonneg_right hsum_BH_prod (by dsimp [Nf, Ng]; positivity)
      _ = 80 * L_X * Real.sqrt (((M_0 : ℝ) + Q' ^ 2) * ((N_0 : ℝ) + Q' ^ 2)) * Nf * Ng := by ring
  have herr_tot :
      (∑ d ∈ Finset.Ioc 0 (Nat.floor Q'),
        ∑ _ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive,
          ((d : ℝ) / (Nat.totient d : ℝ)) * ((32 / (X : ℝ) ^ 3) * Nf * Ng)) ≤
      16 * L_X * Real.sqrt (((M_0 : ℝ) + Q' ^ 2) * ((N_0 : ℝ) + Q' ^ 2)) * Nf * Ng := by
    simp_rw [← Finset.sum_mul]
    have h1 : (X : ℝ) ^ 2 * (32 / (X : ℝ) ^ 3) ≤ 16 := by
      have h2 : (X : ℝ) ^ 2 * (32 / (X : ℝ) ^ 3) = 32 / (X : ℝ) := by
        have hX_ne : (X : ℝ) ≠ 0 := ne_of_gt hX_pos_r
        field_simp
      rw [h2, div_le_iff₀ hX_pos_r]; linarith only [hX_ge2_r]
    have hsq_ge1 : 1 ≤ Real.sqrt (((M_0 : ℝ) + Q' ^ 2) * ((N_0 : ℝ) + Q' ^ 2)) := by
      rw [← Real.sqrt_one]
      refine Real.sqrt_le_sqrt ?_
      have hM1 : (1 : ℝ) ≤ (M_0 : ℝ) + Q' ^ 2 := by
        have : (1 : ℝ) ≤ (M_0 : ℝ) := by exact_mod_cast hM0_pos
        nlinarith only [this, sq_nonneg Q']
      have hN1 : (1 : ℝ) ≤ (N_0 : ℝ) + Q' ^ 2 := by
        have : (1 : ℝ) ≤ (N_0 : ℝ) := by exact_mod_cast hN0_pos
        nlinarith only [this, sq_nonneg Q']
      nlinarith only [hM1, hN1]
    calc (∑ d ∈ Finset.Ioc 0 (Nat.floor Q'),
          ∑ _ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ((d : ℝ) / (Nat.totient d : ℝ))) * ((32 / (X : ℝ) ^ 3) * Nf * Ng)
        ≤ (X : ℝ) ^ 2 * ((32 / (X : ℝ) ^ 3) * Nf * Ng) :=
          mul_le_mul_of_nonneg_right hsum_d_le (by dsimp [Nf, Ng]; positivity)
      _ = ((X : ℝ) ^ 2 * (32 / (X : ℝ) ^ 3)) * (Nf * Ng) := by ring
      _ ≤ 16 * (Nf * Ng) := mul_le_mul_of_nonneg_right h1 (by dsimp [Nf, Ng]; positivity)
      _ ≤ (16 * L_X * Real.sqrt (((M_0 : ℝ) + Q' ^ 2) * ((N_0 : ℝ) + Q' ^ 2))) * (Nf * Ng) := by
          refine mul_le_mul_of_nonneg_right ?_ (by dsimp [Nf, Ng]; positivity)
          nlinarith only [hLX_ge1, hsq_ge1]
      _ = 16 * L_X * Real.sqrt (((M_0 : ℝ) + Q' ^ 2) * ((N_0 : ℝ) + Q' ^ 2)) * Nf * Ng := by ring
  calc (∑ d ∈ Finset.Ioc 0 (Nat.floor Q'),
        ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive,
          ((d : ℝ) / (Nat.totient d : ℝ)) *
            ((Finset.Icc 1 X).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun K =>
              ‖∑ m ∈ Finset.Icc 1 M_0,
                ∑ k ∈ (Finset.Icc 1 N_0).filter (fun k => m * k ≤ K),
                  f m * g k * ξ ((m * k : ℕ) : ZMod d)‖))
      ≤ (∑ d ∈ Finset.Ioc 0 (Nat.floor Q'),
          ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ((1 / (H : ℝ)) *
              ∑ p ∈ Finset.range H ×ˢ Finset.range H,
                B_H p.1 p.2 * (((d : ℝ) / (Nat.totient d : ℝ)) * (‖Sf p ξ‖ * ‖Sg p ξ‖)))) +
        (∑ d ∈ Finset.Ioc 0 (Nat.floor Q'),
          ∑ _ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ((d : ℝ) / (Nat.totient d : ℝ)) * ((32 / (X : ℝ) ^ 3) * Nf * Ng)) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun ξ hξ => hpt_dξ d hd ξ hξ
    _ ≤ 80 * L_X * Real.sqrt (((M_0 : ℝ) + Q' ^ 2) * ((N_0 : ℝ) + Q' ^ 2)) * Nf * Ng +
          16 * L_X * Real.sqrt (((M_0 : ℝ) + Q' ^ 2) * ((N_0 : ℝ) + Q' ^ 2)) * Nf * Ng :=
        add_le_add hfour_tot herr_tot
    _ ≤ 120 * L_X * Real.sqrt (((M_0 : ℝ) + Q' ^ 2) * ((N_0 : ℝ) + Q' ^ 2)) * Nf * Ng := by
        have hprod_nn : 0 ≤ L_X * Real.sqrt (((M_0 : ℝ) + Q' ^ 2) * ((N_0 : ℝ) + Q' ^ 2)) * Nf * Ng := by
          dsimp [Nf, Ng]; positivity
        nlinarith only [hprod_nn]

/-- General dyadic partition of `Finset.Ioc A_0 B_0` (`1 ≤ A_0`, `B_0 ≤ 2 ^ J * A_0`) into pairwise
disjoint blocks `Finset.Ioc (2 ^ j * A_0) (min B_0 (2 ^ (j + 1) * A_0))` for `j ∈ Finset.range J`. -/
lemma finset_Ioc_dyadic_partition {A_0 B_0 J : ℕ} (_hA : 1 ≤ A_0) (hB : B_0 ≤ 2 ^ J * A_0) :
    let block : ℕ → Finset ℕ := fun j =>
      Finset.Ioc (2 ^ j * A_0) (min B_0 (2 ^ (j + 1) * A_0))
    (∀ j₁ ∈ Finset.range J, ∀ j₂ ∈ Finset.range J, j₁ ≠ j₂ → Disjoint (block j₁) (block j₂)) ∧
    Finset.Ioc A_0 B_0 = (Finset.range J).biUnion block := by
  have hpart : ∀ K_steps B' : ℕ, B' ≤ 2 ^ K_steps * A_0 →
      Finset.Ioc A_0 B' =
        (Finset.range K_steps).biUnion (fun j => Finset.Ioc (2 ^ j * A_0) (min B' (2 ^ (j + 1) * A_0))) := by
    intro K_steps
    induction K_steps with
    | zero =>
      intro B' hB'
      simp only [pow_zero, one_mul, Finset.range_zero, Finset.biUnion_empty] at hB' ⊢
      ext n; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    | succ m ih =>
      intro B' hB'
      rw [Finset.range_add_one, Finset.biUnion_insert]
      by_cases hle_m : B' ≤ 2 ^ m * A_0
      · have hempty : Finset.Ioc (2 ^ m * A_0) (min B' (2 ^ (m + 1) * A_0)) = ∅ := by
          ext n; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
          have : min B' (2 ^ (m + 1) * A_0) ≤ 2 ^ m * A_0 :=
            le_trans (Nat.min_le_left _ _) hle_m
          omega
        rw [hempty, Finset.empty_union]
        exact ih B' hle_m
      · push_neg at hle_m
        have hmin_top : min B' (2 ^ (m + 1) * A_0) = B' := Nat.min_eq_left hB'
        rw [hmin_top]
        have hcongr_m :
            (Finset.range m).biUnion (fun j => Finset.Ioc (2 ^ j * A_0) (min B' (2 ^ (j + 1) * A_0))) =
            (Finset.range m).biUnion (fun j => Finset.Ioc (2 ^ j * A_0) (min (2 ^ m * A_0) (2 ^ (j + 1) * A_0))) := by
          refine Finset.biUnion_congr rfl fun j hj => ?_
          have hj_lt : j < m := Finset.mem_range.mp hj
          have hpow : 2 ^ (j + 1) * A_0 ≤ 2 ^ m * A_0 :=
            Nat.mul_le_mul_right A_0 (Nat.pow_le_pow_right (by norm_num) hj_lt)
          rw [Nat.min_eq_right (le_trans hpow (le_of_lt hle_m)), Nat.min_eq_right hpow]
        rw [hcongr_m, ← ih (2 ^ m * A_0) (le_refl _)]
        ext n
        simp only [Finset.mem_Ioc, Finset.mem_union]
        have hA_le : A_0 ≤ 2 ^ m * A_0 :=
          Nat.le_mul_of_pos_left A_0 (Nat.pow_pos (by norm_num))
        omega
  intro block
  have hdisj : ∀ j₁ ∈ Finset.range J, ∀ j₂ ∈ Finset.range J, j₁ ≠ j₂ →
      Disjoint (block j₁) (block j₂) := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun n hn1 hn2 => ?_
    rcases Finset.mem_Ioc.mp hn1 with ⟨hlo1, hhi1⟩
    rcases Finset.mem_Ioc.mp hn2 with ⟨hlo2, hhi2⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (j₁ + 1) * A_0 ≤ 2 ^ j₂ * A_0 :=
        Nat.mul_le_mul_right A_0 (Nat.pow_le_pow_right (by norm_num) hlt)
      have h1 : n ≤ 2 ^ (j₁ + 1) * A_0 := le_trans hhi1 (Nat.min_le_right _ _)
      omega
    · have hpow : 2 ^ (j₂ + 1) * A_0 ≤ 2 ^ j₁ * A_0 :=
        Nat.mul_le_mul_right A_0 (Nat.pow_le_pow_right (by norm_num) hgt)
      have h2 : n ≤ 2 ^ (j₂ + 1) * A_0 := le_trans hhi2 (Nat.min_le_right _ _)
      omega
  exact ⟨hdisj, hpart J B_0 hB⟩

/-- Pointwise factorization & support properties of `vaughanLambdaFlat U V`:
for `1 ≤ U` and `1 ≤ V`:
1. `vaughanLambdaFlat U V n = ∑ m ∈ n.divisors, vaughanFlatBeta V m * vaughanFlatAlpha U (n / m)`,
   where `vaughanFlatBeta V = μ - μ_{≤ V}` and `vaughanFlatAlpha U = (Λ - Λ_{≤ U}) * ζ`;
2. `(m ≤ Nat.floor V → vaughanFlatBeta V m = 0)` and `|(μ - μ_{≤ V}) m| ≤ 1`;
3. `(k ≤ Nat.floor U → vaughanFlatAlpha U k = 0)` and `0 ≤ ((Λ - Λ_{≤ U}) * ζ) k ≤ Real.log k` (`1 ≤ k`). -/
lemma vaughanLambdaFlat_factorization_and_bounds {U V : ℝ} (_hU : 1 ≤ U) (_hV : 1 ≤ V) :
    let β_V : ℕ → ℝ := fun m =>
      ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - vaughanMoebiusLEV V) m
    let α_U : ℕ → ℝ := fun k =>
      ((ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k
    (∀ n : ℕ, vaughanLambdaFlat U V n = ∑ m ∈ n.divisors, β_V m * α_U (n / m)) ∧
    (∀ m : ℕ, (m ≤ Nat.floor V → β_V m = 0) ∧ |β_V m| ≤ 1) ∧
    (∀ k : ℕ, (k ≤ Nat.floor U → α_U k = 0) ∧
      (1 ≤ k → 0 ≤ α_U k ∧ α_U k ≤ Real.log (k : ℝ))) := by
  let β_V : ℕ → ℝ := fun m =>
    ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - vaughanMoebiusLEV V) m
  let α_U : ℕ → ℝ := fun k =>
    ((ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k
  have hfact : ∀ n : ℕ, vaughanLambdaFlat U V n = ∑ m ∈ n.divisors, β_V m * α_U (n / m) := by
    intro n
    unfold vaughanLambdaFlat
    rw [mul_comm ((ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)),
      ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun m k => β_V m * α_U k)]
  have hβ : ∀ m : ℕ, (m ≤ Nat.floor V → β_V m = 0) ∧ |β_V m| ≤ 1 := by
    intro m
    dsimp [β_V]
    unfold vaughanMoebiusLEV
    change ((m ≤ Nat.floor V →
        ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) m -
          (if 1 ≤ m ∧ m ≤ Nat.floor V then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0)) = 0) ∧
      |((ArithmeticFunction.moebius : ArithmeticFunction ℝ) m -
          (if 1 ≤ m ∧ m ≤ Nat.floor V then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0))| ≤ 1)
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · refine ⟨fun hmV => ?_, ?_⟩
      · rw [if_pos ⟨hm_pos, hmV⟩, ArithmeticFunction.intCoe_apply, sub_self]
      · by_cases hmV : m ≤ Nat.floor V
        · rw [if_pos ⟨hm_pos, hmV⟩, ArithmeticFunction.intCoe_apply, sub_self, abs_zero]
          exact zero_le_one
        · rw [if_neg (fun h => hmV h.2), sub_zero, ArithmeticFunction.intCoe_apply]
          by_cases hsf : Squarefree m
          · have h1 : (ArithmeticFunction.moebius m) ^ 2 = 1 :=
              ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
            have h2 : (((ArithmeticFunction.moebius m : ℤ) : ℝ)) ^ 2 ≤ 1 := by
              exact_mod_cast le_of_eq h1
            exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith only [h2])
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; norm_num
  have hα : ∀ k : ℕ, (k ≤ Nat.floor U → α_U k = 0) ∧
      (1 ≤ k → 0 ≤ α_U k ∧ α_U k ≤ Real.log (k : ℝ)) := by
    intro k
    change (k ≤ Nat.floor U →
        ((ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k = 0) ∧
      (1 ≤ k →
        0 ≤ ((ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k ∧
        ((ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k ≤ Real.log (k : ℝ))
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal
        (fun a b => (ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) a *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) b)]
    have hdiff_a : ∀ a : ℕ, 1 ≤ a →
        (ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) a =
          if Nat.floor U < a then ArithmeticFunction.vonMangoldt a else 0 := by
      intro a ha1
      change ArithmeticFunction.vonMangoldt a - vaughanLambdaLEU U a = _
      unfold vaughanLambdaLEU
      dsimp only [ArithmeticFunction.coe_mk]
      by_cases haU : a ≤ Nat.floor U
      · rw [if_pos ⟨ha1, haU⟩, if_neg (not_lt.mpr haU), sub_self]
      · rw [if_neg (fun h => haU h.2), if_pos (lt_of_not_ge haU), sub_zero]
    refine ⟨fun hkU => ?_, fun hk1 => ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      · refine Finset.sum_eq_zero fun a ha => ?_
        have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
        have ha_le : a ≤ Nat.floor U :=
          le_trans (Nat.le_of_dvd hk_pos (Nat.dvd_of_mem_divisors ha)) hkU
        rw [hdiff_a a ha1, if_neg (not_lt.mpr ha_le), zero_mul]
    · have hpt_a : ∀ a ∈ k.divisors,
          0 ≤ (ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) a *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (k / a) ∧
          (ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) a *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (k / a) ≤
            (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) a *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (k / a) := by
        intro a ha
        have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
        have hb_ne0 : k / a ≠ 0 :=
          Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hk1 (Nat.dvd_of_mem_divisors ha)) ha1)
        rw [hdiff_a a ha1, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
          if_neg hb_ne0, Nat.cast_one, mul_one, mul_one]
        split_ifs
        · exact ⟨ArithmeticFunction.vonMangoldt_nonneg, le_rfl⟩
        · exact ⟨le_rfl, ArithmeticFunction.vonMangoldt_nonneg⟩
      refine ⟨Finset.sum_nonneg fun a ha => (hpt_a a ha).1, ?_⟩
      calc (∑ a ∈ k.divisors,
            (ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) a *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (k / a))
          ≤ ∑ a ∈ k.divisors,
              (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) a *
                (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (k / a) :=
            Finset.sum_le_sum fun a ha => (hpt_a a ha).2
        _ = (ArithmeticFunction.vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k := by
            rw [ArithmeticFunction.mul_apply,
              Nat.sum_divisorsAntidiagonal
                (fun a b => ArithmeticFunction.vonMangoldt a *
                  (ArithmeticFunction.zeta : ArithmeticFunction ℝ) b)]
        _ = Real.log (k : ℝ) := by
            rw [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply]
  exact ⟨hfact, hβ, hα⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional Large-Conductor Type-II Vaughan Shell Bound**:
For any `2 ≤ x`, `2 ≤ U`, `2 ≤ V`, `1 ≤ D_0`, `1 ≤ Q ≤ x`, and `1 ≤ r` with `X := ⌊x⌋₊`:
`∑_{d ∈ Ioc ⌊D_0⌋ ⌊Q / r⌋} (1 / φ(d)) ∑_{ξ prim mod d} max_{1 ≤ K ≤ X} ‖∑_{1 ≤ n ≤ K, Coprime n r} Λ♭_{U, V}(n) ξ(n)‖ ≤
  3840 * ((x * (1 + Real.log x)^3) / D_0 +
          x * (1 + Real.log x)^4 * (1 / Real.sqrt U + 1 / Real.sqrt V) +
          (Q / r) * Real.sqrt x * (1 + Real.log x)^3)`. -/
theorem bv_lambdaFlat_large_conductor_bound
    {x U V D_0 Q : ℝ} {r : ℕ}
    (hx : 2 ≤ x) (hU2 : 2 ≤ U) (hV2 : 2 ≤ V)
    (hD0_ge1 : 1 ≤ D_0)
    (hQ_ge1 : 1 ≤ Q) (hQx : Q ≤ x) (hr1 : 1 ≤ r) :
    let X := Nat.floor x
    (∑ d ∈ Finset.Ioc (Nat.floor D_0) (Nat.floor (Q / (r : ℝ))),
      ((1 : ℝ) / (Nat.totient d : ℝ)) *
        ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive,
          ((Finset.Icc 1 X).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, (Nat.one_le_floor_iff x).mpr (by linarith only [hx])⟩⟩
            fun K =>
              ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
                ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)‖)) ≤
    3840 *
      ((x * (1 + Real.log x) ^ 3) / D_0 +
        x * (1 + Real.log x) ^ 4 * (1 / Real.sqrt U + 1 / Real.sqrt V) +
        (Q / (r : ℝ)) * Real.sqrt x * (1 + Real.log x) ^ 3) := by
  intro X
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hX_ge2 : 2 ≤ X := (Nat.le_floor_iff (le_of_lt hx_pos)).mpr hx
  have hX_le_x : (X : ℝ) ≤ x := Nat.floor_le (le_of_lt hx_pos)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num) hx)
  let L_x : ℝ := 1 + Real.log x
  have hLx_ge1 : 1 ≤ L_x := by dsimp [L_x]; linarith only [hlogx_pos]
  have hLx_pos : 0 < L_x := lt_of_lt_of_le zero_lt_one hLx_ge1
  have hLX_le_Lx : 1 + Real.log (X : ℝ) ≤ L_x :=
    add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr (by omega)) hX_le_x)
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hQr_le_X : Nat.floor (Q / (r : ℝ)) ≤ X := by
    have hQr_x : Q / (r : ℝ) ≤ x :=
      le_trans (div_le_self (by linarith only [hQ_ge1]) (by exact_mod_cast hr1)) hQx
    exact Nat.floor_mono hQr_x
  -- Check if the conductor range `Finset.Ioc ⌊D_0⌋ ⌊Q / r⌋` is empty!
  by_cases hD_empty : Nat.floor (Q / (r : ℝ)) ≤ Nat.floor D_0
  · have hempty : Finset.Ioc (Nat.floor D_0) (Nat.floor (Q / (r : ℝ))) = ∅ := by
      ext d; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]
    have hU_pos : 0 < U := lt_of_lt_of_le (by norm_num) hU2
    have hV_pos : 0 < V := lt_of_lt_of_le (by norm_num) hV2
    have hD0_pos : 0 < D_0 := lt_of_lt_of_le zero_lt_one hD0_ge1
    positivity
  push_neg at hD_empty
  -- Number of dyadic steps `J := ⌊2 * Real.log X⌋₊ + 1 ≤ 2 * L_x` satisfies `X ≤ 2 ^ J`!
  let J : ℕ := Nat.floor (2 * Real.log (X : ℝ)) + 1
  have hJ_le_2Lx : (J : ℝ) ≤ 2 * L_x := by
    dsimp [J, L_x]
    push_cast
    have h1 : ((Nat.floor (2 * Real.log (X : ℝ)) : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) :=
      Nat.floor_le (by positivity)
    have h2 : Real.log (X : ℝ) ≤ Real.log x :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) hX_le_x
    linarith only [h1, h2]
  have hX_le_2J : X ≤ 2 ^ J := by
    have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
      have he : Real.exp 1 < (2 : ℝ) ^ 2 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hl := Real.log_lt_log (Real.exp_pos 1) he
      rw [Real.log_exp, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
    have hJ_gt : 2 * Real.log (X : ℝ) < (J : ℝ) := by
      dsimp [J]; push_cast; exact Nat.lt_floor_add_one _
    have hlog_lt : Real.log (X : ℝ) < Real.log ((2 : ℝ) ^ J) := by
      rw [Real.log_pow]
      nlinarith only [hlog2_half, hJ_gt, Real.log_pos (by exact_mod_cast hX_ge2 : (1 : ℝ) < (X : ℝ))]
    have hexp_lt : (X : ℝ) < (2 : ℝ) ^ J := by
      rw [← Real.exp_log (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (X : ℝ)),
        ← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) J)]
      exact Real.exp_lt_exp.mpr hlog_lt
    exact le_of_lt (by exact_mod_cast hexp_lt)
  -- Unpack `vaughanLambdaFlat_factorization_and_bounds`!
  rcases vaughanLambdaFlat_factorization_and_bounds (le_trans (by norm_num) hU2) (le_trans (by norm_num) hV2)
    with ⟨hflat_eq, hβ_prop, hα_prop⟩
  dsimp only at hflat_eq hβ_prop hα_prop
  let β_r : ℕ → ℂ := fun m =>
    if Nat.Coprime m r then
      ((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - vaughanMoebiusLEV V) m : ℝ) : ℂ)
    else 0
  let α_r : ℕ → ℂ := fun k =>
    if Nat.Coprime k r then
      ((((ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k : ℝ) : ℂ)
    else 0
  let V_fl : ℕ := Nat.floor V
  let U_fl : ℕ := Nat.floor U
  have hVfl_pos : 1 ≤ V_fl := (Nat.one_le_floor_iff V).mpr (le_trans (by norm_num) hV2)
  have hUfl_pos : 1 ≤ U_fl := (Nat.one_le_floor_iff U).mpr (le_trans (by norm_num) hU2)
  have hV_half : V / 2 ≤ (V_fl : ℝ) := by
    have hlt : V - 1 < (V_fl : ℝ) := Nat.sub_one_lt_floor V
    linarith only [hlt, hV2]
  have hU_half : U / 2 ≤ (U_fl : ℝ) := by
    have hlt : U - 1 < (U_fl : ℝ) := Nat.sub_one_lt_floor U
    linarith only [hlt, hU2]
  -- Dyadic `M`-shells `MBlock j = Finset.Ioc (2 ^ j * V_fl) (min X (2 ^ (j + 1) * V_fl))` for `j < J`!
  have hX_le_2JV : X ≤ 2 ^ J * V_fl := le_trans hX_le_2J (Nat.le_mul_of_pos_right _ hVfl_pos)
  rcases finset_Ioc_dyadic_partition hVfl_pos hX_le_2JV with ⟨hM_disj, hM_part⟩
  let MBlock : ℕ → Finset ℕ := fun j =>
    Finset.Ioc (2 ^ j * V_fl) (min X (2 ^ (j + 1) * V_fl))
  -- For any `1 ≤ K ≤ X` and character `ξ mod d`, rewrite `∑_{1 ≤ n ≤ K, Coprime n r} Λ♭(n) ξ(n)` as the sum over `j < J`!
  have hchar_M_decomp : ∀ {d : ℕ} (ξ : DirichletCharacter ℂ d) (K : ℕ), K ∈ Finset.Icc 1 X →
      (∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
        ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)) =
      ∑ j ∈ (Finset.range J).filter (fun j => (2 ^ j * V_fl) * U_fl < X),
        ∑ m ∈ Finset.Icc 1 (min X (2 ^ (j + 1) * V_fl)),
          ∑ k ∈ (Finset.Icc 1 (X / (2 ^ j * V_fl + 1))).filter (fun k => m * k ≤ K),
            ((if m ∈ MBlock j then β_r m else 0) * α_r k * ξ ((m * k : ℕ) : ZMod d)) := by
    intro d ξ K hK
    have hKX : K ≤ X := (Finset.mem_Icc.mp hK).2
    -- First expand `Λ♭(n)` into `(m, k) ∈ Ioc V_fl X ×ˢ Ioc U_fl X` with `m * k ≤ K`!
    have hstep1 :
        (∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
          ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)) =
        ∑ m ∈ Finset.Ioc V_fl X,
          ∑ k ∈ (Finset.Icc 1 X).filter (fun k => m * k ≤ K),
            β_r m * α_r k * ξ ((m * k : ℕ) : ZMod d) := by
      -- Swap `(n ∈ Icc 1 K, m ∈ n.divisors)` to `(m ∈ Icc 1 K, k ∈ Icc 1 (K / m))` and extend to `Icc 1 X`!
      let LSet := ((Finset.Icc 1 K).filter (fun n => Nat.Coprime n r)).sigma (fun n => n.divisors)
      have hL_eq :
          (∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
            ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)) =
          ∑ p ∈ LSet,
            ((((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - vaughanMoebiusLEV V) p.2) *
              (((ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) *
                (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (p.1 / p.2)) : ℝ) : ℂ) *
              ξ (p.1 : ZMod d)) := by
        dsimp only [LSet]
        rw [Finset.sum_sigma]
        simp_rw [hflat_eq, Complex.ofReal_sum, Finset.sum_mul]
      rw [hL_eq]
      let RSet := (Finset.Icc 1 X).sigma
        (fun m => (Finset.Icc 1 X).filter (fun k => m * k ≤ K ∧ Nat.Coprime (m * k) r))
      have hbij_LR :
          (∑ p ∈ LSet,
            ((((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - vaughanMoebiusLEV V) p.2) *
              (((ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) *
                (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (p.1 / p.2)) : ℝ) : ℂ) *
              ξ (p.1 : ZMod d))) =
          ∑ q_p ∈ RSet,
            ((((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - vaughanMoebiusLEV V) q_p.1) *
              (((ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) *
                (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) q_p.2) : ℝ) : ℂ) *
              ξ ((q_p.1 * q_p.2 : ℕ) : ZMod d)) := by
        symm
        refine Finset.sum_bij (fun q_p _ => (⟨q_p.1 * q_p.2, q_p.1⟩ : Σ _ : ℕ, ℕ))
          (fun ⟨m, k⟩ hq => by
            rcases Finset.mem_sigma.mp hq with ⟨hm_icc, hk_f⟩
            rcases Finset.mem_filter.mp hk_f with ⟨hk_icc, hmkK, hcp⟩
            have hmk1 : 1 ≤ m * k := Nat.mul_pos (Finset.mem_Icc.mp hm_icc).1 (Finset.mem_Icc.mp hk_icc).1
            exact Finset.mem_sigma.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmk1, hmkK⟩, hcp⟩,
               Nat.mem_divisors.mpr ⟨dvd_mul_right m k, Nat.ne_of_gt hmk1⟩⟩)
          (fun ⟨m₁, k₁⟩ h₁ ⟨m₂, k₂⟩ _ heq => by
            have hm_eq : m₁ = m₂ := congrArg Sigma.snd heq
            have hp_eq : m₁ * k₁ = m₂ * k₂ := congrArg Sigma.fst heq
            subst hm_eq
            have hm_pos : 0 < m₁ := (Finset.mem_Icc.mp (Finset.mem_sigma.mp h₁).1).1
            have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left hm_pos hp_eq
            subst hk_eq; rfl)
          (fun ⟨n, m⟩ hp => by
            rcases Finset.mem_sigma.mp hp with ⟨hn_f, hm_div⟩
            rcases Finset.mem_filter.mp hn_f with ⟨hn_icc, hcp⟩
            rcases Finset.mem_Icc.mp hn_icc with ⟨hn1, hnK⟩
            have hm_dvd : m ∣ n := Nat.dvd_of_mem_divisors hm_div
            have hm1 : 1 ≤ m := Nat.pos_of_mem_divisors hm_div
            have hmX : m ≤ X := le_trans (Nat.le_of_dvd hn1 hm_dvd) (le_trans hnK hKX)
            let k := n / m
            have hmk : m * k = n := Nat.mul_div_cancel' hm_dvd
            have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd hn1 hm_dvd) hm1
            have hkX : k ≤ X := le_trans (Nat.div_le_self n m) (le_trans hnK hKX)
            refine ⟨⟨m, k⟩, Finset.mem_sigma.mpr
              ⟨Finset.mem_Icc.mpr ⟨hm1, hmX⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkX⟩, hmk.symm ▸ hnK, hmk.symm ▸ hcp⟩⟩, ?_⟩
            dsimp only; rw [hmk])
          (fun ⟨m, k⟩ hq => by
            have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hq).1).1
            dsimp only; rw [Nat.mul_div_right k hm_pos])
      rw [hbij_LR]
      dsimp only [RSet]
      rw [Finset.sum_sigma]
      -- Absorb `Nat.Coprime (m * k) r ↔ Nat.Coprime m r ∧ Nat.Coprime k r` into `β_r m * α_r k` and drop `m ≤ V_fl`!
      have hrewrite_m : ∀ m ∈ Finset.Icc 1 X,
          (∑ k ∈ (Finset.Icc 1 X).filter (fun k => m * k ≤ K ∧ Nat.Coprime (m * k) r),
            ((((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - vaughanMoebiusLEV V) m) *
              (((ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) *
                (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k) : ℝ) : ℂ) *
              ξ ((m * k : ℕ) : ZMod d))) =
          ∑ k ∈ (Finset.Icc 1 X).filter (fun k => m * k ≤ K),
            β_r m * α_r k * ξ ((m * k : ℕ) : ZMod d) := by
        intro m _
        simp_rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [β_r, α_r]
        by_cases hmk : m * k ≤ K
        · by_cases hcm : Nat.Coprime m r <;> by_cases hck : Nat.Coprime k r
          · have hcmk : Nat.Coprime (m * k) r := Nat.Coprime.mul_left hcm hck
            rw [if_pos ⟨hmk, hcmk⟩, if_pos hmk, if_pos hcm, if_pos hck, Complex.ofReal_mul]
          · have hncmk : ¬ Nat.Coprime (m * k) r := fun h => hck (Nat.coprime_mul_iff_left.mp h).2
            rw [if_pos hmk, if_neg (fun h => hncmk h.2), if_neg hck, mul_zero, zero_mul]
          · have hncmk : ¬ Nat.Coprime (m * k) r := fun h => hcm (Nat.coprime_mul_iff_left.mp h).1
            rw [if_pos hmk, if_neg (fun h => hncmk h.2), if_neg hcm, zero_mul, zero_mul]
          · have hncmk : ¬ Nat.Coprime (m * k) r := fun h => hcm (Nat.coprime_mul_iff_left.mp h).1
            rw [if_pos hmk, if_neg (fun h => hncmk h.2), if_neg hcm, zero_mul, zero_mul]
        · rw [if_neg (fun h => hmk h.1), if_neg hmk]
      rw [Finset.sum_congr rfl hrewrite_m]
      -- Drop `m ≤ V_fl` since `β_r m = 0` for `m ≤ V_fl`!
      symm
      refine Finset.sum_subset
        (fun m hm => Finset.mem_Icc.mpr
          ⟨le_trans hVfl_pos (le_of_lt (Finset.mem_Ioc.mp hm).1), (Finset.mem_Ioc.mp hm).2⟩)
        fun m hm hnot_ioc => ?_
      have hm_le_V : m ≤ V_fl := by
        have hmX := (Finset.mem_Icc.mp hm).2
        by_contra hgt; exact hnot_ioc (Finset.mem_Ioc.mpr ⟨lt_of_not_ge hgt, hmX⟩)
      have hβ0 : β_r m = 0 := by
        dsimp [β_r]; rw [(hβ_prop m).1 hm_le_V]; simp
      simp [hβ0]
    rw [hstep1, hM_part, Finset.sum_biUnion (fun j₁ h1 j₂ h2 hne => hM_disj j₁ h1 j₂ h2 hne)]
    -- Drop `j ∈ Finset.range J` with `X ≤ (2 ^ j * V_fl) * U_fl` (where every `m ∈ MBlock j` and `k > U_fl` has `m * k > X ≥ K`!)
    have hdrop_j :
        (∑ j ∈ Finset.range J,
          ∑ m ∈ MBlock j,
            ∑ k ∈ (Finset.Icc 1 X).filter (fun k => m * k ≤ K),
              β_r m * α_r k * ξ ((m * k : ℕ) : ZMod d)) =
        ∑ j ∈ (Finset.range J).filter (fun j => (2 ^ j * V_fl) * U_fl < X),
          ∑ m ∈ MBlock j,
            ∑ k ∈ (Finset.Icc 1 X).filter (fun k => m * k ≤ K),
              β_r m * α_r k * ξ ((m * k : ℕ) : ZMod d) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot_f => ?_
      have hge_X : X ≤ (2 ^ j * V_fl) * U_fl :=
        not_lt.mp fun hlt => hnot_f (Finset.mem_filter.mpr ⟨hj, hlt⟩)
      refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k hk => ?_
      have hm_gt : 2 ^ j * V_fl < m := (Finset.mem_Ioc.mp hm).1
      have hmk_le : m * k ≤ K := (Finset.mem_filter.mp hk).2
      have hk_le_U : k ≤ U_fl := by
        by_contra hgt
        have hk_gt : U_fl < k := lt_of_not_ge hgt
        have hprod_gt : (2 ^ j * V_fl) * U_fl < m * k :=
          Nat.mul_lt_mul_of_lt_of_lt hm_gt hk_gt
        omega
      have hα0 : α_r k = 0 := by
        change (if Nat.Coprime k r then
          ((((ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k : ℝ) : ℂ) else 0) = 0
        rw [(hα_prop k).1 hk_le_U]; simp
      rw [hα0, mul_zero, zero_mul]
    rw [hdrop_j]
    -- For each active `j`, rewrite `m ∈ MBlock j` as `m ∈ Icc 1 (min X (2^(j+1) * V_fl))` with indicator,
    -- and restrict `k ∈ Icc 1 X` with `m * k ≤ K` (`m ≥ 2^j * V_fl + 1`) to `k ∈ Icc 1 (X / (2^j * V_fl + 1))`!
    refine Finset.sum_congr rfl fun j _ => ?_
    have hM_sub : MBlock j ⊆ Finset.Icc 1 (min X (2 ^ (j + 1) * V_fl)) := fun m hm =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hm).1; omega, (Finset.mem_Ioc.mp hm).2⟩
    have hrestrict_k : ∀ m ∈ MBlock j,
        (Finset.Icc 1 X).filter (fun k => m * k ≤ K) =
          (Finset.Icc 1 (X / (2 ^ j * V_fl + 1))).filter (fun k => m * k ≤ K) := by
      intro m hm
      have hm_lo : 2 ^ j * V_fl + 1 ≤ m := (Finset.mem_Ioc.mp hm).1
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hk1, _⟩, hmkK⟩
        have hk_div : k ≤ X / (2 ^ j * V_fl + 1) := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          calc k * (2 ^ j * V_fl + 1) = (2 ^ j * V_fl + 1) * k := Nat.mul_comm _ _
            _ ≤ m * k := Nat.mul_le_mul_right k hm_lo
            _ ≤ X := le_trans hmkK hKX
        exact ⟨⟨hk1, hk_div⟩, hmkK⟩
      · rintro ⟨⟨hk1, hk_div⟩, hmkK⟩
        exact ⟨⟨hk1, le_trans hk_div (Nat.div_le_self _ _)⟩, hmkK⟩
    rw [Finset.sum_congr rfl (fun m hm => by rw [hrestrict_k m hm])]
    symm
    have hite_m :
        (∑ m ∈ Finset.Icc 1 (min X (2 ^ (j + 1) * V_fl)),
          ∑ k ∈ (Finset.Icc 1 (X / (2 ^ j * V_fl + 1))).filter (fun k => m * k ≤ K),
            (if m ∈ MBlock j then β_r m else 0) * α_r k * ξ ((m * k : ℕ) : ZMod d)) =
        ∑ m ∈ (Finset.Icc 1 (min X (2 ^ (j + 1) * V_fl))).filter (fun m => m ∈ MBlock j),
          ∑ k ∈ (Finset.Icc 1 (X / (2 ^ j * V_fl + 1))).filter (fun k => m * k ≤ K),
            β_r m * α_r k * ξ ((m * k : ℕ) : ZMod d) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m ∈ MBlock j <;> simp [hm]
    have hfilt_eq :
        (Finset.Icc 1 (min X (2 ^ (j + 1) * V_fl))).filter (fun m => m ∈ MBlock j) = MBlock j := by
      ext m
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hM_sub h, h⟩⟩
    rw [hite_m, hfilt_eq]
  -- Dyadic conductor `D`-shells on `Finset.Ioc (Nat.floor D_0) (Nat.floor (Q / r))`!
  let D_fl : ℕ := Nat.floor D_0
  let Qr_fl : ℕ := Nat.floor (Q / (r : ℝ))
  have hDfl_pos : 1 ≤ D_fl := (Nat.one_le_floor_iff D_0).mpr hD0_ge1
  have hD0_half : D_0 / 2 ≤ (D_fl : ℝ) := by
    by_cases hD0_2 : 2 ≤ D_0
    · have hlt : D_0 - 1 < (D_fl : ℝ) := Nat.sub_one_lt_floor D_0
      linarith only [hlt, hD0_2]
    · have : (1 : ℝ) ≤ (D_fl : ℝ) := by exact_mod_cast hDfl_pos
      linarith only [hD0_2, this]
  have hQr_le_2JD : Qr_fl ≤ 2 ^ J * D_fl :=
    le_trans hQr_le_X (le_trans hX_le_2J (Nat.le_mul_of_pos_right _ hDfl_pos))
  rcases finset_Ioc_dyadic_partition hDfl_pos hQr_le_2JD with ⟨hD_disj, hD_part⟩
  let DBlock : ℕ → Finset ℕ := fun s =>
    Finset.Ioc (2 ^ s * D_fl) (min Qr_fl (2 ^ (s + 1) * D_fl))
  let ActiveS := (Finset.range J).filter (fun s => 2 ^ s * D_fl < Qr_fl)
  let ActiveJ := (Finset.range J).filter (fun j => (2 ^ j * V_fl) * U_fl < X)
  -- Apply `large_sieve_hyperbolic_bilinear_unconditional` on each pair `(s ∈ ActiveS, j ∈ ActiveJ)`!
  have hbox_sj : ∀ s ∈ ActiveS, ∀ j ∈ ActiveJ,
      (∑ d ∈ DBlock s,
        ((1 : ℝ) / (Nat.totient d : ℝ)) *
          ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ((Finset.Icc 1 X).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun K =>
              ‖∑ m ∈ Finset.Icc 1 (min X (2 ^ (j + 1) * V_fl)),
                ∑ k ∈ (Finset.Icc 1 (X / (2 ^ j * V_fl + 1))).filter (fun k => m * k ≤ K),
                  ((if m ∈ MBlock j then β_r m else 0) * α_r k * ξ ((m * k : ℕ) : ZMod d))‖)) ≤
      360 * L_x ^ 2 *
        (x / (((2 ^ s * D_fl : ℕ) : ℝ)) +
          2 * x * (1 / Real.sqrt U + 1 / Real.sqrt V) +
          2 * (((2 ^ s * D_fl : ℕ) : ℝ)) * Real.sqrt x) := by
    intro s hs j hj
    have hs_lt_Qr : 2 ^ s * D_fl < Qr_fl := (Finset.mem_filter.mp hs).2
    have hj_lt_X : (2 ^ j * V_fl) * U_fl < X := (Finset.mem_filter.mp hj).2
    let D_s : ℕ := 2 ^ s * D_fl
    let D_top : ℕ := min Qr_fl (2 ^ (s + 1) * D_fl)
    have hDs_pos : 1 ≤ D_s := Nat.mul_pos (Nat.pow_pos (by norm_num)) hDfl_pos
    have hDs_pos_r : (0 : ℝ) < (D_s : ℝ) := Nat.cast_pos.mpr hDs_pos
    have hDtop_ge1 : (1 : ℝ) ≤ (D_top : ℝ) := by
      have : 1 ≤ D_top := le_min (by omega) (Nat.mul_pos (Nat.pow_pos (by norm_num)) hDfl_pos)
      exact_mod_cast this
    have hDtop_le_X : (D_top : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast le_trans (Nat.min_le_left _ _) hQr_le_X
    have hDtop_le_2Ds : (D_top : ℝ) ≤ 2 * (D_s : ℝ) := by
      have hnat : D_top ≤ 2 * D_s := by
        dsimp [D_top, D_s]; rw [pow_succ', mul_assoc]; exact Nat.min_le_right _ _
      exact_mod_cast hnat
    let M_j : ℕ := 2 ^ j * V_fl
    have hMj_pos : 1 ≤ M_j := Nat.mul_pos (Nat.pow_pos (by norm_num)) hVfl_pos
    have hMj_pos_r : (0 : ℝ) < (M_j : ℝ) := Nat.cast_pos.mpr hMj_pos
    let M_0 : ℕ := min X (2 ^ (j + 1) * V_fl)
    let N_0 : ℕ := X / (M_j + 1)
    have hM0_pos : 1 ≤ M_0 := le_min (by omega) (Nat.mul_pos (Nat.pow_pos (by norm_num)) hVfl_pos)
    have hM0_le_X : M_0 ≤ X := Nat.min_le_left _ _
    have hM0_le_2Mj : (M_0 : ℝ) ≤ 2 * (M_j : ℝ) := by
      have hnat : M_0 ≤ 2 * M_j := by
        dsimp [M_0, M_j]; rw [pow_succ', mul_assoc]; exact Nat.min_le_right _ _
      exact_mod_cast hnat
    have hN0_pos : 1 ≤ N_0 := by
      dsimp [N_0, M_j]
      refine Nat.div_pos ?_ (by omega)
      -- `(2 ^ j * V_fl) * U_fl < X` with `1 ≤ U_fl` implies `2 ^ j * V_fl + 1 ≤ X`!
      have : 2 ^ j * V_fl ≤ (2 ^ j * V_fl) * U_fl := Nat.le_mul_of_pos_right _ hUfl_pos
      omega
    have hN0_le_X : N_0 ≤ X := Nat.div_le_self _ _
    have hN0_le_quot : (N_0 : ℝ) ≤ x / (M_j : ℝ) := by
      rw [le_div_iff₀ hMj_pos_r]
      have hnat : N_0 * M_j ≤ X :=
        le_trans (Nat.mul_le_mul_left N_0 (Nat.le_succ M_j)) (Nat.div_mul_le_self X (M_j + 1))
      exact le_trans (by exact_mod_cast hnat) hX_le_x
    -- Bound `‖β|_{MBlock j}‖₂ ≤ √(2 * M_j)` and `‖α|_{[1, N_0]}‖₂ ≤ √(x / M_j) * L_x`!
    let f_j : ℕ → ℂ := fun m => if m ∈ MBlock j then β_r m else 0
    have hfj_L2 : Real.sqrt (∑ m ∈ Finset.Icc 1 M_0, ‖f_j m‖ ^ 2) ≤ Real.sqrt (2 * (M_j : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      have hpt : ∀ m ∈ Finset.Icc 1 M_0, ‖f_j m‖ ^ 2 ≤ if m ∈ MBlock j then (1 : ℝ) else 0 := by
        intro m _
        dsimp [f_j, β_r]
        by_cases hm : m ∈ MBlock j
        · rw [if_pos hm]
          split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs]
            exact pow_le_one₀ (abs_nonneg _) (hβ_prop m).2
          · simp
        · simp [hm]
      calc (∑ m ∈ Finset.Icc 1 M_0, ‖f_j m‖ ^ 2)
          ≤ ∑ m ∈ Finset.Icc 1 M_0, (if m ∈ MBlock j then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hpt
        _ = (((Finset.Icc 1 M_0).filter (fun m => m ∈ MBlock j)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((MBlock j).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (fun m hm => (Finset.mem_filter.mp hm).2)
        _ ≤ (M_j : ℝ) := by
            dsimp [MBlock]
            rw [Nat.card_Ioc]
            have hcard_le : min X (2 ^ (j + 1) * V_fl) - 2 ^ j * V_fl ≤ M_j := by
              have : min X (2 ^ (j + 1) * V_fl) ≤ 2 * M_j := by
                dsimp [M_j]; rw [pow_succ', mul_assoc]; exact Nat.min_le_right _ _
              dsimp [M_j] at this ⊢; omega
            exact_mod_cast hcard_le
        _ ≤ 2 * (M_j : ℝ) := by linarith only [hMj_pos_r]
    have hα_L2 : Real.sqrt (∑ k ∈ Finset.Icc 1 N_0, ‖α_r k‖ ^ 2) ≤
        Real.sqrt (x / (M_j : ℝ)) * L_x := by
      rw [← Real.sqrt_sq (le_of_lt hLx_pos), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hpt : ∀ k ∈ Finset.Icc 1 N_0, ‖α_r k‖ ^ 2 ≤ L_x ^ 2 := by
        intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
        change ‖if Nat.Coprime k r then
          ((((ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k : ℝ) : ℂ) else 0‖ ^ 2 ≤ L_x ^ 2
        split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs]
          rcases (hα_prop k).2 hk1 with ⟨hα_nn, hα_le⟩
          rw [abs_of_nonneg hα_nn]
          have hlogk : Real.log (k : ℝ) ≤ L_x := by
            have hk_x : (k : ℝ) ≤ x :=
              le_trans (by exact_mod_cast le_trans hkN hN0_le_X) hX_le_x
            have h1 := Real.log_le_log (Nat.cast_pos.mpr hk1) hk_x
            dsimp [L_x]; linarith only [h1]
          exact pow_le_pow_left₀ hα_nn (le_trans hα_le hlogk) 2
        · simp; positivity
      calc (∑ k ∈ Finset.Icc 1 N_0, ‖α_r k‖ ^ 2)
          ≤ ∑ _k ∈ Finset.Icc 1 N_0, L_x ^ 2 := Finset.sum_le_sum hpt
        _ = (N_0 : ℝ) * L_x ^ 2 := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ (x / (M_j : ℝ)) * L_x ^ 2 := mul_le_mul_of_nonneg_right hN0_le_quot (sq_nonneg _)
    have hnorm_prod :
        Real.sqrt (∑ m ∈ Finset.Icc 1 M_0, ‖f_j m‖ ^ 2) *
          Real.sqrt (∑ k ∈ Finset.Icc 1 N_0, ‖α_r k‖ ^ 2) ≤
        Real.sqrt (2 * x) * L_x := by
      calc Real.sqrt (∑ m ∈ Finset.Icc 1 M_0, ‖f_j m‖ ^ 2) *
            Real.sqrt (∑ k ∈ Finset.Icc 1 N_0, ‖α_r k‖ ^ 2)
          ≤ Real.sqrt (2 * (M_j : ℝ)) * (Real.sqrt (x / (M_j : ℝ)) * L_x) :=
            mul_le_mul hfj_L2 hα_L2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = (Real.sqrt (2 * (M_j : ℝ)) * Real.sqrt (x / (M_j : ℝ))) * L_x := by ring
        _ = Real.sqrt (2 * x) * L_x := by
            rw [← Real.sqrt_mul (by positivity)]
            congr 2
            have hM_ne : (M_j : ℝ) ≠ 0 := ne_of_gt hMj_pos_r
            field_simp
    -- Bound `(1 / φ(d)) ≤ (1 / D_s) * (d / φ(d))` on `d ∈ DBlock s` and invoke `large_sieve_hyperbolic_bilinear_unconditional`!
    have hLS := large_sieve_hyperbolic_bilinear_unconditional
      hX_ge2 hM0_pos hM0_le_X hN0_pos hN0_le_X (Q' := (D_top : ℝ)) hDtop_ge1 hDtop_le_X f_j α_r
    rw [Nat.floor_natCast] at hLS
    have hDBlock_sub : DBlock s ⊆ Finset.Ioc 0 D_top := fun d hd =>
      Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le (by positivity) (Finset.mem_Ioc.mp hd).1, (Finset.mem_Ioc.mp hd).2⟩
    have hshell_LS :
        (∑ d ∈ DBlock s,
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                DirichletCharacter.IsPrimitive,
              ((Finset.Icc 1 X).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun K =>
                ‖∑ m ∈ Finset.Icc 1 M_0,
                  ∑ k ∈ (Finset.Icc 1 N_0).filter (fun k => m * k ≤ K),
                    f_j m * α_r k * ξ ((m * k : ℕ) : ZMod d)‖)) ≤
        (1 / (D_s : ℝ)) *
          (120 * L_x * Real.sqrt (((M_0 : ℝ) + (D_top : ℝ) ^ 2) * ((N_0 : ℝ) + (D_top : ℝ) ^ 2)) *
            (Real.sqrt (2 * x) * L_x)) := by
      have h1 :
          (∑ d ∈ DBlock s,
            ((1 : ℝ) / (Nat.totient d : ℝ)) *
              ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                  DirichletCharacter.IsPrimitive,
                ((Finset.Icc 1 X).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun K =>
                  ‖∑ m ∈ Finset.Icc 1 M_0,
                    ∑ k ∈ (Finset.Icc 1 N_0).filter (fun k => m * k ≤ K),
                      f_j m * α_r k * ξ ((m * k : ℕ) : ZMod d)‖)) ≤
          (1 / (D_s : ℝ)) *
            ∑ d ∈ Finset.Ioc 0 D_top,
              ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                  DirichletCharacter.IsPrimitive,
                ((d : ℝ) / (Nat.totient d : ℝ)) *
                  ((Finset.Icc 1 X).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun K =>
                    ‖∑ m ∈ Finset.Icc 1 M_0,
                      ∑ k ∈ (Finset.Icc 1 N_0).filter (fun k => m * k ≤ K),
                        f_j m * α_r k * ξ ((m * k : ℕ) : ZMod d)‖) := by
        rw [Finset.mul_sum]
        have h1_mem_X : (1 : ℕ) ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have hsup_nn : ∀ {d' : ℕ} (ξ' : DirichletCharacter ℂ d'),
            0 ≤ (Finset.Icc 1 X).sup' ⟨1, h1_mem_X⟩ (fun K =>
              ‖∑ m ∈ Finset.Icc 1 M_0,
                ∑ k ∈ (Finset.Icc 1 N_0).filter (fun k => m * k ≤ K),
                  f_j m * α_r k * ξ' ((m * k : ℕ) : ZMod d')‖) := fun ξ' =>
          le_trans (norm_nonneg _)
            (Finset.le_sup'
              (f := fun K => ‖∑ m ∈ Finset.Icc 1 M_0,
                ∑ k ∈ (Finset.Icc 1 N_0).filter (fun k => m * k ≤ K),
                  f_j m * α_r k * ξ' ((m * k : ℕ) : ZMod _)‖) h1_mem_X)
        refine le_trans (Finset.sum_le_sum fun d hd => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg hDBlock_sub
            (fun _ _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun ξ' _ =>
              mul_nonneg (by positivity) (hsup_nn ξ'))))
        have hd_gt : (D_s : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_Ioc.mp hd).1
        have htot_d_pos : (0 : ℝ) < (Nat.totient d : ℝ) :=
          Nat.cast_pos.mpr (Nat.totient_pos.mpr (by have := (Finset.mem_Ioc.mp hd).1; omega))
        have hrat_d : (1 : ℝ) / (Nat.totient d : ℝ) ≤ (1 / (D_s : ℝ)) * ((d : ℝ) / (Nat.totient d : ℝ)) := by
          rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ htot_d_pos (mul_pos htot_d_pos hDs_pos_r)]
          nlinarith only [hd_gt, htot_d_pos]
        rw [← Finset.mul_sum, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hrat_d
          (Finset.sum_nonneg fun ξ' _ => hsup_nn ξ')
      refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine le_trans hLS ?_
      rw [mul_assoc (120 * (1 + Real.log (X : ℝ)) * _)]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLX_le_Lx (by norm_num))
          (Real.sqrt_nonneg _))
        hnorm_prod
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (by positivity)
    -- Bound `M_j ≤ 2 * x / U` and `x / M_j ≤ 2 * x / V`, and unpack `√(...)`!
    have hMj_le_2xU : (M_j : ℝ) ≤ 2 * x / U := by
      have hU_pos : 0 < U := lt_of_lt_of_le (by norm_num) hU2
      rw [le_div_iff₀ hU_pos]
      have h1 : (M_j : ℝ) * (U_fl : ℝ) ≤ x :=
        le_trans (by exact_mod_cast le_of_lt hj_lt_X) hX_le_x
      calc (M_j : ℝ) * U ≤ (M_j : ℝ) * (2 * (U_fl : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hU_half]) (le_of_lt hMj_pos_r)
        _ = 2 * ((M_j : ℝ) * (U_fl : ℝ)) := by ring
        _ ≤ 2 * x := by linarith only [h1]
    have hxMj_le_2xV : x / (M_j : ℝ) ≤ 2 * x / V := by
      have hV_pos : 0 < V := lt_of_lt_of_le (by norm_num) hV2
      have hV_le_2Mj : V ≤ 2 * (M_j : ℝ) := by
        have hVfl_le_Mj : (V_fl : ℝ) ≤ (M_j : ℝ) := by
          exact_mod_cast (Nat.le_mul_of_pos_left V_fl (Nat.pow_pos (by norm_num)) : V_fl ≤ M_j)
        linarith only [hV_half, hVfl_le_Mj]
      rw [div_le_div_iff₀ hMj_pos_r hV_pos]
      nlinarith only [hV_le_2Mj, hx_pos]
    -- `√(((M_0 + D_top^2) * (N_0 + D_top^2))) * √(2 * x)` unpacked via `(A + B)^2`!
    have hsqrt_unpack :
        (1 / (D_s : ℝ)) *
          (Real.sqrt (((M_0 : ℝ) + (D_top : ℝ) ^ 2) * ((N_0 : ℝ) + (D_top : ℝ) ^ 2)) *
            Real.sqrt (2 * x)) ≤
        3 * (x / (D_s : ℝ) +
          2 * x * (1 / Real.sqrt U + 1 / Real.sqrt V) +
          2 * (D_s : ℝ) * Real.sqrt x) := by
      have hU_pos : 0 < U := lt_of_lt_of_le (by norm_num) hU2
      have hV_pos : 0 < V := lt_of_lt_of_le (by norm_num) hV2
      -- Bound `(M_0 + D_top^2) * (N_0 + D_top^2) * (2 * x)` inside `Real.sqrt`!
      have hprod_in :
          ((M_0 : ℝ) + (D_top : ℝ) ^ 2) * ((N_0 : ℝ) + (D_top : ℝ) ^ 2) * (2 * x) ≤
            4 * x ^ 2 + 32 * x ^ 2 * (D_s : ℝ) ^ 2 / U + 16 * x ^ 2 * (D_s : ℝ) ^ 2 / V +
              32 * x * (D_s : ℝ) ^ 4 := by
        have h1 : ((M_0 : ℝ) + (D_top : ℝ) ^ 2) * ((N_0 : ℝ) + (D_top : ℝ) ^ 2) ≤
            (2 * (M_j : ℝ) + 4 * (D_s : ℝ) ^ 2) * (x / (M_j : ℝ) + 4 * (D_s : ℝ) ^ 2) := by
          have hD2 : (D_top : ℝ) ^ 2 ≤ 4 * (D_s : ℝ) ^ 2 := by
            calc (D_top : ℝ) ^ 2 ≤ (2 * (D_s : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hDtop_le_2Ds 2
              _ = 4 * (D_s : ℝ) ^ 2 := by ring
          exact mul_le_mul (add_le_add hM0_le_2Mj hD2) (add_le_add hN0_le_quot hD2)
            (by positivity) (by positivity)
        have h2 : (2 * (M_j : ℝ) + 4 * (D_s : ℝ) ^ 2) * (x / (M_j : ℝ) + 4 * (D_s : ℝ) ^ 2) =
            2 * x + 8 * (M_j : ℝ) * (D_s : ℝ) ^ 2 + 4 * (x / (M_j : ℝ)) * (D_s : ℝ) ^ 2 +
              16 * (D_s : ℝ) ^ 4 := by
          have hM_ne : (M_j : ℝ) ≠ 0 := ne_of_gt hMj_pos_r
          field_simp; ring
        have h3 : 2 * x + 8 * (M_j : ℝ) * (D_s : ℝ) ^ 2 + 4 * (x / (M_j : ℝ)) * (D_s : ℝ) ^ 2 +
              16 * (D_s : ℝ) ^ 4 ≤
            2 * x + 16 * x * (D_s : ℝ) ^ 2 / U + 8 * x * (D_s : ℝ) ^ 2 / V + 16 * (D_s : ℝ) ^ 4 := by
          have ha : 8 * (M_j : ℝ) * (D_s : ℝ) ^ 2 ≤ 16 * x * (D_s : ℝ) ^ 2 / U := by
            calc 8 * (M_j : ℝ) * (D_s : ℝ) ^ 2 ≤ 8 * (2 * x / U) * (D_s : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMj_le_2xU (by norm_num)) (sq_nonneg _)
              _ = 16 * x * (D_s : ℝ) ^ 2 / U := by ring
          have hb : 4 * (x / (M_j : ℝ)) * (D_s : ℝ) ^ 2 ≤ 8 * x * (D_s : ℝ) ^ 2 / V := by
            calc 4 * (x / (M_j : ℝ)) * (D_s : ℝ) ^ 2 ≤ 4 * (2 * x / V) * (D_s : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxMj_le_2xV (by norm_num)) (sq_nonneg _)
              _ = 8 * x * (D_s : ℝ) ^ 2 / V := by ring
          linarith only [ha, hb]
        calc ((M_0 : ℝ) + (D_top : ℝ) ^ 2) * ((N_0 : ℝ) + (D_top : ℝ) ^ 2) * (2 * x)
            ≤ (2 * x + 16 * x * (D_s : ℝ) ^ 2 / U + 8 * x * (D_s : ℝ) ^ 2 / V + 16 * (D_s : ℝ) ^ 4) *
                (2 * x) :=
              mul_le_mul_of_nonneg_right (le_trans h1 (h2 ▸ h3)) (by positivity)
          _ = 4 * x ^ 2 + 32 * x ^ 2 * (D_s : ℝ) ^ 2 / U + 16 * x ^ 2 * (D_s : ℝ) ^ 2 / V +
                32 * x * (D_s : ℝ) ^ 4 := by ring
      rw [one_div_mul_eq_div, div_le_iff₀ hDs_pos_r, ← Real.sqrt_mul (by positivity)]
      let a1 : ℝ := 3 * x
      let a2 : ℝ := 6 * x * (D_s : ℝ) / Real.sqrt U
      let a3 : ℝ := 6 * x * (D_s : ℝ) / Real.sqrt V
      let a4 : ℝ := 6 * (D_s : ℝ) ^ 2 * Real.sqrt x
      have ha1_nn : 0 ≤ a1 := by dsimp [a1]; positivity
      have ha2_nn : 0 ≤ a2 := by dsimp [a2]; positivity
      have ha3_nn : 0 ≤ a3 := by dsimp [a3]; positivity
      have ha4_nn : 0 ≤ a4 := by dsimp [a4]; positivity
      have hrhs_eq :
          3 * (x / (D_s : ℝ) + 2 * x * (1 / Real.sqrt U + 1 / Real.sqrt V) +
            2 * (D_s : ℝ) * Real.sqrt x) * (D_s : ℝ) = a1 + a2 + a3 + a4 := by
        dsimp [a1, a2, a3, a4]
        have hDs_ne : (D_s : ℝ) ≠ 0 := ne_of_gt hDs_pos_r
        field_simp; ring
      rw [hrhs_eq]
      have hsum_nn : 0 ≤ a1 + a2 + a3 + a4 := by linarith only [ha1_nn, ha2_nn, ha3_nn, ha4_nn]
      rw [← Real.sqrt_sq hsum_nn]
      refine Real.sqrt_le_sqrt (le_trans hprod_in ?_)
      have hdiag_le : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 ≤ (a1 + a2 + a3 + a4) ^ 2 := by
        nlinarith only [ha1_nn, ha2_nn, ha3_nn, ha4_nn]
      have ha1_sq : a1 ^ 2 = 9 * x ^ 2 := by dsimp [a1]; ring
      have ha2_sq : a2 ^ 2 = 36 * x ^ 2 * (D_s : ℝ) ^ 2 / U := by
        dsimp [a2]; rw [div_pow, Real.sq_sqrt (le_of_lt hU_pos)]; ring
      have ha3_sq : a3 ^ 2 = 36 * x ^ 2 * (D_s : ℝ) ^ 2 / V := by
        dsimp [a3]; rw [div_pow, Real.sq_sqrt (le_of_lt hV_pos)]; ring
      have ha4_sq : a4 ^ 2 = 36 * x * (D_s : ℝ) ^ 4 := by
        dsimp [a4]; rw [mul_pow, Real.sq_sqrt (le_of_lt hx_pos)]; ring
      have hle1 : 4 * x ^ 2 ≤ a1 ^ 2 := by rw [ha1_sq]; nlinarith only [sq_nonneg x]
      have hle2 : 32 * x ^ 2 * (D_s : ℝ) ^ 2 / U ≤ a2 ^ 2 := by
        rw [ha2_sq]
        exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (x * (D_s : ℝ))]) (le_of_lt hU_pos)
      have hle3 : 16 * x ^ 2 * (D_s : ℝ) ^ 2 / V ≤ a3 ^ 2 := by
        rw [ha3_sq]
        exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (x * (D_s : ℝ))]) (le_of_lt hV_pos)
      have hle4 : 32 * x * (D_s : ℝ) ^ 4 ≤ a4 ^ 2 := by
        rw [ha4_sq]
        have : 0 ≤ x * (D_s : ℝ) ^ 4 := by positivity
        linarith only [this]
      linarith only [hdiag_le, hle1, hle2, hle3, hle4]
    calc (∑ d ∈ DBlock s,
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                DirichletCharacter.IsPrimitive,
              ((Finset.Icc 1 X).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun K =>
                ‖∑ m ∈ Finset.Icc 1 M_0,
                  ∑ k ∈ (Finset.Icc 1 N_0).filter (fun k => m * k ≤ K),
                    f_j m * α_r k * ξ ((m * k : ℕ) : ZMod d)‖))
        ≤ (1 / (D_s : ℝ)) *
            (120 * L_x * Real.sqrt (((M_0 : ℝ) + (D_top : ℝ) ^ 2) * ((N_0 : ℝ) + (D_top : ℝ) ^ 2)) *
              (Real.sqrt (2 * x) * L_x)) := hshell_LS
      _ = 120 * L_x ^ 2 *
            ((1 / (D_s : ℝ)) *
              (Real.sqrt (((M_0 : ℝ) + (D_top : ℝ) ^ 2) * ((N_0 : ℝ) + (D_top : ℝ) ^ 2)) *
                Real.sqrt (2 * x))) := by ring
      _ ≤ 120 * L_x ^ 2 *
            (3 * (x / (D_s : ℝ) +
              2 * x * (1 / Real.sqrt U + 1 / Real.sqrt V) +
              2 * (D_s : ℝ) * Real.sqrt x)) :=
          mul_le_mul_of_nonneg_left hsqrt_unpack (by positivity)
      _ = 360 * L_x ^ 2 *
            (x / (((2 ^ s * D_fl : ℕ) : ℝ)) +
              2 * x * (1 / Real.sqrt U + 1 / Real.sqrt V) +
              2 * (((2 ^ s * D_fl : ℕ) : ℝ)) * Real.sqrt x) := by
          dsimp [D_s]; ring
  -- Subadditivity of `sup_K` over `j ∈ ActiveJ` for each `(d, ξ)`!
  have hIcc_ne : (Finset.Icc 1 X).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hsup_subadd : ∀ {d : ℕ} (ξ : DirichletCharacter ℂ d),
      ((Finset.Icc 1 X).sup' hIcc_ne
        fun K =>
          ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
            ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)‖) ≤
      ∑ j ∈ ActiveJ,
        ((Finset.Icc 1 X).sup' hIcc_ne fun K =>
          ‖∑ m ∈ Finset.Icc 1 (min X (2 ^ (j + 1) * V_fl)),
            ∑ k ∈ (Finset.Icc 1 (X / (2 ^ j * V_fl + 1))).filter (fun k => m * k ≤ K),
              ((if m ∈ MBlock j then β_r m else 0) * α_r k * ξ ((m * k : ℕ) : ZMod d))‖) := by
    intro d ξ
    refine Finset.sup'_le _ _ fun K hK => ?_
    rw [hchar_M_decomp ξ K hK]
    refine le_trans (norm_sum_le ActiveJ _) (Finset.sum_le_sum fun j _ => ?_)
    exact Finset.le_sup'
      (f := fun K' => ‖∑ m ∈ Finset.Icc 1 (min X (2 ^ (j + 1) * V_fl)),
        ∑ k ∈ (Finset.Icc 1 (X / (2 ^ j * V_fl + 1))).filter (fun k => m * k ≤ K'),
          ((if m ∈ MBlock j then β_r m else 0) * α_r k * ξ ((m * k : ℕ) : ZMod d))‖) hK
  -- Partition `Finset.Ioc D_fl Qr_fl = ActiveS.biUnion DBlock`!
  have hD_active_part : Finset.Ioc D_fl Qr_fl = ActiveS.biUnion DBlock := by
    rw [hD_part]
    dsimp [ActiveS]
    ext d
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨s, hs, hd⟩
      exact ⟨s, ⟨hs, lt_of_lt_of_le (Finset.mem_Ioc.mp hd).1
        (le_trans (Finset.mem_Ioc.mp hd).2 (Nat.min_le_left _ _))⟩, hd⟩
    · rintro ⟨s, ⟨hs, _⟩, hd⟩
      exact ⟨s, hs, hd⟩
  have hActiveJ_le : (ActiveJ.card : ℝ) ≤ 2 * L_x := by
    have hnat : ActiveJ.card ≤ J := by
      simpa only [Finset.card_range] using Finset.card_filter_le (Finset.range J) _
    exact le_trans (by exact_mod_cast hnat) hJ_le_2Lx
  have hActiveS_le : (ActiveS.card : ℝ) ≤ 2 * L_x := by
    have hnat : ActiveS.card ≤ J := by
      simpa only [Finset.card_range] using Finset.card_filter_le (Finset.range J) _
    exact le_trans (by exact_mod_cast hnat) hJ_le_2Lx
  -- Per-shell bound summed over `j ∈ ActiveJ` (`≤ 720 * L_x ^ 3 * (...)`)!
  have hbox_s : ∀ s ∈ ActiveS,
      (∑ d ∈ DBlock s,
        ((1 : ℝ) / (Nat.totient d : ℝ)) *
          ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ((Finset.Icc 1 X).sup' hIcc_ne
              fun K =>
                ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
                  ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)‖)) ≤
      720 * L_x ^ 3 *
        (x / (((2 ^ s * D_fl : ℕ) : ℝ)) +
          2 * x * (1 / Real.sqrt U + 1 / Real.sqrt V) +
          2 * (((2 ^ s * D_fl : ℕ) : ℝ)) * Real.sqrt x) := by
    intro s hs
    have hstep1 :
        (∑ d ∈ DBlock s,
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                DirichletCharacter.IsPrimitive,
              ((Finset.Icc 1 X).sup' hIcc_ne
                fun K =>
                  ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
                    ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)‖)) ≤
        ∑ j ∈ ActiveJ,
          ∑ d ∈ DBlock s,
            ((1 : ℝ) / (Nat.totient d : ℝ)) *
              ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                  DirichletCharacter.IsPrimitive,
                ((Finset.Icc 1 X).sup' hIcc_ne fun K =>
                  ‖∑ m ∈ Finset.Icc 1 (min X (2 ^ (j + 1) * V_fl)),
                    ∑ k ∈ (Finset.Icc 1 (X / (2 ^ j * V_fl + 1))).filter (fun k => m * k ≤ K),
                      ((if m ∈ MBlock j then β_r m else 0) * α_r k * ξ ((m * k : ℕ) : ZMod d))‖) := by
      have hswap :
          (∑ j ∈ ActiveJ,
            ∑ d ∈ DBlock s,
              ((1 : ℝ) / (Nat.totient d : ℝ)) *
                ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                    DirichletCharacter.IsPrimitive,
                  ((Finset.Icc 1 X).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun K =>
                    ‖∑ m ∈ Finset.Icc 1 (min X (2 ^ (j + 1) * V_fl)),
                      ∑ k ∈ (Finset.Icc 1 (X / (2 ^ j * V_fl + 1))).filter (fun k => m * k ≤ K),
                        ((if m ∈ MBlock j then β_r m else 0) * α_r k * ξ ((m * k : ℕ) : ZMod d))‖)) =
          ∑ d ∈ DBlock s,
            ((1 : ℝ) / (Nat.totient d : ℝ)) *
              ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                  DirichletCharacter.IsPrimitive,
                ∑ j ∈ ActiveJ,
                  ((Finset.Icc 1 X).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun K =>
                    ‖∑ m ∈ Finset.Icc 1 (min X (2 ^ (j + 1) * V_fl)),
                      ∑ k ∈ (Finset.Icc 1 (X / (2 ^ j * V_fl + 1))).filter (fun k => m * k ≤ K),
                        ((if m ∈ MBlock j then β_r m else 0) * α_r k * ξ ((m * k : ℕ) : ZMod d))‖) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
      rw [hswap]
      exact Finset.sum_le_sum fun d _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => hsup_subadd ξ) (by positivity)
    have hU_pos : 0 < U := lt_of_lt_of_le (by norm_num) hU2
    have hV_pos : 0 < V := lt_of_lt_of_le (by norm_num) hV2
    have hDs_pos_r : (0 : ℝ) < (((2 ^ s * D_fl : ℕ) : ℝ)) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by norm_num)) hDfl_pos)
    calc (∑ d ∈ DBlock s, _)
        ≤ ∑ _j ∈ ActiveJ,
            (360 * L_x ^ 2 *
              (x / (((2 ^ s * D_fl : ℕ) : ℝ)) +
                2 * x * (1 / Real.sqrt U + 1 / Real.sqrt V) +
                2 * (((2 ^ s * D_fl : ℕ) : ℝ)) * Real.sqrt x)) :=
          le_trans hstep1 (Finset.sum_le_sum fun j hj => hbox_sj s hs j hj)
      _ = (ActiveJ.card : ℝ) *
            (360 * L_x ^ 2 *
              (x / (((2 ^ s * D_fl : ℕ) : ℝ)) +
                2 * x * (1 / Real.sqrt U + 1 / Real.sqrt V) +
                2 * (((2 ^ s * D_fl : ℕ) : ℝ)) * Real.sqrt x)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * L_x) *
            (360 * L_x ^ 2 *
              (x / (((2 ^ s * D_fl : ℕ) : ℝ)) +
                2 * x * (1 / Real.sqrt U + 1 / Real.sqrt V) +
                2 * (((2 ^ s * D_fl : ℕ) : ℝ)) * Real.sqrt x)) :=
          mul_le_mul_of_nonneg_right hActiveJ_le (by positivity)
      _ = 720 * L_x ^ 3 *
            (x / (((2 ^ s * D_fl : ℕ) : ℝ)) +
              2 * x * (1 / Real.sqrt U + 1 / Real.sqrt V) +
              2 * (((2 ^ s * D_fl : ℕ) : ℝ)) * Real.sqrt x) := by ring
  -- Three geometric / cardinality sums over `s ∈ ActiveS`!
  have hD0_pos : 0 < D_0 := lt_of_lt_of_le zero_lt_one hD0_ge1
  have hU_pos : 0 < U := lt_of_lt_of_le (by norm_num) hU2
  have hV_pos : 0 < V := lt_of_lt_of_le (by norm_num) hV2
  have hsum_s_term1 :
      (∑ s ∈ ActiveS, x / (((2 ^ s * D_fl : ℕ) : ℝ))) ≤ (4 * x) / D_0 := by
    have hgeom_half : ∀ M : ℕ,
        (∑ s ∈ Finset.range M, (1 / 2 : ℝ) ^ s) = 2 - 2 * (1 / 2 : ℝ) ^ M := by
      intro M
      induction M with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
    have hpt : ∀ s ∈ ActiveS,
        x / (((2 ^ s * D_fl : ℕ) : ℝ)) = (x / (D_fl : ℝ)) * ((1 / 2 : ℝ) ^ s) := by
      intro s _
      push_cast
      rw [one_div_pow]
      have h2s_ne : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
      have hDf_ne : (D_fl : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    have hsub_sum :
        (∑ s ∈ ActiveS, (1 / 2 : ℝ) ^ s) ≤ 2 := by
      calc (∑ s ∈ ActiveS, (1 / 2 : ℝ) ^ s)
          ≤ ∑ s ∈ Finset.range J, (1 / 2 : ℝ) ^ s :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = 2 - 2 * (1 / 2 : ℝ) ^ J := hgeom_half J
        _ ≤ 2 := by
            have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ J := by positivity
            linarith only [this]
    have hDfl_pos_r : (0 : ℝ) < (D_fl : ℝ) := Nat.cast_pos.mpr hDfl_pos
    have hquot : (x / (D_fl : ℝ)) * 2 ≤ (4 * x) / D_0 := by
      rw [mul_comm, ← mul_div_assoc, div_le_div_iff₀ hDfl_pos_r hD0_pos]
      nlinarith only [hD0_half, hx_pos]
    exact le_trans (mul_le_mul_of_nonneg_left hsub_sum (by positivity)) hquot
  have hsum_s_term2 :
      (∑ _s ∈ ActiveS, (2 * x * (1 / Real.sqrt U + 1 / Real.sqrt V))) ≤
        4 * L_x * x * (1 / Real.sqrt U + 1 / Real.sqrt V) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (ActiveS.card : ℝ) * (2 * x * (1 / Real.sqrt U + 1 / Real.sqrt V))
        ≤ (2 * L_x) * (2 * x * (1 / Real.sqrt U + 1 / Real.sqrt V)) :=
          mul_le_mul_of_nonneg_right hActiveS_le (by positivity)
      _ = 4 * L_x * x * (1 / Real.sqrt U + 1 / Real.sqrt V) := by ring
  have hsum_s_term3 :
      (∑ s ∈ ActiveS, 2 * (((2 ^ s * D_fl : ℕ) : ℝ)) * Real.sqrt x) ≤
        4 * (Q / (r : ℝ)) * Real.sqrt x := by
    have h0_mem : 0 ∈ ActiveS := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [J]; omega), ?_⟩
      simpa using hD_empty
    let s_max : ℕ := ActiveS.max' ⟨0, h0_mem⟩
    have hsmax_mem : s_max ∈ ActiveS := Finset.max'_mem ActiveS ⟨0, h0_mem⟩
    have hsmax_lt_Qr : 2 ^ s_max * D_fl < Qr_fl := (Finset.mem_filter.mp hsmax_mem).2
    have hActive_sub_max : ActiveS ⊆ Finset.range (s_max + 1) := fun s hs =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' ActiveS s hs))
    have hgeom2 : ∀ M : ℕ, (∑ s ∈ Finset.range M, (2 : ℕ) ^ s) + 1 = 2 ^ M := by
      intro M
      induction M with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, pow_succ']; omega
    have hnat_sum :
        (∑ s ∈ ActiveS, 2 ^ s * D_fl) ≤ 2 * (2 ^ s_max * D_fl) := by
      calc (∑ s ∈ ActiveS, 2 ^ s * D_fl)
          ≤ ∑ s ∈ Finset.range (s_max + 1), 2 ^ s * D_fl :=
            Finset.sum_le_sum_of_subset (hActive_sub_max)
        _ = (∑ s ∈ Finset.range (s_max + 1), 2 ^ s) * D_fl := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 ^ (s_max + 1)) * D_fl := by
            have hle : (∑ s ∈ Finset.range (s_max + 1), (2 : ℕ) ^ s) ≤ 2 ^ (s_max + 1) := by
              have := hgeom2 (s_max + 1); omega
            exact Nat.mul_le_mul_right D_fl hle
        _ = 2 * (2 ^ s_max * D_fl) := by rw [pow_succ', mul_assoc]
    have hreal_sum :
        (∑ s ∈ ActiveS, (((2 ^ s * D_fl : ℕ) : ℝ))) ≤ 2 * (Q / (r : ℝ)) := by
      have h1 : (∑ s ∈ ActiveS, (((2 ^ s * D_fl : ℕ) : ℝ))) ≤ 2 * (((2 ^ s_max * D_fl : ℕ) : ℝ)) := by
        exact_mod_cast hnat_sum
      have h2 : (((2 ^ s_max * D_fl : ℕ) : ℝ)) ≤ (Qr_fl : ℝ) := by
        exact_mod_cast le_of_lt hsmax_lt_Qr
      have h3 : (Qr_fl : ℝ) ≤ Q / (r : ℝ) :=
        Nat.floor_le (div_nonneg (le_trans zero_le_one hQ_ge1) (le_of_lt hr_pos_r))
      linarith only [h1, h2, h3]
    have hfactor :
        (∑ s ∈ ActiveS, 2 * (((2 ^ s * D_fl : ℕ) : ℝ)) * Real.sqrt x) =
          (2 * Real.sqrt x) * (∑ s ∈ ActiveS, (((2 ^ s * D_fl : ℕ) : ℝ))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hfactor]
    calc (2 * Real.sqrt x) * (∑ s ∈ ActiveS, (((2 ^ s * D_fl : ℕ) : ℝ)))
        ≤ (2 * Real.sqrt x) * (2 * (Q / (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hreal_sum (by positivity)
      _ = 4 * (Q / (r : ℝ)) * Real.sqrt x := by ring
  -- Assemble the full sum over `Finset.Ioc D_fl Qr_fl = ActiveS.biUnion DBlock`!
  change (∑ d ∈ Finset.Ioc D_fl Qr_fl, _) ≤ _
  have hD_active_disj : ∀ s₁ ∈ (ActiveS : Set ℕ), ∀ s₂ ∈ (ActiveS : Set ℕ),
      s₁ ≠ s₂ → Disjoint (DBlock s₁) (DBlock s₂) := fun s₁ h1 s₂ h2 hne =>
    hD_disj s₁ (Finset.mem_filter.mp h1).1 s₂ (Finset.mem_filter.mp h2).1 hne
  rw [hD_active_part, Finset.sum_biUnion hD_active_disj]
  calc (∑ s ∈ ActiveS,
        ∑ d ∈ DBlock s,
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                DirichletCharacter.IsPrimitive,
              ((Finset.Icc 1 X).sup' hIcc_ne
                fun K =>
                  ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
                    ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)‖))
      ≤ ∑ s ∈ ActiveS,
          (720 * L_x ^ 3 *
            (x / (((2 ^ s * D_fl : ℕ) : ℝ)) +
              2 * x * (1 / Real.sqrt U + 1 / Real.sqrt V) +
              2 * (((2 ^ s * D_fl : ℕ) : ℝ)) * Real.sqrt x)) :=
        Finset.sum_le_sum hbox_s
    _ = 720 * L_x ^ 3 *
          ((∑ s ∈ ActiveS, x / (((2 ^ s * D_fl : ℕ) : ℝ))) +
            (∑ _s ∈ ActiveS, (2 * x * (1 / Real.sqrt U + 1 / Real.sqrt V))) +
            (∑ s ∈ ActiveS, 2 * (((2 ^ s * D_fl : ℕ) : ℝ)) * Real.sqrt x)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 720 * L_x ^ 3 *
          ((4 * x) / D_0 +
            4 * L_x * x * (1 / Real.sqrt U + 1 / Real.sqrt V) +
            4 * (Q / (r : ℝ)) * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hsum_s_term1 hsum_s_term2) hsum_s_term3)
          (by positivity)
    _ = 2880 *
          ((x * L_x ^ 3) / D_0 +
            x * L_x ^ 4 * (1 / Real.sqrt U + 1 / Real.sqrt V) +
            (Q / (r : ℝ)) * Real.sqrt x * L_x ^ 3) := by ring
    _ ≤ 3840 *
          ((x * (1 + Real.log x) ^ 3) / D_0 +
            x * (1 + Real.log x) ^ 4 * (1 / Real.sqrt U + 1 / Real.sqrt V) +
            (Q / (r : ℝ)) * Real.sqrt x * (1 + Real.log x) ^ 3) := by
        dsimp [L_x]
        have htot_nn :
            0 ≤ (x * (1 + Real.log x) ^ 3) / D_0 +
              x * (1 + Real.log x) ^ 4 * (1 / Real.sqrt U + 1 / Real.sqrt V) +
              (Q / (r : ℝ)) * Real.sqrt x * (1 + Real.log x) ^ 3 := by
          have : 0 ≤ Q / (r : ℝ) := div_nonneg (le_trans zero_le_one hQ_ge1) (le_of_lt hr_pos_r)
          positivity
        linarith only [htot_nn]

/-!
## 3. Full `SiegelWalfiszTheorem ⟹ MellendijkBombieriVinogradov ∧ BombieriVinogradovTheorem`
-/

/-- **Siegel–Walfisz Postulate** (exact structural match to `siegel_walfisz` in
`amellendijk/lean-bombieri-vinogradov`):
for every `A, C : ℕ`, there exists an implied constant `C_SW : ℝ` such that for all `x ≥ 2`,
`1 ≤ q ≤ (Real.log x) ^ C`, and every unit residue `a : ZMod q` (`IsUnit a`),
`|mellendijkChebyPsi x a - x / (Nat.totient q : ℝ)| ≤ C_SW * (x / (Real.log x) ^ A)`. -/
def SiegelWalfiszTheorem : Prop :=
  ∀ A C : ℕ, ∃ C_SW : ℝ,
    ∀ x : ℝ, 2 ≤ x → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log x) ^ C →
      ∀ a : ZMod q, IsUnit a →
        |mellendijkChebyPsi x a - x / (Nat.totient q : ℝ)| ≤
          C_SW * (x / (Real.log x) ^ A)

/-- Supermultiplicativity of Euler's totient function: `φ(a) * φ(b) ≤ φ(a * b)` for all `a, b ≥ 1`. -/
lemma nat_totient_supermultiplicative {a b : ℕ} (ha : 1 ≤ a) (_hb : 1 ≤ b) :
    Nat.totient a * Nat.totient b ≤ Nat.totient (a * b) := by
  have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have h1 : Nat.totient a * Nat.totient b * Nat.gcd a b ≤
      Nat.totient (a * b) * Nat.gcd a b := by
    rw [← Nat.totient_gcd_mul_totient_mul a b, mul_comm (Nat.totient (Nat.gcd a b))]
    exact Nat.mul_le_mul_left _ (Nat.totient_le _)
  exact Nat.le_of_mul_le_mul_right h1 hg_pos

/-- Polylogarithmic bounds for reciprocal totient and divisor-weighted totient sums (`M ≥ 1`):
1. `∑_{1 ≤ r ≤ M} 1 / φ(r) ≤ (1 + Real.log M) ^ 2`;
2. `∑_{1 ≤ r ≤ M} r.divisors.card / φ(r) ≤ (1 + Real.log M) ^ 4`. -/
lemma sum_inv_totient_and_divisors_le {M : ℕ} (hM : 1 ≤ M) :
    ((∑ r ∈ Finset.Icc 1 M, (1 : ℝ) / (Nat.totient r : ℝ)) ≤
      (1 + Real.log (M : ℝ)) ^ 2) ∧
    ((∑ r ∈ Finset.Icc 1 M, ((r.divisors.card : ℝ) / (Nat.totient r : ℝ))) ≤
      (1 + Real.log (M : ℝ)) ^ 4) := by
  have h2pow_le : ∀ {d : ℕ}, Squarefree d → (2 : ℝ) ^ d.primeFactors.card ≤ (d : ℝ) := by
    intro d hsf
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
    rw [Nat.cast_prod, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by norm_num) fun p hp =>
      by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
  have hpart1 :
      (∑ r ∈ Finset.Icc 1 M, (1 : ℝ) / (Nat.totient r : ℝ)) ≤
        (1 + Real.log (M : ℝ)) ^ 2 := by
    have hpt : ∀ r ∈ Finset.Icc 1 M,
        (1 : ℝ) / (Nat.totient r : ℝ) ≤
          ∑ d ∈ r.divisors.filter Squarefree,
            ((1 / (d : ℝ)) * (1 / ((r / d : ℕ) : ℝ))) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr1)
      have hsplit : (1 : ℝ) / (Nat.totient r : ℝ) =
          (1 / (r : ℝ)) * ((r : ℝ) / (Nat.totient r : ℝ)) := by
        field_simp
      rw [hsplit]
      calc (1 / (r : ℝ)) * ((r : ℝ) / (Nat.totient r : ℝ))
          ≤ (1 / (r : ℝ)) *
              (∑ d ∈ r.divisors.filter Squarefree, ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left (div_totient_le_sum_sqfree_divisors hr1) (by positivity)
        _ = ∑ d ∈ r.divisors.filter Squarefree,
              ((1 / (r : ℝ)) * ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ))) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ d ∈ r.divisors.filter Squarefree,
              ((1 / (d : ℝ)) * (1 / ((r / d : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun d hd => ?_
            rcases Finset.mem_filter.mp hd with ⟨hd_div, hsf_d⟩
            have hd_dvd : d ∣ r := Nat.dvd_of_mem_divisors hd_div
            have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd_div
            have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
            have hr_eq : (r : ℝ) = (d : ℝ) * ((r / d : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
            have hrat : (2 : ℝ) ^ d.primeFactors.card / (d : ℝ) ≤ 1 :=
              (div_le_one hd_pos_r).mpr (h2pow_le hsf_d)
            calc (1 / (r : ℝ)) * ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ))
                ≤ (1 / (r : ℝ)) * 1 := mul_le_mul_of_nonneg_left hrat (by positivity)
              _ = (1 / (d : ℝ)) * (1 / ((r / d : ℕ) : ℝ)) := by
                  rw [mul_one, hr_eq, one_div_mul_one_div]
    let Sig1 := (Finset.Icc 1 M).sigma (fun r => r.divisors.filter Squarefree)
    let φ1 : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    have hmaps1 : ∀ x ∈ Sig1, φ1 x ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M := by
      intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hr_icc, hd_f⟩
      rcases Finset.mem_Icc.mp hr_icc with ⟨hr1, hrM⟩
      have hd_div := (Finset.mem_filter.mp hd_f).1
      have hd_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hd_div
      have hd_pos : 1 ≤ x.2 := Nat.pos_of_mem_divisors hd_div
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd_pos, le_trans (Nat.le_of_dvd hr1 hd_dvd) hrM⟩,
         Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr1 hd_dvd) hd_pos,
           le_trans (Nat.div_le_self _ _) hrM⟩⟩
    have hinj1 : ∀ x₁ ∈ Sig1, ∀ x₂ ∈ Sig1, φ1 x₁ = φ1 x₂ → x₁ = x₂ := by
      intro x₁ hx₁ x₂ hx₂ hφ
      have hd1 : x₁.2 ∣ x₁.1 :=
        Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1
      have hd2 : x₂.2 ∣ x₂.1 :=
        Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1
      have heq2 : x₁.2 = x₂.2 := congrArg Prod.fst hφ
      have heq_q : x₁.1 / x₁.2 = x₂.1 / x₂.2 := congrArg Prod.snd hφ
      have heq1 : x₁.1 = x₂.1 := by
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq_q, heq2]
      cases x₁; cases x₂; dsimp at heq1 heq2; subst heq1 heq2; rfl
    calc (∑ r ∈ Finset.Icc 1 M, (1 : ℝ) / (Nat.totient r : ℝ))
        ≤ ∑ x ∈ Sig1, ((1 / (x.2 : ℝ)) * (1 / ((x.1 / x.2 : ℕ) : ℝ))) := by
          dsimp [Sig1]; rw [Finset.sum_sigma]; exact Finset.sum_le_sum hpt
      _ ≤ ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
            ((1 / (p.1 : ℝ)) * (1 / (p.2 : ℝ))) := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps1]
          refine Finset.sum_le_sum fun p _ => ?_
          have hcongr :
              (∑ x ∈ Sig1.filter (fun x => φ1 x = p),
                ((1 / (x.2 : ℝ)) * (1 / ((x.1 / x.2 : ℕ) : ℝ)))) =
              ((Sig1.filter (fun x => φ1 x = p)).card : ℝ) *
                ((1 / (p.1 : ℝ)) * (1 / (p.2 : ℝ))) := by
            have h1 : ∀ x ∈ Sig1.filter (fun x => φ1 x = p),
                ((1 / (x.2 : ℝ)) * (1 / ((x.1 / x.2 : ℕ) : ℝ))) =
                  ((1 / (p.1 : ℝ)) * (1 / (p.2 : ℝ))) := by
              intro x hx
              have heq : φ1 x = p := (Finset.mem_filter.mp hx).2
              rw [show x.1 / x.2 = p.2 from congrArg Prod.snd heq,
                show x.2 = p.1 from congrArg Prod.fst heq]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
          rw [hcongr]
          have hle1 : (Sig1.filter (fun x => φ1 x = p)).card ≤ 1 :=
            Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ =>
              hinj1 x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1
                ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
          calc ((Sig1.filter (fun x => φ1 x = p)).card : ℝ) * _
              ≤ 1 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hle1) (by positivity)
            _ = _ := one_mul _
      _ = (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ)) ^ 2 := by
          rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum, sq]
      _ ≤ (1 + Real.log (M : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
            (harmonic_Icc_le_one_add_log hM) 2
  refine ⟨hpart1, ?_⟩
  -- Part 2: `r.divisors.card / φ(r) ≤ ∑_{e ∈ r.divisors} (1 / φ(e)) * (1 / φ(r / e))`!
  have hpt2 : ∀ r ∈ Finset.Icc 1 M,
      ((r.divisors.card : ℝ) / (Nat.totient r : ℝ)) ≤
        ∑ e ∈ r.divisors,
          ((1 / (Nat.totient e : ℝ)) * (1 / (Nat.totient (r / e) : ℝ))) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hcard_eq : ((r.divisors.card : ℝ) / (Nat.totient r : ℝ)) =
        ∑ _e ∈ r.divisors, ((1 : ℝ) / (Nat.totient r : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hcard_eq]
    refine Finset.sum_le_sum fun e he => ?_
    have he_dvd : e ∣ r := Nat.dvd_of_mem_divisors he
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have hq1 : 1 ≤ r / e := Nat.div_pos (Nat.le_of_dvd hr1 he_dvd) he1
    have hsuper : (Nat.totient e : ℝ) * (Nat.totient (r / e) : ℝ) ≤ (Nat.totient r : ℝ) := by
      have hnat := nat_totient_supermultiplicative he1 hq1
      rw [Nat.mul_div_cancel' he_dvd] at hnat
      exact_mod_cast hnat
    have hprod_pos : (0 : ℝ) < (Nat.totient e : ℝ) * (Nat.totient (r / e) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr he1))
        (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1))
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le hprod_pos hsuper
  let Sig2 := (Finset.Icc 1 M).sigma (fun r => r.divisors)
  let φ2 : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
  have hmaps2 : ∀ x ∈ Sig2, φ2 x ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M := by
    intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hr_icc, he_div⟩
    rcases Finset.mem_Icc.mp hr_icc with ⟨hr1, hrM⟩
    have he_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors he_div
    have he1 : 1 ≤ x.2 := Nat.pos_of_mem_divisors he_div
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨he1, le_trans (Nat.le_of_dvd hr1 he_dvd) hrM⟩,
       Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr1 he_dvd) he1,
         le_trans (Nat.div_le_self _ _) hrM⟩⟩
  have hinj2 : ∀ x₁ ∈ Sig2, ∀ x₂ ∈ Sig2, φ2 x₁ = φ2 x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hφ
    have hd1 : x₁.2 ∣ x₁.1 := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₁).2
    have hd2 : x₂.2 ∣ x₂.1 := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₂).2
    have heq2 : x₁.2 = x₂.2 := congrArg Prod.fst hφ
    have heq_q : x₁.1 / x₁.2 = x₂.1 / x₂.2 := congrArg Prod.snd hφ
    have heq1 : x₁.1 = x₂.1 := by
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq_q, heq2]
    cases x₁; cases x₂; dsimp at heq1 heq2; subst heq1 heq2; rfl
  calc (∑ r ∈ Finset.Icc 1 M, ((r.divisors.card : ℝ) / (Nat.totient r : ℝ)))
      ≤ ∑ x ∈ Sig2, ((1 / (Nat.totient x.2 : ℝ)) * (1 / (Nat.totient (x.1 / x.2) : ℝ))) := by
        dsimp [Sig2]; rw [Finset.sum_sigma]; exact Finset.sum_le_sum hpt2
    _ ≤ ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
          ((1 / (Nat.totient p.1 : ℝ)) * (1 / (Nat.totient p.2 : ℝ))) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
        refine Finset.sum_le_sum fun p _ => ?_
        have hcongr :
            (∑ x ∈ Sig2.filter (fun x => φ2 x = p),
              ((1 / (Nat.totient x.2 : ℝ)) * (1 / (Nat.totient (x.1 / x.2) : ℝ)))) =
            ((Sig2.filter (fun x => φ2 x = p)).card : ℝ) *
              ((1 / (Nat.totient p.1 : ℝ)) * (1 / (Nat.totient p.2 : ℝ))) := by
          have h1 : ∀ x ∈ Sig2.filter (fun x => φ2 x = p),
              ((1 / (Nat.totient x.2 : ℝ)) * (1 / (Nat.totient (x.1 / x.2) : ℝ))) =
                ((1 / (Nat.totient p.1 : ℝ)) * (1 / (Nat.totient p.2 : ℝ))) := by
            intro x hx
            have heq : φ2 x = p := (Finset.mem_filter.mp hx).2
            rw [show x.1 / x.2 = p.2 from congrArg Prod.snd heq,
              show x.2 = p.1 from congrArg Prod.fst heq]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        rw [hcongr]
        have hle1 : (Sig2.filter (fun x => φ2 x = p)).card ≤ 1 :=
          Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ =>
            hinj2 x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1
              ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
        calc ((Sig2.filter (fun x => φ2 x = p)).card : ℝ) * _
            ≤ 1 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hle1) (by positivity)
          _ = _ := one_mul _
    _ = (∑ e ∈ Finset.Icc 1 M, (1 : ℝ) / (Nat.totient e : ℝ)) ^ 2 := by
        rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum, sq]
    _ ≤ ((1 + Real.log (M : ℝ)) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hpart1 2
    _ = (1 + Real.log (M : ℝ)) ^ 4 := by ring

/-- Auxiliary polylogarithmic domination constant `(2 : ℝ) ^ M * (2 * (M + A + 1)) ^ (M + A + 1)`,
kept as a top-level `def` so `ring` treats it as an atomic constant rather than expanding high-degree powers. -/
def bvPolylogDomConst (A M : ℕ) : ℝ :=
  (2 : ℝ) ^ M * (2 * ((M + A + 1 : ℕ) : ℝ)) ^ (M + A + 1)

lemma bvPolylogDomConst_nonneg (A M : ℕ) : 0 ≤ bvPolylogDomConst A M := by
  unfold bvPolylogDomConst; positivity

/-- Shifted logarithm `1 + Real.log x`, kept as a top-level `def` so `ring` does not binomially expand
high powers `(1 + Real.log x) ^ M`. -/
def bvShiftedLog (x : ℝ) : ℝ := 1 + Real.log x

/-- Polylog-to-`x / (Real.log x)^A` domination: for any `M, A : ℕ` and `x ≥ Real.exp 1` (`1 ≤ Real.log x`),
`Real.sqrt x * (1 + Real.log x) ^ M ≤ bvPolylogDomConst A M * (x / (Real.log x) ^ A)`. -/
lemma sqrt_mul_one_add_log_pow_le_div_log_pow (M A : ℕ) {x : ℝ} (hx_e : Real.exp 1 ≤ x) :
    Real.sqrt x * (1 + Real.log x) ^ M ≤
      bvPolylogDomConst A M * (x / (Real.log x) ^ A) := by
  unfold bvPolylogDomConst
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_e
  have hlog_ge1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx_e
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlog_ge1
  let N : ℕ := M + A + 1
  have hN_pos : 1 ≤ N := by dsimp [N]; omega
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  -- Prove `Real.sqrt x * (Real.log x) ^ N ≤ (2 * N) ^ N * x` via `Real.log (x ^ (1 / (2 N))) ≤ x ^ (1 / (2 N))`!
  let p : ℝ := (1 : ℝ) / (2 * (N : ℝ))
  let y : ℝ := x ^ p
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos p
  have hlog_y : Real.log y = p * Real.log x := Real.log_rpow hx_pos p
  have hle_y : Real.log y ≤ y :=
    le_trans (Real.log_le_sub_one_of_pos hy_pos) (by linarith)
  have hlog_le_2Ny : Real.log x ≤ (2 * (N : ℝ)) * y := by
    rw [hlog_y] at hle_y
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    have hp2N : (2 * (N : ℝ)) * (p * Real.log x) = Real.log x := by
      dsimp [p]; have : (N : ℝ) ≠ 0 := ne_of_gt hN_pos_r; field_simp
    calc Real.log x = (2 * (N : ℝ)) * (p * Real.log x) := hp2N.symm
      _ ≤ (2 * (N : ℝ)) * y := mul_le_mul_of_nonneg_left hle_y (le_of_lt h2N_pos)
  have hyN_eq : y ^ N = Real.sqrt x := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx_pos), Real.sqrt_eq_rpow]
    congr 1
    dsimp [p]; have : (N : ℝ) ≠ 0 := ne_of_gt hN_pos_r; field_simp
  have hpowN : (Real.log x) ^ N ≤ (2 * (N : ℝ)) ^ N * Real.sqrt x := by
    calc (Real.log x) ^ N ≤ ((2 * (N : ℝ)) * y) ^ N :=
          pow_le_pow_left₀ (le_of_lt hlog_pos) hlog_le_2Ny N
      _ = (2 * (N : ℝ)) ^ N * y ^ N := mul_pow _ _ _
      _ = (2 * (N : ℝ)) ^ N * Real.sqrt x := by rw [hyN_eq]
  have hsqrt_N : Real.sqrt x * (Real.log x) ^ N ≤ (2 * (N : ℝ)) ^ N * x := by
    calc Real.sqrt x * (Real.log x) ^ N
        ≤ Real.sqrt x * ((2 * (N : ℝ)) ^ N * Real.sqrt x) :=
          mul_le_mul_of_nonneg_left hpowN (Real.sqrt_nonneg _)
      _ = (2 * (N : ℝ)) ^ N * (Real.sqrt x * Real.sqrt x) := by ring
      _ = (2 * (N : ℝ)) ^ N * x := by rw [Real.mul_self_sqrt (le_of_lt hx_pos)]
  have hLx_le : (1 + Real.log x) ^ M ≤ (2 : ℝ) ^ M * (Real.log x) ^ M := by
    calc (1 + Real.log x) ^ M ≤ (2 * Real.log x) ^ M :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hlog_ge1]) M
      _ = (2 : ℝ) ^ M * (Real.log x) ^ M := mul_pow _ _ _
  have hMA_le_N : (Real.log x) ^ (M + A) ≤ (Real.log x) ^ N :=
    pow_le_pow_right₀ hlog_ge1 (by dsimp [N]; omega)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hlog_pos A)]
  calc Real.sqrt x * (1 + Real.log x) ^ M * (Real.log x) ^ A
      ≤ Real.sqrt x * ((2 : ℝ) ^ M * (Real.log x) ^ M) * (Real.log x) ^ A :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLx_le (Real.sqrt_nonneg _))
          (by positivity)
    _ = (2 : ℝ) ^ M * (Real.sqrt x * (Real.log x) ^ (M + A)) := by rw [pow_add]; ring
    _ ≤ (2 : ℝ) ^ M * (Real.sqrt x * (Real.log x) ^ N) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hMA_le_N (Real.sqrt_nonneg _))
          (by positivity)
    _ ≤ (2 : ℝ) ^ M * ((2 * (N : ℝ)) ^ N * x) :=
        mul_le_mul_of_nonneg_left hsqrt_N (by positivity)
    _ = (2 : ℝ) ^ M * (2 * ((M + A + 1 : ℕ) : ℝ)) ^ (M + A + 1) * x := by
        dsimp [N]; ring

/-- Prime-power coprimality omission bound for von Mangoldt:
for any `2 ≤ x`, `K ≤ Nat.floor x`, and `1 ≤ r` with `(r : ℝ) ≤ x`,
`∑_{1 ≤ n ≤ K, ¬ Coprime n r} Λ(n) ≤ 2 * (1 + Real.log x) ^ 2`. -/
lemma sum_vonMangoldt_not_coprime_le {x : ℝ} {K r : ℕ}
    (hx : 2 ≤ x) (hKX : K ≤ Nat.floor x) (hr1 : 1 ≤ r) (hrx : (r : ℝ) ≤ x) :
    (∑ n ∈ (Finset.Icc 1 K).filter (fun n => ¬ Nat.Coprime n r),
      ArithmeticFunction.vonMangoldt n) ≤
    2 * (1 + Real.log x) ^ 2 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hlogx_pos : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num) hx)
  let S_pp := (Finset.Icc 1 K).filter
    (fun n => ¬ Nat.Coprime n r ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have hrestrict :
      (∑ n ∈ (Finset.Icc 1 K).filter (fun n => ¬ Nat.Coprime n r),
        ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ S_pp, ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_subset
      (fun n hn => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2.1⟩)
      fun n hn hnot => ?_
    rcases Finset.mem_filter.mp hn with ⟨hn_icc, hncp⟩
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hn_icc, hncp, hne⟩)
  rw [hrestrict]
  let E_max : ℕ := Nat.floor (2 * Real.log x) + 1
  have hE_le : (E_max : ℝ) ≤ 2 * (1 + Real.log x) := by
    dsimp [E_max]; push_cast
    have : ((Nat.floor (2 * Real.log x) : ℕ) : ℝ) ≤ 2 * Real.log x := Nat.floor_le (by positivity)
    linarith only [this]
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
    have he : Real.exp 1 < (2 : ℝ) ^ 2 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hl := Real.log_lt_log (Real.exp_pos 1) he
    rw [Real.log_exp, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
  let Grid := r.primeFactors ×ˢ Finset.Icc 1 E_max
  have hsub_img : S_pp ⊆ Grid.image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_icc, hncp, hΛ_ne⟩
    have hnX : n ≤ Nat.floor x := le_trans (Finset.mem_Icc.mp hn_icc).2 hKX
    have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ_ne
    rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk_pos, hp_eq⟩
    have hnot_p : ¬ Nat.Coprime p r := fun hcp => hncp (hp_eq ▸ hcp.pow_left k)
    have hp_dvd : p ∣ r := by
      by_contra hndvd
      exact hnot_p (hp.coprime_iff_not_dvd.mpr hndvd)
    have hp_mem : p ∈ r.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, Nat.ne_of_gt hr1⟩
    have hk_le_E : k ≤ E_max := by
      have h2k_le_n : 2 ^ k ≤ n := hp_eq ▸ Nat.pow_le_pow_left hp.two_le k
      have h2k_le_x : ((2 : ℝ) ^ k) ≤ x :=
        le_trans (by exact_mod_cast le_trans h2k_le_n hnX) (Nat.floor_le (le_of_lt hx_pos))
      have hlog_le : Real.log ((2 : ℝ) ^ k) ≤ Real.log x :=
        Real.log_le_log (pow_pos (by norm_num) k) h2k_le_x
      rw [Real.log_pow] at hlog_le
      have hk_lt : (k : ℝ) < (E_max : ℝ) := by
        have hE_gt : 2 * Real.log x < (E_max : ℝ) := by
          dsimp [E_max]; push_cast; exact Nat.lt_floor_add_one _
        nlinarith only [hlog2_half, hlog_le, hE_gt, Nat.cast_nonneg (α := ℝ) k]
      exact le_of_lt (by exact_mod_cast hk_lt)
    exact Finset.mem_image.mpr
      ⟨(p, k), Finset.mem_product.mpr ⟨hp_mem, Finset.mem_Icc.mpr ⟨hk_pos, hk_le_E⟩⟩, hp_eq⟩
  have hinj_pow : Set.InjOn (fun pk : ℕ × ℕ => pk.1 ^ pk.2) (Grid : Set (ℕ × ℕ)) := by
    intro ⟨p₁, k₁⟩ h1 ⟨p₂, k₂⟩ h2 heq
    dsimp only at heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp h1) with ⟨hp1_f, hk1_icc⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp h2) with ⟨hp2_f, _⟩
    have hp1 : Nat.Prime p₁ := (Nat.mem_primeFactors.mp hp1_f).1
    have hp2 : Nat.Prime p₂ := (Nat.mem_primeFactors.mp hp2_f).1
    have hk1_pos : 1 ≤ k₁ := (Finset.mem_Icc.mp hk1_icc).1
    have hp1_dvd : p₁ ∣ p₂ ^ k₂ := heq ▸ dvd_pow_self p₁ (by omega)
    have hp_eq : p₁ = p₂ :=
      (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp (hp1.dvd_of_dvd_pow hp1_dvd)
    subst hp_eq
    have hk_eq : k₁ = k₂ := Nat.pow_right_injective hp1.two_le heq
    subst hk_eq; rfl
  have hlog_primes :
      (∑ p ∈ r.primeFactors, Real.log (p : ℝ)) ≤ Real.log x := by
    have hpos_p : ∀ p ∈ r.primeFactors, (p : ℝ) ≠ 0 := fun p hp =>
      Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero
    rw [← Real.log_prod hpos_p]
    have hprod_le_r : (∏ p ∈ r.primeFactors, p) ≤ r :=
      Nat.le_of_dvd hr1 (Nat.prod_primeFactors_dvd r)
    have hprod_pos : (0 : ℝ) < (∏ p ∈ r.primeFactors, (p : ℝ)) :=
      Finset.prod_pos fun p hp => Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos
    have hprod_le_x : (∏ p ∈ r.primeFactors, (p : ℝ)) ≤ x :=
      le_trans (by rw [← Nat.cast_prod]; exact_mod_cast hprod_le_r) hrx
    exact Real.log_le_log hprod_pos hprod_le_x
  calc (∑ n ∈ S_pp, ArithmeticFunction.vonMangoldt n)
      ≤ ∑ n ∈ Grid.image (fun pk => pk.1 ^ pk.2), ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_img
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = ∑ pk ∈ Grid, ArithmeticFunction.vonMangoldt (pk.1 ^ pk.2) :=
        Finset.sum_image hinj_pow
    _ = ∑ p ∈ r.primeFactors, ∑ k ∈ Finset.Icc 1 E_max,
          ArithmeticFunction.vonMangoldt (p ^ k) := by
        dsimp [Grid]; rw [Finset.sum_product]
    _ = (E_max : ℝ) * (∑ p ∈ r.primeFactors, Real.log (p : ℝ)) := by
        have h1 : ∀ p ∈ r.primeFactors,
            (∑ k ∈ Finset.Icc 1 E_max, ArithmeticFunction.vonMangoldt (p ^ k)) =
              (E_max : ℝ) * Real.log (p : ℝ) := by
          intro p hp
          have hp_pr : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
          have h2 : ∀ k ∈ Finset.Icc 1 E_max,
              ArithmeticFunction.vonMangoldt (p ^ k) = Real.log (p : ℝ) := by
            intro k hk
            have hk_ne : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
            rw [ArithmeticFunction.vonMangoldt_apply_pow hk_ne,
              ArithmeticFunction.vonMangoldt_apply_prime hp_pr]
          rw [Finset.sum_congr rfl h2, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    _ ≤ (2 * (1 + Real.log x)) * (1 + Real.log x) :=
        mul_le_mul hE_le (le_trans hlog_primes (by linarith only [hlogx_pos]))
          (Finset.sum_nonneg fun p hp =>
            Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le))
          (by positivity)
    _ = 2 * (1 + Real.log x) ^ 2 := by ring

/-- Non-principal character periodicity & summation-by-parts bounds (`1 < d`, `ξ ≠ 1`):
1. `∑ u : (ZMod d)ˣ, ξ (u : ZMod d) = 0`;
2. `‖∑_{1 ≤ j ≤ M} ξ(j)‖ ≤ d` for every `M : ℕ`;
3. `‖∑_{1 ≤ j ≤ L} ln(e * j) * ξ(j)‖ ≤ 2 * d * Real.log x` whenever `2 ≤ x`, `1 ≤ e`, and `e * L ≤ x`. -/
lemma nonprincipal_char_sum_const_and_log_le {d : ℕ} [NeZero d] (hd : 1 < d)
    (ξ : DirichletCharacter ℂ d) (hξ_ne : ξ ≠ 1) :
    ((∑ u : (ZMod d)ˣ, ξ (u : ZMod d)) = 0) ∧
    (∀ M : ℕ, ‖∑ j ∈ Finset.Icc 1 M, ξ (j : ZMod d)‖ ≤ (d : ℝ)) ∧
    (∀ {x : ℝ}, 2 ≤ x → ∀ {e L : ℕ}, 1 ≤ e → ((e * L : ℕ) : ℝ) ≤ x →
      ‖∑ j ∈ Finset.Icc 1 L, ((Real.log ((e * j : ℕ) : ℝ) : ℝ) : ℂ) * ξ (j : ZMod d)‖ ≤
        2 * (d : ℝ) * Real.log x) := by
  have hsum_zmod : (∑ z : ZMod d, ξ z) = 0 := MulChar.sum_eq_zero_of_ne_one hξ_ne
  have hξ_norm_le1 : ∀ z : ZMod d, ‖ξ z‖ ≤ 1 := by
    intro z
    have hns := dirichletCharacter_normSq_apply ξ z
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hns]
    split_ifs <;> simp
  -- 1. `∑ u : (ZMod d)ˣ, ξ (u : ZMod d) = 0`!
  have hsum_units : (∑ u : (ZMod d)ˣ, ξ (u : ZMod d)) = 0 := by
    rw [← hsum_zmod]
    let emb : (ZMod d)ˣ ↪ ZMod d := ⟨Units.val, Units.val_injective⟩
    have hmap : (∑ u : (ZMod d)ˣ, ξ (u : ZMod d)) = ∑ z ∈ Finset.univ.map emb, ξ z :=
      (Finset.sum_map Finset.univ emb (fun z => ξ z)).symm
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hnot => ?_
    have hnu : ¬ IsUnit z := by
      intro hu
      rcases hu with ⟨u, rfl⟩
      exact hnot (Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩)
    exact MulChar.map_nonunit ξ hnu
  -- Complete block of `d` consecutive integers sums to `0`!
  have hblock_zero : ∀ a : ℕ,
      (∑ j ∈ Finset.Ioc a (a + d), ξ (j : ZMod d)) = 0 := by
    intro a
    -- Bijection `z : ZMod d ↦ a + 1 + ((z - ((a + 1 : ℕ) : ZMod d)).val)` onto `Finset.Ioc a (a + d)`!
    rw [← hsum_zmod]
    symm
    refine Finset.sum_bij
      (fun (z : ZMod d) _ => a + 1 + (z - ((a + 1 : ℕ) : ZMod d)).val)
      (fun z _ => by
        dsimp only
        have hlt : (z - ((a + 1 : ℕ) : ZMod d)).val < d := ZMod.val_lt _
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      (fun z₁ _ z₂ _ heq => by
        dsimp only at heq
        have hv : (z₁ - ((a + 1 : ℕ) : ZMod d)).val = (z₂ - ((a + 1 : ℕ) : ZMod d)).val := by
          omega
        have hc := congrArg (fun n : ℕ => (n : ZMod d)) hv
        dsimp only at hc
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hc
        calc z₁ = (z₁ - ((a + 1 : ℕ) : ZMod d)) + ((a + 1 : ℕ) : ZMod d) := (sub_add_cancel _ _).symm
          _ = (z₂ - ((a + 1 : ℕ) : ZMod d)) + ((a + 1 : ℕ) : ZMod d) := by rw [hc]
          _ = z₂ := sub_add_cancel _ _)
      (fun j hj => by
        rcases Finset.mem_Ioc.mp hj with ⟨hlo, hhi⟩
        refine ⟨(j : ZMod d), Finset.mem_univ _, ?_⟩
        dsimp only
        have hsub : ((j : ZMod d) - ((a + 1 : ℕ) : ZMod d)) = (((j - (a + 1) : ℕ) : ZMod d)) := by
          rw [Nat.cast_sub (by omega)]
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]
        omega)
      (fun z _ => by
        dsimp only
        congr 1
        have hcast : ((a + 1 + (z - ((a + 1 : ℕ) : ZMod d)).val : ℕ) : ZMod d) =
            ((a + 1 : ℕ) : ZMod d) + (((z - ((a + 1 : ℕ) : ZMod d)).val : ℕ) : ZMod d) :=
          Nat.cast_add (a + 1) _
        rw [hcast, ZMod.natCast_zmod_val]
        ring)
  -- 2. Strong induction on `M` for `‖∑_{1 ≤ j ≤ M} ξ(j)‖ ≤ d`!
  have hconst_le : ∀ M : ℕ, ‖∑ j ∈ Finset.Icc 1 M, ξ (j : ZMod d)‖ ≤ (d : ℝ) := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      by_cases hlt : M < d
      · calc ‖∑ j ∈ Finset.Icc 1 M, ξ (j : ZMod d)‖
            ≤ ∑ j ∈ Finset.Icc 1 M, ‖ξ (j : ZMod d)‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_le_sum fun j _ => hξ_norm_le1 _
          _ = (M : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
          _ ≤ (d : ℝ) := by exact_mod_cast le_of_lt hlt
      · have hdM : d ≤ M := not_lt.mp hlt
        have hpart : Finset.Icc 1 M = Finset.Icc 1 (M - d) ∪ Finset.Ioc (M - d) M := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Icc 1 (M - d)) (Finset.Ioc (M - d) M) :=
          Finset.disjoint_left.mpr fun j h1 h2 => by
            have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
        rw [hpart, Finset.sum_union hdisj]
        have hM_eq : M = (M - d) + d := (Nat.sub_add_cancel hdM).symm
        have hzero : (∑ j ∈ Finset.Ioc (M - d) M, ξ (j : ZMod d)) = 0 := by
          have hIoc_eq : Finset.Ioc (M - d) M = Finset.Ioc (M - d) ((M - d) + d) :=
            congrArg (Finset.Ioc (M - d)) hM_eq
          rw [hIoc_eq]
          exact hblock_zero (M - d)
        rw [hzero, add_zero]
        exact ih (M - d) (by omega)
  refine ⟨hsum_units, hconst_le, fun {x} hx {e L} he1 heLx => ?_⟩
  -- 3. Discrete summation by parts on monotone `b(j) = Real.log (e * j)`!
  have hlogx_pos : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num) hx)
  rcases Nat.eq_zero_or_pos L with rfl | hL_pos
  · have hempty : Finset.Icc 1 0 = ∅ := by decide
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity
  · let S : ℕ → ℂ := fun m => ∑ j ∈ Finset.Icc 1 m, ξ (j : ZMod d)
    let b : ℕ → ℝ := fun j => Real.log ((e * j : ℕ) : ℝ)
    have hS_step : ∀ m : ℕ, ξ ((m + 1 : ℕ) : ZMod d) = S (m + 1) - S m := by
      intro m
      dsimp [S]
      have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (m + 1) ∉ Finset.Icc 1 m := fun h => by
        have := (Finset.mem_Icc.mp h).2; omega
      rw [hins, Finset.sum_insert hnot, add_sub_cancel_right]
    -- Summation by parts identity for `L = k + 1`!
    have hsbp : ∀ k : ℕ,
        (∑ j ∈ Finset.Icc 1 (k + 1), ((b j : ℝ) : ℂ) * ξ (j : ZMod d)) =
          ((b (k + 1) : ℝ) : ℂ) * S (k + 1) -
            ∑ j ∈ Finset.Icc 1 k, (((b (j + 1) - b j : ℝ) : ℂ) * S j) := by
      intro k
      induction k with
      | zero =>
        have h1 : Finset.Icc 1 1 = {1} := by decide
        have h0 : Finset.Icc 1 0 = ∅ := by decide
        dsimp [S]; rw [h1, h0, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_empty, sub_zero]
      | succ m ih =>
        have hins1 : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot1 : (m + 2) ∉ Finset.Icc 1 (m + 1) := fun h => by
          have := (Finset.mem_Icc.mp h).2; omega
        have hins2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot2 : (m + 1) ∉ Finset.Icc 1 m := fun h => by
          have := (Finset.mem_Icc.mp h).2; omega
        rw [hins1, Finset.sum_insert hnot1, ih, hS_step (m + 1), hins2, Finset.sum_insert hnot2]
        push_cast; ring
    have htele : ∀ k : ℕ,
        b 1 + (∑ j ∈ Finset.Icc 1 k, (b (j + 1) - b j)) = b (k + 1) := by
      intro k
      induction k with
      | zero =>
        have h0 : Finset.Icc 1 0 = ∅ := by decide
        rw [h0, Finset.sum_empty, add_zero]
      | succ m ih =>
        have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : (m + 1) ∉ Finset.Icc 1 m := fun h => by
          have := (Finset.mem_Icc.mp h).2; omega
        rw [hins, Finset.sum_insert hnot]
        linarith only [ih]
    let k : ℕ := L - 1
    have hk1 : k + 1 = L := Nat.sub_add_cancel hL_pos
    have hb_nn : ∀ j : ℕ, 1 ≤ j → 0 ≤ b j := fun j hj =>
      Real.log_nonneg (by exact_mod_cast Nat.mul_pos he1 hj)
    have hb_mono : ∀ j : ℕ, 1 ≤ j → 0 ≤ b (j + 1) - b j := fun j hj =>
      sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos he1 hj))
        (by exact_mod_cast Nat.mul_le_mul_left e (Nat.le_succ j)))
    have hbL_le : b L ≤ Real.log x :=
      Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos he1 hL_pos)) heLx
    rw [← hk1, hsbp k]
    calc ‖((b (k + 1) : ℝ) : ℂ) * S (k + 1) -
            ∑ j ∈ Finset.Icc 1 k, (((b (j + 1) - b j : ℝ) : ℂ) * S j)‖
        ≤ ‖((b (k + 1) : ℝ) : ℂ) * S (k + 1)‖ +
            ‖∑ j ∈ Finset.Icc 1 k, (((b (j + 1) - b j : ℝ) : ℂ) * S j)‖ :=
          norm_sub_le _ _
      _ ≤ b (k + 1) * (d : ℝ) +
            ∑ j ∈ Finset.Icc 1 k, (b (j + 1) - b j) * (d : ℝ) := by
          refine add_le_add ?_ ?_
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb_nn (k + 1) (by omega))]
            exact mul_le_mul_of_nonneg_left (hconst_le (k + 1)) (hb_nn (k + 1) (by omega))
          · refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j hj => ?_)
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb_mono j hj1)]
            exact mul_le_mul_of_nonneg_left (hconst_le j) (hb_mono j hj1)
      _ = (b (k + 1) + (∑ j ∈ Finset.Icc 1 k, (b (j + 1) - b j))) * (d : ℝ) := by
          rw [← Finset.sum_mul, add_mul]
      _ ≤ (2 * b (k + 1)) * (d : ℝ) := by
          have hb1_nn : 0 ≤ b 1 := hb_nn 1 le_rfl
          have ht := htele k
          exact mul_le_mul_of_nonneg_right (by linarith only [hb1_nn, ht]) (Nat.cast_nonneg _)
      _ = 2 * (d : ℝ) * b L := by rw [hk1]; ring
      _ ≤ 2 * (d : ℝ) * Real.log x :=
          mul_le_mul_of_nonneg_left hbL_le (by positivity)

/-- Möbius-divisor identity for the coprimality indicator (`1 ≤ k`, `1 ≤ r`):
`(if Nat.Coprime k r then 1 else 0) = ∑_{e ∈ r.divisors, e ∣ k} μ(e)`. -/
lemma coprime_indicator_eq_sum_moebius_divisors {k r : ℕ} (_hk1 : 1 ≤ k) (hr1 : 1 ≤ r) :
    (if Nat.Coprime k r then (1 : ℝ) else 0) =
      ∑ e ∈ r.divisors.filter (fun e => e ∣ k), ((ArithmeticFunction.moebius e : ℤ) : ℝ) := by
  let g : ℕ := Nat.gcd k r
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hr1
  have hdiv_eq : r.divisors.filter (fun e => e ∣ k) = g.divisors := by
    ext e
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨fun ⟨⟨her, _⟩, hek⟩ => ⟨Nat.dvd_gcd hek her, Nat.ne_of_gt hg_pos⟩,
      fun ⟨heg, _⟩ => ⟨⟨dvd_trans heg (Nat.gcd_dvd_right k r), Nat.ne_of_gt hr1⟩,
        dvd_trans heg (Nat.gcd_dvd_left k r)⟩⟩
  rw [hdiv_eq]
  have hzm :
      ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) g =
      (1 : ArithmeticFunction ℝ) g := by
    rw [mul_comm, ArithmeticFunction.coe_zeta_mul_coe_moebius]
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal
      (fun e b => (ArithmeticFunction.moebius : ArithmeticFunction ℝ) e *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) b),
    ArithmeticFunction.one_apply] at hzm
  have hpt : ∀ e ∈ g.divisors,
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) e *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (g / e) =
        ((ArithmeticFunction.moebius e : ℤ) : ℝ) := by
    intro e he
    have hdiv_ne : g / e ≠ 0 :=
      Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hg_pos (Nat.dvd_of_mem_divisors he))
        (Nat.pos_of_mem_divisors he))
    rw [ArithmeticFunction.intCoe_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, if_neg hdiv_ne, Nat.cast_one, mul_one]
  rw [Finset.sum_congr rfl hpt] at hzm
  exact hzm.symm

set_option maxHeartbeats 800000 in
/-- **Small-Conductor Type-II Vaughan Bound from `SiegelWalfiszTheorem`**:
Under `SiegelWalfiszTheorem`, for any `A_sw, C_sw : ℕ` there exists `C_SW ≥ 1` such that for all
`4 ≤ x`, `2 ≤ U`, `2 ≤ V`, `1 < d` with `(d : ℝ) ≤ (Real.log (Real.sqrt x)) ^ C_sw`, `1 ≤ r` with
`(r : ℝ) ≤ x`, every primitive character `ξ : DirichletCharacter ℂ d`, and every `1 ≤ K ≤ ⌊x⌋₊`:
`‖∑_{1 ≤ n ≤ K, Coprime n r} Λ♭_{U, V}(n) ξ(n)‖ ≤
  φ(d) * C_SW * 2 ^ A_sw * (x / (Real.log x) ^ A_sw) +
  √x * Real.log x + 2 * (1 + Real.log x) ^ 2 + U * Real.log U +
  2 * U * V * (Real.log U + Real.log x) * d * r.divisors.card`. -/
theorem bv_lambdaFlat_small_conductor_of_siegelWalfisz
    (hSW : SiegelWalfiszTheorem) (A_sw C_sw : ℕ) :
    ∃ C_SW : ℝ, 1 ≤ C_SW ∧
      ∀ {x U V : ℝ} {d r : ℕ},
        4 ≤ x → 2 ≤ U → 2 ≤ V →
        1 < d → (d : ℝ) ≤ (Real.log (Real.sqrt x)) ^ C_sw →
        1 ≤ r → (r : ℝ) ≤ x →
        ∀ ξ : DirichletCharacter ℂ d, ξ.IsPrimitive →
        ∀ K ∈ Finset.Icc 1 (Nat.floor x),
          ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
            ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)‖ ≤
          (Nat.totient d : ℝ) * C_SW * (2 : ℝ) ^ A_sw * (x / (Real.log x) ^ A_sw) +
            Real.sqrt x * Real.log x +
            2 * (1 + Real.log x) ^ 2 +
            U * Real.log U +
            2 * U * V * (Real.log U + Real.log x) * (d : ℝ) * (r.divisors.card : ℝ) := by
  obtain ⟨C_SW_raw, hSW_raw⟩ := hSW A_sw C_sw
  let C_SW : ℝ := max C_SW_raw 1
  refine ⟨C_SW, le_max_right _ _,
    fun {x U V d r} hx4 hU2 hV2 hd1 hd_log hr1 hrx ξ hprim K hK => ?_⟩
  have hx2 : 2 ≤ x := le_trans (by norm_num) hx4
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx4
  have hlogx_pos : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num) hx4)
  have hlogU_pos : 0 < Real.log U := Real.log_pos (lt_of_lt_of_le (by norm_num) hU2)
  haveI : NeZero d := ⟨by omega⟩
  have hξ_ne1 : ξ ≠ 1 := by
    intro h1
    have hc := (DirichletCharacter.eq_one_iff_conductor_eq_one (by omega)).mp h1
    have hp := (DirichletCharacter.isPrimitive_def ξ).mp hprim
    omega
  rcases nonprincipal_char_sum_const_and_log_le hd1 ξ hξ_ne1 with ⟨hξ_units0, hξ_const, hξ_log⟩
  have hξ_le1 : ∀ z : ZMod d, ‖ξ z‖ ≤ 1 := by
    intro z
    have hns := dirichletCharacter_normSq_apply ξ z
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hns]
    split_ifs <;> simp
  rcases Finset.mem_Icc.mp hK with ⟨hK1, hKX⟩
  have hK_le_x : (K : ℝ) ≤ x :=
    le_trans (by exact_mod_cast hKX) (Nat.floor_le (le_of_lt hx_pos))
  -- Split `Λ♭_{U, V}(n) = Λ(n) - Λ♯_{U, V}(n) - Λ_{≤ U}(n)` via `vaughan_lambda_decomp`!
  let S_flat : ℂ :=
    ∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
      ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)
  let S_lam : ℂ :=
    ∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ξ (n : ZMod d)
  let S_sharp : ℂ :=
    ∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
      ((vaughanLambdaSharp U V n : ℝ) : ℂ) * ξ (n : ZMod d)
  let S_leu : ℂ :=
    ∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
      ((vaughanLambdaLEU U n : ℝ) : ℂ) * ξ (n : ZMod d)
  have hflat_split : S_flat = S_lam - S_sharp - S_leu := by
    dsimp [S_flat, S_lam, S_sharp, S_leu]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hv := vaughan_lambda_decomp U V n
    have hv' : vaughanLambdaFlat U V n =
        ArithmeticFunction.vonMangoldt n - vaughanLambdaSharp U V n - vaughanLambdaLEU U n := by
      linarith only [hv]
    rw [hv']; push_cast; ring
  -- Piece A: `‖S_leu‖ ≤ U * Real.log U`!
  have hSleu_le : ‖S_leu‖ ≤ U * Real.log U := by
    have hU0 : 0 ≤ U := le_trans (by norm_num) hU2
    calc ‖S_leu‖
        ≤ ∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
            vaughanLambdaLEU U n := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
          rw [norm_mul, Complex.norm_real]
          have hnn : 0 ≤ vaughanLambdaLEU U n := by
            unfold vaughanLambdaLEU; dsimp only [ArithmeticFunction.coe_mk]
            split_ifs
            · exact ArithmeticFunction.vonMangoldt_nonneg
            · exact le_rfl
          rw [Real.norm_of_nonneg hnn]
          calc vaughanLambdaLEU U n * ‖ξ (n : ZMod d)‖
              ≤ vaughanLambdaLEU U n * 1 := mul_le_mul_of_nonneg_left (hξ_le1 _) hnn
            _ = vaughanLambdaLEU U n := mul_one _
      _ ≤ ∑ n ∈ (Finset.Icc 1 K).filter (fun n => 1 ≤ n ∧ n ≤ Nat.floor U),
            Real.log U := by
          calc (∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r), vaughanLambdaLEU U n)
              ≤ ∑ n ∈ Finset.Icc 1 K, vaughanLambdaLEU U n :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun n _ _ => by
                    unfold vaughanLambdaLEU; dsimp only [ArithmeticFunction.coe_mk]
                    split_ifs
                    · exact ArithmeticFunction.vonMangoldt_nonneg
                    · exact le_rfl)
            _ = ∑ n ∈ (Finset.Icc 1 K).filter (fun n => 1 ≤ n ∧ n ≤ Nat.floor U),
                  ArithmeticFunction.vonMangoldt n := by
                unfold vaughanLambdaLEU; dsimp only [ArithmeticFunction.coe_mk]
                rw [Finset.sum_filter]
            _ ≤ ∑ n ∈ (Finset.Icc 1 K).filter (fun n => 1 ≤ n ∧ n ≤ Nat.floor U),
                  Real.log U := by
                refine Finset.sum_le_sum fun n hn => ?_
                rcases (Finset.mem_filter.mp hn).2 with ⟨hn1, hnU⟩
                exact le_trans ArithmeticFunction.vonMangoldt_le_log
                  (Real.log_le_log (Nat.cast_pos.mpr hn1)
                    (le_trans (by exact_mod_cast hnU) (Nat.floor_le hU0)))
      _ ≤ ∑ _n ∈ Finset.Icc 1 (Nat.floor U), Real.log U := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => le_of_lt hlogU_pos)
          intro n hn
          rcases (Finset.mem_filter.mp hn).2 with ⟨hn1, hnU⟩
          exact Finset.mem_Icc.mpr ⟨hn1, hnU⟩
      _ = ((Nat.floor U : ℕ) : ℝ) * Real.log U := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ U * Real.log U :=
          mul_le_mul_of_nonneg_right (Nat.floor_le hU0) (le_of_lt hlogU_pos)
  -- Piece B: `‖S_sharp‖ ≤ 2 * U * V * (Real.log U + Real.log x) * d * r.divisors.card`!
  -- General helper for a Dirichlet convolution `∑_{m ∣ n} g(m) * h(n / m)` twisted by `ξ` on `Coprime n r`:
  have hconv_char_bound :
      ∀ (g : ℕ → ℝ) (h : ℕ → ℝ) (B_h : ℝ),
        0 ≤ B_h →
        (∀ e ∈ r.divisors, ∀ L : ℕ, ((e * L : ℕ) : ℝ) ≤ x →
          ‖∑ j ∈ Finset.Icc 1 L, ((h (e * j) : ℝ) : ℂ) * ξ (j : ZMod d)‖ ≤ B_h) →
        ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
          ((∑ m ∈ n.divisors, g m * h (n / m) : ℝ) : ℂ) * ξ (n : ZMod d)‖ ≤
        (∑ m ∈ Finset.Icc 1 K, |g m|) * (r.divisors.card : ℝ) * B_h := by
    intro g h B_h hBh_nn hB_bound
    -- Swap `(n ∈ (Icc 1 K).filter (Coprime · r), m ∈ n.divisors)` to `(m ∈ (Icc 1 K).filter (Coprime · r), k ∈ (Icc 1 (K / m)).filter (Coprime · r))`!
    let L_sig := ((Finset.Icc 1 K).filter (fun n => Nat.Coprime n r)).sigma (fun n => n.divisors)
    let R_sig := ((Finset.Icc 1 K).filter (fun m => Nat.Coprime m r)).sigma
      (fun m => (Finset.Icc 1 (K / m)).filter (fun k => Nat.Coprime k r))
    have hswap_mk :
        (∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
          ((∑ m ∈ n.divisors, g m * h (n / m) : ℝ) : ℂ) * ξ (n : ZMod d)) =
        ∑ m ∈ (Finset.Icc 1 K).filter (fun m => Nat.Coprime m r),
          ((g m : ℝ) : ℂ) * ξ (m : ZMod d) *
            (∑ k ∈ (Finset.Icc 1 (K / m)).filter (fun k => Nat.Coprime k r),
              ((h k : ℝ) : ℂ) * ξ (k : ZMod d)) := by
      have hL :
          (∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
            ((∑ m ∈ n.divisors, g m * h (n / m) : ℝ) : ℂ) * ξ (n : ZMod d)) =
          ∑ p ∈ L_sig, (((g p.2 * h (p.1 / p.2) : ℝ) : ℂ) * ξ (p.1 : ZMod d)) := by
        dsimp only [L_sig]; rw [Finset.sum_sigma]
        simp_rw [Complex.ofReal_sum, Finset.sum_mul]
      rw [hL]
      have hbij :
          (∑ p ∈ L_sig, (((g p.2 * h (p.1 / p.2) : ℝ) : ℂ) * ξ (p.1 : ZMod d))) =
          ∑ q_p ∈ R_sig, (((g q_p.1 * h q_p.2 : ℝ) : ℂ) * ξ ((q_p.1 * q_p.2 : ℕ) : ZMod d)) := by
        symm
        refine Finset.sum_bij (fun q_p _ => (⟨q_p.1 * q_p.2, q_p.1⟩ : Σ _ : ℕ, ℕ))
          (fun ⟨m, k⟩ hq => by
            rcases Finset.mem_sigma.mp hq with ⟨hm_f, hk_f⟩
            rcases Finset.mem_filter.mp hm_f with ⟨hm_icc, hcm⟩
            rcases Finset.mem_filter.mp hk_f with ⟨hk_icc, hck⟩
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_icc).1
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_icc).1
            have hmk1 : 1 ≤ m * k := Nat.mul_pos hm1 hk1
            have hmkK : m * k ≤ K :=
              (Nat.le_div_iff_mul_le hm1).mp (Finset.mem_Icc.mp hk_icc).2 |> fun h => by
                rwa [Nat.mul_comm] at h
            exact Finset.mem_sigma.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmk1, hmkK⟩, Nat.Coprime.mul_left hcm hck⟩,
               Nat.mem_divisors.mpr ⟨dvd_mul_right m k, Nat.ne_of_gt hmk1⟩⟩)
          (fun ⟨m₁, k₁⟩ h1 ⟨m₂, k₂⟩ _ heq => by
            have hm_eq : m₁ = m₂ := congrArg Sigma.snd heq
            have hp_eq : m₁ * k₁ = m₂ * k₂ := congrArg Sigma.fst heq
            subst hm_eq
            have hm_pos : 0 < m₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).1).1).1
            have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left hm_pos hp_eq
            subst hk_eq; rfl)
          (fun ⟨n, m⟩ hp => by
            rcases Finset.mem_sigma.mp hp with ⟨hn_f, hm_div⟩
            rcases Finset.mem_filter.mp hn_f with ⟨hn_icc, hcp⟩
            rcases Finset.mem_Icc.mp hn_icc with ⟨hn1, hnK⟩
            have hm_dvd : m ∣ n := Nat.dvd_of_mem_divisors hm_div
            have hm1 : 1 ≤ m := Nat.pos_of_mem_divisors hm_div
            let k := n / m
            have hmk : m * k = n := Nat.mul_div_cancel' hm_dvd
            have hcp_mk : Nat.Coprime m r ∧ Nat.Coprime k r :=
              Nat.coprime_mul_iff_left.mp (hmk.symm ▸ hcp)
            have hk_div : k ≤ K / m :=
              (Nat.le_div_iff_mul_le hm1).mpr (by rw [Nat.mul_comm, hmk]; exact hnK)
            refine ⟨⟨m, k⟩, Finset.mem_sigma.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, le_trans (Nat.le_of_dvd hn1 hm_dvd) hnK⟩, hcp_mk.1⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hm_dvd) hm1, hk_div⟩, hcp_mk.2⟩⟩, ?_⟩
            dsimp only; rw [hmk])
          (fun ⟨m, k⟩ hq => by
            have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).1).1).1
            dsimp only; rw [Nat.mul_div_right k hm_pos])
      rw [hbij]
      dsimp only [R_sig]; rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_mul, Nat.cast_mul, map_mul]; ring
    rw [hswap_mk]
    -- Now for each `m ∈ Icc 1 K`, bound the inner coprime `k`-sum via Möbius inversion `1_{Coprime k r} = ∑_{e ∣ gcd(k, r)} μ(e)`!
    have hinner_k : ∀ m ∈ Finset.Icc 1 K,
        ‖∑ k ∈ (Finset.Icc 1 (K / m)).filter (fun k => Nat.Coprime k r),
          ((h k : ℝ) : ℂ) * ξ (k : ZMod d)‖ ≤
        (r.divisors.card : ℝ) * B_h := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      let M_k : ℕ := K / m
      -- Rewrite filtered `k`-sum using `coprime_indicator_eq_sum_moebius_divisors`!
      let K_sig := (Finset.Icc 1 M_k).sigma (fun k => r.divisors.filter (fun e => e ∣ k))
      let E_sig := r.divisors.sigma (fun e => Finset.Icc 1 (K / (m * e)))
      have hmoeb_swap :
          (∑ k ∈ (Finset.Icc 1 M_k).filter (fun k => Nat.Coprime k r),
            ((h k : ℝ) : ℂ) * ξ (k : ZMod d)) =
          ∑ e ∈ r.divisors,
            (((ArithmeticFunction.moebius e : ℤ) : ℝ) : ℂ) * ξ (e : ZMod d) *
              (∑ j ∈ Finset.Icc 1 (K / (m * e)),
                ((h (e * j) : ℝ) : ℂ) * ξ (j : ZMod d)) := by
        have h1 :
            (∑ k ∈ (Finset.Icc 1 M_k).filter (fun k => Nat.Coprime k r),
              ((h k : ℝ) : ℂ) * ξ (k : ZMod d)) =
            ∑ p ∈ K_sig,
              ((((ArithmeticFunction.moebius p.2 : ℤ) : ℝ) : ℂ) *
                ((h p.1 : ℝ) : ℂ) * ξ (p.1 : ZMod d)) := by
          rw [Finset.sum_filter]
          have hpt : ∀ k ∈ Finset.Icc 1 M_k,
              (if Nat.Coprime k r then ((h k : ℝ) : ℂ) * ξ (k : ZMod d) else 0) =
                ∑ e ∈ r.divisors.filter (fun e => e ∣ k),
                  ((((ArithmeticFunction.moebius e : ℤ) : ℝ) : ℂ) *
                    ((h k : ℝ) : ℂ) * ξ (k : ZMod d)) := by
            intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hci := congrArg (fun t : ℝ => (t : ℂ) * (((h k : ℝ) : ℂ) * ξ (k : ZMod d)))
              (coprime_indicator_eq_sum_moebius_divisors hk1 hr1)
            dsimp only at hci
            have hlhs :
                (((if Nat.Coprime k r then (1 : ℝ) else 0 : ℝ) : ℂ)) *
                    (((h k : ℝ) : ℂ) * ξ (k : ZMod d)) =
                  if Nat.Coprime k r then ((h k : ℝ) : ℂ) * ξ (k : ZMod d) else 0 := by
              split_ifs <;> simp
            rw [hlhs, Complex.ofReal_sum, Finset.sum_mul] at hci
            rw [hci]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [Finset.sum_congr rfl hpt]
          dsimp only [K_sig]; rw [Finset.sum_sigma]
        rw [h1]
        have hbij_e :
            (∑ p ∈ K_sig,
              ((((ArithmeticFunction.moebius p.2 : ℤ) : ℝ) : ℂ) *
                ((h p.1 : ℝ) : ℂ) * ξ (p.1 : ZMod d))) =
            ∑ q_p ∈ E_sig,
              ((((ArithmeticFunction.moebius q_p.1 : ℤ) : ℝ) : ℂ) *
                ((h (q_p.1 * q_p.2) : ℝ) : ℂ) * ξ ((q_p.1 * q_p.2 : ℕ) : ZMod d)) := by
          symm
          refine Finset.sum_bij (fun q_p _ => (⟨q_p.1 * q_p.2, q_p.1⟩ : Σ _ : ℕ, ℕ))
            (fun ⟨e, j⟩ hq => by
              rcases Finset.mem_sigma.mp hq with ⟨he_div, hj_icc⟩
              rcases Finset.mem_Icc.mp hj_icc with ⟨hj1, hj_hi⟩
              have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he_div
              have hej_le_Mk : e * j ≤ M_k := by
                dsimp [M_k]
                rw [Nat.le_div_iff_mul_le hm1]
                have hme : j * (m * e) ≤ K :=
                  (Nat.le_div_iff_mul_le (Nat.mul_pos hm1 he1)).mp hj_hi
                calc (e * j) * m = j * (m * e) := by ring
                  _ ≤ K := hme
              exact Finset.mem_sigma.mpr
                ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos he1 hj1, hej_le_Mk⟩,
                 Finset.mem_filter.mpr ⟨he_div, dvd_mul_right e j⟩⟩)
            (fun ⟨e₁, j₁⟩ h1 ⟨e₂, j₂⟩ _ heq => by
              have he_eq : e₁ = e₂ := congrArg Sigma.snd heq
              have hp_eq : e₁ * j₁ = e₂ * j₂ := congrArg Sigma.fst heq
              subst he_eq
              have he_pos : 0 < e₁ := Nat.pos_of_mem_divisors (Finset.mem_sigma.mp h1).1
              have hj_eq : j₁ = j₂ := Nat.eq_of_mul_eq_mul_left he_pos hp_eq
              subst hj_eq; rfl)
            (fun ⟨k, e⟩ hp => by
              rcases Finset.mem_sigma.mp hp with ⟨hk_icc, he_f⟩
              rcases Finset.mem_Icc.mp hk_icc with ⟨hk1, hk_Mk⟩
              rcases Finset.mem_filter.mp he_f with ⟨he_div, he_dvd_k⟩
              have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he_div
              let j := k / e
              have hej : e * j = k := Nat.mul_div_cancel' he_dvd_k
              have hj_hi : j ≤ K / (m * e) := by
                rw [Nat.le_div_iff_mul_le (Nat.mul_pos hm1 he1)]
                have hk_m : k * m ≤ K := (Nat.le_div_iff_mul_le hm1).mp hk_Mk
                calc j * (m * e) = (e * j) * m := by ring
                  _ = k * m := by rw [hej]
                  _ ≤ K := hk_m
              refine ⟨⟨e, j⟩, Finset.mem_sigma.mpr
                ⟨he_div, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hk1 he_dvd_k) he1, hj_hi⟩⟩, ?_⟩
              dsimp only; rw [hej])
            (fun _ _ => rfl)
        rw [hbij_e]
        dsimp only [E_sig]; rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.cast_mul, map_mul]; ring
      rw [hmoeb_swap]
      calc ‖∑ e ∈ r.divisors,
              (((ArithmeticFunction.moebius e : ℤ) : ℝ) : ℂ) * ξ (e : ZMod d) *
                (∑ j ∈ Finset.Icc 1 (K / (m * e)),
                  ((h (e * j) : ℝ) : ℂ) * ξ (j : ZMod d))‖
          ≤ ∑ _e ∈ r.divisors, B_h := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun e he => ?_)
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hmoeb_le1 : |((ArithmeticFunction.moebius e : ℤ) : ℝ)| ≤ 1 := by
              by_cases hsf : Squarefree e
              · have h1 : (ArithmeticFunction.moebius e) ^ 2 = 1 :=
                  ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
                have h2 : (((ArithmeticFunction.moebius e : ℤ) : ℝ)) ^ 2 ≤ 1 := by
                  exact_mod_cast le_of_eq h1
                exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith only [h2])
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; norm_num
            have hprod_le1 : |((ArithmeticFunction.moebius e : ℤ) : ℝ)| * ‖ξ (e : ZMod d)‖ ≤ 1 := by
              calc |((ArithmeticFunction.moebius e : ℤ) : ℝ)| * ‖ξ (e : ZMod d)‖
                  ≤ 1 * 1 := mul_le_mul hmoeb_le1 (hξ_le1 _) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            have heL_le_x : ((e * (K / (m * e)) : ℕ) : ℝ) ≤ x := by
              have hnat : e * (K / (m * e)) ≤ K := by
                calc e * (K / (m * e))
                    ≤ m * (e * (K / (m * e))) := Nat.le_mul_of_pos_left _ hm1
                  _ = (m * e) * (K / (m * e)) := (Nat.mul_assoc _ _ _).symm
                  _ ≤ K := Nat.mul_div_le K (m * e)
              exact le_trans (by exact_mod_cast hnat) hK_le_x
            calc |((ArithmeticFunction.moebius e : ℤ) : ℝ)| * ‖ξ (e : ZMod d)‖ *
                  ‖∑ j ∈ Finset.Icc 1 (K / (m * e)), ((h (e * j) : ℝ) : ℂ) * ξ (j : ZMod d)‖
                ≤ 1 * B_h := mul_le_mul hprod_le1 (hB_bound e he _ heL_le_x) (norm_nonneg _) zero_le_one
              _ = B_h := one_mul _
        _ = (r.divisors.card : ℝ) * B_h := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ‖∑ m ∈ (Finset.Icc 1 K).filter (fun m => Nat.Coprime m r),
            ((g m : ℝ) : ℂ) * ξ (m : ZMod d) *
              (∑ k ∈ (Finset.Icc 1 (K / m)).filter (fun k => Nat.Coprime k r),
                ((h k : ℝ) : ℂ) * ξ (k : ZMod d))‖
        ≤ ∑ m ∈ Finset.Icc 1 K, |g m| * ((r.divisors.card : ℝ) * B_h) := by
          refine le_trans (norm_sum_le _ _) ?_
          refine le_trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => norm_nonneg _)) ?_
          refine Finset.sum_le_sum fun m hm => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 : |g m| * ‖ξ (m : ZMod d)‖ ≤ |g m| := by
            calc |g m| * ‖ξ (m : ZMod d)‖ ≤ |g m| * 1 :=
                  mul_le_mul_of_nonneg_left (hξ_le1 _) (abs_nonneg _)
              _ = |g m| := mul_one _
          exact mul_le_mul h1 (hinner_k m hm) (norm_nonneg _) (abs_nonneg _)
      _ = (∑ m ∈ Finset.Icc 1 K, |g m|) * (r.divisors.card : ℝ) * B_h := by
          rw [← Finset.sum_mul]; ring
  -- Apply `hconv_char_bound` to the `log` and `zeta` convolutions of `vaughanLambdaSharp U V`!
  have hSsharp_le :
      ‖S_sharp‖ ≤ 2 * U * V * (Real.log U + Real.log x) * (d : ℝ) * (r.divisors.card : ℝ) := by
    have hU0 : 0 ≤ U := le_trans (by norm_num) hU2
    have hV0 : 0 ≤ V := le_trans (by norm_num) hV2
    have hsharp_eq :
        S_sharp =
          (∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
            ((∑ m ∈ n.divisors, vaughanMoebiusLEV V m * Real.log ((n / m : ℕ) : ℝ) : ℝ) : ℂ) *
              ξ (n : ZMod d)) -
          (∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
            ((∑ m ∈ n.divisors, (vaughanLambdaLEU U * vaughanMoebiusLEV V) m * (1 : ℝ) : ℝ) : ℂ) *
              ξ (n : ZMod d)) := by
      dsimp only [S_sharp]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hconv_n :
          vaughanLambdaSharp U V n =
            (∑ m ∈ n.divisors, vaughanMoebiusLEV V m * Real.log ((n / m : ℕ) : ℝ)) -
              (∑ m ∈ n.divisors, (vaughanLambdaLEU U * vaughanMoebiusLEV V) m * (1 : ℝ)) := by
        unfold vaughanLambdaSharp
        change (vaughanMoebiusLEV V * ArithmeticFunction.log) n -
          (vaughanLambdaLEU U * vaughanMoebiusLEV V *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n = _
        rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
          Nat.sum_divisorsAntidiagonal (fun m k => vaughanMoebiusLEV V m * ArithmeticFunction.log k),
          Nat.sum_divisorsAntidiagonal
            (fun m k => (vaughanLambdaLEU U * vaughanMoebiusLEV V) m *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ) k)]
        congr 1
        refine Finset.sum_congr rfl fun m hm => ?_
        have hk_ne0 : n / m ≠ 0 :=
          Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_divisors hm))
            (Nat.pos_of_mem_divisors hm))
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg hk_ne0,
          Nat.cast_one]
      rw [hconv_n, Complex.ofReal_sub, sub_mul]
    have hmoeb_L1 : (∑ m ∈ Finset.Icc 1 K, |vaughanMoebiusLEV V m|) ≤ V := by
      calc (∑ m ∈ Finset.Icc 1 K, |vaughanMoebiusLEV V m|)
          ≤ ∑ m ∈ (Finset.Icc 1 K).filter (fun m => 1 ≤ m ∧ m ≤ Nat.floor V), (1 : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun m _ => ?_
            unfold vaughanMoebiusLEV; dsimp only [ArithmeticFunction.coe_mk]
            split_ifs with hv
            · by_cases hsf : Squarefree m
              · have h1 : (ArithmeticFunction.moebius m) ^ 2 = 1 :=
                  ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
                have h2 : (((ArithmeticFunction.moebius m : ℤ) : ℝ)) ^ 2 ≤ 1 := by
                  exact_mod_cast le_of_eq h1
                exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith only [h2])
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; norm_num
            · simp
        _ ≤ ∑ _m ∈ Finset.Icc 1 (Nat.floor V), (1 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun m hm => Finset.mem_Icc.mpr (Finset.mem_filter.mp hm).2)
              (fun _ _ _ => zero_le_one)
        _ = ((Nat.floor V : ℕ) : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        _ ≤ V := Nat.floor_le hV0
    have hconv_UV_L1 :
        (∑ m ∈ Finset.Icc 1 K, |(vaughanLambdaLEU U * vaughanMoebiusLEV V) m|) ≤
          U * V * Real.log U := by
      let SigUV := (Finset.Icc 1 K).sigma (fun m => m.divisorsAntidiagonal)
      let FiltUV := SigUV.filter
        (fun x_uv => 1 ≤ x_uv.2.1 ∧ x_uv.2.1 ≤ Nat.floor U ∧
          1 ≤ x_uv.2.2 ∧ x_uv.2.2 ≤ Nat.floor V)
      calc (∑ m ∈ Finset.Icc 1 K, |(vaughanLambdaLEU U * vaughanMoebiusLEV V) m|)
          ≤ ∑ m ∈ Finset.Icc 1 K,
              ∑ ab ∈ m.divisorsAntidiagonal, |vaughanLambdaLEU U ab.1| * |vaughanMoebiusLEV V ab.2| := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [ArithmeticFunction.mul_apply]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
            exact le_of_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
        _ = ∑ x_uv ∈ SigUV, |vaughanLambdaLEU U x_uv.2.1| * |vaughanMoebiusLEV V x_uv.2.2| := by
            dsimp only [SigUV]; rw [Finset.sum_sigma]
        _ = ∑ x_uv ∈ FiltUV,
              |vaughanLambdaLEU U x_uv.2.1| * |vaughanMoebiusLEV V x_uv.2.2| := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun x_uv _ hnot => ?_
            unfold vaughanLambdaLEU vaughanMoebiusLEV
            dsimp only [ArithmeticFunction.coe_mk]
            by_cases hu : 1 ≤ x_uv.2.1 ∧ x_uv.2.1 ≤ Nat.floor U
            · have hv : ¬ (1 ≤ x_uv.2.2 ∧ x_uv.2.2 ≤ Nat.floor V) :=
                fun hv => hnot (Finset.mem_filter.mpr ⟨by assumption, hu.1, hu.2, hv.1, hv.2⟩)
              rw [if_neg hv, abs_zero, mul_zero]
            · rw [if_neg hu, abs_zero, zero_mul]
        _ ≤ ∑ _p ∈ Finset.Icc 1 (Nat.floor U) ×ˢ Finset.Icc 1 (Nat.floor V), Real.log U := by
            let φ_uv : (Σ _ : ℕ, ℕ × ℕ) → ℕ × ℕ := fun x_uv => x_uv.2
            have hmaps_uv : ∀ x_uv ∈ FiltUV,
                φ_uv x_uv ∈ Finset.Icc 1 (Nat.floor U) ×ˢ Finset.Icc 1 (Nat.floor V) := by
              intro x_uv hx
              rcases (Finset.mem_filter.mp hx).2 with ⟨ha1, haU, hb1, hbV⟩
              exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haU⟩, Finset.mem_Icc.mpr ⟨hb1, hbV⟩⟩
            have hinj_uv : ∀ x₁ ∈ SigUV, ∀ x₂ ∈ SigUV, φ_uv x₁ = φ_uv x₂ → x₁ = x₂ := by
              intro x₁ hx₁ x₂ hx₂ heq
              have hm1 := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx₁).2
              have hm2 := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx₂).2
              have heq2 : x₁.2 = x₂.2 := heq
              have heq1 : x₁.1 = x₂.1 := by rw [← hm1.1, ← hm2.1, heq2]
              cases x₁; cases x₂; dsimp at heq1 heq2; subst heq1 heq2; rfl
            rw [← Finset.sum_fiberwise_of_maps_to hmaps_uv]
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_a1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
            have hp_aU : p.1 ≤ Nat.floor U := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).2
            have hpt_uv : ∀ x_uv ∈ FiltUV.filter (fun x_uv => φ_uv x_uv = p),
                |vaughanLambdaLEU U x_uv.2.1| * |vaughanMoebiusLEV V x_uv.2.2| ≤ Real.log U := by
              intro x_uv hx
              have heq_p : x_uv.2 = p := (Finset.mem_filter.mp hx).2
              rw [heq_p]
              have hL_le : |vaughanLambdaLEU U p.1| ≤ Real.log U := by
                unfold vaughanLambdaLEU; dsimp only [ArithmeticFunction.coe_mk]
                rw [if_pos ⟨hp_a1, hp_aU⟩, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                exact le_trans ArithmeticFunction.vonMangoldt_le_log
                  (Real.log_le_log (Nat.cast_pos.mpr hp_a1)
                    (le_trans (by exact_mod_cast hp_aU) (Nat.floor_le hU0)))
              have hM_le : |vaughanMoebiusLEV V p.2| ≤ 1 := by
                unfold vaughanMoebiusLEV; dsimp only [ArithmeticFunction.coe_mk]
                split_ifs
                · by_cases hsf : Squarefree p.2
                  · have h1 : (ArithmeticFunction.moebius p.2) ^ 2 = 1 :=
                      ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
                    have h2 : (((ArithmeticFunction.moebius p.2 : ℤ) : ℝ)) ^ 2 ≤ 1 := by
                      exact_mod_cast le_of_eq h1
                    exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith only [h2])
                  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; norm_num
                · norm_num
              calc |vaughanLambdaLEU U p.1| * |vaughanMoebiusLEV V p.2|
                  ≤ Real.log U * 1 := mul_le_mul hL_le hM_le (abs_nonneg _) (le_of_lt hlogU_pos)
                _ = Real.log U := mul_one _
            have hle1 : (FiltUV.filter (fun x_uv => φ_uv x_uv = p)).card ≤ 1 :=
              Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ =>
                hinj_uv x₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).1
                  x₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).1
                  ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
            calc (∑ x_uv ∈ FiltUV.filter (fun x_uv => φ_uv x_uv = p),
                    |vaughanLambdaLEU U x_uv.2.1| * |vaughanMoebiusLEV V x_uv.2.2|)
                ≤ ∑ _x_uv ∈ FiltUV.filter (fun x_uv => φ_uv x_uv = p), Real.log U :=
                  Finset.sum_le_sum hpt_uv
              _ = (((FiltUV.filter (fun x_uv => φ_uv x_uv = p)).card : ℝ)) * Real.log U := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 1 * Real.log U := mul_le_mul_of_nonneg_right (by exact_mod_cast hle1) (le_of_lt hlogU_pos)
              _ = Real.log U := one_mul _
        _ = ((Nat.floor U : ℕ) : ℝ) * ((Nat.floor V : ℕ) : ℝ) * Real.log U := by
            rw [Finset.sum_const, Finset.card_product, Nat.card_Icc, Nat.card_Icc,
              Nat.add_sub_cancel, Nat.add_sub_cancel, nsmul_eq_mul]
            push_cast; ring
        _ ≤ U * V * Real.log U :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (Nat.floor_le hU0) (Nat.floor_le hV0) (Nat.cast_nonneg _) hU0)
              (le_of_lt hlogU_pos)
    have hlog_part := hconv_char_bound (fun m => vaughanMoebiusLEV V m)
      (fun k => Real.log (k : ℝ)) (2 * (d : ℝ) * Real.log x) (by positivity)
      (fun e he L heLx => hξ_log hx2 (Nat.pos_of_mem_divisors he) heLx)
    have hzeta_part := hconv_char_bound (fun m => (vaughanLambdaLEU U * vaughanMoebiusLEV V) m)
      (fun _ => (1 : ℝ)) (d : ℝ) (Nat.cast_nonneg _)
      (fun _ _ L _ => by simpa only [Complex.ofReal_one, one_mul] using hξ_const L)
    rw [hsharp_eq]
    have htri := norm_sub_le
      (∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
        ((∑ m ∈ n.divisors, vaughanMoebiusLEV V m * Real.log ((n / m : ℕ) : ℝ) : ℝ) : ℂ) * ξ (n : ZMod d))
      (∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
        ((∑ m ∈ n.divisors, (vaughanLambdaLEU U * vaughanMoebiusLEV V) m * (1 : ℝ) : ℝ) : ℂ) * ξ (n : ZMod d))
    have h1 : (∑ m ∈ Finset.Icc 1 K, |vaughanMoebiusLEV V m|) * (r.divisors.card : ℝ) *
        (2 * (d : ℝ) * Real.log x) ≤
        2 * U * V * Real.log x * (d : ℝ) * (r.divisors.card : ℝ) := by
      calc (∑ m ∈ Finset.Icc 1 K, |vaughanMoebiusLEV V m|) * (r.divisors.card : ℝ) *
              (2 * (d : ℝ) * Real.log x)
          ≤ V * (r.divisors.card : ℝ) * (2 * (d : ℝ) * Real.log x) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hmoeb_L1 (Nat.cast_nonneg _))
              (by positivity)
        _ = 1 * (2 * V * Real.log x * (d : ℝ) * (r.divisors.card : ℝ)) := by ring
        _ ≤ U * (2 * V * Real.log x * (d : ℝ) * (r.divisors.card : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) hU2) (by positivity)
        _ = 2 * U * V * Real.log x * (d : ℝ) * (r.divisors.card : ℝ) := by ring
    have h2 : (∑ m ∈ Finset.Icc 1 K, |(vaughanLambdaLEU U * vaughanMoebiusLEV V) m|) *
        (r.divisors.card : ℝ) * (d : ℝ) ≤
        2 * U * V * Real.log U * (d : ℝ) * (r.divisors.card : ℝ) := by
      have hUV_nn : 0 ≤ U * V * Real.log U * (d : ℝ) * (r.divisors.card : ℝ) := by positivity
      calc (∑ m ∈ Finset.Icc 1 K, |(vaughanLambdaLEU U * vaughanMoebiusLEV V) m|) *
              (r.divisors.card : ℝ) * (d : ℝ)
          ≤ (U * V * Real.log U) * (r.divisors.card : ℝ) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hconv_UV_L1 (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
        _ ≤ 2 * U * V * Real.log U * (d : ℝ) * (r.divisors.card : ℝ) := by
            linarith only [hUV_nn]
    have hcomb : 2 * U * V * Real.log x * (d : ℝ) * (r.divisors.card : ℝ) +
        2 * U * V * Real.log U * (d : ℝ) * (r.divisors.card : ℝ) =
        2 * U * V * (Real.log U + Real.log x) * (d : ℝ) * (r.divisors.card : ℝ) := by ring
    linarith only [htri, hlog_part, hzeta_part, h1, h2, hcomb]
  -- Piece C: `‖S_lam‖` via `sum_vonMangoldt_not_coprime_le` + `SiegelWalfiszTheorem`!
  have hSlam_le :
      ‖S_lam‖ ≤
        (Nat.totient d : ℝ) * C_SW * (2 : ℝ) ^ A_sw * (x / (Real.log x) ^ A_sw) +
          Real.sqrt x * Real.log x +
          2 * (1 + Real.log x) ^ 2 := by
    let S_all : ℂ :=
      ∑ n ∈ Finset.Icc 1 K, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ξ (n : ZMod d)
    have hdiff_ncp : ‖S_all - S_lam‖ ≤ 2 * (1 + Real.log x) ^ 2 := by
      have hpart_r :
          S_all - S_lam =
            ∑ n ∈ (Finset.Icc 1 K).filter (fun n => ¬ Nat.Coprime n r),
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ξ (n : ZMod d) := by
        dsimp [S_all, S_lam]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K) (fun n => Nat.Coprime n r)]
        ring
      rw [hpart_r]
      calc ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => ¬ Nat.Coprime n r),
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ξ (n : ZMod d)‖
          ≤ ∑ n ∈ (Finset.Icc 1 K).filter (fun n => ¬ Nat.Coprime n r),
              ArithmeticFunction.vonMangoldt n := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            calc ArithmeticFunction.vonMangoldt n * ‖ξ (n : ZMod d)‖
                ≤ ArithmeticFunction.vonMangoldt n * 1 :=
                  mul_le_mul_of_nonneg_left (hξ_le1 _) ArithmeticFunction.vonMangoldt_nonneg
              _ = ArithmeticFunction.vonMangoldt n := mul_one _
        _ ≤ 2 * (1 + Real.log x) ^ 2 := sum_vonMangoldt_not_coprime_le hx2 hKX hr1 hrx
    have hSall_le :
        ‖S_all‖ ≤
          (Nat.totient d : ℝ) * C_SW * (2 : ℝ) ^ A_sw * (x / (Real.log x) ^ A_sw) +
            Real.sqrt x * Real.log x := by
      have hsw_term_nn :
          0 ≤ (Nat.totient d : ℝ) * C_SW * (2 : ℝ) ^ A_sw * (x / (Real.log x) ^ A_sw) := by
        have : 1 ≤ C_SW := le_max_right _ _
        positivity
      have hsqrt_term_nn : 0 ≤ Real.sqrt x * Real.log x := by positivity
      by_cases hK_small : (K : ℝ) < Real.sqrt x
      · -- Small `K < √x`: elementary bound `‖S_all‖ ≤ K * Real.log x ≤ √x * Real.log x`!
        have htriv : ‖S_all‖ ≤ Real.sqrt x * Real.log x := by
          calc ‖S_all‖
              ≤ ∑ n ∈ Finset.Icc 1 K, ArithmeticFunction.vonMangoldt n := by
                refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
                rw [norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                calc ArithmeticFunction.vonMangoldt n * ‖ξ (n : ZMod d)‖
                    ≤ ArithmeticFunction.vonMangoldt n * 1 :=
                      mul_le_mul_of_nonneg_left (hξ_le1 _) ArithmeticFunction.vonMangoldt_nonneg
                  _ = ArithmeticFunction.vonMangoldt n := mul_one _
            _ ≤ ∑ _n ∈ Finset.Icc 1 K, Real.log x := by
                refine Finset.sum_le_sum fun n hn => ?_
                rcases Finset.mem_Icc.mp hn with ⟨hn1, hnK⟩
                exact le_trans ArithmeticFunction.vonMangoldt_le_log
                  (Real.log_le_log (Nat.cast_pos.mpr hn1)
                    (le_trans (by exact_mod_cast hnK) hK_le_x))
            _ = (K : ℝ) * Real.log x := by
                rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            _ ≤ Real.sqrt x * Real.log x :=
                mul_le_mul_of_nonneg_right (le_of_lt hK_small) (le_of_lt hlogx_pos)
        linarith only [htriv, hsw_term_nn]
      · -- Large `√x ≤ K ≤ x`: partition by `u : (ZMod d)ˣ` and invoke `SiegelWalfiszTheorem`!
        have hsqrt_le_K : Real.sqrt x ≤ (K : ℝ) := not_lt.mp hK_small
        have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt x := by
          have h4 : (2 : ℝ) = Real.sqrt 4 := by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [h4]; exact Real.sqrt_le_sqrt hx4
        have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := le_trans hsqrt_ge2 hsqrt_le_K
        have hlog_sqrt_eq : Real.log (Real.sqrt x) = (1 / 2 : ℝ) * Real.log x := by
          rw [Real.log_sqrt (le_of_lt hx_pos)]; ring
        have hlog_sqrt_pos : 0 < Real.log (Real.sqrt x) := by
          rw [hlog_sqrt_eq]; positivity
        have hlog_sqrt_le_K : Real.log (Real.sqrt x) ≤ Real.log (K : ℝ) :=
          Real.log_le_log (lt_of_lt_of_le (by norm_num) hsqrt_ge2) hsqrt_le_K
        have hd_le_logK : (d : ℝ) ≤ (Real.log (K : ℝ)) ^ C_sw :=
          le_trans hd_log (pow_le_pow_left₀ (le_of_lt hlog_sqrt_pos) hlog_sqrt_le_K C_sw)
        -- Partition `S_all` by `u : (ZMod d)ˣ`!
        have hSall_units :
            S_all =
              ∑ u : (ZMod d)ˣ,
                ξ (u : ZMod d) *
                  (((mellendijkChebyPsi (K : ℝ) (u : ZMod d) -
                    (K : ℝ) / (Nat.totient d : ℝ)) : ℝ) : ℂ) := by
          have hsum_psi :
              S_all =
                ∑ u : (ZMod d)ˣ,
                  ξ (u : ZMod d) * ((mellendijkChebyPsi (K : ℝ) (u : ZMod d) : ℝ) : ℂ) := by
            dsimp [S_all]
            unfold mellendijkChebyPsi
            rw [Nat.floor_natCast]
            have hioc_eq : Finset.Ioc 0 K = Finset.Icc 1 K := by
              ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
            simp_rw [hioc_eq, Complex.ofReal_sum, Finset.mul_sum]
            -- Drop `¬ IsUnit (n : ZMod d)` on LHS, then fiber over `(Finset.univ : Finset (ZMod d)ˣ)`!
            have hdrop_nu :
                (∑ n ∈ Finset.Icc 1 K, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ξ (n : ZMod d)) =
                ∑ n ∈ (Finset.Icc 1 K).filter (fun (n : ℕ) => IsUnit (n : ZMod d)),
                  ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ξ (n : ZMod d) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun n _ hnot => ?_
              have hnu : ¬ IsUnit (n : ZMod d) :=
                fun hu => hnot (Finset.mem_filter.mpr ⟨by assumption, hu⟩)
              rw [MulChar.map_nonunit ξ hnu, mul_zero]
            rw [hdrop_nu]
            symm
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ => ?_
            by_cases hisu : IsUnit (n : ZMod d)
            · rw [if_pos hisu]
              rcases hisu with ⟨u₀, hu₀⟩
              rw [Finset.sum_eq_single u₀]
              · rw [if_pos hu₀.symm, hu₀, mul_comm]
              · intro u _ hne
                have hne_val : (n : ZMod d) ≠ (u : ZMod d) := by
                  rw [← hu₀]; exact fun h => hne (Units.ext h.symm)
                rw [if_neg hne_val]
              · intro hnot; exact absurd (Finset.mem_univ u₀) hnot
            · rw [if_neg hisu]
              refine Finset.sum_eq_zero fun u _ => ?_
              have hne_val : (n : ZMod d) ≠ (u : ZMod d) := fun h => hisu (h ▸ u.isUnit)
              rw [if_neg hne_val]
          have hsub0 :
              (∑ u : (ZMod d)ˣ,
                ξ (u : ZMod d) * (((K : ℝ) / (Nat.totient d : ℝ) : ℝ) : ℂ)) = 0 := by
            rw [← Finset.sum_mul, hξ_units0, zero_mul]
          rw [hsum_psi]
          calc (∑ u : (ZMod d)ˣ, ξ (u : ZMod d) * ((mellendijkChebyPsi (K : ℝ) (u : ZMod d) : ℝ) : ℂ))
              = (∑ u : (ZMod d)ˣ, ξ (u : ZMod d) * ((mellendijkChebyPsi (K : ℝ) (u : ZMod d) : ℝ) : ℂ)) -
                  (∑ u : (ZMod d)ˣ, ξ (u : ZMod d) * (((K : ℝ) / (Nat.totient d : ℝ) : ℝ) : ℂ)) := by
                rw [hsub0, sub_zero]
            _ = _ := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun u _ => ?_
                push_cast; ring
        have hSW_bound :
            ‖S_all‖ ≤
              (Nat.totient d : ℝ) * C_SW * (2 : ℝ) ^ A_sw * (x / (Real.log x) ^ A_sw) := by
          rw [hSall_units]
          have hpt_u : ∀ u : (ZMod d)ˣ,
              ‖ξ (u : ZMod d) *
                (((mellendijkChebyPsi (K : ℝ) (u : ZMod d) -
                  (K : ℝ) / (Nat.totient d : ℝ)) : ℝ) : ℂ)‖ ≤
              C_SW * (2 : ℝ) ^ A_sw * (x / (Real.log x) ^ A_sw) := by
            intro u
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hsw_u := hSW_raw (K : ℝ) hK_ge2 d (by omega) hd_le_logK (u : ZMod d) u.isUnit
            have hsw_C :
                C_SW_raw * ((K : ℝ) / (Real.log (K : ℝ)) ^ A_sw) ≤
                  C_SW * ((K : ℝ) / (Real.log (K : ℝ)) ^ A_sw) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _)
                (div_nonneg (Nat.cast_nonneg _)
                  (pow_nonneg (le_of_lt (lt_of_lt_of_le hlog_sqrt_pos hlog_sqrt_le_K)) A_sw))
            have hquot_K :
                (K : ℝ) / (Real.log (K : ℝ)) ^ A_sw ≤
                  (2 : ℝ) ^ A_sw * (x / (Real.log x) ^ A_sw) := by
              calc (K : ℝ) / (Real.log (K : ℝ)) ^ A_sw
                  ≤ x / (Real.log (Real.sqrt x)) ^ A_sw :=
                    div_le_div₀ (le_of_lt hx_pos) hK_le_x
                      (pow_pos hlog_sqrt_pos A_sw)
                      (pow_le_pow_left₀ (le_of_lt hlog_sqrt_pos) hlog_sqrt_le_K A_sw)
                _ = (2 : ℝ) ^ A_sw * (x / (Real.log x) ^ A_sw) := by
                    rw [hlog_sqrt_eq, mul_pow, one_div_pow]
                    have h2_ne : (2 : ℝ) ^ A_sw ≠ 0 := pow_ne_zero A_sw (by norm_num)
                    have hl_ne : (Real.log x) ^ A_sw ≠ 0 := pow_ne_zero A_sw (ne_of_gt hlogx_pos)
                    field_simp
            have hu_le :
                |mellendijkChebyPsi (K : ℝ) (u : ZMod d) - (K : ℝ) / (Nat.totient d : ℝ)| ≤
                  C_SW * (2 : ℝ) ^ A_sw * (x / (Real.log x) ^ A_sw) := by
              have hCSW_nn : 0 ≤ C_SW := le_trans zero_le_one (le_max_right _ _)
              calc |mellendijkChebyPsi (K : ℝ) (u : ZMod d) - (K : ℝ) / (Nat.totient d : ℝ)|
                  ≤ C_SW * ((K : ℝ) / (Real.log (K : ℝ)) ^ A_sw) := le_trans hsw_u hsw_C
                _ ≤ C_SW * ((2 : ℝ) ^ A_sw * (x / (Real.log x) ^ A_sw)) :=
                    mul_le_mul_of_nonneg_left hquot_K hCSW_nn
                _ = C_SW * (2 : ℝ) ^ A_sw * (x / (Real.log x) ^ A_sw) := by ring
            calc ‖ξ (u : ZMod d)‖ *
                  |mellendijkChebyPsi (K : ℝ) (u : ZMod d) - (K : ℝ) / (Nat.totient d : ℝ)|
                ≤ 1 * (C_SW * (2 : ℝ) ^ A_sw * (x / (Real.log x) ^ A_sw)) :=
                  mul_le_mul (hξ_le1 _) hu_le (abs_nonneg _) zero_le_one
              _ = C_SW * (2 : ℝ) ^ A_sw * (x / (Real.log x) ^ A_sw) := one_mul _
          calc ‖∑ u : (ZMod d)ˣ,
                  ξ (u : ZMod d) *
                    (((mellendijkChebyPsi (K : ℝ) (u : ZMod d) -
                      (K : ℝ) / (Nat.totient d : ℝ)) : ℝ) : ℂ)‖
              ≤ ∑ _u : (ZMod d)ˣ, (C_SW * (2 : ℝ) ^ A_sw * (x / (Real.log x) ^ A_sw)) :=
                le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun u _ => hpt_u u)
            _ = (Nat.totient d : ℝ) * C_SW * (2 : ℝ) ^ A_sw * (x / (Real.log x) ^ A_sw) := by
                rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient d, nsmul_eq_mul]
                ring
        linarith only [hSW_bound, hsqrt_term_nn]
    have htri_lam : ‖S_lam‖ ≤ ‖S_all‖ + ‖S_all - S_lam‖ := by
      have h := norm_sub_le S_all (S_all - S_lam)
      simpa only [sub_sub_cancel] using h
    linarith only [htri_lam, hSall_le, hdiff_ncp]
  -- Combine Pieces A, B, and C!
  have htri1 := norm_sub_le (S_lam - S_sharp) S_leu
  have htri2 := norm_sub_le S_lam S_sharp
  change ‖S_flat‖ ≤ _
  rw [hflat_split]
  linarith only [htri1, htri2, hSlam_le, hSsharp_le, hSleu_le]

set_option maxHeartbeats 800000 in
/-- **Main Deduction: `SiegelWalfiszTheorem ⟹ MellendijkBombieriVinogradov`**
(`Challenge.siegel_walfisz ⟹ Challenge.bombieri_vinogradov` with **zero** auxiliary postulates,
discharging `SmoothExistence` and `LargeSieve_convolution` unconditionally via our Section 2 discrete
Fejér hyperbolic Large-Sieve shell theorem `bv_lambdaFlat_large_conductor_bound`):
for every `A : ℕ` there exists `C : ℝ` such that for all `x ≥ 2` and `1 ≤ Q ≤ √x / (Real.log x) ^ (A + 3)`,
`∑_{1 ≤ q ≤ ⌊Q⌋} (⨆_{y ∈ [1, x]} ⨆_{a : (ZMod q)ˣ} |ψ(y; q, a) - y / φ(q)|) ≤ C * x / (Real.log x) ^ A`. -/
theorem siegelWalfisz_implies_mellendijkBombieriVinogradov
    (hSW : SiegelWalfiszTheorem) :
    MellendijkBombieriVinogradov := by
  intro A
  let X_0 : ℝ := Real.exp ((4 : ℝ) ^ (A + 7))
  obtain ⟨C_SW1, hCSW1_ge1, hSW1_bound⟩ :=
    bv_lambdaFlat_small_conductor_of_siegelWalfisz hSW (3 * A + 14) (A + 7)
  obtain ⟨C_PNT_raw, hPNT_raw⟩ := hSW (A + 3) 0
  let C_PNT : ℝ := max C_PNT_raw 1
  have hCPNT_ge1 : 1 ≤ C_PNT := le_max_right _ _
  let C_compact : ℝ :=
    (X_0 / (Real.log 2) ^ (A + 3)) * (1 + (4 : ℝ) ^ (A + 7)) * ((4 : ℝ) ^ (A + 7)) ^ A
  let C_asymp : ℝ :=
    4 * C_PNT * (2 : ℝ) ^ (A + 3) +
      4 * bvPolylogDomConst A 4 +
      2 * ((2 * A + 14 : ℕ) : ℝ) * bvPolylogDomConst A (2 * A + 15) +
      4 * bvPolylogDomConst A (4 * A + 29) +
      C_SW1 * (2 : ℝ) ^ (5 * A + 28) +
      8 * ((2 * A + 15 : ℕ) : ℝ) * bvPolylogDomConst A (6 * A + 45) +
      134400
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK4_nn : 0 ≤ bvPolylogDomConst A 4 := bvPolylogDomConst_nonneg A 4
  have hK15_nn : 0 ≤ bvPolylogDomConst A (2 * A + 15) := bvPolylogDomConst_nonneg A (2 * A + 15)
  have hK29_nn : 0 ≤ bvPolylogDomConst A (4 * A + 29) := bvPolylogDomConst_nonneg A (4 * A + 29)
  have hK45_nn : 0 ≤ bvPolylogDomConst A (6 * A + 45) := bvPolylogDomConst_nonneg A (6 * A + 45)
  have hCcomp_nn : 0 ≤ C_compact := by dsimp [C_compact, X_0]; positivity
  have hCasymp_nn : 0 ≤ C_asymp := by dsimp [C_asymp]; positivity
  refine ⟨C_compact + C_asymp, fun x hx Q hQ1 hQ_hi => ?_⟩
  rw [mul_div_assoc]
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hlogx_pos : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num) hx)
  by_cases hx_small : x ≤ X_0
  · -- Compact regime `2 ≤ x ≤ X_0`: direct triangle bound without Vaughan!
    have hlogx_ge_log2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hlogx_le_X0 : Real.log x ≤ (4 : ℝ) ^ (A + 7) := by
      simpa only [X_0, Real.log_exp] using Real.log_le_log hx_pos hx_small
    have hQ_le_const : Q ≤ X_0 / (Real.log 2) ^ (A + 3) := by
      have hsqrt_le_x : Real.sqrt x ≤ x := by
        have h1 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx_pos)
        have h2 : 1 ≤ Real.sqrt x := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hx])
        nlinarith only [h1, h2]
      calc Q ≤ Real.sqrt x / (Real.log x) ^ (A + 3) := hQ_hi
        _ ≤ X_0 / (Real.log 2) ^ (A + 3) :=
            div_le_div₀ (le_of_lt (Real.exp_pos _)) (le_trans hsqrt_le_x hx_small)
              (pow_pos hlog2_pos (A + 3))
              (pow_le_pow_left₀ (le_of_lt hlog2_pos) hlogx_ge_log2 (A + 3))
    have hpt_comp : ∀ q ∈ Finset.Icc 1 (Nat.floor Q),
        (⨆ y ∈ Set.Icc (1 : ℝ) x, ⨆ a : (ZMod q)ˣ,
          |mellendijkChebyPsi y (a : ZMod q) - y / (Nat.totient q : ℝ)|) ≤
        x * (1 + (4 : ℝ) ^ (A + 7)) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      haveI : NeZero q := ⟨Nat.ne_of_gt hq1⟩
      haveI : Nonempty (ZMod q)ˣ := inferInstance
      refine ciSup_le fun y => ?_
      by_cases hy : y ∈ Set.Icc (1 : ℝ) x
      · haveI : Nonempty (y ∈ Set.Icc (1 : ℝ) x) := ⟨hy⟩
        refine ciSup_le fun _ => ciSup_le fun a => ?_
        rcases mellendijkChebyPsi_mono_and_le (a : ZMod q) with ⟨hpsi_nn, _, hpsi_le⟩
        have hpsi_y_nn : 0 ≤ mellendijkChebyPsi y (a : ZMod q) := hpsi_nn
        have h1 : mellendijkChebyPsi y (a : ZMod q) ≤ x * (4 : ℝ) ^ (A + 7) := by
          calc mellendijkChebyPsi y (a : ZMod q)
              ≤ y * Real.log y := hpsi_le hy.1
            _ ≤ x * Real.log x :=
                mul_le_mul hy.2 (Real.log_le_log (lt_of_lt_of_le zero_lt_one hy.1) hy.2)
                  (Real.log_nonneg hy.1) (le_of_lt hx_pos)
            _ ≤ x * (4 : ℝ) ^ (A + 7) :=
                mul_le_mul_of_nonneg_left hlogx_le_X0 (le_of_lt hx_pos)
        have h2 : 0 ≤ y / (Nat.totient q : ℝ) :=
          div_nonneg (le_trans zero_le_one hy.1) (Nat.cast_nonneg _)
        have h3 : y / (Nat.totient q : ℝ) ≤ x := by
          have htot1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) :=
            by exact_mod_cast Nat.totient_pos.mpr hq1
          calc y / (Nat.totient q : ℝ) ≤ y / 1 :=
                div_le_div_of_nonneg_left (le_trans zero_le_one hy.1) zero_lt_one htot1
            _ ≤ x := by linarith only [hy.2]
        have hx_expand : x * (1 + (4 : ℝ) ^ (A + 7)) = x + x * (4 : ℝ) ^ (A + 7) := by ring
        have h4nn : 0 ≤ x * (4 : ℝ) ^ (A + 7) := by positivity
        exact abs_le.mpr
          ⟨by linarith only [hx_expand, hpsi_y_nn, h3, h4nn],
           by linarith only [hx_expand, h1, h2, hx_pos]⟩
      · simp [hy]; positivity
    have hlog_ratio : 1 ≤ ((4 : ℝ) ^ (A + 7)) ^ A / (Real.log x) ^ A :=
      (one_le_div (pow_pos hlogx_pos A)).mpr
        (pow_le_pow_left₀ (le_of_lt hlogx_pos) hlogx_le_X0 A)
    calc (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
          (⨆ y ∈ Set.Icc (1 : ℝ) x, ⨆ a : (ZMod q)ˣ,
            |mellendijkChebyPsi y (a : ZMod q) - y / (Nat.totient q : ℝ)|))
        ≤ ∑ _q ∈ Finset.Icc 1 (Nat.floor Q), (x * (1 + (4 : ℝ) ^ (A + 7))) :=
          Finset.sum_le_sum hpt_comp
      _ = ((Nat.floor Q : ℕ) : ℝ) * (x * (1 + (4 : ℝ) ^ (A + 7))) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (X_0 / (Real.log 2) ^ (A + 3)) * (x * (1 + (4 : ℝ) ^ (A + 7))) :=
          mul_le_mul_of_nonneg_right
            (le_trans (Nat.floor_le (le_trans zero_le_one hQ1)) hQ_le_const)
            (by positivity)
      _ ≤ (X_0 / (Real.log 2) ^ (A + 3)) * (x * (1 + (4 : ℝ) ^ (A + 7))) *
            (((4 : ℝ) ^ (A + 7)) ^ A / (Real.log x) ^ A) :=
          le_mul_of_one_le_right (by dsimp [X_0]; positivity) hlog_ratio
      _ = C_compact * (x / (Real.log x) ^ A) := by dsimp [C_compact]; ring
      _ ≤ (C_compact + C_asymp) * (x / (Real.log x) ^ A) :=
          mul_le_mul_of_nonneg_right (by linarith only [hCasymp_nn]) (by positivity)
  · -- Asymptotic regime `X_0 < x`: `Real.log x > 4 ^ (A + 7) ≥ 4`, `4 ≤ x`, `1 ≤ Q ≤ √x ≤ x`!
    have hx_gt_X0 : X_0 < x := not_le.mp hx_small
    have h4pow_ge4 : (4 : ℝ) ≤ (4 : ℝ) ^ (A + 7) := by
      calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
        _ ≤ (4 : ℝ) ^ (A + 7) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hlogx_ge_4pow : (4 : ℝ) ^ (A + 7) ≤ Real.log x := by
      have hl := Real.log_lt_log (Real.exp_pos _) hx_gt_X0
      simpa only [X_0, Real.log_exp] using le_of_lt hl
    have hlogx_ge4 : (4 : ℝ) ≤ Real.log x := le_trans h4pow_ge4 hlogx_ge_4pow
    have hlogx_ge1 : (1 : ℝ) ≤ Real.log x := le_trans (by norm_num) hlogx_ge4
    have hx_ge_e : Real.exp 1 ≤ x := by
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (A + 7) := le_trans (by norm_num) h4pow_ge4
      exact le_trans (Real.exp_le_exp.mpr h1) (le_of_lt hx_gt_X0)
    have hx4 : (4 : ℝ) ≤ x := by
      have he1_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he2_gt4 : (4 : ℝ) ≤ Real.exp ((4 : ℝ) ^ (A + 7)) := by
        have h2_le : (2 : ℝ) ≤ (4 : ℝ) ^ (A + 7) := le_trans (by norm_num) h4pow_ge4
        have hsq : (4 : ℝ) < Real.exp 2 := by
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith only [he1_gt2, this]
        exact le_trans (le_of_lt hsq) (Real.exp_le_exp.mpr h2_le)
      exact le_trans he2_gt4 (le_of_lt hx_gt_X0)
    have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt x := by
      have h2 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h2]; exact Real.sqrt_le_sqrt hx4
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt x := le_trans (by norm_num) hsqrt_ge2
    have hQ_le_sqrt : Q ≤ Real.sqrt x := by
      have hpow_ge1 : (1 : ℝ) ≤ (Real.log x) ^ (A + 3) := one_le_pow₀ hlogx_ge1
      calc Q ≤ Real.sqrt x / (Real.log x) ^ (A + 3) := hQ_hi
        _ ≤ Real.sqrt x / 1 := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) zero_lt_one hpow_ge1
        _ = Real.sqrt x := div_one _
    have hQx : Q ≤ x := by
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx_pos)
      nlinarith only [hQ_le_sqrt, hsqrt_ge1, hsq]
    let L_x : ℝ := bvShiftedLog x
    have hLx_ge2 : (2 : ℝ) ≤ L_x := by dsimp [L_x, bvShiftedLog]; linarith only [hlogx_ge1]
    have hLx_pos : (0 : ℝ) < L_x := lt_of_lt_of_le (by norm_num) hLx_ge2
    have hLx_le_2log : L_x ≤ 2 * Real.log x := by dsimp [L_x, bvShiftedLog]; linarith only [hlogx_ge1]
    let D_0 : ℝ := L_x ^ (A + 6)
    let U : ℝ := L_x ^ (2 * A + 14)
    let V : ℝ := L_x ^ (2 * A + 14)
    have hD0_ge2 : (2 : ℝ) ≤ D_0 := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ L_x ^ 1 := pow_le_pow_left₀ (by norm_num) hLx_ge2 1
        _ ≤ L_x ^ (A + 6) := pow_le_pow_right₀ (le_trans (by norm_num) hLx_ge2) (by omega)
    have hU_ge2 : (2 : ℝ) ≤ U := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ L_x ^ 1 := pow_le_pow_left₀ (by norm_num) hLx_ge2 1
        _ ≤ L_x ^ (2 * A + 14) := pow_le_pow_right₀ (le_trans (by norm_num) hLx_ge2) (by omega)
    have hV_ge2 : (2 : ℝ) ≤ V := hU_ge2
    have hD0_pos : (0 : ℝ) < D_0 := lt_of_lt_of_le (by norm_num) hD0_ge2
    have hU_pos : (0 : ℝ) < U := lt_of_lt_of_le (by norm_num) hU_ge2
    have hV_pos : (0 : ℝ) < V := hU_pos
    have hsqrtU_eq : Real.sqrt U = L_x ^ (A + 7) := by
      dsimp [U]
      rw [show 2 * A + 14 = (A + 7) * 2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
    have hsqrtV_eq : Real.sqrt V = L_x ^ (A + 7) := hsqrtU_eq
    have hlogU_le : Real.log U ≤ ((2 * A + 14 : ℕ) : ℝ) * L_x := by
      dsimp [U]
      rw [Real.log_pow]
      have hlogLx : Real.log L_x ≤ L_x :=
        le_trans (Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) hLx_ge2)) (by linarith)
      exact mul_le_mul_of_nonneg_left hlogLx (Nat.cast_nonneg _)
    -- Verify `D_0 ≤ (Real.log (Real.sqrt x)) ^ (A + 7)` for `bv_lambdaFlat_small_conductor_of_siegelWalfisz`!
    have hD0_le_logsqrt : D_0 ≤ (Real.log (Real.sqrt x)) ^ (A + 7) := by
      have hlog_sqrt : Real.log (Real.sqrt x) = (1 / 2 : ℝ) * Real.log x := by
        rw [Real.log_sqrt (le_of_lt hx_pos)]; ring
      rw [hlog_sqrt]
      have h1 : D_0 ≤ (2 : ℝ) ^ (A + 6) * (Real.log x) ^ (A + 6) := by
        calc D_0 = L_x ^ (A + 6) := rfl
          _ ≤ (2 * Real.log x) ^ (A + 6) := pow_le_pow_left₀ (by positivity) hLx_le_2log (A + 6)
          _ = (2 : ℝ) ^ (A + 6) * (Real.log x) ^ (A + 6) := mul_pow _ _ _
      have h2 : (2 : ℝ) ^ (A + 6) ≤ Real.log x / (2 : ℝ) ^ (A + 7) := by
        rw [le_div_iff₀ (pow_pos (by norm_num) (A + 7))]
        have h2pow : (2 : ℝ) ^ (A + 6) * (2 : ℝ) ^ (A + 7) ≤ (4 : ℝ) ^ (A + 7) := by
          have ha : (2 : ℝ) ^ (A + 6) ≤ (2 : ℝ) ^ (A + 7) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          calc (2 : ℝ) ^ (A + 6) * (2 : ℝ) ^ (A + 7)
              ≤ (2 : ℝ) ^ (A + 7) * (2 : ℝ) ^ (A + 7) :=
                mul_le_mul_of_nonneg_right ha (by positivity)
            _ = (4 : ℝ) ^ (A + 7) := by rw [← mul_pow]; norm_num
        exact le_trans h2pow hlogx_ge_4pow
      calc D_0 ≤ (2 : ℝ) ^ (A + 6) * (Real.log x) ^ (A + 6) := h1
        _ ≤ (Real.log x / (2 : ℝ) ^ (A + 7)) * (Real.log x) ^ (A + 6) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ((1 / 2 : ℝ) * Real.log x) ^ (A + 7) := by
            rw [mul_pow, one_div_pow, pow_succ]; ring
    let X : ℕ := Nat.floor x
    have hX_ge2 : 2 ≤ X := (Nat.le_floor_iff (le_of_lt hx_pos)).mpr hx
    have hIcc_ne : (Finset.Icc 1 X).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    let Q_fl : ℕ := Nat.floor Q
    have hQfl_pos : 1 ≤ Q_fl := (Nat.one_le_floor_iff Q).mpr hQ1
    have hQfl_le_Q : (Q_fl : ℝ) ≤ Q := Nat.floor_le (le_trans zero_le_one hQ1)
    have hQfl_le_x : (Q_fl : ℝ) ≤ x := le_trans hQfl_le_Q hQx
    have hLQfl_le_Lx : 1 + Real.log (Q_fl : ℝ) ≤ L_x := by
      dsimp [L_x, bvShiftedLog]
      exact add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr hQfl_pos) hQfl_le_x)
    rcases sum_inv_totient_and_divisors_le hQfl_pos with ⟨hsum_inv_tot_raw, hsum_div_tot_raw⟩
    have hsum_inv_tot :
        (∑ r ∈ Finset.Icc 1 Q_fl, (1 : ℝ) / (Nat.totient r : ℝ)) ≤ L_x ^ 2 :=
      le_trans hsum_inv_tot_raw (pow_le_pow_left₀ (by positivity) hLQfl_le_Lx 2)
    have hsum_div_tot :
        (∑ r ∈ Finset.Icc 1 Q_fl, ((r.divisors.card : ℝ) / (Nat.totient r : ℝ))) ≤ L_x ^ 4 :=
      le_trans hsum_div_tot_raw (pow_le_pow_left₀ (by positivity) hLQfl_le_Lx 4)
    -- Pointwise `(y, u)`-independent bound for each `q ∈ Finset.Icc 1 Q_fl`!
    have hpt_q : ∀ q ∈ Finset.Icc 1 Q_fl,
        (⨆ y ∈ Set.Icc (1 : ℝ) x, ⨆ u : (ZMod q)ˣ,
          |mellendijkChebyPsi y (u : ZMod q) - y / (Nat.totient q : ℝ)|) ≤
        ((Nat.totient q : ℝ)⁻¹) *
            (C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 3)) +
              2 * Real.sqrt x * L_x + 2 * L_x ^ 2) +
          2 * ((2 * A + 14 : ℕ) : ℝ) * L_x ^ (2 * A + 15) +
          4 * L_x ^ (4 * A + 29) +
          ((Nat.totient q : ℝ)⁻¹) *
            ∑ d ∈ q.divisors.filter (fun d => 1 < d),
              ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                  DirichletCharacter.IsPrimitive,
                ((Finset.Icc 1 X).sup' hIcc_ne fun K =>
                  ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n (q / d)),
                    ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)‖) := by
      intro q hq
      rcases Finset.mem_Icc.mp hq with ⟨hq1, hqQ⟩
      have hqx : (q : ℝ) ≤ x := le_trans (by exact_mod_cast hqQ) hQfl_le_x
      haveI : NeZero q := ⟨Nat.ne_of_gt hq1⟩
      haveI : Nonempty (ZMod q)ˣ := inferInstance
      refine ciSup_le fun y => ?_
      by_cases hy : y ∈ Set.Icc (1 : ℝ) x
      · haveI : Nonempty (y ∈ Set.Icc (1 : ℝ) x) := ⟨hy⟩
        refine ciSup_le fun _ => ciSup_le fun u => ?_
        -- Relate `mellendijkChebyPsi y u - y / φ(q)` to `mellendijkDelta Λ y q u + (1 / φ(q)) * (ψ_q(y) - y)`!
        have hpsi_delta_eq :
            mellendijkChebyPsi y (u : ZMod q) - y / (Nat.totient q : ℝ) =
              mellendijkDelta (fun n => ArithmeticFunction.vonMangoldt n) y q (u : ZMod q) +
                ((Nat.totient q : ℝ)⁻¹) *
                  ((∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => Nat.Coprime q n),
                    ArithmeticFunction.vonMangoldt n) - y) := by
          unfold mellendijkChebyPsi mellendijkDelta
          have hioc : Finset.Ioc 0 (Nat.floor y) = Finset.Icc 1 (Nat.floor y) := by
            ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
          rw [hioc, div_eq_inv_mul]; ring
        -- Piece 0: `|(∑_{1 ≤ n ≤ ⌊y⌋, Coprime q n} Λ(n)) - y|`
        have hpiece0 :
            |(∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => Nat.Coprime q n),
              ArithmeticFunction.vonMangoldt n) - y| ≤
            C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 3)) +
              2 * Real.sqrt x * L_x + 2 * L_x ^ 2 := by
          have hpsi1_eq :
              (∑ n ∈ Finset.Icc 1 (Nat.floor y), ArithmeticFunction.vonMangoldt n) =
                mellendijkChebyPsi y (0 : ZMod 1) := by
            unfold mellendijkChebyPsi
            have hioc : (Finset.Ioc 0 (Nat.floor y)).filter
                (fun (n : ℕ) => (n : ZMod 1) = (0 : ZMod 1)) = Finset.Icc 1 (Nat.floor y) := by
              ext n
              simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc,
                Subsingleton.elim (n : ZMod 1) (0 : ZMod 1), and_true]
              omega
            rw [hioc]
          have hncp_eq :
              (∑ n ∈ Finset.Icc 1 (Nat.floor y), ArithmeticFunction.vonMangoldt n) -
                (∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => Nat.Coprime q n),
                  ArithmeticFunction.vonMangoldt n) =
              ∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => ¬ Nat.Coprime n q),
                ArithmeticFunction.vonMangoldt n := by
            have hcomm_f :
                (Finset.Icc 1 (Nat.floor y)).filter (fun n => Nat.Coprime q n) =
                  (Finset.Icc 1 (Nat.floor y)).filter (fun n => Nat.Coprime n q) := by
              ext n; simp only [Finset.mem_filter, Nat.coprime_comm]
            rw [hcomm_f,
              ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (Nat.floor y))
                (fun n => Nat.Coprime n q)]
            ring
          have hncp_le :
              |(∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => ¬ Nat.Coprime n q),
                ArithmeticFunction.vonMangoldt n)| ≤ 2 * L_x ^ 2 := by
            rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)]
            exact sum_vonMangoldt_not_coprime_le hx (Nat.floor_mono hy.2) hq1 hqx
          have hpnt_y :
              |mellendijkChebyPsi y (0 : ZMod 1) - y| ≤
                C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 3)) +
                  2 * Real.sqrt x * L_x := by
            have hpnt_nn1 : 0 ≤ C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 3)) := by
              positivity
            have hpnt_nn2 : 0 ≤ 2 * Real.sqrt x * L_x := by positivity
            by_cases hy_small : y < Real.sqrt x
            · rcases mellendijkChebyPsi_mono_and_le (0 : ZMod 1) with ⟨hp_nn, _, hp_le⟩
              have hp_y_nn : 0 ≤ mellendijkChebyPsi y (0 : ZMod 1) := hp_nn
              have h1 : mellendijkChebyPsi y (0 : ZMod 1) ≤ Real.sqrt x * L_x := by
                calc mellendijkChebyPsi y (0 : ZMod 1)
                    ≤ y * Real.log y := hp_le hy.1
                  _ ≤ Real.sqrt x * Real.log x :=
                      mul_le_mul (le_of_lt hy_small)
                        (Real.log_le_log (lt_of_lt_of_le zero_lt_one hy.1) hy.2)
                        (Real.log_nonneg hy.1) (Real.sqrt_nonneg _)
                  _ ≤ Real.sqrt x * L_x :=
                      mul_le_mul_of_nonneg_left (by dsimp [L_x, bvShiftedLog]; linarith)
                        (Real.sqrt_nonneg _)
              have h2 : |mellendijkChebyPsi y (0 : ZMod 1) - y| ≤ 2 * Real.sqrt x * L_x := by
                have hy_le : y ≤ Real.sqrt x * L_x := by
                  calc y ≤ Real.sqrt x * 1 := by linarith only [hy_small]
                    _ ≤ Real.sqrt x * L_x :=
                        mul_le_mul_of_nonneg_left (le_trans (by norm_num) hLx_ge2) (Real.sqrt_nonneg _)
                exact abs_le.mpr
                  ⟨by linarith only [hp_y_nn, hy_le, hpnt_nn2],
                   by linarith only [h1, hy.1, hpnt_nn2]⟩
              linarith only [h2, hpnt_nn1]
            · have hsqrt_le_y : Real.sqrt x ≤ y := not_lt.mp hy_small
              have hy_ge2 : (2 : ℝ) ≤ y := le_trans hsqrt_ge2 hsqrt_le_y
              have hisu0 : IsUnit (0 : ZMod 1) := ⟨1, Subsingleton.elim _ _⟩
              have hsw1 := hPNT_raw y hy_ge2 1 Nat.one_pos (by norm_num) (0 : ZMod 1) hisu0
              rw [Nat.totient_one, Nat.cast_one, div_one] at hsw1
              have hlog_sqrt : Real.log (Real.sqrt x) = (1 / 2 : ℝ) * Real.log x := by
                rw [Real.log_sqrt (le_of_lt hx_pos)]; ring
              have hlog_sqrt_pos : 0 < Real.log (Real.sqrt x) := by rw [hlog_sqrt]; positivity
              have hlog_sqrt_le_y : Real.log (Real.sqrt x) ≤ Real.log y :=
                Real.log_le_log (lt_of_lt_of_le (by norm_num) hsqrt_ge2) hsqrt_le_y
              have hquot_y :
                  y / (Real.log y) ^ (A + 3) ≤
                    (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 3)) := by
                calc y / (Real.log y) ^ (A + 3)
                    ≤ x / (Real.log (Real.sqrt x)) ^ (A + 3) :=
                      div_le_div₀ (le_of_lt hx_pos) hy.2
                        (pow_pos hlog_sqrt_pos (A + 3))
                        (pow_le_pow_left₀ (le_of_lt hlog_sqrt_pos) hlog_sqrt_le_y (A + 3))
                  _ = (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 3)) := by
                      rw [hlog_sqrt, mul_pow, one_div_pow]
                      have h2_ne : (2 : ℝ) ^ (A + 3) ≠ 0 := pow_ne_zero (A + 3) (by norm_num)
                      have hl_ne : (Real.log x) ^ (A + 3) ≠ 0 :=
                        pow_ne_zero (A + 3) (ne_of_gt hlogx_pos)
                      field_simp
              have h1 : |mellendijkChebyPsi y (0 : ZMod 1) - y| ≤
                  C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 3)) := by
                calc |mellendijkChebyPsi y (0 : ZMod 1) - y|
                    ≤ C_PNT_raw * (y / (Real.log y) ^ (A + 3)) := hsw1
                  _ ≤ C_PNT * (y / (Real.log y) ^ (A + 3)) :=
                      mul_le_mul_of_nonneg_right (le_max_left _ _)
                        (div_nonneg (le_trans zero_le_one hy.1)
                          (pow_nonneg (le_of_lt (lt_of_lt_of_le hlog_sqrt_pos hlog_sqrt_le_y)) (A + 3)))
                  _ ≤ C_PNT * ((2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 3))) :=
                      mul_le_mul_of_nonneg_left hquot_y (le_trans zero_le_one hCPNT_ge1)
                  _ = C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 3)) := by ring
              linarith only [h1, hpnt_nn2]
          have hdecomp :
              (∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => Nat.Coprime q n),
                ArithmeticFunction.vonMangoldt n) - y =
              (mellendijkChebyPsi y (0 : ZMod 1) - y) -
                (∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => ¬ Nat.Coprime n q),
                  ArithmeticFunction.vonMangoldt n) := by
            linarith only [hpsi1_eq, hncp_eq]
          rw [hdecomp]
          have htri := abs_sub
            (mellendijkChebyPsi y (0 : ZMod 1) - y)
            (∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => ¬ Nat.Coprime n q),
              ArithmeticFunction.vonMangoldt n)
          linarith only [htri, hpnt_y, hncp_le]
        -- Decompose `mellendijkDelta Λ = mellendijkDelta Λ♯ + mellendijkDelta Λ♭ + mellendijkDelta Λ_{≤ U}`!
        have hdelta_vaughan :
            mellendijkDelta (fun n => ArithmeticFunction.vonMangoldt n) y q (u : ZMod q) =
              mellendijkDelta (fun n => vaughanLambdaSharp U V n) y q (u : ZMod q) +
                mellendijkDelta (fun n => vaughanLambdaFlat U V n) y q (u : ZMod q) +
                mellendijkDelta (fun n => vaughanLambdaLEU U n) y q (u : ZMod q) := by
          unfold mellendijkDelta
          have hv1 : ∀ S : Finset ℕ,
              (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) =
                (∑ n ∈ S, vaughanLambdaSharp U V n) +
                  (∑ n ∈ S, vaughanLambdaFlat U V n) +
                  (∑ n ∈ S, vaughanLambdaLEU U n) := by
            intro S
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun n _ => vaughan_lambda_decomp U V n
          rw [hv1, hv1]; ring
        -- Piece 1: `|mellendijkDelta Λ_{≤ U} y q u| ≤ 2 * (2 * A + 14) * L_x ^ (2 * A + 15)`!
        have hpiece1 :
            |mellendijkDelta (fun n => vaughanLambdaLEU U n) y q (u : ZMod q)| ≤
              2 * ((2 * A + 14 : ℕ) : ℝ) * L_x ^ (2 * A + 15) := by
          have hU0 : 0 ≤ U := le_trans (by norm_num) hU_ge2
          have hlogU_pos : 0 < Real.log U := Real.log_pos (lt_of_lt_of_le (by norm_num) hU_ge2)
          have hnn_leu : ∀ n : ℕ, 0 ≤ vaughanLambdaLEU U n := by
            intro n; unfold vaughanLambdaLEU; dsimp only [ArithmeticFunction.coe_mk]
            split_ifs
            · exact ArithmeticFunction.vonMangoldt_nonneg
            · exact le_rfl
          have hsum_leu :
              (∑ n ∈ Finset.Icc 1 (Nat.floor y), vaughanLambdaLEU U n) ≤ U * Real.log U := by
            calc (∑ n ∈ Finset.Icc 1 (Nat.floor y), vaughanLambdaLEU U n)
                = ∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => 1 ≤ n ∧ n ≤ Nat.floor U),
                    ArithmeticFunction.vonMangoldt n := by
                  unfold vaughanLambdaLEU; dsimp only [ArithmeticFunction.coe_mk]
                  rw [Finset.sum_filter]
              _ ≤ ∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => 1 ≤ n ∧ n ≤ Nat.floor U),
                    Real.log U := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  rcases (Finset.mem_filter.mp hn).2 with ⟨hn1, hnU⟩
                  exact le_trans ArithmeticFunction.vonMangoldt_le_log
                    (Real.log_le_log (Nat.cast_pos.mpr hn1)
                      (le_trans (by exact_mod_cast hnU) (Nat.floor_le hU0)))
              _ ≤ ∑ _n ∈ Finset.Icc 1 (Nat.floor U), Real.log U :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (fun n hn => Finset.mem_Icc.mpr (Finset.mem_filter.mp hn).2)
                    (fun _ _ _ => le_of_lt hlogU_pos)
              _ = ((Nat.floor U : ℕ) : ℝ) * Real.log U := by
                  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
              _ ≤ U * Real.log U :=
                  mul_le_mul_of_nonneg_right (Nat.floor_le hU0) (le_of_lt hlogU_pos)
          have ha_le :
              (∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun (n : ℕ) => (n : ZMod q) = (u : ZMod q)),
                vaughanLambdaLEU U n) ≤ U * Real.log U :=
            le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun n _ _ => hnn_leu n)) hsum_leu
          have hb_le :
              ((Nat.totient q : ℝ)⁻¹) *
                (∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => Nat.Coprime q n),
                  vaughanLambdaLEU U n) ≤ U * Real.log U := by
            have hinv : ((Nat.totient q : ℝ)⁻¹) ≤ 1 :=
              inv_le_one_of_one_le₀ (by exact_mod_cast Nat.totient_pos.mpr hq1)
            have hs :
                (∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => Nat.Coprime q n),
                  vaughanLambdaLEU U n) ≤ U * Real.log U :=
              le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun n _ _ => hnn_leu n)) hsum_leu
            calc ((Nat.totient q : ℝ)⁻¹) * _
                ≤ 1 * (U * Real.log U) :=
                  mul_le_mul hinv hs (Finset.sum_nonneg fun n _ => hnn_leu n) zero_le_one
              _ = U * Real.log U := one_mul _
          have ha_nn :
              0 ≤ ∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun (n : ℕ) => (n : ZMod q) = (u : ZMod q)),
                vaughanLambdaLEU U n := Finset.sum_nonneg fun n _ => hnn_leu n
          have hb_nn :
              0 ≤ ((Nat.totient q : ℝ)⁻¹) *
                (∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => Nat.Coprime q n),
                  vaughanLambdaLEU U n) :=
            mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun n _ => hnn_leu n)
          have hraw : |mellendijkDelta (fun n => vaughanLambdaLEU U n) y q (u : ZMod q)| ≤
              2 * (U * Real.log U) := by
            unfold mellendijkDelta
            exact abs_le.mpr ⟨by linarith only [ha_nn, hb_le, ha_le, hb_nn],
              by linarith only [ha_le, hb_nn, ha_nn, hb_le]⟩
          calc |mellendijkDelta (fun n => vaughanLambdaLEU U n) y q (u : ZMod q)|
              ≤ 2 * (U * Real.log U) := hraw
            _ ≤ 2 * (U * (((2 * A + 14 : ℕ) : ℝ) * L_x)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hlogU_le hU0) (by norm_num)
            _ = 2 * ((2 * A + 14 : ℕ) : ℝ) * L_x ^ (2 * A + 15) := by
                dsimp [U]; rw [pow_succ]; ring
        -- Piece 2: `|mellendijkDelta Λ♯ y q u| ≤ 4 * L_x ^ (4 * A + 29)`!
        have hpiece2 :
            |mellendijkDelta (fun n => vaughanLambdaSharp U V n) y q (u : ZMod q)| ≤
              4 * L_x ^ (4 * A + 29) := by
          have hs := (bv_lambdaSharp_bound hx (le_trans (by norm_num) hU_ge2)
            (le_trans (by norm_num) hV_ge2)).1 hy.2 hq1 u
          calc |mellendijkDelta (fun n => vaughanLambdaSharp U V n) y q (u : ZMod q)|
              ≤ 4 * U * V * Real.log x := hs
            _ ≤ 4 * U * V * L_x :=
                mul_le_mul_of_nonneg_left (by dsimp [L_x, bvShiftedLog]; linarith) (by positivity)
            _ = 4 * L_x ^ (4 * A + 29) := by
                dsimp [U, V]
                rw [show 4 * A + 29 = (2 * A + 14) + (2 * A + 14) + 1 by omega,
                  pow_add, pow_add, pow_one]; ring
        -- Piece 3: `|mellendijkDelta Λ♭ y q u|` bounded uniformly over `K = ⌊y⌋₊ ∈ Icc 1 X`!
        have hpiece3 :
            |mellendijkDelta (fun n => vaughanLambdaFlat U V n) y q (u : ZMod q)| ≤
              ((Nat.totient q : ℝ)⁻¹) *
                ∑ d ∈ q.divisors.filter (fun d => 1 < d),
                  ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                      DirichletCharacter.IsPrimitive,
                    ((Finset.Icc 1 X).sup' hIcc_ne fun K =>
                      ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n (q / d)),
                        ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)‖) := by
          have hy_mem : Nat.floor y ∈ Finset.Icc 1 X :=
            Finset.mem_Icc.mpr ⟨(Nat.one_le_floor_iff y).mpr hy.1, Nat.floor_mono hy.2⟩
          refine le_trans (mellendijkDelta_le_nonprincipal_conductor_sum _ y u) ?_
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
          refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun ξ _ => ?_
          exact Finset.le_sup'
            (f := fun K =>
              ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n (q / d)),
                ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)‖) hy_mem
        -- Combine Pieces 0, 1, 2, 3!
        rw [hpsi_delta_eq, hdelta_vaughan]
        have htri_a := abs_add_le
          (mellendijkDelta (fun n => vaughanLambdaSharp U V n) y q (u : ZMod q) +
            mellendijkDelta (fun n => vaughanLambdaFlat U V n) y q (u : ZMod q) +
            mellendijkDelta (fun n => vaughanLambdaLEU U n) y q (u : ZMod q))
          (((Nat.totient q : ℝ)⁻¹) *
            ((∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => Nat.Coprime q n),
              ArithmeticFunction.vonMangoldt n) - y))
        have htri_b := abs_add_le
          (mellendijkDelta (fun n => vaughanLambdaSharp U V n) y q (u : ZMod q) +
            mellendijkDelta (fun n => vaughanLambdaFlat U V n) y q (u : ZMod q))
          (mellendijkDelta (fun n => vaughanLambdaLEU U n) y q (u : ZMod q))
        have htri_c := abs_add_le
          (mellendijkDelta (fun n => vaughanLambdaSharp U V n) y q (u : ZMod q))
          (mellendijkDelta (fun n => vaughanLambdaFlat U V n) y q (u : ZMod q))
        have h0_mul :
            |((Nat.totient q : ℝ)⁻¹) *
              ((∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => Nat.Coprime q n),
                ArithmeticFunction.vonMangoldt n) - y)| ≤
            ((Nat.totient q : ℝ)⁻¹) *
              (C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 3)) +
                2 * Real.sqrt x * L_x + 2 * L_x ^ 2) := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
          exact mul_le_mul_of_nonneg_left hpiece0 (inv_nonneg.mpr (Nat.cast_nonneg _))
        linarith only [htri_a, htri_b, htri_c, h0_mul, hpiece1, hpiece2, hpiece3]
      · simp [hy]
        have : 0 ≤ C_PNT := le_trans zero_le_one hCPNT_ge1
        refine add_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity)) (by positivity)) ?_
        refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun ξ _ =>
            le_trans (norm_nonneg _)
              (Finset.le_sup'
                (f := fun K =>
                  ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n (q / d)),
                    ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)‖)
                (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)))
    -- Sum Pieces 0, 1, 2 over `q ∈ Finset.Icc 1 Q_fl`!
    have hsum_P0 :
        (∑ q ∈ Finset.Icc 1 Q_fl,
          ((Nat.totient q : ℝ)⁻¹) *
            (C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 3)) +
              2 * Real.sqrt x * L_x + 2 * L_x ^ 2)) ≤
        (4 * C_PNT * (2 : ℝ) ^ (A + 3) + 4 * bvPolylogDomConst A 4) * (x / (Real.log x) ^ A) := by
      have htot_inv :
          (∑ q ∈ Finset.Icc 1 Q_fl, ((Nat.totient q : ℝ)⁻¹)) ≤ L_x ^ 2 := by
        simpa only [one_div] using hsum_inv_tot
      rw [← Finset.sum_mul]
      have hLx2_le : L_x ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
        calc L_x ^ 2 ≤ (2 * Real.log x) ^ 2 := pow_le_pow_left₀ (by positivity) hLx_le_2log 2
          _ = 4 * (Real.log x) ^ 2 := by ring
      have ha :
          L_x ^ 2 * (C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 3))) ≤
            4 * C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ A) := by
        calc L_x ^ 2 * (C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 3)))
            ≤ (4 * (Real.log x) ^ 2) * (C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 3))) :=
              mul_le_mul_of_nonneg_right hLx2_le (by positivity)
          _ = 4 * C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 1)) := by
              have hl_ne : Real.log x ≠ 0 := ne_of_gt hlogx_pos
              have hpowL : (Real.log x) ^ (A + 3) = (Real.log x) ^ (A + 1) * (Real.log x) ^ 2 := by
                rw [show A + 3 = (A + 1) + 2 by omega, pow_add]
              rw [hpowL]
              field_simp
          _ ≤ 4 * C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ A) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (le_of_lt hx_pos) (pow_pos hlogx_pos A)
                  (pow_le_pow_right₀ hlogx_ge1 (Nat.le_succ A)))
                (by positivity)
      have hb :
          L_x ^ 2 * (2 * Real.sqrt x * L_x + 2 * L_x ^ 2) ≤
            4 * bvPolylogDomConst A 4 * (x / (Real.log x) ^ A) := by
        have h1 : 2 * Real.sqrt x * L_x + 2 * L_x ^ 2 ≤ 4 * Real.sqrt x * L_x ^ 2 := by
          have ha1 : 2 * Real.sqrt x * L_x ≤ 2 * Real.sqrt x * L_x ^ 2 := by
            have : L_x ≤ L_x ^ 2 := by nlinarith only [hLx_ge2]
            nlinarith only [this, hsqrt_ge1]
          have ha2 : 2 * L_x ^ 2 ≤ 2 * Real.sqrt x * L_x ^ 2 := by
            have : (0 : ℝ) ≤ L_x ^ 2 := sq_nonneg L_x
            nlinarith only [this, hsqrt_ge1]
          linarith only [ha1, ha2]
        calc L_x ^ 2 * (2 * Real.sqrt x * L_x + 2 * L_x ^ 2)
            ≤ L_x ^ 2 * (4 * Real.sqrt x * L_x ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = 4 * (Real.sqrt x * L_x ^ 4) := by ring
          _ ≤ 4 * (bvPolylogDomConst A 4 * (x / (Real.log x) ^ A)) :=
              mul_le_mul_of_nonneg_left
                (sqrt_mul_one_add_log_pow_le_div_log_pow 4 A hx_ge_e) (by norm_num)
          _ = 4 * bvPolylogDomConst A 4 * (x / (Real.log x) ^ A) := by ring
      have hstep :
          (∑ q ∈ Finset.Icc 1 Q_fl, ((Nat.totient q : ℝ)⁻¹)) *
              (C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 3)) +
                2 * Real.sqrt x * L_x + 2 * L_x ^ 2) ≤
          L_x ^ 2 *
              (C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 3)) +
                2 * Real.sqrt x * L_x + 2 * L_x ^ 2) :=
        mul_le_mul_of_nonneg_right htot_inv (by positivity)
      have hsplit_mul :
          L_x ^ 2 *
              (C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 3)) +
                2 * Real.sqrt x * L_x + 2 * L_x ^ 2) =
          L_x ^ 2 * (C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ (A + 3))) +
            L_x ^ 2 * (2 * Real.sqrt x * L_x + 2 * L_x ^ 2) := by ring
      have hrhs_add :
          (4 * C_PNT * (2 : ℝ) ^ (A + 3) + 4 * bvPolylogDomConst A 4) * (x / (Real.log x) ^ A) =
            4 * C_PNT * (2 : ℝ) ^ (A + 3) * (x / (Real.log x) ^ A) +
              4 * bvPolylogDomConst A 4 * (x / (Real.log x) ^ A) := by ring
      linarith only [hstep, hsplit_mul, ha, hb, hrhs_add]
    have hsum_P1 :
        (∑ _q ∈ Finset.Icc 1 Q_fl, (2 * ((2 * A + 14 : ℕ) : ℝ) * L_x ^ (2 * A + 15))) ≤
          (2 * ((2 * A + 14 : ℕ) : ℝ) * bvPolylogDomConst A (2 * A + 15)) * (x / (Real.log x) ^ A) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      calc (Q_fl : ℝ) * (2 * ((2 * A + 14 : ℕ) : ℝ) * L_x ^ (2 * A + 15))
          ≤ Real.sqrt x * (2 * ((2 * A + 14 : ℕ) : ℝ) * L_x ^ (2 * A + 15)) :=
            mul_le_mul_of_nonneg_right (le_trans hQfl_le_Q hQ_le_sqrt) (by positivity)
        _ = 2 * ((2 * A + 14 : ℕ) : ℝ) * (Real.sqrt x * L_x ^ (2 * A + 15)) := by ring
        _ ≤ 2 * ((2 * A + 14 : ℕ) : ℝ) * (bvPolylogDomConst A (2 * A + 15) * (x / (Real.log x) ^ A)) :=
            mul_le_mul_of_nonneg_left
              (sqrt_mul_one_add_log_pow_le_div_log_pow (2 * A + 15) A hx_ge_e)
              (by positivity)
        _ = (2 * ((2 * A + 14 : ℕ) : ℝ) * bvPolylogDomConst A (2 * A + 15)) * (x / (Real.log x) ^ A) := by ring
    have hsum_P2 :
        (∑ _q ∈ Finset.Icc 1 Q_fl, (4 * L_x ^ (4 * A + 29))) ≤
          (4 * bvPolylogDomConst A (4 * A + 29)) * (x / (Real.log x) ^ A) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      calc (Q_fl : ℝ) * (4 * L_x ^ (4 * A + 29))
          ≤ Real.sqrt x * (4 * L_x ^ (4 * A + 29)) :=
            mul_le_mul_of_nonneg_right (le_trans hQfl_le_Q hQ_le_sqrt) (by positivity)
        _ = 4 * (Real.sqrt x * L_x ^ (4 * A + 29)) := by ring
        _ ≤ 4 * (bvPolylogDomConst A (4 * A + 29) * (x / (Real.log x) ^ A)) :=
            mul_le_mul_of_nonneg_left
              (sqrt_mul_one_add_log_pow_le_div_log_pow (4 * A + 29) A hx_ge_e) (by norm_num)
        _ = (4 * bvPolylogDomConst A (4 * A + 29)) * (x / (Real.log x) ^ A) := by ring
    -- Reindex Piece 3 (`(q ∈ Icc 1 Q_fl, d ∈ q.divisors with 1 < d)`) into `(r ∈ Icc 1 Q_fl, d ∈ Ioc 1 ⌊Q / r⌋)`!
    let FlatTerm : ℕ → ℕ → ℝ := fun r d =>
      ((1 : ℝ) / (Nat.totient d : ℝ)) *
        ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive,
          ((Finset.Icc 1 X).sup' hIcc_ne fun K =>
            ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
              ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)‖)
    have hFlatTerm_nn : ∀ r d : ℕ, 0 ≤ FlatTerm r d := by
      intro r d
      dsimp [FlatTerm]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun ξ _ =>
        le_trans (norm_nonneg _)
          (Finset.le_sup'
            (f := fun K =>
              ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
                ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)‖)
            (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)))
    have hreindex_P3 :
        (∑ q ∈ Finset.Icc 1 Q_fl,
          ((Nat.totient q : ℝ)⁻¹) *
            ∑ d ∈ q.divisors.filter (fun d => 1 < d),
              ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                  DirichletCharacter.IsPrimitive,
                ((Finset.Icc 1 X).sup' hIcc_ne fun K =>
                  ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n (q / d)),
                    ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)‖)) ≤
        ∑ r ∈ Finset.Icc 1 Q_fl,
          ((1 : ℝ) / (Nat.totient r : ℝ)) *
            (∑ d ∈ Finset.Ioc 1 (Nat.floor (Q / (r : ℝ))), FlatTerm r d) := by
      let QSig := (Finset.Icc 1 Q_fl).sigma (fun q => q.divisors.filter (fun d => 1 < d))
      let RSig := (Finset.Icc 1 Q_fl).sigma (fun r => Finset.Ioc 1 (Nat.floor (Q / (r : ℝ))))
      let φ_qr : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x_q => ⟨x_q.1 / x_q.2, x_q.2⟩
      have hmaps_qr : ∀ x_q ∈ QSig, φ_qr x_q ∈ RSig := by
        intro x_q hx
        rcases Finset.mem_sigma.mp hx with ⟨hq_icc, hd_f⟩
        rcases Finset.mem_Icc.mp hq_icc with ⟨hq1, hqQ⟩
        rcases Finset.mem_filter.mp hd_f with ⟨hd_div, hd1⟩
        have hd_dvd : x_q.2 ∣ x_q.1 := Nat.dvd_of_mem_divisors hd_div
        have hd_pos : 1 ≤ x_q.2 := le_of_lt hd1
        let r := x_q.1 / x_q.2
        have hr1 : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hq1 hd_dvd) hd_pos
        have hrQ : r ≤ Q_fl := le_trans (Nat.div_le_self _ _) hqQ
        have hd_le_Qr : x_q.2 ≤ Nat.floor (Q / (r : ℝ)) := by
          have hdr_eq : x_q.2 * r = x_q.1 := Nat.mul_div_cancel' hd_dvd
          have hdr_le_Q : (x_q.2 : ℝ) * (r : ℝ) ≤ Q :=
            le_trans (by exact_mod_cast (hdr_eq.symm ▸ hqQ : x_q.2 * r ≤ Q_fl)) hQfl_le_Q
          have hd_le_div : (x_q.2 : ℝ) ≤ Q / (r : ℝ) :=
            (le_div_iff₀ (Nat.cast_pos.mpr hr1)).mpr hdr_le_Q
          simpa only [Nat.floor_natCast] using Nat.floor_mono hd_le_div
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrQ⟩, Finset.mem_Ioc.mpr ⟨hd1, hd_le_Qr⟩⟩
      have hinj_qr : ∀ x₁ ∈ QSig, ∀ x₂ ∈ QSig, φ_qr x₁ = φ_qr x₂ → x₁ = x₂ := by
        intro x₁ hx₁ x₂ hx₂ heq
        have hd1 : x₁.2 ∣ x₁.1 :=
          Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1
        have hd2 : x₂.2 ∣ x₂.1 :=
          Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1
        have h_r : x₁.1 / x₁.2 = x₂.1 / x₂.2 := congrArg Sigma.fst heq
        have h_d : x₁.2 = x₂.2 := congrArg Sigma.snd heq
        have h_q : x₁.1 = x₂.1 := by
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, h_r, h_d]
        cases x₁; cases x₂; dsimp at h_q h_d; subst h_q h_d; rfl
      have hlhs_sig :
          (∑ q ∈ Finset.Icc 1 Q_fl,
            ((Nat.totient q : ℝ)⁻¹) *
              ∑ d ∈ q.divisors.filter (fun d => 1 < d),
                ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                    DirichletCharacter.IsPrimitive,
                  ((Finset.Icc 1 X).sup' hIcc_ne fun K =>
                    ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n (q / d)),
                      ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)‖)) ≤
          ∑ x_q ∈ QSig, ((1 : ℝ) / (Nat.totient (x_q.1 / x_q.2) : ℝ)) * FlatTerm (x_q.1 / x_q.2) x_q.2 := by
        dsimp only [QSig]
        rw [Finset.sum_sigma]
        refine Finset.sum_le_sum fun q hq => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd => ?_
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
        have hd1 : 1 ≤ d := le_of_lt (Finset.mem_filter.mp hd).2
        have hr1 : 1 ≤ q / d := Nat.div_pos (Nat.le_of_dvd hq1 hd_dvd) hd1
        have hsuper : (Nat.totient (q / d) : ℝ) * (Nat.totient d : ℝ) ≤ (Nat.totient q : ℝ) := by
          have hnat := nat_totient_supermultiplicative hr1 hd1
          rw [Nat.div_mul_cancel hd_dvd] at hnat
          exact_mod_cast hnat
        have hprod_pos : (0 : ℝ) < (Nat.totient (q / d) : ℝ) * (Nat.totient d : ℝ) :=
          mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1))
            (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1))
        have hinv_le : ((Nat.totient q : ℝ)⁻¹) ≤
            ((1 : ℝ) / (Nat.totient (q / d) : ℝ)) * ((1 : ℝ) / (Nat.totient d : ℝ)) := by
          rw [← one_div, one_div_mul_one_div]
          exact one_div_le_one_div_of_le hprod_pos hsuper
        dsimp only [FlatTerm]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hinv_le
          (Finset.sum_nonneg fun ξ _ =>
            le_trans (norm_nonneg _)
              (Finset.le_sup'
                (f := fun K =>
                  ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n (q / d)),
                    ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)‖)
                (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)))
      refine le_trans hlhs_sig ?_
      have hrhs_sig :
          (∑ r ∈ Finset.Icc 1 Q_fl,
            ((1 : ℝ) / (Nat.totient r : ℝ)) *
              (∑ d ∈ Finset.Ioc 1 (Nat.floor (Q / (r : ℝ))), FlatTerm r d)) =
          ∑ y_r ∈ RSig, ((1 : ℝ) / (Nat.totient y_r.1 : ℝ)) * FlatTerm y_r.1 y_r.2 := by
        dsimp only [RSig]; rw [Finset.sum_sigma]
        exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
      rw [hrhs_sig, ← Finset.sum_fiberwise_of_maps_to hmaps_qr]
      refine Finset.sum_le_sum fun y_r _ => ?_
      have hcongr :
          (∑ x_q ∈ QSig.filter (fun x_q => φ_qr x_q = y_r),
            ((1 : ℝ) / (Nat.totient (x_q.1 / x_q.2) : ℝ)) * FlatTerm (x_q.1 / x_q.2) x_q.2) =
          ((QSig.filter (fun x_q => φ_qr x_q = y_r)).card : ℝ) *
            (((1 : ℝ) / (Nat.totient y_r.1 : ℝ)) * FlatTerm y_r.1 y_r.2) := by
        have h1 : ∀ x_q ∈ QSig.filter (fun x_q => φ_qr x_q = y_r),
            ((1 : ℝ) / (Nat.totient (x_q.1 / x_q.2) : ℝ)) * FlatTerm (x_q.1 / x_q.2) x_q.2 =
              ((1 : ℝ) / (Nat.totient y_r.1 : ℝ)) * FlatTerm y_r.1 y_r.2 := by
          intro x_q hx
          have heq : φ_qr x_q = y_r := (Finset.mem_filter.mp hx).2
          rw [show x_q.1 / x_q.2 = y_r.1 from congrArg Sigma.fst heq,
            show x_q.2 = y_r.2 from congrArg Sigma.snd heq]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      have hle1 : (QSig.filter (fun x_q => φ_qr x_q = y_r)).card ≤ 1 :=
        Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ =>
          hinj_qr x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1
            ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
      calc ((QSig.filter (fun x_q => φ_qr x_q = y_r)).card : ℝ) * _
          ≤ 1 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hle1)
            (mul_nonneg (by positivity) (hFlatTerm_nn _ _))
        _ = _ := one_mul _
    -- Split `Finset.Ioc 1 (Nat.floor (Q / r))` into `⊆ Finset.Ioc 1 ⌊D_0⌋` + `Finset.Ioc ⌊D_0⌋ ⌊Q / r⌋`!
    have hsplit_Ioc_d : ∀ r ∈ Finset.Icc 1 Q_fl,
        (∑ d ∈ Finset.Ioc 1 (Nat.floor (Q / (r : ℝ))), FlatTerm r d) ≤
          (∑ d ∈ Finset.Ioc 1 (Nat.floor D_0), FlatTerm r d) +
            (∑ d ∈ Finset.Ioc (Nat.floor D_0) (Nat.floor (Q / (r : ℝ))), FlatTerm r d) := by
      intro r _
      have hsub_u :
          Finset.Ioc 1 (Nat.floor (Q / (r : ℝ))) ⊆
            Finset.Ioc 1 (Nat.floor D_0) ∪
              Finset.Ioc (Nat.floor D_0) (Nat.floor (Q / (r : ℝ))) := by
        intro d hd
        rcases Finset.mem_Ioc.mp hd with ⟨h1, h2⟩
        rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ioc]
        by_cases hdD : d ≤ Nat.floor D_0
        · exact Or.inl ⟨h1, hdD⟩
        · exact Or.inr ⟨not_le.mp hdD, h2⟩
      have hdisj_u :
          Disjoint (Finset.Ioc 1 (Nat.floor D_0))
            (Finset.Ioc (Nat.floor D_0) (Nat.floor (Q / (r : ℝ)))) :=
        Finset.disjoint_left.mpr fun d h1 h2 => by
          have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [← Finset.sum_union hdisj_u]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun d _ _ => hFlatTerm_nn r d)
    -- Bound Piece 3a: small conductors `d ∈ Finset.Ioc 1 (Nat.floor D_0)`!
    have hsum_P3a :
        (∑ r ∈ Finset.Icc 1 Q_fl,
          ((1 : ℝ) / (Nat.totient r : ℝ)) *
            (∑ d ∈ Finset.Ioc 1 (Nat.floor D_0), FlatTerm r d)) ≤
        (C_SW1 * (2 : ℝ) ^ (5 * A + 28) +
          8 * ((2 * A + 15 : ℕ) : ℝ) * bvPolylogDomConst A (6 * A + 45)) *
            (x / (Real.log x) ^ A) := by
      have hD0_nn : 0 ≤ D_0 := le_trans (by norm_num) hD0_ge2
      have hpt_r_small : ∀ r ∈ Finset.Icc 1 Q_fl,
          (∑ d ∈ Finset.Ioc 1 (Nat.floor D_0), FlatTerm r d) ≤
            D_0 ^ 2 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14)) +
              D_0 * (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U) +
              2 * D_0 ^ 2 * U * V * (Real.log U + L_x) * (r.divisors.card : ℝ) := by
        intro r hr
        rcases Finset.mem_Icc.mp hr with ⟨hr1, hrQ⟩
        have hrx : (r : ℝ) ≤ x := le_trans (by exact_mod_cast hrQ) hQfl_le_x
        have hpt_d_small : ∀ d ∈ Finset.Ioc 1 (Nat.floor D_0),
            FlatTerm r d ≤
              D_0 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14)) +
                (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U) +
                2 * D_0 * U * V * (Real.log U + L_x) * (r.divisors.card : ℝ) := by
          intro d hd
          rcases Finset.mem_Ioc.mp hd with ⟨hd1, hd_fl⟩
          have hd_le_D0 : (d : ℝ) ≤ D_0 :=
            le_trans (by exact_mod_cast hd_fl) (Nat.floor_le hD0_nn)
          have hd_le_log : (d : ℝ) ≤ (Real.log (Real.sqrt x)) ^ (A + 7) :=
            le_trans hd_le_D0 hD0_le_logsqrt
          have htot_d_pos : (0 : ℝ) < (Nat.totient d : ℝ) :=
            Nat.cast_pos.mpr (Nat.totient_pos.mpr (le_of_lt hd1))
          have htot_le_D0 : (Nat.totient d : ℝ) ≤ D_0 :=
            le_trans (by exact_mod_cast Nat.totient_le d) hd_le_D0
          haveI : NeZero d := ⟨by omega⟩
          have hcard_prim :
              (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                DirichletCharacter.IsPrimitive).card : ℝ) ≤ (Nat.totient d : ℝ) := by
            have hcard_eq : Fintype.card (DirichletCharacter ℂ d) = Nat.totient d := by
              rw [← Nat.card_eq_fintype_card]
              exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
            have hsub_le :
                ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                  DirichletCharacter.IsPrimitive).card ≤ Nat.totient d := by
              rw [← hcard_eq, ← Finset.card_univ]
              exact Finset.card_filter_le _ _
            exact_mod_cast hsub_le
          have hsup_ξ : ∀ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                DirichletCharacter.IsPrimitive,
              ((Finset.Icc 1 X).sup' hIcc_ne fun K =>
                ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n r),
                  ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)‖) ≤
              D_0 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14)) +
                (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U) +
                2 * D_0 * U * V * (Real.log U + L_x) * (r.divisors.card : ℝ) := by
            intro ξ hξ
            have hprim : ξ.IsPrimitive := (Finset.mem_filter.mp hξ).2
            refine Finset.sup'_le _ _ fun K hK => ?_
            have hraw := hSW1_bound hx4 hU_ge2 hV_ge2 hd1 hd_le_log hr1 hrx ξ hprim K hK
            have ha1 :
                (Nat.totient d : ℝ) * C_SW1 * (2 : ℝ) ^ (3 * A + 14) *
                    (x / (Real.log x) ^ (3 * A + 14)) ≤
                  D_0 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) *
                    (x / (Real.log x) ^ (3 * A + 14)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right htot_le_D0 (le_trans zero_le_one hCSW1_ge1))
                  (by positivity))
                (by positivity)
            have ha2 : Real.sqrt x * Real.log x ≤ Real.sqrt x * L_x :=
              mul_le_mul_of_nonneg_left (by dsimp [L_x, bvShiftedLog]; linarith) (Real.sqrt_nonneg _)
            have ha3 :
                2 * U * V * (Real.log U + Real.log x) * (d : ℝ) * (r.divisors.card : ℝ) ≤
                  2 * D_0 * U * V * (Real.log U + L_x) * (r.divisors.card : ℝ) := by
              have hlogU_pos : 0 < Real.log U := Real.log_pos (lt_of_lt_of_le (by norm_num) hU_ge2)
              have hl : Real.log U + Real.log x ≤ Real.log U + L_x := by dsimp [L_x, bvShiftedLog]; linarith
              calc 2 * U * V * (Real.log U + Real.log x) * (d : ℝ) * (r.divisors.card : ℝ)
                  = (2 * U * V * (r.divisors.card : ℝ)) * ((Real.log U + Real.log x) * (d : ℝ)) := by ring
                _ ≤ (2 * U * V * (r.divisors.card : ℝ)) * ((Real.log U + L_x) * D_0) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul hl hd_le_D0 (Nat.cast_nonneg _) (by positivity))
                      (by positivity)
                _ = 2 * D_0 * U * V * (Real.log U + L_x) * (r.divisors.card : ℝ) := by ring
            have hLx_def : 1 + Real.log x = L_x := rfl
            rw [hLx_def] at hraw
            linarith only [hraw, ha1, ha2, ha3]
          dsimp only [FlatTerm]
          have hlogU_pos : 0 < Real.log U := Real.log_pos (lt_of_lt_of_le (by norm_num) hU_ge2)
          calc ((1 : ℝ) / (Nat.totient d : ℝ)) *
                ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                    DirichletCharacter.IsPrimitive,
                  ((Finset.Icc 1 X).sup' hIcc_ne fun K => _)
              ≤ ((1 : ℝ) / (Nat.totient d : ℝ)) *
                  ∑ _ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                      DirichletCharacter.IsPrimitive,
                    (D_0 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14)) +
                      (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U) +
                      2 * D_0 * U * V * (Real.log U + L_x) * (r.divisors.card : ℝ)) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsup_ξ) (by positivity)
            _ = (((1 : ℝ) / (Nat.totient d : ℝ)) *
                  (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                    DirichletCharacter.IsPrimitive).card : ℝ)) *
                  (D_0 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14)) +
                    (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U) +
                    2 * D_0 * U * V * (Real.log U + L_x) * (r.divisors.card : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
            _ ≤ 1 *
                  (D_0 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14)) +
                    (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U) +
                    2 * D_0 * U * V * (Real.log U + L_x) * (r.divisors.card : ℝ)) := by
                have hrat1 :
                    ((1 : ℝ) / (Nat.totient d : ℝ)) *
                      (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                        DirichletCharacter.IsPrimitive).card : ℝ) ≤ 1 := by
                  calc ((1 : ℝ) / (Nat.totient d : ℝ)) * _
                      ≤ ((1 : ℝ) / (Nat.totient d : ℝ)) * (Nat.totient d : ℝ) :=
                        mul_le_mul_of_nonneg_left hcard_prim (by positivity)
                    _ = 1 := one_div_mul_cancel (ne_of_gt htot_d_pos)
                exact mul_le_mul_of_nonneg_right hrat1 (by positivity)
            _ = _ := one_mul _
        have hlogU_pos : 0 < Real.log U := Real.log_pos (lt_of_lt_of_le (by norm_num) hU_ge2)
        have hcard_Ioc : ((Finset.Ioc 1 (Nat.floor D_0)).card : ℝ) ≤ D_0 := by
          rw [Nat.card_Ioc]
          exact le_trans (by exact_mod_cast Nat.sub_le (Nat.floor D_0) 1) (Nat.floor_le hD0_nn)
        calc (∑ d ∈ Finset.Ioc 1 (Nat.floor D_0), FlatTerm r d)
            ≤ ∑ _d ∈ Finset.Ioc 1 (Nat.floor D_0),
                (D_0 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14)) +
                  (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U) +
                  2 * D_0 * U * V * (Real.log U + L_x) * (r.divisors.card : ℝ)) :=
              Finset.sum_le_sum hpt_d_small
          _ = ((Finset.Ioc 1 (Nat.floor D_0)).card : ℝ) *
                (D_0 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14)) +
                  (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U) +
                  2 * D_0 * U * V * (Real.log U + L_x) * (r.divisors.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ D_0 *
                (D_0 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14)) +
                  (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U) +
                  2 * D_0 * U * V * (Real.log U + L_x) * (r.divisors.card : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_Ioc (by positivity)
          _ = _ := by ring
      -- Sum `hpt_r_small` weighted by `1 / φ(r)` over `r ∈ Finset.Icc 1 Q_fl`!
      have hstep_r :
          (∑ r ∈ Finset.Icc 1 Q_fl,
            ((1 : ℝ) / (Nat.totient r : ℝ)) *
              (∑ d ∈ Finset.Ioc 1 (Nat.floor D_0), FlatTerm r d)) ≤
          (∑ r ∈ Finset.Icc 1 Q_fl, (1 : ℝ) / (Nat.totient r : ℝ)) *
              (D_0 ^ 2 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14)) +
                D_0 * (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U)) +
            (∑ r ∈ Finset.Icc 1 Q_fl, ((r.divisors.card : ℝ) / (Nat.totient r : ℝ))) *
              (2 * D_0 ^ 2 * U * V * (Real.log U + L_x)) := by
        calc (∑ r ∈ Finset.Icc 1 Q_fl,
              ((1 : ℝ) / (Nat.totient r : ℝ)) *
                (∑ d ∈ Finset.Ioc 1 (Nat.floor D_0), FlatTerm r d))
            ≤ ∑ r ∈ Finset.Icc 1 Q_fl,
                (((1 : ℝ) / (Nat.totient r : ℝ)) *
                  (D_0 ^ 2 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14)) +
                    D_0 * (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U)) +
                  ((r.divisors.card : ℝ) / (Nat.totient r : ℝ)) *
                    (2 * D_0 ^ 2 * U * V * (Real.log U + L_x))) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hm := mul_le_mul_of_nonneg_left (hpt_r_small r hr)
                (by positivity : 0 ≤ (1 : ℝ) / (Nat.totient r : ℝ))
              have hrew :
                  ((1 : ℝ) / (Nat.totient r : ℝ)) *
                    (D_0 ^ 2 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14)) +
                      D_0 * (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U) +
                      2 * D_0 ^ 2 * U * V * (Real.log U + L_x) * (r.divisors.card : ℝ)) =
                  ((1 : ℝ) / (Nat.totient r : ℝ)) *
                    (D_0 ^ 2 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14)) +
                      D_0 * (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U)) +
                    ((r.divisors.card : ℝ) / (Nat.totient r : ℝ)) *
                      (2 * D_0 ^ 2 * U * V * (Real.log U + L_x)) := by ring
              rwa [hrew] at hm
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      have hlogU_pos : 0 < Real.log U := Real.log_pos (lt_of_lt_of_le (by norm_num) hU_ge2)
      have hstep_Lx :
          (∑ r ∈ Finset.Icc 1 Q_fl, (1 : ℝ) / (Nat.totient r : ℝ)) *
              (D_0 ^ 2 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14)) +
                D_0 * (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U)) +
            (∑ r ∈ Finset.Icc 1 Q_fl, ((r.divisors.card : ℝ) / (Nat.totient r : ℝ))) *
              (2 * D_0 ^ 2 * U * V * (Real.log U + L_x)) ≤
          L_x ^ 2 * (D_0 ^ 2 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14))) +
            (L_x ^ 2 * D_0 * (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U) +
              L_x ^ 4 * (2 * D_0 ^ 2 * U * V * (Real.log U + L_x))) := by
        have ha := mul_le_mul_of_nonneg_right hsum_inv_tot
          (by positivity :
            0 ≤ D_0 ^ 2 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14)) +
              D_0 * (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U))
        have hb := mul_le_mul_of_nonneg_right hsum_div_tot
          (by positivity : 0 ≤ 2 * D_0 ^ 2 * U * V * (Real.log U + L_x))
        linarith only [ha, hb]
      -- Bound the SW main part `L_x ^ 2 * D_0 ^ 2 * ... ≤ C_SW1 * 2 ^ (5 * A + 28) * (x / (Real.log x) ^ A)`!
      have hSW_part :
          L_x ^ 2 * (D_0 ^ 2 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14))) ≤
            C_SW1 * (2 : ℝ) ^ (5 * A + 28) * (x / (Real.log x) ^ A) := by
        have hLx_pow : L_x ^ (2 * A + 14) ≤ (2 : ℝ) ^ (2 * A + 14) * (Real.log x) ^ (2 * A + 14) := by
          calc L_x ^ (2 * A + 14) ≤ (2 * Real.log x) ^ (2 * A + 14) :=
                pow_le_pow_left₀ (by positivity) hLx_le_2log (2 * A + 14)
            _ = (2 : ℝ) ^ (2 * A + 14) * (Real.log x) ^ (2 * A + 14) := mul_pow _ _ _
        have hrew1 :
            L_x ^ 2 * (D_0 ^ 2 * C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14))) =
              L_x ^ (2 * A + 14) * (C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14))) := by
          dsimp [D_0]
          rw [← pow_mul, show 2 * A + 14 = 2 + (A + 6) * 2 by omega, pow_add]
          ring
        rw [hrew1]
        calc L_x ^ (2 * A + 14) * (C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14)))
            ≤ ((2 : ℝ) ^ (2 * A + 14) * (Real.log x) ^ (2 * A + 14)) *
                (C_SW1 * (2 : ℝ) ^ (3 * A + 14) * (x / (Real.log x) ^ (3 * A + 14))) :=
              mul_le_mul_of_nonneg_right hLx_pow (by positivity)
          _ = C_SW1 * (2 : ℝ) ^ (5 * A + 28) * (x / (Real.log x) ^ A) := by
              have hl_ne : Real.log x ≠ 0 := ne_of_gt hlogx_pos
              have hpow2 : (2 : ℝ) ^ (5 * A + 28) = (2 : ℝ) ^ (2 * A + 14) * (2 : ℝ) ^ (3 * A + 14) := by
                rw [show 5 * A + 28 = (2 * A + 14) + (3 * A + 14) by omega, pow_add]
              have hpowL : (Real.log x) ^ (3 * A + 14) = (Real.log x) ^ A * (Real.log x) ^ (2 * A + 14) := by
                rw [show 3 * A + 14 = A + (2 * A + 14) by omega, pow_add]
              rw [hpow2, hpowL]
              field_simp
      -- Bound the polylog / `√x` remainder by `8 * (2 * A + 15) * bvPolylogDomConst A (6 * A + 45) * (x / (Real.log x) ^ A)`!
      have hrem_part :
          L_x ^ 2 * D_0 * (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U) +
            L_x ^ 4 * (2 * D_0 ^ 2 * U * V * (Real.log U + L_x)) ≤
          8 * ((2 * A + 15 : ℕ) : ℝ) * bvPolylogDomConst A (6 * A + 45) * (x / (Real.log x) ^ A) := by
        have hLx_ge1 : (1 : ℝ) ≤ L_x := le_trans (by norm_num) hLx_ge2
        have hA15_ge1 : (1 : ℝ) ≤ ((2 * A + 15 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ 2 * A + 15)
        have ht1 : L_x ^ 2 * D_0 * (Real.sqrt x * L_x) ≤
            ((2 * A + 15 : ℕ) : ℝ) * (Real.sqrt x * L_x ^ (6 * A + 45)) := by
          have heq1 : L_x ^ 2 * D_0 * (Real.sqrt x * L_x) = Real.sqrt x * L_x ^ (A + 9) := by
            dsimp [D_0]
            rw [show A + 9 = 2 + (A + 6) + 1 by omega, pow_add, pow_add, pow_one]; ring
          rw [heq1]
          calc Real.sqrt x * L_x ^ (A + 9)
              ≤ Real.sqrt x * L_x ^ (6 * A + 45) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ hLx_ge1 (by omega)) (Real.sqrt_nonneg _)
            _ = 1 * (Real.sqrt x * L_x ^ (6 * A + 45)) := (one_mul _).symm
            _ ≤ ((2 * A + 15 : ℕ) : ℝ) * (Real.sqrt x * L_x ^ (6 * A + 45)) :=
                mul_le_mul_of_nonneg_right hA15_ge1 (by positivity)
        have ht2 : L_x ^ 2 * D_0 * (2 * L_x ^ 2) ≤
            2 * ((2 * A + 15 : ℕ) : ℝ) * (Real.sqrt x * L_x ^ (6 * A + 45)) := by
          have heq2 : L_x ^ 2 * D_0 * (2 * L_x ^ 2) = 2 * (1 * L_x ^ (A + 10)) := by
            dsimp [D_0]
            rw [show A + 10 = 2 + (A + 6) + 2 by omega, pow_add, pow_add]; ring
          rw [heq2]
          calc 2 * (1 * L_x ^ (A + 10))
              ≤ 2 * (Real.sqrt x * L_x ^ (6 * A + 45)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hsqrt_ge1 (pow_le_pow_right₀ hLx_ge1 (by omega))
                    (by positivity) (Real.sqrt_nonneg _))
                  (by norm_num)
            _ = (2 * 1) * (Real.sqrt x * L_x ^ (6 * A + 45)) := by ring
            _ ≤ (2 * ((2 * A + 15 : ℕ) : ℝ)) * (Real.sqrt x * L_x ^ (6 * A + 45)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hA15_ge1 (by norm_num)) (by positivity)
            _ = 2 * ((2 * A + 15 : ℕ) : ℝ) * (Real.sqrt x * L_x ^ (6 * A + 45)) := by ring
        have ht3 : L_x ^ 2 * D_0 * (U * Real.log U) ≤
            ((2 * A + 15 : ℕ) : ℝ) * (Real.sqrt x * L_x ^ (6 * A + 45)) := by
          have h14_le_15 : ((2 * A + 14 : ℕ) : ℝ) ≤ ((2 * A + 15 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 * A + 14 ≤ 2 * A + 15)
          calc L_x ^ 2 * D_0 * (U * Real.log U)
              ≤ L_x ^ 2 * D_0 * (U * (((2 * A + 14 : ℕ) : ℝ) * L_x)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hlogU_le (le_trans (by norm_num) hU_ge2))
                  (by positivity)
            _ = ((2 * A + 14 : ℕ) : ℝ) * (1 * L_x ^ (3 * A + 23)) := by
                dsimp [D_0, U]
                rw [show 3 * A + 23 = 2 + (A + 6) + (2 * A + 14) + 1 by omega,
                  pow_add, pow_add, pow_add, pow_one]; ring
            _ ≤ ((2 * A + 15 : ℕ) : ℝ) * (Real.sqrt x * L_x ^ (6 * A + 45)) :=
                mul_le_mul h14_le_15
                  (mul_le_mul hsqrt_ge1 (pow_le_pow_right₀ hLx_ge1 (by omega))
                    (by positivity) (Real.sqrt_nonneg _))
                  (by positivity) (by positivity)
        have ht4 : L_x ^ 4 * (2 * D_0 ^ 2 * U * V * (Real.log U + L_x)) ≤
            4 * ((2 * A + 15 : ℕ) : ℝ) * (Real.sqrt x * L_x ^ (6 * A + 45)) := by
          have hlogU_add : Real.log U + L_x ≤ ((2 * A + 15 : ℕ) : ℝ) * L_x := by
            have hcast : ((2 * A + 15 : ℕ) : ℝ) = ((2 * A + 14 : ℕ) : ℝ) + 1 := by push_cast; ring
            rw [hcast]; linarith only [hlogU_le]
          calc L_x ^ 4 * (2 * D_0 ^ 2 * U * V * (Real.log U + L_x))
              ≤ L_x ^ 4 * (2 * D_0 ^ 2 * U * V * (((2 * A + 15 : ℕ) : ℝ) * L_x)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hlogU_add (by positivity))
                  (by positivity)
            _ = 2 * ((2 * A + 15 : ℕ) : ℝ) * (1 * L_x ^ (6 * A + 45)) := by
                dsimp [D_0, U, V]
                rw [← pow_mul,
                  show 6 * A + 45 = 4 + (A + 6) * 2 + (2 * A + 14) + (2 * A + 14) + 1 by omega,
                  pow_add, pow_add, pow_add, pow_add, pow_one]; ring
            _ ≤ 4 * ((2 * A + 15 : ℕ) : ℝ) * (Real.sqrt x * L_x ^ (6 * A + 45)) := by
                have h1 : 1 * L_x ^ (6 * A + 45) ≤ Real.sqrt x * L_x ^ (6 * A + 45) :=
                  mul_le_mul_of_nonneg_right hsqrt_ge1 (by positivity)
                have h2 : 0 ≤ ((2 * A + 15 : ℕ) : ℝ) * (Real.sqrt x * L_x ^ (6 * A + 45)) := by
                  positivity
                nlinarith only [h1, h2, hA15_ge1]
        have hsum_4 :
            L_x ^ 2 * D_0 * (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U) +
              L_x ^ 4 * (2 * D_0 ^ 2 * U * V * (Real.log U + L_x)) ≤
            8 * ((2 * A + 15 : ℕ) : ℝ) * (Real.sqrt x * L_x ^ (6 * A + 45)) := by
          have hexp :
              L_x ^ 2 * D_0 * (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U) =
                L_x ^ 2 * D_0 * (Real.sqrt x * L_x) +
                  L_x ^ 2 * D_0 * (2 * L_x ^ 2) +
                  L_x ^ 2 * D_0 * (U * Real.log U) := by
            rw [mul_add, mul_add]
          linarith only [hexp, ht1, ht2, ht3, ht4]
        calc L_x ^ 2 * D_0 * (Real.sqrt x * L_x + 2 * L_x ^ 2 + U * Real.log U) +
              L_x ^ 4 * (2 * D_0 ^ 2 * U * V * (Real.log U + L_x))
            ≤ 8 * ((2 * A + 15 : ℕ) : ℝ) * (Real.sqrt x * L_x ^ (6 * A + 45)) := hsum_4
          _ ≤ 8 * ((2 * A + 15 : ℕ) : ℝ) * (bvPolylogDomConst A (6 * A + 45) * (x / (Real.log x) ^ A)) :=
              mul_le_mul_of_nonneg_left
                (sqrt_mul_one_add_log_pow_le_div_log_pow (6 * A + 45) A hx_ge_e)
                (by positivity)
          _ = 8 * ((2 * A + 15 : ℕ) : ℝ) * bvPolylogDomConst A (6 * A + 45) * (x / (Real.log x) ^ A) := by ring
      have hrhs_eq :
          (C_SW1 * (2 : ℝ) ^ (5 * A + 28) +
            8 * ((2 * A + 15 : ℕ) : ℝ) * bvPolylogDomConst A (6 * A + 45)) *
              (x / (Real.log x) ^ A) =
          C_SW1 * (2 : ℝ) ^ (5 * A + 28) * (x / (Real.log x) ^ A) +
            8 * ((2 * A + 15 : ℕ) : ℝ) * bvPolylogDomConst A (6 * A + 45) * (x / (Real.log x) ^ A) := by ring
      linarith only [hstep_r, hstep_Lx, hSW_part, hrem_part, hrhs_eq]
    -- Bound Piece 3b: large conductors `d ∈ Finset.Ioc (Nat.floor D_0) (Nat.floor (Q / r))` via Section 2!
    have hsum_P3b :
        (∑ r ∈ Finset.Icc 1 Q_fl,
          ((1 : ℝ) / (Nat.totient r : ℝ)) *
            (∑ d ∈ Finset.Ioc (Nat.floor D_0) (Nat.floor (Q / (r : ℝ))), FlatTerm r d)) ≤
        134400 * (x / (Real.log x) ^ A) := by
      have hpt_r_large : ∀ r ∈ Finset.Icc 1 Q_fl,
          (∑ d ∈ Finset.Ioc (Nat.floor D_0) (Nat.floor (Q / (r : ℝ))), FlatTerm r d) ≤
            3840 * ((3 * x) / L_x ^ (A + 3) + (Q / (r : ℝ)) * Real.sqrt x * L_x ^ 3) := by
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hlarge := bv_lambdaFlat_large_conductor_bound
          hx hU_ge2 hV_ge2 (le_trans (by norm_num) hD0_ge2) hQ1 hQx hr1
        change (∑ d ∈ Finset.Ioc (Nat.floor D_0) (Nat.floor (Q / (r : ℝ))), FlatTerm r d) ≤ _ at hlarge
        refine le_trans hlarge ?_
        have hLx_def : 1 + Real.log x = L_x := rfl
        rw [hLx_def, hsqrtU_eq]
        refine le_of_eq ?_
        dsimp [D_0]
        have hLx_ne : L_x ≠ 0 := ne_of_gt hLx_pos
        have hpow6 : L_x ^ (A + 6) = L_x ^ 3 * L_x ^ (A + 3) := by
          rw [show A + 6 = 3 + (A + 3) by omega, pow_add]
        have hpow7 : L_x ^ (A + 7) = L_x ^ 4 * L_x ^ (A + 3) := by
          rw [show A + 7 = 4 + (A + 3) by omega, pow_add]
        rw [hpow6, hpow7]
        field_simp; ring
      calc (∑ r ∈ Finset.Icc 1 Q_fl,
            ((1 : ℝ) / (Nat.totient r : ℝ)) *
              (∑ d ∈ Finset.Ioc (Nat.floor D_0) (Nat.floor (Q / (r : ℝ))), FlatTerm r d))
          ≤ ∑ r ∈ Finset.Icc 1 Q_fl,
              (((1 : ℝ) / (Nat.totient r : ℝ)) *
                (3840 * ((3 * x) / L_x ^ (A + 3) + (Q / (r : ℝ)) * Real.sqrt x * L_x ^ 3))) :=
            Finset.sum_le_sum fun r hr =>
              mul_le_mul_of_nonneg_left (hpt_r_large r hr) (by positivity)
        _ = 3840 *
              (((3 * x) / L_x ^ (A + 3)) *
                  (∑ r ∈ Finset.Icc 1 Q_fl, (1 : ℝ) / (Nat.totient r : ℝ)) +
                (Q * Real.sqrt x * L_x ^ 3) *
                  (∑ r ∈ Finset.Icc 1 Q_fl, (1 : ℝ) / ((r : ℝ) * (Nat.totient r : ℝ)))) := by
            have h1 : ∀ r ∈ Finset.Icc 1 Q_fl,
                ((1 : ℝ) / (Nat.totient r : ℝ)) *
                  (3840 * ((3 * x) / L_x ^ (A + 3) + (Q / (r : ℝ)) * Real.sqrt x * L_x ^ 3)) =
                3840 *
                  ((((3 * x) / L_x ^ (A + 3)) * ((1 : ℝ) / (Nat.totient r : ℝ))) +
                    ((Q * Real.sqrt x * L_x ^ 3) * ((1 : ℝ) / ((r : ℝ) * (Nat.totient r : ℝ))))) := by
              intro r _
              ring
            rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 3840 *
              (((3 * x) / L_x ^ (A + 3)) * L_x ^ 2 +
                (Q * Real.sqrt x * L_x ^ 3) * 4) :=
            mul_le_mul_of_nonneg_left
              (add_le_add
                (mul_le_mul_of_nonneg_left hsum_inv_tot (by positivity))
                (mul_le_mul_of_nonneg_left (sum_inv_mul_totient_le_four hQfl_pos) (by positivity)))
              (by norm_num)
        _ ≤ 3840 * (3 * (x / (Real.log x) ^ A) + 32 * (x / (Real.log x) ^ A)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
            · have heq : ((3 * x) / L_x ^ (A + 3)) * L_x ^ 2 = 3 * (x / L_x ^ (A + 1)) := by
                have hLx_ne : L_x ≠ 0 := ne_of_gt hLx_pos
                have hpow : L_x ^ (A + 3) = L_x ^ (A + 1) * L_x ^ 2 := by
                  rw [show A + 3 = (A + 1) + 2 by omega, pow_add]
                rw [hpow]
                field_simp
              rw [heq]
              have hpow_le : (Real.log x) ^ A ≤ L_x ^ (A + 1) := by
                calc (Real.log x) ^ A ≤ L_x ^ A :=
                      pow_le_pow_left₀ (le_of_lt hlogx_pos) (by dsimp [L_x, bvShiftedLog]; linarith) A
                  _ ≤ L_x ^ (A + 1) :=
                      pow_le_pow_right₀ (le_trans (by norm_num) hLx_ge2) (Nat.le_succ A)
              exact mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (le_of_lt hx_pos) (pow_pos hlogx_pos A) hpow_le)
                (by norm_num)
            · have hLx3 : L_x ^ 3 ≤ 8 * (Real.log x) ^ 3 := by
                calc L_x ^ 3 ≤ (2 * Real.log x) ^ 3 :=
                      pow_le_pow_left₀ (by positivity) hLx_le_2log 3
                  _ = 8 * (Real.log x) ^ 3 := by ring
              calc (Q * Real.sqrt x * L_x ^ 3) * 4
                  ≤ ((Real.sqrt x / (Real.log x) ^ (A + 3)) * Real.sqrt x * (8 * (Real.log x) ^ 3)) * 4 := by
                    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
                    exact mul_le_mul
                      (mul_le_mul_of_nonneg_right hQ_hi (Real.sqrt_nonneg _))
                      hLx3 (by positivity) (by positivity)
                _ = 32 * ((Real.sqrt x * Real.sqrt x) * (Real.log x) ^ 3 / (Real.log x) ^ (A + 3)) := by
                    ring
                _ = 32 * (x / (Real.log x) ^ A) := by
                    have hl_ne : Real.log x ≠ 0 := ne_of_gt hlogx_pos
                    have hpow : (Real.log x) ^ (A + 3) = (Real.log x) ^ A * (Real.log x) ^ 3 :=
                      pow_add (Real.log x) A 3
                    rw [Real.mul_self_sqrt (le_of_lt hx_pos), hpow]
                    field_simp
        _ = 134400 * (x / (Real.log x) ^ A) := by ring
    -- Combine `hreindex_P3`, `hsplit_Ioc_d`, `hsum_P3a`, and `hsum_P3b`!
    have hsum_P3 :
        (∑ q ∈ Finset.Icc 1 Q_fl,
          ((Nat.totient q : ℝ)⁻¹) *
            ∑ d ∈ q.divisors.filter (fun d => 1 < d),
              ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                  DirichletCharacter.IsPrimitive,
                ((Finset.Icc 1 X).sup' hIcc_ne fun K =>
                  ‖∑ n ∈ (Finset.Icc 1 K).filter (fun n => Nat.Coprime n (q / d)),
                    ((vaughanLambdaFlat U V n : ℝ) : ℂ) * ξ (n : ZMod d)‖)) ≤
        (C_SW1 * (2 : ℝ) ^ (5 * A + 28) +
          8 * ((2 * A + 15 : ℕ) : ℝ) * bvPolylogDomConst A (6 * A + 45) + 134400) *
            (x / (Real.log x) ^ A) := by
      have hsplit_sum :
          (∑ r ∈ Finset.Icc 1 Q_fl,
            ((1 : ℝ) / (Nat.totient r : ℝ)) *
              (∑ d ∈ Finset.Ioc 1 (Nat.floor (Q / (r : ℝ))), FlatTerm r d)) ≤
          (∑ r ∈ Finset.Icc 1 Q_fl,
            ((1 : ℝ) / (Nat.totient r : ℝ)) *
              (∑ d ∈ Finset.Ioc 1 (Nat.floor D_0), FlatTerm r d)) +
            (∑ r ∈ Finset.Icc 1 Q_fl,
              ((1 : ℝ) / (Nat.totient r : ℝ)) *
                (∑ d ∈ Finset.Ioc (Nat.floor D_0) (Nat.floor (Q / (r : ℝ))), FlatTerm r d)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun r hr => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hsplit_Ioc_d r hr) (by positivity)
      have hrhs_add :
          (C_SW1 * (2 : ℝ) ^ (5 * A + 28) +
            8 * ((2 * A + 15 : ℕ) : ℝ) * bvPolylogDomConst A (6 * A + 45) + 134400) *
              (x / (Real.log x) ^ A) =
          (C_SW1 * (2 : ℝ) ^ (5 * A + 28) +
            8 * ((2 * A + 15 : ℕ) : ℝ) * bvPolylogDomConst A (6 * A + 45)) *
              (x / (Real.log x) ^ A) +
            134400 * (x / (Real.log x) ^ A) := by ring
      linarith only [hreindex_P3, hsplit_sum, hsum_P3a, hsum_P3b, hrhs_add]
    -- Final assembly across all `q ∈ Finset.Icc 1 Q_fl`!
    have htot_sum :
        (∑ q ∈ Finset.Icc 1 Q_fl,
          (⨆ y ∈ Set.Icc (1 : ℝ) x, ⨆ a : (ZMod q)ˣ,
            |mellendijkChebyPsi y (a : ZMod q) - y / (Nat.totient q : ℝ)|)) ≤
        C_asymp * (x / (Real.log x) ^ A) := by
      have h1 := Finset.sum_le_sum hpt_q
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
      have hrhs_eq :
          C_asymp * (x / (Real.log x) ^ A) =
            (4 * C_PNT * (2 : ℝ) ^ (A + 3) + 4 * bvPolylogDomConst A 4) * (x / (Real.log x) ^ A) +
              (2 * ((2 * A + 14 : ℕ) : ℝ) * bvPolylogDomConst A (2 * A + 15)) * (x / (Real.log x) ^ A) +
              (4 * bvPolylogDomConst A (4 * A + 29)) * (x / (Real.log x) ^ A) +
              (C_SW1 * (2 : ℝ) ^ (5 * A + 28) +
                8 * ((2 * A + 15 : ℕ) : ℝ) * bvPolylogDomConst A (6 * A + 45) + 134400) *
                  (x / (Real.log x) ^ A) := by
        dsimp [C_asymp]; ring
      linarith only [h1, hsum_P0, hsum_P1, hsum_P2, hsum_P3, hrhs_eq]
    calc (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
          (⨆ y ∈ Set.Icc (1 : ℝ) x, ⨆ a : (ZMod q)ˣ,
            |mellendijkChebyPsi y (a : ZMod q) - y / (Nat.totient q : ℝ)|))
        ≤ C_asymp * (x / (Real.log x) ^ A) := htot_sum
      _ ≤ (C_compact + C_asymp) * (x / (Real.log x) ^ A) :=
          mul_le_mul_of_nonneg_right (by linarith only [hCcomp_nn]) (by positivity)

/-- **Combined Bombieri–Vinogradov Deduction (`SiegelWalfiszTheorem ⟹ MellendijkBombieriVinogradov ∧ BombieriVinogradovTheorem`)**:
`SiegelWalfiszTheorem` alone implies BOTH the upstream comparator statement
`MellendijkBombieriVinogradov` (`Challenge.bombieri_vinogradov` with `Q ≤ √x / (Real.log x)^(A + 3)`)
AND our `θ(x; q, a)` `BombieriVinogradovTheorem`. -/
theorem siegelWalfisz_implies_mellendijk_and_bombieriVinogradov
    (hSW : SiegelWalfiszTheorem) :
    MellendijkBombieriVinogradov ∧ BombieriVinogradovTheorem := by
  have hMBV := siegelWalfisz_implies_mellendijkBombieriVinogradov hSW
  exact ⟨hMBV, bombieriVinogradov_of_mellendijk_chebyPsi hMBV⟩

/-- **Bounded Prime Gaps Directly from `SiegelWalfiszTheorem`**:
Combining `siegelWalfisz_implies_mellendijk_and_bombieriVinogradov` with our Maynard simplex sieve
(`exists_boundedPrimeGaps_of_bombieriVinogradov`) yields bounded gaps between primes from
`SiegelWalfiszTheorem` alone. -/
theorem exists_boundedPrimeGaps_of_siegelWalfisz
    (hSW : SiegelWalfiszTheorem) :
    ∃ Δ : ℕ, BoundedPrimeGaps Δ :=
  exists_boundedPrimeGaps_of_bombieriVinogradov
    (siegelWalfisz_implies_mellendijk_and_bombieriVinogradov hSW).2

/-- **Arbitrary `r`-Prime Bounded Clusters Directly from `SiegelWalfiszTheorem`**:
For every `r ≥ 2`, `SiegelWalfiszTheorem` implies `∃ Δ, BoundedPrimeClusters r Δ`. -/
theorem boundedPrimeClusters_of_siegelWalfisz
    (hSW : SiegelWalfiszTheorem) (r : ℕ) (hr : 2 ≤ r) :
    ∃ Δ : ℕ, BoundedPrimeClusters r Δ :=
  boundedPrimeClusters_of_bombieriVinogradov
    (siegelWalfisz_implies_mellendijk_and_bombieriVinogradov hSW).2 r hr

/-- **`(p, P_6)` Shifted-Prime Twins Directly from `SiegelWalfiszTheorem`**:
Under `SiegelWalfiszTheorem`, there exist infinitely many primes `p` such that every prime factor of
`p + 2` exceeds `p ^ (2 / 13)` and `primeOmega (p + 2) ≤ 6`. -/
theorem almostPrimeTwins_P6_of_siegelWalfisz
    (hSW : SiegelWalfiszTheorem) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      (p : ℝ) ^ (2 / 13 : ℝ) < ((p + 2).minFac : ℝ) ∧ primeOmega (p + 2) ≤ 6 :=
  almostPrimeTwins_P6_of_bombieriVinogradov
    (siegelWalfisz_implies_mellendijk_and_bombieriVinogradov hSW).2

/-- **Two-Curve Shtuka Graph Dichotomy Directly from `SiegelWalfiszTheorem`**:
Under `SiegelWalfiszTheorem`, infinitely many primes `p` (on `(p - 1) f(p) = ln p`) satisfy either
`Nat.Prime (p + 2)` on the bottom twin-prime curve `(p + 1) f(p + 2) = ln(p + 2)`, or `p + 2` is a
rough `P_6` (`2 ≤ Ω(p + 2) ≤ 6`) jumping strictly above the twin-prime curve by `p ^ (2 / 13)`. -/
theorem twoCurve_shtukaGraph_almostPrimeTwin_of_siegelWalfisz
    (hSW : SiegelWalfiszTheorem) :
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
      ((p - 1 : ℕ) : ℝ) * shtukaOrdinalf p = Real.log (p : ℝ) ∧
      ((Nat.Prime (p + 2) ∧ primeOmega (p + 2) = 1 ∧
          ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2) = Real.log ((p + 2 : ℕ) : ℝ)) ∨
        (¬ Nat.Prime (p + 2) ∧ 2 ≤ primeOmega (p + 2) ∧ primeOmega (p + 2) ≤ 6 ∧
          (p : ℝ) ^ (2 / 13 : ℝ) * Real.log ((p + 2 : ℕ) : ℝ) <
            ((p + 1 : ℕ) : ℝ) * shtukaOrdinalf (p + 2))) :=
  twoCurve_shtukaGraph_almostPrimeTwin_collapse
    (siegelWalfisz_implies_mellendijk_and_bombieriVinogradov hSW).2

end

end F1.ThetaLinkModel
