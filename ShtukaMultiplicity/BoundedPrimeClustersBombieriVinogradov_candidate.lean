import ShtukaMultiplicity.MaynardSieveBombieriVinogradov_candidate

/-!
# Bounded Prime Gaps & `r`-Prime Clusters from Textbook Bombieri–Vinogradov (`θ = 1 / 2`) & Positive Distribution Level (`θ > 0`)

> **STATUS: ACTIVE FRONTIER (Auxiliary-Hypothesis-Free `BoundedPrimeGaps` & `BoundedPrimeClusters` Endpoints — Zero Tensor Vocabulary)**

Building directly on `MaynardSimplexSieveDiagonalization_candidate.lean` and
`MaynardSieveBombieriVinogradov_candidate.lean`, this module completes the end-to-end analytic
sieve transfer and clears all auxiliary `hTransfer` / `lam` / `W`-trick hypotheses on
`BoundedPrimeGaps Δ` and `BoundedPrimeClusters r Δ`:

1. **Multidimensional `S₂` Simplex Box Asymptotic Lower Bound**
   (`maynardS2CoordQuadraticForm_simplex_lower_bound`):
   - Splits `maynardS2CoordQuadraticForm_diagonalization` into its `s = 1` diagonal and `s ≠ 1`
     off-diagonal (`≤ O(2^k k^2 / √w)` via `sum_sqfreeCoprimeFinset_totientMinusTwo_kernel_le` and
     `sum_sqfree_coprime_sieve_tail_le`), applies `1 / φ(u) ≤ totientMinusTwo u * u^2 / φ(u)^4` on
     odd `W`-coprime squarefree `u`, bounds the non-coprime drops via `piFinset_nonCoprime_drop_le`,
     and proves the coordinatewise lower bound against
     `(((φ(W) / W) * ln R)^(k + 1)) * maynardBoxIntegralJCoord k L x g m₀`.
2. **Asymptotic `W`-Tricked Sieve Transfer from `PrimeThetaDistributionLevel θ`**
   (`maynard_asymptotic_wTrick_transfer_of_primeThetaDistributionLevel`):
   - Cancels `X` and `((φ(W) / W)^k)` identically between `S₁` and `S₂`, absorbs the Cauchy–Schwarz
     divisor-eliminated progression error via textbook unweighted `PrimeThetaDistributionLevel θ`
     at exponent `A = 2^(4 k) + 8 k + 6`, and proves that for every `0 < θ ≤ 1 / 2` and `0 < ε < θ / 2`
     the discrete progression Rayleigh quotient achieves `(θ / 2 - ε) * maynardBoxRayleighQuotient k L x g`.
3. **Clearing Auxiliary Sieve Hypotheses on `BoundedPrimeGaps Δ` & `BoundedPrimeClusters r Δ`**:
   - `boundedPrimeGaps_of_bombieriVinogradov_admissible1400` and
     `exists_boundedPrimeGaps_of_bombieriVinogradov`: deduces `BoundedPrimeGaps Δ` (`k = 1400`,
     `M_{1400}(F) > 4.063 > 4`) from the single textbook hypothesis `BombieriVinogradovTheorem`.
   - `boundedPrimeClusters_of_primeThetaDistributionLevel` and
     `boundedPrimeClusters_of_bombieriVinogradov`: deduces `∃ Δ, BoundedPrimeClusters r Δ` for
     **every** `r ≥ 2` from any `PrimeThetaDistributionLevel θ` (`0 < θ`).
4. **Unconditional Sub-`√N` Global Composite Leakage of `shtukaReciprocalResolvent`**:
   - `sum_composite_shtukaReciprocalResolvent_le_two_sqrt`: proves unconditionally that
     `∑_{2 ≤ m ≤ N, ¬ Prime m} shtukaReciprocalResolvent m ≤ 2 * (√N - 1)`.
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators Classical
open F1.ExponentialCoverFlow

/-!
## 1. Multidimensional `S₂` Simplex Box Asymptotic Lower Bound
-/

/-- Leading `m₀`-slice sum `V^{(m₀)}(u)` of `s2MarginalZ` over `v ∈ sqfreeCoprimeFinset R W`
coprime to `u i` for all `i ≠ m₀`. -/
def s2CellSliceSum (k L R W : ℕ) (m₀ : Fin k) (x : Fin (L + 1) → ℝ) (g : Fin L → ℝ)
    (u : Fin k → ℕ) : ℝ :=
  ∑ v ∈ (sqfreeCoprimeFinset R W).filter (fun v => ∀ i : Fin k, i ≠ m₀ → Nat.Coprime v (u i)),
    (∑ a : Fin k → Fin L,
      if (∑ i : Fin k, x (a i).succ) ≤ 1 ∧
          (∀ i : Fin k, inSimplexLogBin R x (a i) (if i = m₀ then v else u i)) then
        ∏ i : Fin k, g (a i)
      else 0) / (Nat.totient v : ℝ)

/-- Unconstrained `m₀`-slice sum `V_full^{(m₀)}(u)` over all `v ∈ sqfreeCoprimeFinset R W`. -/
def s2CellSliceFull (k L R W : ℕ) (m₀ : Fin k) (x : Fin (L + 1) → ℝ) (g : Fin L → ℝ)
    (u : Fin k → ℕ) : ℝ :=
  ∑ v ∈ sqfreeCoprimeFinset R W,
    (∑ a : Fin k → Fin L,
      if (∑ i : Fin k, x (a i).succ) ≤ 1 ∧
          (∀ i : Fin k, inSimplexLogBin R x (a i) (if i = m₀ then v else u i)) then
        ∏ i : Fin k, g (a i)
      else 0) / (Nat.totient v : ℝ)

/-- Nonnegativity and `G^k * S_tot` upper bound for `s2CellSliceSum` and `s2CellSliceFull`. -/
lemma s2CellSlice_bounds {k L R W : ℕ} {T : ℝ} {x : Fin (L + 1) → ℝ} {g : Fin L → ℝ}
    (m₀ : Fin k) (hR : 1 ≤ R) (hx : IsSimplexPartition L T x) (hg_nn : ∀ j : Fin L, 0 ≤ g j)
    (u : Fin k → ℕ) :
    0 ≤ s2CellSliceSum k L R W m₀ x g u ∧
    s2CellSliceSum k L R W m₀ x g u ≤ s2CellSliceFull k L R W m₀ x g u ∧
    s2CellSliceFull k L R W m₀ x g u ≤
      (∑ j : Fin L, g j) ^ k * sqfreeCoprimeTotientSum W (R : ℝ) := by
  let G := ∑ j : Fin L, g j
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun j _ => hg_nn j
  have hdisj := (inSimplexLogBin_properties hR hx).2.1
  let term : ℕ → ℝ := fun v =>
    (∑ a : Fin k → Fin L,
      if (∑ i : Fin k, x (a i).succ) ≤ 1 ∧
          (∀ i : Fin k, inSimplexLogBin R x (a i) (if i = m₀ then v else u i)) then
        ∏ i : Fin k, g (a i)
      else 0) / (Nat.totient v : ℝ)
  have hterm_nn : ∀ v : ℕ, 0 ≤ term v := fun v =>
    div_nonneg
      (Finset.sum_nonneg fun a _ => by
        split_ifs
        · exact Finset.prod_nonneg fun i _ => hg_nn (a i)
        · exact le_rfl)
      (Nat.cast_nonneg _)
  have hterm_le : ∀ v : ℕ, term v ≤ G ^ k * (1 / (Nat.totient v : ℝ)) := by
    intro v
    dsimp [term]
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_right ?_ (one_div_nonneg.mpr (Nat.cast_nonneg _))
    by_cases hex : ∃ a₀ : Fin k → Fin L,
        ∀ i : Fin k, inSimplexLogBin R x (a₀ i) (if i = m₀ then v else u i)
    · obtain ⟨a₀, ha₀⟩ := hex
      have huniq : ∀ a : Fin k → Fin L,
          (∀ i : Fin k, inSimplexLogBin R x (a i) (if i = m₀ then v else u i)) → a = a₀ :=
        fun a ha => funext fun i => hdisj (a i) (a₀ i) _ (ha i) (ha₀ i)
      rw [Finset.sum_eq_single a₀]
      · split_ifs
        · calc (∏ i : Fin k, g (a₀ i))
              ≤ ∏ _i : Fin k, G := Finset.prod_le_prod (fun i _ => hg_nn (a₀ i)) fun i _ =>
                  Finset.single_le_sum (fun m _ => hg_nn m) (Finset.mem_univ (a₀ i))
            _ = G ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        · exact pow_nonneg hG_nn k
      · intro a _ ha_ne
        rw [if_neg (fun h => ha_ne (huniq a h.2))]
      · intro hnot
        exact absurd (Finset.mem_univ a₀) hnot
    · rw [Finset.sum_eq_zero fun a _ => if_neg (fun h => hex ⟨a, h.2⟩)]
      exact pow_nonneg hG_nn k
  refine ⟨Finset.sum_nonneg fun v _ => hterm_nn v,
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun v _ _ => hterm_nn v),
    ?_⟩
  calc s2CellSliceFull k L R W m₀ x g u
      ≤ ∑ v ∈ sqfreeCoprimeFinset R W, (G ^ k * (1 / (Nat.totient v : ℝ))) :=
        Finset.sum_le_sum fun v _ => hterm_le v
    _ = G ^ k * (∑ v ∈ sqfreeCoprimeFinset R W, (1 / (Nat.totient v : ℝ))) :=
        (Finset.mul_sum _ _ _).symm
    _ = G ^ k * sqfreeCoprimeTotientSum W (R : ℝ) := by
        rw [sum_sqfreeCoprimeFinset_eq_totientSum]

/-- **Universal Upper Bound & Diagonal Leading-Slice Decomposition of `s2MarginalZ`**:
Let `W = ∏_{p ≤ w} p` (`w ≥ 7`), `1 ≤ R`, `2 * (k : ℝ) / √w ≤ 1 / 2`, and
`P_A = ∏_{i ∈ univ.erase m₀} (A i / φ(A i)^2)`.
1. For **any** tuple `A : Fin k → ℕ` with `∀ i, 1 ≤ A i` and `A m₀ = 1`:
   `|s2MarginalZ k L R W m₀ x g A| ≤ 2 * (∑ j, g j)^k * P_A * sqfreeCoprimeTotientSum W R`;
2. Whenever `A = u` additionally satisfies `∀ i ≠ m₀, u i ∈ sqfreeCoprimeFinset R W` and
   `∀ i ≠ j, Coprime (u i) (u j)`, with `σ_u = ∏_{i ∈ univ.erase m₀} μ(u i)`:
   `|s2MarginalZ k L R W m₀ x g u - σ_u * P_u * s2CellSliceSum k L R W m₀ x g u| ≤
     (4 * (k : ℝ) / Real.sqrt (w : ℝ)) * (∑ j, g j)^k * P_u * sqfreeCoprimeTotientSum W R`. -/
lemma s2MarginalZ_decomp_bounds {k L R w W : ℕ} {T : ℝ}
    {x : Fin (L + 1) → ℝ} {g : Fin L → ℝ} (m₀ : Fin k)
    (hw : 7 ≤ w) (hR : 1 ≤ R)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p)
    (hkw : 2 * (k : ℝ) / Real.sqrt (w : ℝ) ≤ 1 / 2)
    (hx : IsSimplexPartition L T x) (hg_nn : ∀ j : Fin L, 0 ≤ g j) :
    (∀ A : Fin k → ℕ, (∀ i : Fin k, 1 ≤ A i) → A m₀ = 1 →
      |s2MarginalZ k L R W m₀ x g A| ≤
        2 * (∑ j : Fin L, g j) ^ k *
          (∏ i ∈ Finset.univ.erase m₀, ((A i : ℝ) / (Nat.totient (A i) : ℝ) ^ 2)) *
          sqfreeCoprimeTotientSum W (R : ℝ)) ∧
    (∀ u : Fin k → ℕ, u m₀ = 1 →
      (∀ i : Fin k, i ≠ m₀ → u i ∈ sqfreeCoprimeFinset R W) →
      (∀ i j : Fin k, i ≠ j → Nat.Coprime (u i) (u j)) →
      |s2MarginalZ k L R W m₀ x g u -
          (∏ i ∈ Finset.univ.erase m₀, ((ArithmeticFunction.moebius (u i) : ℤ) : ℝ)) *
            (∏ i ∈ Finset.univ.erase m₀, ((u i : ℝ) / (Nat.totient (u i) : ℝ) ^ 2)) *
            s2CellSliceSum k L R W m₀ x g u| ≤
        (4 * (k : ℝ) / Real.sqrt (w : ℝ)) * (∑ j : Fin L, g j) ^ k *
          (∏ i ∈ Finset.univ.erase m₀, ((u i : ℝ) / (Nat.totient (u i) : ℝ) ^ 2)) *
          sqfreeCoprimeTotientSum W (R : ℝ)) := by
  let S_W := sqfreeCoprimeFinset R W
  let G := ∑ j : Fin L, g j
  let S_tot := sqfreeCoprimeTotientSum W (R : ℝ)
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun j _ => hg_nn j
  have hSW_sum : (∑ v ∈ S_W, (1 / (Nat.totient v : ℝ))) = S_tot :=
    sum_sqfreeCoprimeFinset_eq_totientSum R W
  have hStot_nn : 0 ≤ S_tot := by
    rw [← hSW_sum]; exact Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)
  have hSW_sq : (∑ e ∈ S_W, (1 / (Nat.totient e : ℝ) ^ 2)) ≤ 1 + 2 / Real.sqrt (w : ℝ) := by
    have h1_in : (1 : ℕ) ∈ S_W :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one, Nat.coprime_one_left W⟩
    rw [← Finset.add_sum_erase S_W _ h1_in]
    have her_eq : S_W.erase 1 = (Finset.Icc 2 R).filter (fun s => Squarefree s ∧ Nat.Coprime s W) := by
      ext e
      simp only [S_W, sqfreeCoprimeFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨hne, ⟨h1, h2⟩, hc⟩ => ⟨⟨by omega, h2⟩, hc⟩,
        fun ⟨⟨h2, hR'⟩, hc⟩ => ⟨by omega, ⟨by omega, hR'⟩, hc⟩⟩
    rw [her_eq, hW_eq]
    have ht := sum_sqfree_coprime_sieve_tail_le (R := R) hw
    have h1v : (1 : ℝ) / (Nat.totient 1 : ℝ) ^ 2 = 1 := by simp
    linarith [ht.1, ht.2]
  have hquot_bound :
      ∀ (A : Fin k → ℕ) (_hA_pos : ∀ i : Fin k, 1 ≤ A i) (hA_m0 : A m₀ = 1)
        (D_sub : Finset (Fin k → ℕ))
        (_hsub : D_sub ⊆ (maynardSupportSet k R W).filter (fun r => ∀ i : Fin k, A i ∣ r i))
        (Q_box : Finset (Fin k → ℕ))
        (_hmaps : ∀ r ∈ D_sub, (fun i => if i = m₀ then r m₀ else r i / A i) ∈ Q_box),
        |(∏ i : Fin k, (A i : ℝ)) *
          (∑ r ∈ D_sub,
            (∏ i ∈ Finset.univ.erase m₀,
              (((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / (Nat.totient (r i) : ℝ) ^ 2)) *
            (maynardDiscreteSimplexY k L R W x g r / (Nat.totient (r m₀) : ℝ)))| ≤
        G ^ k * (∏ i ∈ Finset.univ.erase m₀, ((A i : ℝ) / (Nat.totient (A i) : ℝ) ^ 2)) *
          (∑ q ∈ Q_box,
            ((1 / (Nat.totient (q m₀) : ℝ)) *
              (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (q i) : ℝ) ^ 2)))) := by
    intro A hA_pos hA_m0 D_sub hsub Q_box hmaps
    let P_A := ∏ i ∈ Finset.univ.erase m₀, ((A i : ℝ) / (Nat.totient (A i) : ℝ) ^ 2)
    have hPA_nn : 0 ≤ P_A :=
      Finset.prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    let Ψ : (Fin k → ℕ) → (Fin k → ℕ) := fun r i => if i = m₀ then r m₀ else r i / A i
    have hA_prod : (∏ i : Fin k, (A i : ℝ)) = ∏ i ∈ Finset.univ.erase m₀, (A i : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (A i : ℝ)) (Finset.mem_univ m₀),
        hA_m0, Nat.cast_one, one_mul]
    have hpt : ∀ r ∈ D_sub,
        |(∏ i : Fin k, (A i : ℝ)) *
          ((∏ i ∈ Finset.univ.erase m₀,
            (((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / (Nat.totient (r i) : ℝ) ^ 2)) *
          (maynardDiscreteSimplexY k L R W x g r / (Nat.totient (r m₀) : ℝ)))| ≤
        G ^ k * P_A *
          ((1 / (Nat.totient (Ψ r m₀) : ℝ)) *
            (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (Ψ r i) : ℝ) ^ 2))) := by
      intro r hr
      rcases Finset.mem_filter.mp (hsub hr) with ⟨hr_mem, hAr⟩
      rcases maynardSupportSet_coords hr_mem with ⟨_, _, hr_sf, _, _⟩
      have hy := maynardDiscreteSimplexY_properties (W := W) hR hx hg_nn r
      rw [hA_prod, ← mul_assoc, abs_mul, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _),
        abs_of_nonneg (div_nonneg hy.1 (Nat.cast_nonneg _)), Finset.abs_prod]
      have herase_le :
          (∏ i ∈ Finset.univ.erase m₀, (A i : ℝ)) *
            (∏ i ∈ Finset.univ.erase m₀,
              |(((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / (Nat.totient (r i) : ℝ) ^ 2)|) ≤
          P_A * (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (Ψ r i) : ℝ) ^ 2)) := by
        dsimp [P_A]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod
          (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) fun i hi => ?_
        have hne : i ≠ m₀ := (Finset.mem_erase.mp hi).1
        have hΨi : Ψ r i = r i / A i := if_neg hne
        rw [hΨi, abs_div, abs_of_nonneg (sq_nonneg (Nat.totient (r i) : ℝ))]
        have hmul_ri : A i * (r i / A i) = r i := Nat.mul_div_cancel' (hAr i)
        have hcop_i : Nat.Coprime (A i) (r i / A i) :=
          (Nat.squarefree_mul_iff.mp (hmul_ri.symm ▸ hr_sf i)).1
        have htot_ri : (Nat.totient (r i) : ℝ) =
            (Nat.totient (A i) : ℝ) * (Nat.totient (r i / A i) : ℝ) := by
          conv_lhs => rw [← hmul_ri]
          rw [Nat.totient_mul hcop_i, Nat.cast_mul]
        have hmu_le : |((ArithmeticFunction.moebius (r i) : ℤ) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r i)
        calc (A i : ℝ) * (|((ArithmeticFunction.moebius (r i) : ℤ) : ℝ)| / (Nat.totient (r i) : ℝ) ^ 2)
            ≤ (A i : ℝ) * (1 / (Nat.totient (r i) : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmu_le (sq_nonneg _))
                (Nat.cast_nonneg _)
          _ = ((A i : ℝ) / (Nat.totient (A i) : ℝ) ^ 2) *
                (1 / (Nat.totient (r i / A i) : ℝ) ^ 2) := by
              rw [htot_ri]; ring
      have hy_div_le :
          maynardDiscreteSimplexY k L R W x g r / (Nat.totient (r m₀) : ℝ) ≤
            G ^ k * (1 / (Nat.totient (Ψ r m₀) : ℝ)) := by
        have hΨ0 : Ψ r m₀ = r m₀ := if_pos rfl
        rw [hΨ0, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_right hy.2.1 (one_div_nonneg.mpr (Nat.cast_nonneg _))
      calc ((∏ i ∈ Finset.univ.erase m₀, (A i : ℝ)) *
              (∏ i ∈ Finset.univ.erase m₀,
                |(((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / (Nat.totient (r i) : ℝ) ^ 2)|)) *
            (maynardDiscreteSimplexY k L R W x g r / (Nat.totient (r m₀) : ℝ))
          ≤ (P_A * (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (Ψ r i) : ℝ) ^ 2))) *
              (G ^ k * (1 / (Nat.totient (Ψ r m₀) : ℝ))) :=
            mul_le_mul herase_le hy_div_le
              (div_nonneg hy.1 (Nat.cast_nonneg _))
              (mul_nonneg hPA_nn (Finset.prod_nonneg fun _ _ => one_div_nonneg.mpr (sq_nonneg _)))
        _ = G ^ k * P_A *
              ((1 / (Nat.totient (Ψ r m₀) : ℝ)) *
                (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (Ψ r i) : ℝ) ^ 2))) := by ring
    have hinj_Ψ : ∀ r₁ ∈ D_sub, ∀ r₂ ∈ D_sub, Ψ r₁ = Ψ r₂ → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ hΨ
      have hd1 := (Finset.mem_filter.mp (hsub hr₁)).2
      have hd2 := (Finset.mem_filter.mp (hsub hr₂)).2
      funext i
      have hi := congrFun hΨ i
      dsimp [Ψ] at hi
      by_cases him : i = m₀
      · rw [if_pos him, if_pos him] at hi
        rw [him]; exact hi
      · rw [if_neg him, if_neg him] at hi
        rw [← Nat.mul_div_cancel' (hd1 i), ← Nat.mul_div_cancel' (hd2 i), hi]
    rw [Finset.mul_sum]
    calc |∑ r ∈ D_sub, _|
        ≤ ∑ r ∈ D_sub, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ D_sub,
            (G ^ k * P_A *
              ((1 / (Nat.totient (Ψ r m₀) : ℝ)) *
                (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (Ψ r i) : ℝ) ^ 2)))) :=
          Finset.sum_le_sum hpt
      _ = G ^ k * P_A *
            (∑ r ∈ D_sub,
              ((1 / (Nat.totient (Ψ r m₀) : ℝ)) *
                (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (Ψ r i) : ℝ) ^ 2)))) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ G ^ k * P_A *
            (∑ q ∈ Q_box,
              ((1 / (Nat.totient (q m₀) : ℝ)) *
                (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (q i) : ℝ) ^ 2)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hG_nn k) hPA_nn)
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_le_sum fun q _ => ?_
          have hcongr :
              (∑ r ∈ D_sub.filter (fun r => Ψ r = q),
                ((1 / (Nat.totient (Ψ r m₀) : ℝ)) *
                  (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (Ψ r i) : ℝ) ^ 2)))) =
              ((D_sub.filter (fun r => Ψ r = q)).card : ℝ) *
                ((1 / (Nat.totient (q m₀) : ℝ)) *
                  (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (q i) : ℝ) ^ 2))) := by
            have h1 : ∀ r ∈ D_sub.filter (fun r => Ψ r = q),
                ((1 / (Nat.totient (Ψ r m₀) : ℝ)) *
                  (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (Ψ r i) : ℝ) ^ 2))) =
                ((1 / (Nat.totient (q m₀) : ℝ)) *
                  (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (q i) : ℝ) ^ 2))) := by
              intro r hrf
              rw [(Finset.mem_filter.mp hrf).2]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
          rw [hcongr]
          have hle1 : (D_sub.filter (fun r => Ψ r = q)).card ≤ 1 :=
            Finset.card_le_one.mpr fun r₁ h1 r₂ h2 =>
              hinj_Ψ r₁ (Finset.mem_filter.mp h1).1 r₂ (Finset.mem_filter.mp h2).1
                ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
          have hq_nn : 0 ≤ (1 / (Nat.totient (q m₀) : ℝ)) *
              (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (q i) : ℝ) ^ 2)) :=
            mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
              (Finset.prod_nonneg fun _ _ => one_div_nonneg.mpr (sq_nonneg _))
          calc ((D_sub.filter (fun r => Ψ r = q)).card : ℝ) * _
              ≤ 1 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hle1) hq_nn
            _ = _ := one_mul _
  let Q_full := Fintype.piFinset (fun _ : Fin k => S_W)
  have hQ_full_sum :
      (∑ q ∈ Q_full,
        ((1 / (Nat.totient (q m₀) : ℝ)) *
          (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (q i) : ℝ) ^ 2)))) =
      S_tot * (∑ e ∈ S_W, (1 / (Nat.totient e : ℝ) ^ 2)) ^ (k - 1) := by
    let F_coord : Fin k → ℕ → ℝ := fun i e =>
      if i = m₀ then 1 / (Nat.totient e : ℝ) else 1 / (Nat.totient e : ℝ) ^ 2
    have hpt_q : ∀ q ∈ Q_full,
        (1 / (Nat.totient (q m₀) : ℝ)) *
          (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (q i) : ℝ) ^ 2)) =
        ∏ i : Fin k, F_coord i (q i) := by
      intro q _
      rw [← Finset.mul_prod_erase Finset.univ (fun i => F_coord i (q i)) (Finset.mem_univ m₀)]
      have h0 : F_coord m₀ (q m₀) = 1 / (Nat.totient (q m₀) : ℝ) := if_pos rfl
      have her : (∏ i ∈ Finset.univ.erase m₀, F_coord i (q i)) =
          ∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (q i) : ℝ) ^ 2) :=
        Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
      rw [h0, her]
    rw [Finset.sum_congr rfl hpt_q,
      (Finset.prod_univ_sum (fun _ : Fin k => S_W) F_coord).symm,
      ← Finset.mul_prod_erase Finset.univ (fun i => ∑ e ∈ S_W, F_coord i e) (Finset.mem_univ m₀)]
    have h0 : (∑ e ∈ S_W, F_coord m₀ e) = S_tot := by
      dsimp [F_coord]; simp only [↓reduceIte]; exact hSW_sum
    have her : (∏ i ∈ Finset.univ.erase m₀, (∑ e ∈ S_W, F_coord i e)) =
        (∑ e ∈ S_W, (1 / (Nat.totient e : ℝ) ^ 2)) ^ (k - 1) := by
      have hc : ∀ i ∈ Finset.univ.erase m₀,
          (∑ e ∈ S_W, F_coord i e) = ∑ e ∈ S_W, (1 / (Nat.totient e : ℝ) ^ 2) := by
        intro i hi
        exact Finset.sum_congr rfl fun e _ => if_neg (Finset.mem_erase.mp hi).1
      rw [Finset.prod_congr rfl hc, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_univ, Fintype.card_fin]
    rw [h0, her]
  have hpow_km1_sub :
      (∑ e ∈ S_W, (1 / (Nat.totient e : ℝ) ^ 2)) ^ (k - 1) - 1 ≤
        4 * (k : ℝ) / Real.sqrt (w : ℝ) := by
    have hpow_le :
        (∑ e ∈ S_W, (1 / (Nat.totient e : ℝ) ^ 2)) ^ (k - 1) ≤
          (1 + 2 / Real.sqrt (w : ℝ)) ^ (k - 1) :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (sq_nonneg _)) hSW_sq (k - 1)
    have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.sub_le k 1
    have ht_nn : (0 : ℝ) ≤ 2 / Real.sqrt (w : ℝ) :=
      div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hNt : ((k - 1 : ℕ) : ℝ) * (2 / Real.sqrt (w : ℝ)) ≤ 1 / 2 :=
      le_trans (mul_le_mul_of_nonneg_right hkm1_le ht_nn)
        (by linarith [show (k : ℝ) * (2 / Real.sqrt (w : ℝ)) = 2 * (k : ℝ) / Real.sqrt (w : ℝ) by ring])
    have hb := one_add_pow_sub_one_le_two_mul (k - 1) (t := 2 / Real.sqrt (w : ℝ)) ht_nn hNt
    have hmul_le : 2 * ((k - 1 : ℕ) : ℝ) * (2 / Real.sqrt (w : ℝ)) ≤ 4 * (k : ℝ) / Real.sqrt (w : ℝ) := by
      have h1 : 2 * ((k - 1 : ℕ) : ℝ) * (2 / Real.sqrt (w : ℝ)) =
          4 * (((k - 1 : ℕ) : ℝ) * (1 / Real.sqrt (w : ℝ))) := by ring
      have h2 : 4 * (k : ℝ) / Real.sqrt (w : ℝ) =
          4 * ((k : ℝ) * (1 / Real.sqrt (w : ℝ))) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hkm1_le (one_div_nonneg.mpr (Real.sqrt_nonneg _)))
        (by norm_num)
    exact le_trans (sub_le_sub_right hpow_le 1) (le_trans hb hmul_le)
  have hmaps_full : ∀ (A : Fin k → ℕ), (∀ i : Fin k, 1 ≤ A i) →
      ∀ r ∈ (maynardSupportSet k R W).filter (fun r => ∀ i : Fin k, A i ∣ r i),
        (fun i => if i = m₀ then r m₀ else r i / A i) ∈ Q_full := by
    intro A hA_pos r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_mem, hAr⟩
    rcases maynardSupportSet_coords hr_mem with ⟨hr_bds, _, hr_sf, hr_cpW, _⟩
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i = m₀
    · rw [if_pos hi]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr (hr_bds m₀), hr_sf m₀, hr_cpW m₀⟩
    · rw [if_neg hi]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd (hr_bds i).1 (hAr i)) (hA_pos i),
            le_trans (Nat.div_le_self _ _) (hr_bds i).2⟩,
         (hr_sf i).squarefree_of_dvd (Nat.div_dvd_of_dvd (hAr i)),
         (hr_cpW i).coprime_dvd_left (Nat.div_dvd_of_dvd (hAr i))⟩
  refine ⟨fun A hA_pos hA_m0 => ?_, fun u hu_m0 hu_SW hu_pair => ?_⟩
  · let D_A := (maynardSupportSet k R W).filter (fun r => ∀ i : Fin k, A i ∣ r i)
    have h1 := hquot_bound A hA_pos hA_m0 D_A (Finset.Subset.refl _) Q_full (hmaps_full A hA_pos)
    change |s2MarginalZ k L R W m₀ x g A| ≤ _ at h1
    rw [hQ_full_sum] at h1
    have h4k_le1 : 4 * (k : ℝ) / Real.sqrt (w : ℝ) ≤ 1 := by
      linarith only [hkw, show 4 * (k : ℝ) / Real.sqrt (w : ℝ) =
        2 * (2 * (k : ℝ) / Real.sqrt (w : ℝ)) by ring]
    have hpow_le2 : (∑ e ∈ S_W, (1 / (Nat.totient e : ℝ) ^ 2)) ^ (k - 1) ≤ 2 := by
      linarith only [hpow_km1_sub, h4k_le1]
    let P_A := ∏ i ∈ Finset.univ.erase m₀, ((A i : ℝ) / (Nat.totient (A i) : ℝ) ^ 2)
    have hPA_nn : 0 ≤ P_A :=
      Finset.prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    calc |s2MarginalZ k L R W m₀ x g A|
        ≤ G ^ k * P_A * (S_tot * (∑ e ∈ S_W, (1 / (Nat.totient e : ℝ) ^ 2)) ^ (k - 1)) := h1
      _ ≤ G ^ k * P_A * (S_tot * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le2 hStot_nn)
            (mul_nonneg (pow_nonneg hG_nn k) hPA_nn)
      _ = 2 * G ^ k * P_A * S_tot := by ring
  · have hu_pos : ∀ i : Fin k, 1 ≤ u i := fun i => by
      by_cases hi : i = m₀
      · rw [hi, hu_m0]
      · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hu_SW i hi)).1).1
    let D_u := (maynardSupportSet k R W).filter (fun r => ∀ i : Fin k, u i ∣ r i)
    let D_lead := D_u.filter (fun r => ∀ i : Fin k, i ≠ m₀ → r i = u i)
    let D_rem := D_u.filter (fun r => ¬ ∀ i : Fin k, i ≠ m₀ → r i = u i)
    let σ_u := ∏ i ∈ Finset.univ.erase m₀, ((ArithmeticFunction.moebius (u i) : ℤ) : ℝ)
    let P_u := ∏ i ∈ Finset.univ.erase m₀, ((u i : ℝ) / (Nat.totient (u i) : ℝ) ^ 2)
    have hPu_nn : 0 ≤ P_u :=
      Finset.prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hZ_split :
        s2MarginalZ k L R W m₀ x g u =
          (∏ i : Fin k, (u i : ℝ)) *
            (∑ r ∈ D_lead,
              (∏ i ∈ Finset.univ.erase m₀,
                (((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / (Nat.totient (r i) : ℝ) ^ 2)) *
              (maynardDiscreteSimplexY k L R W x g r / (Nat.totient (r m₀) : ℝ))) +
          (∏ i : Fin k, (u i : ℝ)) *
            (∑ r ∈ D_rem,
              (∏ i ∈ Finset.univ.erase m₀,
                (((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / (Nat.totient (r i) : ℝ) ^ 2)) *
              (maynardDiscreteSimplexY k L R W x g r / (Nat.totient (r m₀) : ℝ))) := by
      unfold s2MarginalZ
      rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
    have hlead_eq :
        (∏ i : Fin k, (u i : ℝ)) *
          (∑ r ∈ D_lead,
            (∏ i ∈ Finset.univ.erase m₀,
              (((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / (Nat.totient (r i) : ℝ) ^ 2)) *
            (maynardDiscreteSimplexY k L R W x g r / (Nat.totient (r m₀) : ℝ))) =
        σ_u * P_u * s2CellSliceSum k L R W m₀ x g u := by
      have hu_prod : (∏ i : Fin k, (u i : ℝ)) = ∏ i ∈ Finset.univ.erase m₀, (u i : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i => (u i : ℝ)) (Finset.mem_univ m₀),
          hu_m0, Nat.cast_one, one_mul]
      have hpref :
          (∏ i : Fin k, (u i : ℝ)) *
            (∏ i ∈ Finset.univ.erase m₀,
              (((ArithmeticFunction.moebius (u i) : ℤ) : ℝ) / (Nat.totient (u i) : ℝ) ^ 2)) =
          σ_u * P_u := by
        rw [hu_prod]
        dsimp [σ_u, P_u]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ => by ring
      have hcongr_lead : ∀ r ∈ D_lead,
          (∏ i ∈ Finset.univ.erase m₀,
            (((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / (Nat.totient (r i) : ℝ) ^ 2)) *
          (maynardDiscreteSimplexY k L R W x g r / (Nat.totient (r m₀) : ℝ)) =
          (∏ i ∈ Finset.univ.erase m₀,
            (((ArithmeticFunction.moebius (u i) : ℤ) : ℝ) / (Nat.totient (u i) : ℝ) ^ 2)) *
          (maynardDiscreteSimplexY k L R W x g r / (Nat.totient (r m₀) : ℝ)) := by
        intro r hr
        have hru := (Finset.mem_filter.mp hr).2
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [hru i (Finset.mem_erase.mp hi).1]
      rw [Finset.sum_congr rfl hcongr_lead, ← Finset.mul_sum, ← mul_assoc, hpref]
      congr 1
      let V_cop := S_W.filter (fun v => ∀ i : Fin k, i ≠ m₀ → Nat.Coprime v (u i))
      let ρ_u : ℕ → (Fin k → ℕ) := fun v i => if i = m₀ then v else u i
      let cellV : ℕ → ℝ := fun v =>
        (∑ a : Fin k → Fin L,
          if (∑ i : Fin k, x (a i).succ) ≤ 1 ∧
              (∀ i : Fin k, inSimplexLogBin R x (a i) (ρ_u v i)) then
            ∏ i : Fin k, g (a i)
          else 0) / (Nat.totient v : ℝ)
      unfold s2CellSliceSum
      change (∑ r ∈ D_lead, _) = ∑ v ∈ V_cop, cellV v
      rw [← Finset.sum_filter_add_sum_filter_not V_cop (fun v => ρ_u v ∈ maynardSupportSet k R W) cellV]
      have hvanish :
          (∑ v ∈ V_cop.filter (fun v => ¬ ρ_u v ∈ maynardSupportSet k R W), cellV v) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        rcases Finset.mem_filter.mp hv with ⟨hv_cop, hnot_mem⟩
        rcases Finset.mem_filter.mp hv_cop with ⟨hv_SW, hv_pair⟩
        rcases Finset.mem_filter.mp hv_SW with ⟨hv_icc, hv_sf, hv_cpW⟩
        dsimp [cellV]
        rw [Finset.sum_eq_zero]
        · exact zero_div _
        · intro a _
          by_cases hc : (∑ i : Fin k, x (a i).succ) ≤ 1 ∧
              (∀ i : Fin k, inSimplexLogBin R x (a i) (ρ_u v i))
          · exfalso
            have hprod_le := (inSimplexLogBin_properties hR hx).2.2 a (ρ_u v) hc.1 hc.2
            have hmem : ρ_u v ∈ maynardSupportSet k R W := by
              refine mem_maynardSupportSet_of_coords ?_ hprod_le ?_ ?_ ?_
              · intro i; dsimp [ρ_u]; split_ifs with hi
                · exact Finset.mem_Icc.mp hv_icc
                · exact Finset.mem_Icc.mp (Finset.mem_filter.mp (hu_SW i hi)).1
              · intro i; dsimp [ρ_u]; split_ifs with hi
                · exact hv_sf
                · exact (Finset.mem_filter.mp (hu_SW i hi)).2.1
              · intro i; dsimp [ρ_u]; split_ifs with hi
                · exact hv_cpW
                · exact (Finset.mem_filter.mp (hu_SW i hi)).2.2
              · intro i j hij; dsimp [ρ_u]
                by_cases him : i = m₀
                · rw [if_pos him, if_neg (fun hjm => hij (him.trans hjm.symm))]
                  exact hv_pair j (fun hjm => hij (him.trans hjm.symm))
                · by_cases hjm : j = m₀
                  · rw [if_neg him, if_pos hjm]; exact (hv_pair i him).symm
                  · rw [if_neg him, if_neg hjm]; exact hu_pair i j hij
            exact hnot_mem hmem
          · exact if_neg hc
      rw [hvanish, add_zero]
      refine Finset.sum_bij (fun r _ => r m₀) ?_ ?_ ?_ ?_
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hr_Du, hru⟩
        rcases maynardSupportSet_coords (Finset.mem_filter.mp hr_Du).1 with
          ⟨hr_bds, _, hr_sf, hr_cpW, hr_pair⟩
        have hρ_eq : ρ_u (r m₀) = r := by
          funext i; dsimp [ρ_u]; by_cases hi : i = m₀
          · rw [if_pos hi, hi]
          · rw [if_neg hi, hru i hi]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hr_bds m₀), hr_sf m₀, hr_cpW m₀⟩,
           fun i hi => by rw [← hru i hi]; exact hr_pair m₀ i (Ne.symm hi)⟩, ?_⟩
        rw [hρ_eq]; exact (Finset.mem_filter.mp hr_Du).1
      · intro r₁ hr₁ r₂ hr₂ hm
        dsimp only at hm
        have h1 := (Finset.mem_filter.mp hr₁).2
        have h2 := (Finset.mem_filter.mp hr₂).2
        funext i
        by_cases hi : i = m₀
        · rw [hi]; exact hm
        · rw [h1 i hi, h2 i hi]
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨_, hρ_mem⟩
        refine ⟨ρ_u v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hρ_mem, fun i => ?_⟩,
          fun i hi => if_neg hi⟩, if_pos rfl⟩
        dsimp [ρ_u]
        by_cases hi : i = m₀
        · rw [if_pos hi, hi, hu_m0]; exact one_dvd _
        · rw [if_neg hi]
      · intro r hr
        have hru := (Finset.mem_filter.mp hr).2
        have hρ_eq : ρ_u (r m₀) = r := by
          funext i; dsimp [ρ_u]; by_cases hi : i = m₀
          · rw [if_pos hi, hi]
          · rw [if_neg hi, hru i hi]
        dsimp [cellV]
        rw [hρ_eq]
        unfold maynardDiscreteSimplexY
        rw [if_pos (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1]
    let Q_rem := Q_full.filter (fun q => ¬ ∀ i : Fin k, i ≠ m₀ → q i = 1)
    have hmaps_rem : ∀ r ∈ D_rem, (fun i => if i = m₀ then r m₀ else r i / u i) ∈ Q_rem := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_Du, hnot_eq⟩
      refine Finset.mem_filter.mpr ⟨hmaps_full u hu_pos r hr_Du, fun hall_one => hnot_eq fun i hi => ?_⟩
      have hdvd_i : u i ∣ r i := (Finset.mem_filter.mp hr_Du).2 i
      have hqi := hall_one i hi
      dsimp only at hqi
      rw [if_neg hi] at hqi
      rw [← Nat.mul_div_cancel' hdvd_i, hqi, mul_one]
    have hQ_rem_sum :
        (∑ q ∈ Q_rem,
          ((1 / (Nat.totient (q m₀) : ℝ)) *
            (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (q i) : ℝ) ^ 2)))) ≤
        (4 * (k : ℝ) / Real.sqrt (w : ℝ)) * S_tot := by
      let Q_diag := Q_full.filter (fun q => ∀ i : Fin k, i ≠ m₀ → q i = 1)
      have hsplit_Q :
          (∑ q ∈ Q_full,
            ((1 / (Nat.totient (q m₀) : ℝ)) *
              (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (q i) : ℝ) ^ 2)))) =
          (∑ q ∈ Q_diag,
            ((1 / (Nat.totient (q m₀) : ℝ)) *
              (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (q i) : ℝ) ^ 2)))) +
          (∑ q ∈ Q_rem,
            ((1 / (Nat.totient (q m₀) : ℝ)) *
              (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (q i) : ℝ) ^ 2)))) :=
        (Finset.sum_filter_add_sum_filter_not Q_full (fun q => ∀ i : Fin k, i ≠ m₀ → q i = 1) _).symm
      have hQ_diag_eq :
          (∑ q ∈ Q_diag,
            ((1 / (Nat.totient (q m₀) : ℝ)) *
              (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (q i) : ℝ) ^ 2)))) = S_tot := by
        rw [← hSW_sum]
        symm
        refine Finset.sum_bij (fun v _ => fun i => if i = m₀ then v else 1) ?_ ?_ ?_ ?_
        · intro v hv
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, fun i hi => if_neg hi⟩
          dsimp only
          by_cases hi : i = m₀
          · rw [if_pos hi]; exact hv
          · rw [if_neg hi]
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one, Nat.coprime_one_left W⟩
        · intro v₁ _ v₂ _ h
          have hm := congrFun h m₀
          dsimp only at hm
          rwa [if_pos rfl, if_pos rfl] at hm
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hq_pi, hq_one⟩
          refine ⟨q m₀, Fintype.mem_piFinset.mp hq_pi m₀, funext fun i => ?_⟩
          dsimp only
          by_cases hi : i = m₀
          · rw [if_pos hi, hi]
          · rw [if_neg hi, hq_one i hi]
        · intro v _
          dsimp only
          rw [if_pos rfl]
          have h1_prod :
              (∏ i ∈ Finset.univ.erase m₀,
                (1 / (Nat.totient (if i = m₀ then v else 1) : ℝ) ^ 2)) = 1 := by
            refine Finset.prod_eq_one fun i hi => ?_
            rw [if_neg (Finset.mem_erase.mp hi).1]
            simp
          rw [h1_prod, mul_one]
      have hrem_eq :
          (∑ q ∈ Q_rem,
            ((1 / (Nat.totient (q m₀) : ℝ)) *
              (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (q i) : ℝ) ^ 2)))) =
          S_tot * ((∑ e ∈ S_W, (1 / (Nat.totient e : ℝ) ^ 2)) ^ (k - 1) - 1) := by
        have h1 :
            (∑ q ∈ Q_rem,
              ((1 / (Nat.totient (q m₀) : ℝ)) *
                (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (q i) : ℝ) ^ 2)))) =
            S_tot * (∑ e ∈ S_W, (1 / (Nat.totient e : ℝ) ^ 2)) ^ (k - 1) - S_tot := by
          linarith only [hsplit_Q, hQ_full_sum, hQ_diag_eq]
        rw [h1]
        ring
      rw [hrem_eq, mul_comm S_tot]
      exact mul_le_mul_of_nonneg_right hpow_km1_sub hStot_nn
    rw [hZ_split, hlead_eq, add_sub_cancel_left]
    have hrem_bd := hquot_bound u hu_pos hu_m0 D_rem (Finset.filter_subset _ _) Q_rem hmaps_rem
    calc |(∏ i : Fin k, (u i : ℝ)) * (∑ r ∈ D_rem, _)|
        ≤ G ^ k * P_u *
            (∑ q ∈ Q_rem,
              ((1 / (Nat.totient (q m₀) : ℝ)) *
                (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (q i) : ℝ) ^ 2)))) := hrem_bd
      _ ≤ G ^ k * P_u * ((4 * (k : ℝ) / Real.sqrt (w : ℝ)) * S_tot) :=
          mul_le_mul_of_nonneg_left hQ_rem_sum (mul_nonneg (pow_nonneg hG_nn k) hPu_nn)
      _ = (4 * (k : ℝ) / Real.sqrt (w : ℝ)) * G ^ k * P_u * S_tot := by ring

/-- Off-diagonal (`¬ ∀ p, c.2 p = 1`) bound for `maynardS2CoordQuadraticForm_diagonalization`. -/
lemma maynardS2CoordQuadraticForm_offDiag_bound {k L R w W : ℕ} {T : ℝ}
    {x : Fin (L + 1) → ℝ} {g : Fin L → ℝ} (m₀ : Fin k)
    (hk : 1 ≤ k) (hw : 7 ≤ w) (hR : 1 ≤ R)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p)
    (hkw : 2 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ) ≤ 1 / 2)
    (hx : IsSimplexPartition L T x) (hg_nn : ∀ j : Fin L, 0 ≤ g j) :
    |∑ c ∈ (s2ConfigSet k R W m₀).filter (fun c => ¬ ∀ p : Fin k × Fin k, c.2 p = 1),
        (∏ i : Fin k, totientMinusTwo (c.1 i)) *
        (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)) *
        s2MarginalZ k L R W m₀ x g (s1LeftTuple c) *
        s2MarginalZ k L R W m₀ x g (s1RightTuple c)| ≤
    ((2 ^ (k + 3) * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) *
      (∑ j : Fin L, g j) ^ (2 * k) * (sqfreeCoprimeTotientSum W (R : ℝ)) ^ (k + 1) := by
  let S_W := sqfreeCoprimeFinset R W
  let G := ∑ j : Fin L, g j
  let S_tot := sqfreeCoprimeTotientSum W (R : ℝ)
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun j _ => hg_nn j
  have hSW_sum : (∑ v ∈ S_W, (1 / (Nat.totient v : ℝ))) = S_tot :=
    sum_sqfreeCoprimeFinset_eq_totientSum R W
  have hStot_nn : 0 ≤ S_tot := by
    rw [← hSW_sum]; exact Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)
  have hkw1 : 2 * (k : ℝ) / Real.sqrt (w : ℝ) ≤ 1 / 2 := by
    have hk_le_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hdiv_nn : (0 : ℝ) ≤ 2 / Real.sqrt (w : ℝ) :=
      div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hm := mul_le_mul_of_nonneg_right hk_le_sq hdiv_nn
    linarith only [hkw, hm,
      show (k : ℝ) * (2 / Real.sqrt (w : ℝ)) = 2 * (k : ℝ) / Real.sqrt (w : ℝ) by ring,
      show (k : ℝ) ^ 2 * (2 / Real.sqrt (w : ℝ)) = 2 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ) by ring]
  have hZ_top := (s2MarginalZ_decomp_bounds m₀ hw hR hW_eq hkw1 hx hg_nn).1
  let C_off := (s2ConfigSet k R W m₀).filter (fun c => ¬ ∀ p : Fin k × Fin k, c.2 p = 1)
  let F_s2 : (Fin k → ℕ) × (Fin k × Fin k → ℕ) → ℝ := fun c =>
    (∏ i : Fin k, totientMinusTwo (c.1 i)) *
      (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)) *
      s2MarginalZ k L R W m₀ x g (s1LeftTuple c) *
      s2MarginalZ k L R W m₀ x g (s1RightTuple c)
  let ω₂ : ℕ → ℝ := fun u => totientMinusTwo u * (u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 4
  have hω₂_nn : ∀ u : ℕ, 0 ≤ ω₂ u := fun u => by
    dsimp [ω₂]
    refine div_nonneg (mul_nonneg ?_ (sq_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) 4)
    unfold totientMinusTwo
    exact Finset.prod_nonneg fun p hp =>
      sub_nonneg.mpr (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le)
  have hpt_off : ∀ c ∈ C_off,
      |F_s2 c| ≤
        4 * G ^ (2 * k) * S_tot ^ 2 *
          ((∏ i ∈ Finset.univ.erase m₀, ω₂ (c.1 i)) *
            (∏ p : Fin k × Fin k, ((c.2 p : ℝ) ^ 2 / (Nat.totient (c.2 p) : ℝ) ^ 4))) := by
    intro c hc
    have hc_cfg := (Finset.mem_filter.mp hc).1
    rcases Finset.mem_filter.mp hc_cfg with ⟨hc_amb, _, hcp_us, hcp_ss⟩
    rcases Finset.mem_product.mp hc_amb with ⟨hc_u, hc_s⟩
    have hu_pos : ∀ i : Fin k, 1 ≤ c.1 i := fun i => by
      have hi := Fintype.mem_piFinset.mp hc_u i
      by_cases him : i = m₀
      · rw [if_pos him, Finset.mem_singleton] at hi; rw [hi]
      · rw [if_neg him] at hi; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
    have hs_pos : ∀ p : Fin k × Fin k, 1 ≤ c.2 p := fun p => by
      have hp := Fintype.mem_piFinset.mp hc_s p
      by_cases hpm : p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀
      · rw [if_pos hpm, Finset.mem_singleton] at hp; rw [hp]
      · rw [if_neg hpm] at hp; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hA1_pos : ∀ i : Fin k, 1 ≤ s1LeftTuple c i := fun i =>
      Nat.mul_pos (hu_pos i) (Finset.prod_pos fun j _ => hs_pos (i, j))
    have hA2_pos : ∀ j : Fin k, 1 ≤ s1RightTuple c j := fun j =>
      Nat.mul_pos (hu_pos j) (Finset.prod_pos fun i _ => hs_pos (i, j))
    have hu_m0 : c.1 m₀ = 1 := by
      have hm := Fintype.mem_piFinset.mp hc_u m₀
      rw [if_pos rfl, Finset.mem_singleton] at hm; exact hm
    have hA1_m0 : s1LeftTuple c m₀ = 1 := by
      unfold s1LeftTuple; rw [hu_m0, one_mul]
      refine Finset.prod_eq_one fun j _ => ?_
      have hj := Fintype.mem_piFinset.mp hc_s (m₀, j)
      rw [if_pos (Or.inr (Or.inl rfl)), Finset.mem_singleton] at hj; exact hj
    have hA2_m0 : s1RightTuple c m₀ = 1 := by
      unfold s1RightTuple; rw [hu_m0, one_mul]
      refine Finset.prod_eq_one fun i _ => ?_
      have hi := Fintype.mem_piFinset.mp hc_s (i, m₀)
      rw [if_pos (Or.inr (Or.inr rfl)), Finset.mem_singleton] at hi; exact hi
    have hZ1 := hZ_top (s1LeftTuple c) hA1_pos hA1_m0
    have hZ2 := hZ_top (s1RightTuple c) hA2_pos hA2_m0
    have hPA1 :
        (∏ i ∈ Finset.univ.erase m₀, ((s1LeftTuple c i : ℝ) / (Nat.totient (s1LeftTuple c i) : ℝ) ^ 2)) =
        (∏ i ∈ Finset.univ.erase m₀, ((c.1 i : ℝ) / (Nat.totient (c.1 i) : ℝ) ^ 2)) *
          (∏ p : Fin k × Fin k, ((c.2 p : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2)) := by
      have hfac_i : ∀ i ∈ Finset.univ.erase m₀,
          (s1LeftTuple c i : ℝ) / (Nat.totient (s1LeftTuple c i) : ℝ) ^ 2 =
          ((c.1 i : ℝ) / (Nat.totient (c.1 i) : ℝ) ^ 2) *
            (∏ j : Fin k, ((c.2 (i, j) : ℝ) / (Nat.totient (c.2 (i, j)) : ℝ) ^ 2)) := by
        intro i _
        unfold s1LeftTuple
        have hcp1 : Nat.Coprime (c.1 i) (∏ j : Fin k, c.2 (i, j)) :=
          Nat.Coprime.prod_right fun j _ => hcp_us i (i, j)
        have htot_s : Nat.totient (∏ j : Fin k, c.2 (i, j)) = ∏ j : Fin k, Nat.totient (c.2 (i, j)) :=
          (pairwise_coprime_prod_properties Finset.univ (fun j => c.2 (i, j))
            (fun j₁ _ j₂ _ hj => hcp_ss (i, j₁) (i, j₂) (fun h => hj (Prod.mk.inj h).2))).2.1
        rw [Nat.totient_mul hcp1, htot_s, Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, Nat.cast_prod,
          mul_pow, ← Finset.prod_pow, ← div_mul_div_comm, Finset.prod_div_distrib]
      rw [Finset.prod_congr rfl hfac_i, Finset.prod_mul_distrib]
      congr 1
      have hfull_ij :
          (∏ p : Fin k × Fin k, ((c.2 p : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2)) =
          ∏ i : Fin k, ∏ j : Fin k, ((c.2 (i, j) : ℝ) / (Nat.totient (c.2 (i, j)) : ℝ) ^ 2) :=
        Fintype.prod_prod_type (fun p : Fin k × Fin k => ((c.2 p : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2))
      rw [hfull_ij,
        ← Finset.mul_prod_erase Finset.univ
          (fun i : Fin k => ∏ j : Fin k, ((c.2 (i, j) : ℝ) / (Nat.totient (c.2 (i, j)) : ℝ) ^ 2))
          (Finset.mem_univ m₀)]
      have hm0_one : (∏ j : Fin k, ((c.2 (m₀, j) : ℝ) / (Nat.totient (c.2 (m₀, j)) : ℝ) ^ 2)) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        have hj := Fintype.mem_piFinset.mp hc_s (m₀, j)
        rw [if_pos (Or.inr (Or.inl rfl)), Finset.mem_singleton] at hj
        rw [hj]; simp
      rw [hm0_one, one_mul]
    have hPA2 :
        (∏ j ∈ Finset.univ.erase m₀, ((s1RightTuple c j : ℝ) / (Nat.totient (s1RightTuple c j) : ℝ) ^ 2)) =
        (∏ j ∈ Finset.univ.erase m₀, ((c.1 j : ℝ) / (Nat.totient (c.1 j) : ℝ) ^ 2)) *
          (∏ p : Fin k × Fin k, ((c.2 p : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2)) := by
      have hfac_j : ∀ j ∈ Finset.univ.erase m₀,
          (s1RightTuple c j : ℝ) / (Nat.totient (s1RightTuple c j) : ℝ) ^ 2 =
          ((c.1 j : ℝ) / (Nat.totient (c.1 j) : ℝ) ^ 2) *
            (∏ i : Fin k, ((c.2 (i, j) : ℝ) / (Nat.totient (c.2 (i, j)) : ℝ) ^ 2)) := by
        intro j _
        unfold s1RightTuple
        have hcp1 : Nat.Coprime (c.1 j) (∏ i : Fin k, c.2 (i, j)) :=
          Nat.Coprime.prod_right fun i _ => hcp_us j (i, j)
        have htot_s : Nat.totient (∏ i : Fin k, c.2 (i, j)) = ∏ i : Fin k, Nat.totient (c.2 (i, j)) :=
          (pairwise_coprime_prod_properties Finset.univ (fun i => c.2 (i, j))
            (fun i₁ _ i₂ _ hi => hcp_ss (i₁, j) (i₂, j) (fun h => hi (Prod.mk.inj h).1))).2.1
        rw [Nat.totient_mul hcp1, htot_s, Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, Nat.cast_prod,
          mul_pow, ← Finset.prod_pow, ← div_mul_div_comm, Finset.prod_div_distrib]
      rw [Finset.prod_congr rfl hfac_j, Finset.prod_mul_distrib]
      congr 1
      have hfull_ji :
          (∏ p : Fin k × Fin k, ((c.2 p : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2)) =
          ∏ j : Fin k, ∏ i : Fin k, ((c.2 (i, j) : ℝ) / (Nat.totient (c.2 (i, j)) : ℝ) ^ 2) := by
        rw [Fintype.prod_prod_type (fun p : Fin k × Fin k => ((c.2 p : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2)),
          Finset.prod_comm]
      rw [hfull_ji,
        ← Finset.mul_prod_erase Finset.univ
          (fun j : Fin k => ∏ i : Fin k, ((c.2 (i, j) : ℝ) / (Nat.totient (c.2 (i, j)) : ℝ) ^ 2))
          (Finset.mem_univ m₀)]
      have hm0_one : (∏ i : Fin k, ((c.2 (i, m₀) : ℝ) / (Nat.totient (c.2 (i, m₀)) : ℝ) ^ 2)) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        have hi := Fintype.mem_piFinset.mp hc_s (i, m₀)
        rw [if_pos (Or.inr (Or.inr rfl)), Finset.mem_singleton] at hi
        rw [hi]; simp
      rw [hm0_one, one_mul]
    have htot2_u :
        (∏ i : Fin k, totientMinusTwo (c.1 i)) = ∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (c.1 i) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => totientMinusTwo (c.1 i)) (Finset.mem_univ m₀),
        hu_m0, totientMinusTwo_one, one_mul]
    have htot2_nn : 0 ≤ ∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (c.1 i) := by
      refine Finset.prod_nonneg fun i _ => ?_
      unfold totientMinusTwo
      exact Finset.prod_nonneg fun p hp =>
        sub_nonneg.mpr (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le)
    have hmu_s : |∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)| ≤ 1 := by
      rw [Finset.abs_prod]
      calc (∏ p : Fin k × Fin k, |((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)|)
          ≤ ∏ _p : Fin k × Fin k, (1 : ℝ) := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := c.2 p)
        _ = 1 := Finset.prod_const_one
    dsimp [F_s2]
    rw [htot2_u, abs_mul, abs_mul, abs_mul, abs_of_nonneg htot2_nn]
    have hpref_le :
        (∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (c.1 i)) *
          |∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)| ≤
        ∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (c.1 i) := by
      calc (∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (c.1 i)) * _
          ≤ (∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (c.1 i)) * 1 :=
            mul_le_mul_of_nonneg_left hmu_s htot2_nn
        _ = _ := mul_one _
    have hZ12 :
        |s2MarginalZ k L R W m₀ x g (s1LeftTuple c)| *
          |s2MarginalZ k L R W m₀ x g (s1RightTuple c)| ≤
        (2 * G ^ k *
            (∏ i ∈ Finset.univ.erase m₀, ((s1LeftTuple c i : ℝ) / (Nat.totient (s1LeftTuple c i) : ℝ) ^ 2)) *
            S_tot) *
          (2 * G ^ k *
            (∏ j ∈ Finset.univ.erase m₀, ((s1RightTuple c j : ℝ) / (Nat.totient (s1RightTuple c j) : ℝ) ^ 2)) *
            S_tot) :=
      mul_le_mul hZ1 hZ2 (abs_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hG_nn k))
          (Finset.prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) hStot_nn)
    have hcomb :
        (∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (c.1 i)) *
          ((2 * G ^ k *
              ((∏ i ∈ Finset.univ.erase m₀, ((c.1 i : ℝ) / (Nat.totient (c.1 i) : ℝ) ^ 2)) *
                (∏ p : Fin k × Fin k, ((c.2 p : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2))) *
              S_tot) *
            (2 * G ^ k *
              ((∏ j ∈ Finset.univ.erase m₀, ((c.1 j : ℝ) / (Nat.totient (c.1 j) : ℝ) ^ 2)) *
                (∏ p : Fin k × Fin k, ((c.2 p : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2))) *
              S_tot)) =
        4 * G ^ (2 * k) * S_tot ^ 2 *
          ((∏ i ∈ Finset.univ.erase m₀, ω₂ (c.1 i)) *
            (∏ p : Fin k × Fin k, ((c.2 p : ℝ) ^ 2 / (Nat.totient (c.2 p) : ℝ) ^ 4))) := by
      have hu_prod_id :
          (∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (c.1 i)) *
            (∏ i ∈ Finset.univ.erase m₀, ((c.1 i : ℝ) / (Nat.totient (c.1 i) : ℝ) ^ 2)) *
            (∏ j ∈ Finset.univ.erase m₀, ((c.1 j : ℝ) / (Nat.totient (c.1 j) : ℝ) ^ 2)) =
          ∏ i ∈ Finset.univ.erase m₀, ω₂ (c.1 i) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by dsimp [ω₂]; ring
      have hs_prod_id :
          (∏ p : Fin k × Fin k, ((c.2 p : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2)) *
            (∏ p : Fin k × Fin k, ((c.2 p : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2)) =
          ∏ p : Fin k × Fin k, ((c.2 p : ℝ) ^ 2 / (Nat.totient (c.2 p) : ℝ) ^ 4) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p _ => by ring
      have hG2k : G ^ k * G ^ k = G ^ (2 * k) := by rw [← pow_add, two_mul]
      calc (∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (c.1 i)) *
              ((2 * G ^ k *
                  ((∏ i ∈ Finset.univ.erase m₀, ((c.1 i : ℝ) / (Nat.totient (c.1 i) : ℝ) ^ 2)) *
                    (∏ p : Fin k × Fin k, ((c.2 p : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2))) * S_tot) *
                (2 * G ^ k *
                  ((∏ j ∈ Finset.univ.erase m₀, ((c.1 j : ℝ) / (Nat.totient (c.1 j) : ℝ) ^ 2)) *
                    (∏ p : Fin k × Fin k, ((c.2 p : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2))) * S_tot))
          = 4 * (G ^ k * G ^ k) * S_tot ^ 2 *
              (((∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (c.1 i)) *
                  (∏ i ∈ Finset.univ.erase m₀, ((c.1 i : ℝ) / (Nat.totient (c.1 i) : ℝ) ^ 2)) *
                  (∏ j ∈ Finset.univ.erase m₀, ((c.1 j : ℝ) / (Nat.totient (c.1 j) : ℝ) ^ 2))) *
                ((∏ p : Fin k × Fin k, ((c.2 p : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2)) *
                  (∏ p : Fin k × Fin k, ((c.2 p : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2)))) := by ring
        _ = _ := by rw [hG2k, hu_prod_id, hs_prod_id]
    rw [hPA1, hPA2] at hZ12
    calc ((∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (c.1 i)) *
            |∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)|) *
          |s2MarginalZ k L R W m₀ x g (s1LeftTuple c)| *
          |s2MarginalZ k L R W m₀ x g (s1RightTuple c)|
        = ((∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (c.1 i)) *
            |∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)|) *
          (|s2MarginalZ k L R W m₀ x g (s1LeftTuple c)| *
            |s2MarginalZ k L R W m₀ x g (s1RightTuple c)|) := by ring
      _ ≤ (∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (c.1 i)) * _ :=
          mul_le_mul hpref_le hZ12 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) htot2_nn
      _ = _ := hcomb
  let U_amb := Fintype.piFinset (fun i : Fin k => if i = m₀ then ({1} : Finset ℕ) else S_W)
  let S_box := Fintype.piFinset (fun p : Fin k × Fin k =>
    if p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀ then ({1} : Finset ℕ) else S_W)
  let Amb_off := U_amb ×ˢ (S_box.erase (fun _ => 1))
  have hsub_amb : C_off ⊆ Amb_off := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hc_cfg, hnot⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hc_cfg).1 with ⟨hu, hs⟩
    exact Finset.mem_product.mpr ⟨hu, Finset.mem_erase.mpr ⟨fun heq => hnot (fun p => congrFun heq p), hs⟩⟩
  have hu_amb_sum :
      (∑ u ∈ U_amb, (∏ i ∈ Finset.univ.erase m₀, ω₂ (u i))) ≤ (2 * S_tot) ^ (k - 1) := by
    have hpt_u : ∀ u ∈ U_amb,
        (∏ i ∈ Finset.univ.erase m₀, ω₂ (u i)) = ∏ i : Fin k, ω₂ (u i) := by
      intro u hu
      have hm := Fintype.mem_piFinset.mp hu m₀
      rw [if_pos rfl, Finset.mem_singleton] at hm
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ω₂ (u i)) (Finset.mem_univ m₀), hm]
      have hω1 : ω₂ 1 = 1 := by simp [ω₂, totientMinusTwo]
      rw [hω1, one_mul]
    rw [Finset.sum_congr rfl hpt_u,
      (Finset.prod_univ_sum (fun i : Fin k => if i = m₀ then ({1} : Finset ℕ) else S_W)
        (fun _ u => ω₂ u)).symm,
      ← Finset.mul_prod_erase Finset.univ
        (fun i : Fin k => ∑ u ∈ (if i = m₀ then ({1} : Finset ℕ) else S_W), ω₂ u)
        (Finset.mem_univ m₀)]
    have hm0_s : (∑ u ∈ (if (m₀ = m₀) then ({1} : Finset ℕ) else S_W), ω₂ u) = 1 := by
      simp [ω₂, totientMinusTwo]
    rw [hm0_s, one_mul]
    have her_le :
        (∏ i ∈ Finset.univ.erase m₀, (∑ u ∈ (if i = m₀ then ({1} : Finset ℕ) else S_W), ω₂ u)) ≤
        ∏ _i ∈ Finset.univ.erase m₀, (2 * S_tot) := by
      refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun u _ => hω₂_nn u) fun i hi => ?_
      rw [if_neg (Finset.mem_erase.mp hi).1]
      exact sum_sqfreeCoprimeFinset_totientMinusTwo_kernel_le hw hR hW_eq
    refine le_trans her_le (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ m₀),
      Finset.card_univ, Fintype.card_fin]
  have hs_tail_sum :
      (∑ s ∈ S_box.erase (fun _ => 1),
        (∏ p : Fin k × Fin k, ((s p : ℝ) ^ 2 / (Nat.totient (s p) : ℝ) ^ 4))) ≤
      4 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ) := by
    have hs1_mem : (fun _ : Fin k × Fin k => (1 : ℕ)) ∈ S_box := by
      refine Fintype.mem_piFinset.mpr fun p => ?_
      by_cases hp : p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀
      · rw [if_pos hp]; exact Finset.mem_singleton_self 1
      · rw [if_neg hp]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one, Nat.coprime_one_left W⟩
    have herase :
        (∑ s ∈ S_box.erase (fun _ => 1),
          (∏ p : Fin k × Fin k, ((s p : ℝ) ^ 2 / (Nat.totient (s p) : ℝ) ^ 4))) =
        (∑ s ∈ S_box,
          (∏ p : Fin k × Fin k, ((s p : ℝ) ^ 2 / (Nat.totient (s p) : ℝ) ^ 4))) - 1 := by
      have hadd := Finset.add_sum_erase S_box
        (fun s => ∏ p : Fin k × Fin k, ((s p : ℝ) ^ 2 / (Nat.totient (s p) : ℝ) ^ 4)) hs1_mem
      have h1_val : (∏ _p : Fin k × Fin k, ((1 : ℝ) ^ 2 / (Nat.totient 1 : ℝ) ^ 4)) = 1 := by simp
      linarith only [hadd, h1_val]
    rw [herase,
      (Finset.prod_univ_sum
        (fun p : Fin k × Fin k =>
          if p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀ then ({1} : Finset ℕ) else S_W)
        (fun _ u => ((u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 4))).symm]
    have hSW_4 : (∑ u ∈ S_W, ((u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 4)) ≤ 1 + 2 / Real.sqrt (w : ℝ) := by
      have h1_in : (1 : ℕ) ∈ S_W :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one, Nat.coprime_one_left W⟩
      rw [← Finset.add_sum_erase S_W _ h1_in]
      have her_eq : S_W.erase 1 = (Finset.Icc 2 R).filter (fun s => Squarefree s ∧ Nat.Coprime s W) := by
        ext e
        simp only [S_W, sqfreeCoprimeFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨hne, ⟨h1, h2⟩, hc⟩ => ⟨⟨by omega, h2⟩, hc⟩,
          fun ⟨⟨h2, hR'⟩, hc⟩ => ⟨by omega, ⟨by omega, hR'⟩, hc⟩⟩
      rw [her_eq, hW_eq]
      have ht := (sum_sqfree_coprime_sieve_tail_le (R := R) hw).2
      have h1v : (1 : ℝ) ^ 2 / (Nat.totient 1 : ℝ) ^ 4 = 1 := by simp
      linarith only [ht, h1v]
    have hprod_le_pow :
        (∏ p : Fin k × Fin k,
          (∑ u ∈ (if p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀ then ({1} : Finset ℕ) else S_W),
            ((u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 4))) ≤
        (1 + 2 / Real.sqrt (w : ℝ)) ^ (k * k) := by
      calc (∏ p : Fin k × Fin k, _)
          ≤ ∏ _p : Fin k × Fin k, (1 + 2 / Real.sqrt (w : ℝ)) := by
            refine Finset.prod_le_prod
              (fun _ _ => Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 4))
              fun p _ => ?_
            by_cases hp : p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀
            · rw [if_pos hp, Finset.sum_singleton]
              have hnn : (0 : ℝ) ≤ 2 / Real.sqrt (w : ℝ) :=
                div_nonneg (by norm_num) (Real.sqrt_nonneg _)
              simp only [Nat.totient_one, Nat.cast_one, one_pow, div_one]
              linarith only [hnn]
            · rw [if_neg hp]; exact hSW_4
        _ = (1 + 2 / Real.sqrt (w : ℝ)) ^ (k * k) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have ht_nn : (0 : ℝ) ≤ 2 / Real.sqrt (w : ℝ) :=
      div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hNt : ((k * k : ℕ) : ℝ) * (2 / Real.sqrt (w : ℝ)) ≤ 1 / 2 := by
      have hid : ((k * k : ℕ) : ℝ) * (2 / Real.sqrt (w : ℝ)) =
          2 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ) := by push_cast; ring
      rw [hid]; exact hkw
    have hbern := one_add_pow_sub_one_le_two_mul (k * k) (t := 2 / Real.sqrt (w : ℝ)) ht_nn hNt
    have hrhs_eq : 2 * ((k * k : ℕ) : ℝ) * (2 / Real.sqrt (w : ℝ)) =
        4 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ) := by push_cast; ring
    rw [hrhs_eq] at hbern
    exact le_trans (sub_le_sub_right hprod_le_pow 1) hbern
  have hamb_sum :
      (∑ c ∈ Amb_off,
        ((∏ i ∈ Finset.univ.erase m₀, ω₂ (c.1 i)) *
          (∏ p : Fin k × Fin k, ((c.2 p : ℝ) ^ 2 / (Nat.totient (c.2 p) : ℝ) ^ 4)))) ≤
      (2 * S_tot) ^ (k - 1) * (4 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) := by
    dsimp [Amb_off]
    rw [Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]
    exact mul_le_mul hu_amb_sum hs_tail_sum
      (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
        div_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 4))
      (pow_nonneg (mul_nonneg (by norm_num) hStot_nn) (k - 1))
  have hk_add : (k - 1) + 2 = k + 1 := by omega
  have hk_pow2 : 4 * 4 * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k + 3) := by
    have he : k + 3 = (k - 1) + 4 := by omega
    rw [he, pow_add]; ring
  have hStot_pow : S_tot ^ 2 * (2 * S_tot) ^ (k - 1) = (2 : ℝ) ^ (k - 1) * S_tot ^ (k + 1) := by
    rw [mul_pow, ← mul_assoc, mul_comm (S_tot ^ 2) ((2 : ℝ) ^ (k - 1)), mul_assoc, ← pow_add,
      Nat.add_comm 2 (k - 1), hk_add]
  calc |∑ c ∈ C_off, F_s2 c|
      ≤ ∑ c ∈ C_off, |F_s2 c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ C_off,
          (4 * G ^ (2 * k) * S_tot ^ 2 *
            ((∏ i ∈ Finset.univ.erase m₀, ω₂ (c.1 i)) *
              (∏ p : Fin k × Fin k, ((c.2 p : ℝ) ^ 2 / (Nat.totient (c.2 p) : ℝ) ^ 4)))) :=
        Finset.sum_le_sum hpt_off
    _ ≤ ∑ c ∈ Amb_off,
          (4 * G ^ (2 * k) * S_tot ^ 2 *
            ((∏ i ∈ Finset.univ.erase m₀, ω₂ (c.1 i)) *
              (∏ p : Fin k × Fin k, ((c.2 p : ℝ) ^ 2 / (Nat.totient (c.2 p) : ℝ) ^ 4)))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_amb fun c _ _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hG_nn _)) (sq_nonneg _))
            (mul_nonneg (Finset.prod_nonneg fun _ _ => hω₂_nn _)
              (Finset.prod_nonneg fun _ _ => div_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 4)))
    _ = 4 * G ^ (2 * k) * S_tot ^ 2 *
          (∑ c ∈ Amb_off,
            ((∏ i ∈ Finset.univ.erase m₀, ω₂ (c.1 i)) *
              (∏ p : Fin k × Fin k, ((c.2 p : ℝ) ^ 2 / (Nat.totient (c.2 p) : ℝ) ^ 4)))) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * G ^ (2 * k) * S_tot ^ 2 *
          ((2 * S_tot) ^ (k - 1) * (4 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ))) :=
        mul_le_mul_of_nonneg_left hamb_sum
          (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hG_nn _)) (sq_nonneg _))
    _ = ((4 * 4 * (2 : ℝ) ^ (k - 1) * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) *
          G ^ (2 * k) * S_tot ^ (k + 1) := by
        calc 4 * G ^ (2 * k) * S_tot ^ 2 *
              ((2 * S_tot) ^ (k - 1) * (4 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)))
            = 4 * G ^ (2 * k) * (S_tot ^ 2 * (2 * S_tot) ^ (k - 1)) *
                (4 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) := by ring
          _ = 4 * G ^ (2 * k) * ((2 : ℝ) ^ (k - 1) * S_tot ^ (k + 1)) *
                (4 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) := by rw [hStot_pow]
          _ = _ := by ring
    _ = ((2 ^ (k + 3) * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1) := by
        rw [hk_pow2]

/-- Step 1 of `S₂` simplex lower bound: replacing `s2CellSliceSum` by `s2CellSliceFull` loses at most
`(4 * k^2 / √w) * G^(2 * k) * S_tot^(k + 1)`. -/
lemma s2CellSliceFull_to_sum_drop {k L R w W : ℕ} {T : ℝ}
    {x : Fin (L + 1) → ℝ} {g : Fin L → ℝ} (m₀ : Fin k)
    (hR : 1 ≤ R) (hw : 7 ≤ w)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p)
    (hx : IsSimplexPartition L T x) (hg_nn : ∀ j : Fin L, 0 ≤ g j) :
    let U_cop := (Fintype.piFinset (fun i : Fin k =>
      if i = m₀ then ({1} : Finset ℕ) else sqfreeCoprimeFinset R W)).filter
        (fun u => ∀ i j : Fin k, i ≠ j → Nat.Coprime (u i) (u j))
    (∑ u ∈ U_cop,
      (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
        (s2CellSliceFull k L R W m₀ x g u) ^ 2) -
    ((4 * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) *
      (∑ j : Fin L, g j) ^ (2 * k) * (sqfreeCoprimeTotientSum W (R : ℝ)) ^ (k + 1) ≤
    ∑ u ∈ U_cop,
      (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
        (s2CellSliceSum k L R W m₀ x g u) ^ 2 := by
  let S_W := sqfreeCoprimeFinset R W
  let G := ∑ j : Fin L, g j
  let S_tot := sqfreeCoprimeTotientSum W (R : ℝ)
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun j _ => hg_nn j
  have hSW_sum : (∑ v ∈ S_W, (1 / (Nat.totient v : ℝ))) = S_tot :=
    sum_sqfreeCoprimeFinset_eq_totientSum R W
  have hStot_nn : 0 ≤ S_tot := by
    rw [← hSW_sum]; exact Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)
  let U_amb := Fintype.piFinset (fun i : Fin k => if i = m₀ then ({1} : Finset ℕ) else S_W)
  let U_cop := U_amb.filter (fun u => ∀ i j : Fin k, i ≠ j → Nat.Coprime (u i) (u j))
  let V_drop : (Fin k → ℕ) → ℝ := fun u =>
    s2CellSliceFull k L R W m₀ x g u - s2CellSliceSum k L R W m₀ x g u
  have hpt_sq : ∀ u ∈ U_cop,
      (s2CellSliceFull k L R W m₀ x g u) ^ 2 - 2 * (G ^ k * S_tot) * V_drop u ≤
        (s2CellSliceSum k L R W m₀ x g u) ^ 2 := by
    intro u _
    rcases s2CellSlice_bounds m₀ hR hx hg_nn u with ⟨_, hle_full, hfull_le⟩
    have hdrop_nn : 0 ≤ V_drop u := sub_nonneg.mpr hle_full
    have hexp : (s2CellSliceSum k L R W m₀ x g u) ^ 2 =
        (s2CellSliceFull k L R W m₀ x g u) ^ 2 -
          2 * s2CellSliceFull k L R W m₀ x g u * V_drop u + (V_drop u) ^ 2 := by
      dsimp [V_drop]; ring
    have hmul_le :
        2 * s2CellSliceFull k L R W m₀ x g u * V_drop u ≤ 2 * (G ^ k * S_tot) * V_drop u :=
      mul_le_mul_of_nonneg_right (by linarith only [hfull_le]) hdrop_nn
    have hsq_nn := sq_nonneg (V_drop u)
    linarith only [hexp, hmul_le, hsq_nn]
  have hdrop_le_v : ∀ u : Fin k → ℕ,
      V_drop u ≤
        G ^ k *
          (∑ v ∈ S_W.filter (fun v => ¬ ∀ i : Fin k, i ≠ m₀ → Nat.Coprime v (u i)),
            (1 / (Nat.totient v : ℝ))) := by
    intro u
    dsimp [V_drop]
    unfold s2CellSliceFull s2CellSliceSum
    let f_v : ℕ → ℝ := fun v =>
      (∑ a : Fin k → Fin L,
        if (∑ i : Fin k, x (a i).succ) ≤ 1 ∧
            (∀ i : Fin k, inSimplexLogBin R x (a i) (if i = m₀ then v else u i)) then
          ∏ i : Fin k, g (a i)
        else 0) / (Nat.totient v : ℝ)
    have hsplit_v := Finset.sum_filter_add_sum_filter_not S_W
      (fun v => ∀ i : Fin k, i ≠ m₀ → Nat.Coprime v (u i)) f_v
    have hrem_eq :
        (∑ v ∈ S_W, f_v v) -
          (∑ v ∈ S_W.filter (fun v => ∀ i : Fin k, i ≠ m₀ → Nat.Coprime v (u i)), f_v v) =
        ∑ v ∈ S_W.filter (fun v => ¬ ∀ i : Fin k, i ≠ m₀ → Nat.Coprime v (u i)), f_v v :=
      sub_eq_of_eq_add' hsplit_v.symm
    change (∑ v ∈ S_W, f_v v) -
      (∑ v ∈ S_W.filter (fun v => ∀ i : Fin k, i ≠ m₀ → Nat.Coprime v (u i)), f_v v) ≤ _
    rw [hrem_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    dsimp [f_v]
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_right ?_ (one_div_nonneg.mpr (Nat.cast_nonneg _))
    have hdisj := (inSimplexLogBin_properties hR hx).2.1
    by_cases hex : ∃ a₀ : Fin k → Fin L,
        ∀ i : Fin k, inSimplexLogBin R x (a₀ i) (if i = m₀ then v else u i)
    · obtain ⟨a₀, ha₀⟩ := hex
      rw [Finset.sum_eq_single a₀]
      · split_ifs
        · calc (∏ i : Fin k, g (a₀ i))
              ≤ ∏ _i : Fin k, G := Finset.prod_le_prod (fun i _ => hg_nn (a₀ i)) fun i _ =>
                  Finset.single_le_sum (fun m _ => hg_nn m) (Finset.mem_univ (a₀ i))
            _ = G ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        · exact pow_nonneg hG_nn k
      · intro a _ ha_ne
        rw [if_neg (fun h => ha_ne (funext fun i => hdisj (a i) (a₀ i) _ (h.2 i) (ha₀ i)))]
      · intro hnot; exact absurd (Finset.mem_univ a₀) hnot
    · rw [Finset.sum_eq_zero fun a _ => if_neg (fun h => hex ⟨a, h.2⟩)]
      exact pow_nonneg hG_nn k
  let W_non := (Fintype.piFinset (fun _ : Fin k => S_W)).filter
    (fun w => ¬ ∀ i j : Fin k, i ≠ j → Nat.Coprime (w i) (w j))
  have hW_non_le :
      (∑ w ∈ W_non, ∏ i : Fin k, (1 / (Nat.totient (w i) : ℝ))) ≤
        ((2 * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * S_tot ^ k := by
    have hd := piFinset_nonCoprime_drop_le (ι := Fin k) (R := R) (W := W) hw hW_eq
      (fun _ => S_W) (fun _ => Finset.Subset.refl _)
      W_non (fun w hw_m => Finset.mem_filter.mp hw_m)
      (fun _ e => 1 / (Nat.totient e : ℝ))
      (fun _ _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
      (fun _ e he => by
        have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
        have ht_pos : (0 : ℝ) < (Nat.totient e : ℝ) :=
          Nat.cast_pos.mpr (Nat.totient_pos.mpr he1)
        have ht_le : (Nat.totient e : ℝ) ≤ (e : ℝ) := by exact_mod_cast Nat.totient_le e
        calc 1 / (Nat.totient e : ℝ) = (Nat.totient e : ℝ) / (Nat.totient e : ℝ) ^ 2 := by
              have hne := ne_of_gt ht_pos; field_simp
          _ ≤ (e : ℝ) / (Nat.totient e : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right ht_le (sq_nonneg _))
      (fun _ a _ b _ hcop => by
        dsimp only; rw [Nat.totient_mul hcop, Nat.cast_mul]; exact le_of_eq (by ring))
    dsimp only at hd
    rw [Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hSW_sum] at hd
    refine le_trans hd (le_of_eq ?_)
    ring
  have hsum_drop :
      (∑ u ∈ U_cop,
        (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) * V_drop u) ≤
      ((2 * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ k * S_tot ^ k := by
    have h1 :
        (∑ u ∈ U_cop,
          (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) * V_drop u) ≤
        G ^ k *
          (∑ u ∈ U_amb,
            ∑ v ∈ S_W.filter (fun v => ¬ ∀ i : Fin k, i ≠ m₀ → Nat.Coprime v (u i)),
              ((∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
                (1 / (Nat.totient v : ℝ)))) := by
      calc (∑ u ∈ U_cop, _)
          ≤ ∑ u ∈ U_cop,
              ((∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
                (G ^ k * (∑ v ∈ S_W.filter (fun v => ¬ ∀ i : Fin k, i ≠ m₀ → Nat.Coprime v (u i)),
                  (1 / (Nat.totient v : ℝ))))) :=
            Finset.sum_le_sum fun u _ =>
              mul_le_mul_of_nonneg_left (hdrop_le_v u)
                (Finset.prod_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
        _ ≤ ∑ u ∈ U_amb,
              ((∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
                (G ^ k * (∑ v ∈ S_W.filter (fun v => ¬ ∀ i : Fin k, i ≠ m₀ → Nat.Coprime v (u i)),
                  (1 / (Nat.totient v : ℝ))))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              mul_nonneg (Finset.prod_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
                (mul_nonneg (pow_nonneg hG_nn k)
                  (Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)))
        _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← mul_assoc, mul_comm _ (G ^ k), mul_assoc, Finset.mul_sum]
    let Sig := U_amb.sigma (fun u => S_W.filter (fun v => ¬ ∀ i : Fin k, i ≠ m₀ → Nat.Coprime v (u i)))
    let Φ : (Σ _ : Fin k → ℕ, ℕ) → (Fin k → ℕ) := fun x i => if i = m₀ then x.2 else x.1 i
    have hmaps_Φ : ∀ x ∈ Sig, Φ x ∈ W_non := by
      intro x hxS
      rcases Finset.mem_sigma.mp hxS with ⟨hu_amb, hv_f⟩
      rcases Finset.mem_filter.mp hv_f with ⟨hv_SW, hnot_cp⟩
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, fun hall => hnot_cp fun i hi => ?_⟩
      · dsimp [Φ]; by_cases hi : i = m₀
        · rw [if_pos hi]; exact hv_SW
        · rw [if_neg hi]
          have hui := Fintype.mem_piFinset.mp hu_amb i
          rwa [if_neg hi] at hui
      · have hc := hall m₀ i (Ne.symm hi)
        dsimp [Φ] at hc
        rwa [if_pos rfl, if_neg hi] at hc
    have hinj_Φ : ∀ x₁ ∈ Sig, ∀ x₂ ∈ Sig, Φ x₁ = Φ x₂ → x₁ = x₂ := by
      intro x₁ hx₁ x₂ hx₂ hΦ
      have hm1 := Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hx₁).1 m₀
      have hm2 := Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hx₂).1 m₀
      rw [if_pos rfl, Finset.mem_singleton] at hm1 hm2
      have hv_eq : x₁.2 = x₂.2 := by
        have h0 := congrFun hΦ m₀; dsimp [Φ] at h0; rwa [if_pos rfl, if_pos rfl] at h0
      have hu_eq : x₁.1 = x₂.1 := by
        funext i
        by_cases hi : i = m₀
        · rw [hi, hm1, hm2]
        · have hi' := congrFun hΦ i; dsimp [Φ] at hi'; rwa [if_neg hi, if_neg hi] at hi'
      cases x₁; cases x₂; dsimp at hu_eq hv_eq; subst hu_eq; subst hv_eq; rfl
    have hsig_le :
        (∑ u ∈ U_amb,
          ∑ v ∈ S_W.filter (fun v => ¬ ∀ i : Fin k, i ≠ m₀ → Nat.Coprime v (u i)),
            ((∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
              (1 / (Nat.totient v : ℝ)))) ≤
        ∑ w ∈ W_non, ∏ i : Fin k, (1 / (Nat.totient (w i) : ℝ)) := by
      have hsig_eq := (Finset.sum_sigma U_amb
        (fun u => S_W.filter (fun v => ¬ ∀ i : Fin k, i ≠ m₀ → Nat.Coprime v (u i)))
        (fun x : Σ _ : Fin k → ℕ, ℕ =>
          (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (x.1 i) : ℝ))) *
            (1 / (Nat.totient x.2 : ℝ)))).symm
      rw [hsig_eq]
      have hpt_Φ : ∀ x ∈ Sig,
          (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (x.1 i) : ℝ))) *
            (1 / (Nat.totient x.2 : ℝ)) =
          ∏ i : Fin k, (1 / (Nat.totient (Φ x i) : ℝ)) := by
        intro x _
        rw [← Finset.mul_prod_erase Finset.univ (fun i => 1 / (Nat.totient (Φ x i) : ℝ))
          (Finset.mem_univ m₀)]
        have h0 : 1 / (Nat.totient (Φ x m₀) : ℝ) = 1 / (Nat.totient x.2 : ℝ) := by
          dsimp [Φ]; rw [if_pos rfl]
        have her : (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (Φ x i) : ℝ))) =
            ∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (x.1 i) : ℝ)) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          dsimp [Φ]; rw [if_neg (Finset.mem_erase.mp hi).1]
        rw [h0, her, mul_comm]
      rw [Finset.sum_congr rfl hpt_Φ, ← Finset.sum_fiberwise_of_maps_to hmaps_Φ]
      refine Finset.sum_le_sum fun w _ => ?_
      have hcongr :
          (∑ x ∈ Sig.filter (fun x => Φ x = w), ∏ i : Fin k, (1 / (Nat.totient (Φ x i) : ℝ))) =
          ((Sig.filter (fun x => Φ x = w)).card : ℝ) * (∏ i : Fin k, (1 / (Nat.totient (w i) : ℝ))) := by
        have h1 : ∀ x ∈ Sig.filter (fun x => Φ x = w),
            (∏ i : Fin k, (1 / (Nat.totient (Φ x i) : ℝ))) =
            ∏ i : Fin k, (1 / (Nat.totient (w i) : ℝ)) := by
          intro x hxf; rw [(Finset.mem_filter.mp hxf).2]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      have hle1 : (Sig.filter (fun x => Φ x = w)).card ≤ 1 :=
        Finset.card_le_one.mpr fun x₁ h1 x₂ h2 =>
          hinj_Φ x₁ (Finset.mem_filter.mp h1).1 x₂ (Finset.mem_filter.mp h2).1
            ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
      calc ((Sig.filter (fun x => Φ x = w)).card : ℝ) * _
          ≤ 1 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hle1)
              (Finset.prod_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
        _ = _ := one_mul _
    calc (∑ u ∈ U_cop, (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) * V_drop u)
        ≤ G ^ k * (∑ w ∈ W_non, ∏ i : Fin k, (1 / (Nat.totient (w i) : ℝ))) :=
          le_trans h1 (mul_le_mul_of_nonneg_left hsig_le (pow_nonneg hG_nn k))
      _ ≤ G ^ k * (((2 * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * S_tot ^ k) :=
          mul_le_mul_of_nonneg_left hW_non_le (pow_nonneg hG_nn k)
      _ = ((2 * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ k * S_tot ^ k := by ring
  have hsum_step :
      (∑ u ∈ U_cop,
        ((∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
          (s2CellSliceFull k L R W m₀ x g u) ^ 2 -
         2 * (G ^ k * S_tot) *
          ((∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) * V_drop u))) ≤
      ∑ u ∈ U_cop,
        (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
          (s2CellSliceSum k L R W m₀ x g u) ^ 2 := by
    refine Finset.sum_le_sum fun u hu => ?_
    have h1 := mul_le_mul_of_nonneg_left (hpt_sq u hu)
      (Finset.prod_nonneg (s := Finset.univ.erase m₀)
        fun i _ => one_div_nonneg.mpr (Nat.cast_nonneg (Nat.totient (u i))))
    have hid : (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
        ((s2CellSliceFull k L R W m₀ x g u) ^ 2 - 2 * (G ^ k * S_tot) * V_drop u) =
      (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
        (s2CellSliceFull k L R W m₀ x g u) ^ 2 -
        2 * (G ^ k * S_tot) *
          ((∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) * V_drop u) := by ring
    linarith only [h1, hid]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_step
  have herr_mul :
      2 * (G ^ k * S_tot) *
        (∑ u ∈ U_cop, (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) * V_drop u) ≤
      ((4 * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1) := by
    calc 2 * (G ^ k * S_tot) * _
        ≤ 2 * (G ^ k * S_tot) * (((2 * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ k * S_tot ^ k) :=
          mul_le_mul_of_nonneg_left hsum_drop
            (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hG_nn k) hStot_nn))
      _ = ((4 * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * (G ^ k * G ^ k) * (S_tot ^ k * S_tot) := by ring
      _ = ((4 * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1) := by
          rw [← pow_add, ← two_mul, ← pow_succ]
  linarith only [hsum_step, herr_mul]

/-- Step 2 of `S₂` simplex lower bound: dropping pairwise coprimality on `u` loses at most
`(2 * k^2 / √w) * G^(2 * k) * S_tot^(k + 1)`. -/
lemma s2CellSliceFull_coprime_drop {k L R w W : ℕ} {T : ℝ}
    {x : Fin (L + 1) → ℝ} {g : Fin L → ℝ} (m₀ : Fin k)
    (hk : 1 ≤ k) (hR : 1 ≤ R) (hw : 7 ≤ w)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p)
    (hx : IsSimplexPartition L T x) (hg_nn : ∀ j : Fin L, 0 ≤ g j) :
    let U_amb := Fintype.piFinset (fun i : Fin k =>
      if i = m₀ then ({1} : Finset ℕ) else sqfreeCoprimeFinset R W)
    let U_cop := U_amb.filter (fun u => ∀ i j : Fin k, i ≠ j → Nat.Coprime (u i) (u j))
    (∑ u ∈ U_amb,
      (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
        (s2CellSliceFull k L R W m₀ x g u) ^ 2) -
    ((2 * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) *
      (∑ j : Fin L, g j) ^ (2 * k) * (sqfreeCoprimeTotientSum W (R : ℝ)) ^ (k + 1) ≤
    ∑ u ∈ U_cop,
      (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
        (s2CellSliceFull k L R W m₀ x g u) ^ 2 := by
  let S_W := sqfreeCoprimeFinset R W
  let G := ∑ j : Fin L, g j
  let S_tot := sqfreeCoprimeTotientSum W (R : ℝ)
  have hSW_sum : (∑ v ∈ S_W, (1 / (Nat.totient v : ℝ))) = S_tot :=
    sum_sqfreeCoprimeFinset_eq_totientSum R W
  have hStot_nn : 0 ≤ S_tot := by
    rw [← hSW_sum]; exact Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)
  let U_amb := Fintype.piFinset (fun i : Fin k => if i = m₀ then ({1} : Finset ℕ) else S_W)
  let U_cop := U_amb.filter (fun u => ∀ i j : Fin k, i ≠ j → Nat.Coprime (u i) (u j))
  let U_non := U_amb.filter (fun u => ¬ ∀ i j : Fin k, i ≠ j → Nat.Coprime (u i) (u j))
  have hsplit_u := Finset.sum_filter_add_sum_filter_not U_amb
    (fun u => ∀ i j : Fin k, i ≠ j → Nat.Coprime (u i) (u j))
    (fun u => (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
      (s2CellSliceFull k L R W m₀ x g u) ^ 2)
  let Compl := {i : Fin k // i ≠ m₀}
  let res : (Fin k → ℕ) → (Compl → ℕ) := fun u r => u r.1
  let W_sub := U_non.image res
  have hcard_c : Fintype.card Compl = k - 1 := by
    have hequiv : Compl ≃ {i : Fin k // i ∈ Finset.univ.erase m₀} :=
      Equiv.subtypeEquivRight (fun i => by simp [Finset.mem_erase])
    rw [Fintype.card_congr hequiv, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_univ, Fintype.card_fin]
  have hW_sub_mem : ∀ u_c ∈ W_sub,
      u_c ∈ Fintype.piFinset (fun _ : Compl => S_W) ∧
      ¬ ∀ r₁ r₂ : Compl, r₁ ≠ r₂ → Nat.Coprime (u_c r₁) (u_c r₂) := by
    intro u_c huc
    rcases Finset.mem_image.mp huc with ⟨u, hu_non, rfl⟩
    rcases Finset.mem_filter.mp hu_non with ⟨hu_amb, hnot_pair⟩
    have hm := Fintype.mem_piFinset.mp hu_amb m₀
    rw [if_pos rfl, Finset.mem_singleton] at hm
    refine ⟨Fintype.mem_piFinset.mpr fun r => ?_, fun hall => hnot_pair fun i j hij => ?_⟩
    · have hr := Fintype.mem_piFinset.mp hu_amb r.1
      rwa [if_neg r.2] at hr
    · by_cases him : i = m₀
      · rw [him, hm]; exact Nat.coprime_one_left _
      · by_cases hjm : j = m₀
        · rw [hjm, hm]; exact Nat.coprime_one_right _
        · exact hall ⟨i, him⟩ ⟨j, hjm⟩ (fun h => hij (congrArg Subtype.val h))
  have hd_sub := piFinset_nonCoprime_drop_le (ι := Compl) (R := R) (W := W) hw hW_eq
    (fun _ => S_W) (fun _ => Finset.Subset.refl _)
    W_sub hW_sub_mem
    (fun _ e => 1 / (Nat.totient e : ℝ))
    (fun _ _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
    (fun _ e he => by
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
      have ht_pos : (0 : ℝ) < (Nat.totient e : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr he1)
      have ht_le : (Nat.totient e : ℝ) ≤ (e : ℝ) := by exact_mod_cast Nat.totient_le e
      calc 1 / (Nat.totient e : ℝ) = (Nat.totient e : ℝ) / (Nat.totient e : ℝ) ^ 2 := by
            have hne := ne_of_gt ht_pos; field_simp
        _ ≤ (e : ℝ) / (Nat.totient e : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right ht_le (sq_nonneg _))
    (fun _ a _ b _ hcop => by
      dsimp only; rw [Nat.totient_mul hcop, Nat.cast_mul]; exact le_of_eq (by ring))
  dsimp only at hd_sub
  rw [hcard_c, Finset.prod_const, Finset.card_univ, hcard_c, hSW_sum] at hd_sub
  have hres_inj : ∀ u₁ ∈ U_non, ∀ u₂ ∈ U_non, res u₁ = res u₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ hreq
    have hm1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu₁).1 m₀
    have hm2 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu₂).1 m₀
    rw [if_pos rfl, Finset.mem_singleton] at hm1 hm2
    funext i
    by_cases hi : i = m₀
    · rw [hi, hm1, hm2]
    · exact congrFun hreq ⟨i, hi⟩
  have hprod_res : ∀ u : Fin k → ℕ,
      (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) =
        ∏ r : Compl, (1 / (Nat.totient (res u r) : ℝ)) := by
    intro u
    refine Finset.prod_bij (fun i hi => (⟨i, (Finset.mem_erase.mp hi).1⟩ : Compl))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
      (fun _ _ => rfl)
  have hsum_img :
      (∑ u ∈ U_non, ∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) =
      ∑ u_c ∈ W_sub, ∏ r : Compl, (1 / (Nat.totient (u_c r) : ℝ)) := by
    dsimp [W_sub]
    rw [Finset.sum_image hres_inj]
    exact Finset.sum_congr rfl fun u _ => hprod_res u
  have hkm1_sq : ((k - 1 : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le k 1) 2
  have hk_add : (k - 1) + 2 = k + 1 := by omega
  have hUnon_le :
      (∑ u ∈ U_non,
        (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
          (s2CellSliceFull k L R W m₀ x g u) ^ 2) ≤
      ((2 * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1) := by
    calc (∑ u ∈ U_non,
            (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
              (s2CellSliceFull k L R W m₀ x g u) ^ 2)
        ≤ ∑ u ∈ U_non,
            ((G ^ k * S_tot) ^ 2 *
              (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ)))) := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [mul_comm]
          rcases s2CellSlice_bounds m₀ hR hx hg_nn u with ⟨h1, h2, h3⟩
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_trans h1 h2) h3 2)
            (Finset.prod_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
      _ = (G ^ k * S_tot) ^ 2 * (∑ u_c ∈ W_sub, ∏ r : Compl, (1 / (Nat.totient (u_c r) : ℝ))) := by
          rw [← Finset.mul_sum, hsum_img]
      _ ≤ (G ^ k * S_tot) ^ 2 *
            ((((k - 1 : ℕ) : ℝ) ^ 2 * (2 / Real.sqrt (w : ℝ))) * S_tot ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left hd_sub (sq_nonneg _)
      _ ≤ (G ^ k * S_tot) ^ 2 * (((k : ℝ) ^ 2 * (2 / Real.sqrt (w : ℝ))) * S_tot ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hkm1_sq (div_nonneg (by norm_num) (Real.sqrt_nonneg _)))
              (pow_nonneg hStot_nn _))
            (sq_nonneg _)
      _ = ((2 * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1) := by
          calc (G ^ k * S_tot) ^ 2 * (((k : ℝ) ^ 2 * (2 / Real.sqrt (w : ℝ))) * S_tot ^ (k - 1))
              = ((2 * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * (G ^ k * G ^ k) *
                  (S_tot ^ (k - 1) * S_tot ^ 2) := by ring
            _ = _ := by rw [← pow_add, ← two_mul, ← pow_add, hk_add]
  dsimp only
  linarith only [hsplit_u, hUnon_le]

/-- Step 3 of `S₂` simplex lower bound: the unconstrained `U_amb` sum dominates
`(1 - ((k + 1 : ℕ) : ℝ) * δ) * M_log^(k + 1) * maynardBoxIntegralJCoord k L x g m₀`. -/
lemma s2CellSliceFull_simplex_box_lower_bound {k L R W : ℕ} {T δ : ℝ}
    {x : Fin (L + 1) → ℝ} {g : Fin L → ℝ} (m₀ : Fin k)
    (hk : 1 ≤ k) (hL : 1 ≤ L) (hR : 1 ≤ R) (hW_pos : 1 ≤ W)
    (hx : IsSimplexPartition L T x) (hg_nn : ∀ j : Fin L, 0 ≤ g j)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hδ_bin :
      2 * totientAsymptoticConst W ≤
        δ * (((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) * simplexMinBinWidth hL x) :
    (1 - ((k + 1 : ℕ) : ℝ) * δ) *
        (((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) ^ (k + 1) *
        maynardBoxIntegralJCoord k L x g m₀ ≤
    ∑ u ∈ Fintype.piFinset (fun i : Fin k =>
        if i = m₀ then ({1} : Finset ℕ) else sqfreeCoprimeFinset R W),
      (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
        (s2CellSliceFull k L R W m₀ x g u) ^ 2 := by
  let S_W := sqfreeCoprimeFinset R W
  let M_log := ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ)
  have hM_nn : 0 ≤ M_log :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_nonneg (by exact_mod_cast hR))
  let U_amb := Fintype.piFinset (fun i : Fin k => if i = m₀ then ({1} : Finset ℕ) else S_W)
  let Compl := {i : Fin k // i ≠ m₀}
  have hcard_c : Fintype.card Compl = k - 1 := by
    have hequiv : Compl ≃ {i : Fin k // i ∈ Finset.univ.erase m₀} :=
      Equiv.subtypeEquivRight (fun i => by simp [Finset.mem_erase])
    rw [Fintype.card_congr hequiv, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_univ, Fintype.card_fin]
  have hdisj := (inSimplexLogBin_properties hR hx).2.1
  have hbin_sub_SW : ∀ j : Fin L, simplexLogBinFinset R W x j ⊆ S_W := fun j e he => by
    rcases Finset.mem_filter.mp he with ⟨he_icc, hcp, hbin⟩
    exact Finset.mem_filter.mpr ⟨he_icc, hbin.1, hcp⟩
  have hbin_iff : ∀ (j : Fin L) (e : ℕ), e ∈ S_W →
      (inSimplexLogBin R x j e ↔ e ∈ simplexLogBinFinset R W x j) := fun j e he => by
    simp only [simplexLogBinFinset, Finset.mem_filter]
    exact ⟨fun hb => ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.2, hb⟩,
      fun h => h.2.2⟩
  let CellBox : (Compl → Fin L) → Finset (Fin k → ℕ) := fun b =>
    Fintype.piFinset (fun i : Fin k =>
      if h : i = m₀ then ({1} : Finset ℕ) else simplexLogBinFinset R W x (b ⟨i, h⟩))
  have hCell_sub : ∀ b : Compl → Fin L, CellBox b ⊆ U_amb := by
    intro b u hu
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have hi := Fintype.mem_piFinset.mp hu i
    by_cases him : i = m₀
    · rw [dif_pos him] at hi; rw [if_pos him]; exact hi
    · rw [dif_neg him] at hi; rw [if_neg him]; exact hbin_sub_SW _ hi
  have hCell_disj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Compl → Fin L))) CellBox := by
    intro b₁ _ b₂ _ hb_ne
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => hb_ne (funext fun r => ?_)
    have h1 := Fintype.mem_piFinset.mp hu1 r.1
    have h2 := Fintype.mem_piFinset.mp hu2 r.1
    rw [dif_neg r.2] at h1 h2
    exact hdisj (b₁ r) (b₂ r) (u r.1) (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  let InnerDisc : (Compl → Fin L) → ℝ := fun b =>
    ∑ a₀ : Fin L,
      if x a₀.succ + (∑ r : Compl, x (b r).succ) ≤ 1 then
        (∑ v ∈ simplexLogBinFinset R W x a₀, (1 / (Nat.totient v : ℝ))) *
          (g a₀ * ∏ r : Compl, g (b r))
      else 0
  have hfull_on_cell : ∀ (b : Compl → Fin L), ∀ u ∈ CellBox b,
      s2CellSliceFull k L R W m₀ x g u = InnerDisc b := by
    intro b u hu
    have hu_bin : ∀ r : Compl, inSimplexLogBin R x (b r) (u r.1) := by
      intro r
      have hr := Fintype.mem_piFinset.mp hu r.1
      rw [dif_neg r.2] at hr
      exact (Finset.mem_filter.mp hr).2.2
    unfold s2CellSliceFull
    dsimp [InnerDisc]
    have hpt_v : ∀ v ∈ S_W,
        (∑ a : Fin k → Fin L,
          if (∑ i : Fin k, x (a i).succ) ≤ 1 ∧
              (∀ i : Fin k, inSimplexLogBin R x (a i) (if i = m₀ then v else u i)) then
            ∏ i : Fin k, g (a i)
          else 0) / (Nat.totient v : ℝ) =
        ∑ a₀ : Fin L,
          if x a₀.succ + (∑ r : Compl, x (b r).succ) ≤ 1 ∧
              v ∈ simplexLogBinFinset R W x a₀ then
            (1 / (Nat.totient v : ℝ)) * (g a₀ * ∏ r : Compl, g (b r))
          else 0 := by
      intro v hv
      rw [Finset.sum_div]
      let mkA : Fin L → (Fin k → Fin L) := fun a₀ i => if h : i = m₀ then a₀ else b ⟨i, h⟩
      have hmkA_inj : Set.InjOn mkA (↑(Finset.univ : Finset (Fin L)) : Set (Fin L)) := by
        intro a₁ _ a₂ _ h
        have hm := congrFun h m₀; dsimp [mkA] at hm; rwa [dif_pos rfl, dif_pos rfl] at hm
      have hsum_x : ∀ a₀ : Fin L,
          (∑ i : Fin k, x (mkA a₀ i).succ) = x a₀.succ + (∑ r : Compl, x (b r).succ) := by
        intro a₀
        rw [← Finset.add_sum_erase Finset.univ (fun i => x (mkA a₀ i).succ) (Finset.mem_univ m₀)]
        have h0 : x (mkA a₀ m₀).succ = x a₀.succ := by dsimp [mkA]; rw [dif_pos rfl]
        have her : (∑ i ∈ Finset.univ.erase m₀, x (mkA a₀ i).succ) = ∑ r : Compl, x (b r).succ := by
          refine Finset.sum_bij (fun i hi => (⟨i, (Finset.mem_erase.mp hi).1⟩ : Compl))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
            (fun i hi => by dsimp [mkA]; rw [dif_neg (Finset.mem_erase.mp hi).1])
        rw [h0, her]
      have hprod_g : ∀ a₀ : Fin L,
          (∏ i : Fin k, g (mkA a₀ i)) = g a₀ * ∏ r : Compl, g (b r) := by
        intro a₀
        rw [← Finset.mul_prod_erase Finset.univ (fun i => g (mkA a₀ i)) (Finset.mem_univ m₀)]
        have h0 : g (mkA a₀ m₀) = g a₀ := by dsimp [mkA]; rw [dif_pos rfl]
        have her : (∏ i ∈ Finset.univ.erase m₀, g (mkA a₀ i)) = ∏ r : Compl, g (b r) := by
          refine Finset.prod_bij (fun i hi => (⟨i, (Finset.mem_erase.mp hi).1⟩ : Compl))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
            (fun i hi => by dsimp [mkA]; rw [dif_neg (Finset.mem_erase.mp hi).1])
        rw [h0, her]
      calc (∑ a : Fin k → Fin L,
              (if (∑ i : Fin k, x (a i).succ) ≤ 1 ∧
                  (∀ i : Fin k, inSimplexLogBin R x (a i) (if i = m₀ then v else u i)) then
                ∏ i : Fin k, g (a i)
              else 0) / (Nat.totient v : ℝ))
          = ∑ a ∈ Finset.univ.image mkA,
              (if (∑ i : Fin k, x (a i).succ) ≤ 1 ∧
                  (∀ i : Fin k, inSimplexLogBin R x (a i) (if i = m₀ then v else u i)) then
                ∏ i : Fin k, g (a i)
              else 0) / (Nat.totient v : ℝ) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha_not => ?_
            rw [if_neg, zero_div]
            rintro ⟨_, hall_bin⟩
            apply ha_not
            refine Finset.mem_image.mpr ⟨a m₀, Finset.mem_univ _, funext fun i => ?_⟩
            dsimp [mkA]
            by_cases him : i = m₀
            · rw [dif_pos him, him]
            · rw [dif_neg him]
              have hb_i := hall_bin i
              rw [if_neg him] at hb_i
              exact hdisj (b ⟨i, him⟩) (a i) (u i) (hu_bin ⟨i, him⟩) hb_i
        _ = ∑ a₀ : Fin L,
              if x a₀.succ + (∑ r : Compl, x (b r).succ) ≤ 1 ∧
                  v ∈ simplexLogBinFinset R W x a₀ then
                (1 / (Nat.totient v : ℝ)) * (g a₀ * ∏ r : Compl, g (b r))
              else 0 := by
            rw [Finset.sum_image hmkA_inj]
            refine Finset.sum_congr rfl fun a₀ _ => ?_
            have hcond_iff :
                ((∑ i : Fin k, x (mkA a₀ i).succ) ≤ 1 ∧
                  (∀ i : Fin k, inSimplexLogBin R x (mkA a₀ i) (if i = m₀ then v else u i))) ↔
                (x a₀.succ + (∑ r : Compl, x (b r).succ) ≤ 1 ∧
                  v ∈ simplexLogBinFinset R W x a₀) := by
              rw [hsum_x a₀]
              refine and_congr_right fun _ => ⟨fun hall => ?_, fun hvin i => ?_⟩
              · have hm := hall m₀; dsimp [mkA] at hm; rw [dif_pos rfl, if_pos rfl] at hm
                exact (hbin_iff a₀ v hv).mp hm
              · dsimp [mkA]; by_cases him : i = m₀
                · rw [dif_pos him, if_pos him]; exact (hbin_iff a₀ v hv).mpr hvin
                · rw [dif_neg him, if_neg him]; exact hu_bin ⟨i, him⟩
            by_cases hc : x a₀.succ + (∑ r : Compl, x (b r).succ) ≤ 1 ∧ v ∈ simplexLogBinFinset R W x a₀
            · rw [if_pos (hcond_iff.mpr hc), if_pos hc, hprod_g a₀, div_eq_mul_one_div, mul_comm]
            · rw [if_neg (fun h => hc (hcond_iff.mp h)), if_neg hc, zero_div]
    rw [Finset.sum_congr rfl hpt_v, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₀ _ => ?_
    by_cases hc : x a₀.succ + (∑ r : Compl, x (b r).succ) ≤ 1
    · have hrew : ∀ v ∈ S_W,
          (if x a₀.succ + (∑ r : Compl, x (b r).succ) ≤ 1 ∧ v ∈ simplexLogBinFinset R W x a₀ then
            (1 / (Nat.totient v : ℝ)) * (g a₀ * ∏ r : Compl, g (b r))
          else 0) =
          if v ∈ simplexLogBinFinset R W x a₀ then
            (1 / (Nat.totient v : ℝ)) * (g a₀ * ∏ r : Compl, g (b r))
          else 0 := fun v _ => by
        by_cases hvin : v ∈ simplexLogBinFinset R W x a₀
        · rw [if_pos ⟨hc, hvin⟩, if_pos hvin]
        · rw [if_neg (fun h => hvin h.2), if_neg hvin]
      rw [if_pos hc, Finset.sum_congr rfl hrew, ← Finset.sum_filter]
      have hfilt_eq : S_W.filter (fun v => v ∈ simplexLogBinFinset R W x a₀) =
          simplexLogBinFinset R W x a₀ :=
        Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (hbin_sub_SW a₀))
      rw [hfilt_eq, ← Finset.sum_mul]
    · rw [if_neg hc]
      exact Finset.sum_eq_zero fun v _ => if_neg (fun h => hc h.1)
  have hCell_sum : ∀ b : Compl → Fin L,
      (∑ u ∈ CellBox b, ∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) =
        ∏ r : Compl, (∑ e ∈ simplexLogBinFinset R W x (b r), (1 / (Nat.totient e : ℝ))) := by
    intro b
    have hpt_u : ∀ u ∈ CellBox b,
        (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) =
        ∏ i : Fin k, (1 / (Nat.totient (u i) : ℝ)) := by
      intro u hu
      have hm := Fintype.mem_piFinset.mp hu m₀
      rw [dif_pos rfl, Finset.mem_singleton] at hm
      rw [← Finset.mul_prod_erase Finset.univ (fun i => 1 / (Nat.totient (u i) : ℝ))
        (Finset.mem_univ m₀), hm]
      simp
    rw [Finset.sum_congr rfl hpt_u,
      (Finset.prod_univ_sum
        (fun i : Fin k =>
          if h : i = m₀ then ({1} : Finset ℕ) else simplexLogBinFinset R W x (b ⟨i, h⟩))
        (fun _ e => 1 / (Nat.totient e : ℝ))).symm,
      ← Finset.mul_prod_erase Finset.univ
        (fun i : Fin k =>
          ∑ e ∈ (if h : i = m₀ then ({1} : Finset ℕ) else simplexLogBinFinset R W x (b ⟨i, h⟩)),
            (1 / (Nat.totient e : ℝ)))
        (Finset.mem_univ m₀)]
    have h0 :
        (∑ e ∈ (if h : m₀ = m₀ then ({1} : Finset ℕ) else simplexLogBinFinset R W x (b ⟨m₀, h⟩)),
          (1 / (Nat.totient e : ℝ))) = 1 := by simp
    rw [h0, one_mul]
    refine Finset.prod_bij (fun i hi => (⟨i, (Finset.mem_erase.mp hi).1⟩ : Compl))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
      (fun i hi => by rw [dif_neg (Finset.mem_erase.mp hi).1])
  have hbiU_sub : Finset.univ.biUnion CellBox ⊆ U_amb := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨b, _, hub⟩
    exact hCell_sub b hub
  have hbiU_le :
      (∑ b : Compl → Fin L,
        (∏ r : Compl, (∑ e ∈ simplexLogBinFinset R W x (b r), (1 / (Nat.totient e : ℝ)))) *
          (InnerDisc b) ^ 2) ≤
      ∑ u ∈ U_amb,
        (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
          (s2CellSliceFull k L R W m₀ x g u) ^ 2 := by
    have hbiU_eq := Finset.sum_biUnion hCell_disj
      (f := fun u => (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
        (s2CellSliceFull k L R W m₀ x g u) ^ 2)
    calc (∑ b : Compl → Fin L, _)
        = ∑ b : Compl → Fin L,
            ∑ u ∈ CellBox b,
              (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
                (s2CellSliceFull k L R W m₀ x g u) ^ 2 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← hCell_sum b, Finset.sum_mul]
          exact Finset.sum_congr rfl fun u hu => by rw [hfull_on_cell b u hu]
      _ = ∑ u ∈ Finset.univ.biUnion CellBox,
            (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
              (s2CellSliceFull k L R W m₀ x g u) ^ 2 := hbiU_eq.symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hbiU_sub fun _ _ _ =>
          mul_nonneg (Finset.prod_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
            (sq_nonneg _)
  have h1mδ_nn : 0 ≤ 1 - δ := sub_nonneg.mpr hδ_le1
  have hpow_lo : 1 - ((k + 1 : ℕ) : ℝ) * δ ≤ (1 - δ) ^ (k + 1) :=
    one_sub_mul_le_one_sub_pow (k + 1) (le_of_lt hδ_pos) hδ_le1
  have hJ_nn : 0 ≤ maynardBoxIntegralJCoord k L x g m₀ := by
    unfold maynardBoxIntegralJCoord
    refine Finset.sum_nonneg fun b _ => mul_nonneg
      (Finset.prod_nonneg fun r _ => le_of_lt (simplexBinWidth_pos hx (b r))) (sq_nonneg _)
  have hk_add : (k - 1) + 2 = k + 1 := by omega
  have hcell_lo :
      ((1 - δ) * M_log) ^ (k + 1) * maynardBoxIntegralJCoord k L x g m₀ ≤
      ∑ b : Compl → Fin L,
        (∏ r : Compl, (∑ e ∈ simplexLogBinFinset R W x (b r), (1 / (Nat.totient e : ℝ)))) *
          (InnerDisc b) ^ 2 := by
    unfold maynardBoxIntegralJCoord
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    let I_cont :=
      ∑ a₀ : Fin L,
        if x a₀.succ + (∑ r : Compl, x (b r).succ) ≤ 1 then
          simplexBinWidth x a₀ * (g a₀ * ∏ r : Compl, g (b r))
        else 0
    have hIc_nn : 0 ≤ I_cont := Finset.sum_nonneg fun a₀ _ => by
      split_ifs
      · exact mul_nonneg (le_of_lt (simplexBinWidth_pos hx a₀))
          (mul_nonneg (hg_nn a₀) (Finset.prod_nonneg fun r _ => hg_nn (b r)))
      · exact le_rfl
    have hInner_ge : ((1 - δ) * M_log) * I_cont ≤ InnerDisc b := by
      dsimp [I_cont, InnerDisc]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a₀ _ => ?_
      by_cases hc : x a₀.succ + (∑ r : Compl, x (b r).succ) ≤ 1
      · rw [if_pos hc, if_pos hc, ← mul_assoc]
        have hb0 := (sqfree_coprime_bin_rel_bounds hW_pos hR hL hx hδ_bin a₀).1
        have hrew0 : (1 - δ) * M_log * simplexBinWidth x a₀ =
            (1 - δ) * (M_log * simplexBinWidth x a₀) := by ring
        rw [hrew0]
        exact mul_le_mul_of_nonneg_right hb0
          (mul_nonneg (hg_nn a₀) (Finset.prod_nonneg fun r _ => hg_nn (b r)))
      · rw [if_neg hc, if_neg hc, mul_zero]
    have hProd_ge :
        ((1 - δ) * M_log) ^ (k - 1) * (∏ r : Compl, simplexBinWidth x (b r)) ≤
          ∏ r : Compl, (∑ e ∈ simplexLogBinFinset R W x (b r), (1 / (Nat.totient e : ℝ))) := by
      have hpow_c : ((1 - δ) * M_log) ^ (k - 1) = ∏ _r : Compl, ((1 - δ) * M_log) := by
        rw [Finset.prod_const, Finset.card_univ, hcard_c]
      rw [hpow_c, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod
        (fun r _ => mul_nonneg (mul_nonneg h1mδ_nn hM_nn) (le_of_lt (simplexBinWidth_pos hx (b r))))
        fun r _ => ?_
      have hbr := (sqfree_coprime_bin_rel_bounds hW_pos hR hL hx hδ_bin (b r)).1
      have hrew_r : (1 - δ) * M_log * simplexBinWidth x (b r) =
          (1 - δ) * (M_log * simplexBinWidth x (b r)) := by ring
      rw [hrew_r]; exact hbr
    have hpow_split :
        ((1 - δ) * M_log) ^ (k + 1) * ((∏ r : Compl, simplexBinWidth x (b r)) * I_cont ^ 2) =
        (((1 - δ) * M_log) ^ (k - 1) * (∏ r : Compl, simplexBinWidth x (b r))) *
          (((1 - δ) * M_log) * I_cont) ^ 2 := by
      rw [← hk_add, pow_add]; ring
    change ((1 - δ) * M_log) ^ (k + 1) * ((∏ r : Compl, simplexBinWidth x (b r)) * I_cont ^ 2) ≤ _
    rw [hpow_split]
    exact mul_le_mul hProd_ge
      (pow_le_pow_left₀ (mul_nonneg (mul_nonneg h1mδ_nn hM_nn) hIc_nn) hInner_ge 2)
      (sq_nonneg _)
      (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
  rw [mul_pow] at hcell_lo
  exact le_trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow_lo (pow_nonneg hM_nn (k + 1))) hJ_nn)
    (le_trans hcell_lo hbiU_le)

/-- Diagonal (`∀ p, c.2 p = 1`) lower bound for `maynardS2CoordQuadraticForm_diagonalization`. -/
lemma maynardS2CoordQuadraticForm_diag_lower_bound {k L R w W : ℕ} {T : ℝ}
    {x : Fin (L + 1) → ℝ} {g : Fin L → ℝ} (m₀ : Fin k)
    (hk : 1 ≤ k) (hw : 7 ≤ w) (hR : 1 ≤ R)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p)
    (hkw1 : 2 * (k : ℝ) / Real.sqrt (w : ℝ) ≤ 1 / 2)
    (hx : IsSimplexPartition L T x) (hg_nn : ∀ j : Fin L, 0 ≤ g j) :
    let U_cop := (Fintype.piFinset (fun i : Fin k =>
      if i = m₀ then ({1} : Finset ℕ) else sqfreeCoprimeFinset R W)).filter
        (fun u => ∀ i j : Fin k, i ≠ j → Nat.Coprime (u i) (u j))
    (∑ u ∈ U_cop,
      (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
        (s2CellSliceSum k L R W m₀ x g u) ^ 2) -
    ((2 ^ (k + 2) * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) *
      (∑ j : Fin L, g j) ^ (2 * k) * (sqfreeCoprimeTotientSum W (R : ℝ)) ^ (k + 1) ≤
    ∑ u ∈ U_cop,
      (∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (u i)) *
        (s2MarginalZ k L R W m₀ x g u) ^ 2 := by
  let S_W := sqfreeCoprimeFinset R W
  let G := ∑ j : Fin L, g j
  let S_tot := sqfreeCoprimeTotientSum W (R : ℝ)
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun j _ => hg_nn j
  have hSW_sum : (∑ v ∈ S_W, (1 / (Nat.totient v : ℝ))) = S_tot :=
    sum_sqfreeCoprimeFinset_eq_totientSum R W
  have hStot_nn : 0 ≤ S_tot := by
    rw [← hSW_sum]; exact Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)
  let U_amb := Fintype.piFinset (fun i : Fin k => if i = m₀ then ({1} : Finset ℕ) else S_W)
  let U_cop := U_amb.filter (fun u => ∀ i j : Fin k, i ≠ j → Nat.Coprime (u i) (u j))
  let ω₂ : ℕ → ℝ := fun e => totientMinusTwo e * (e : ℝ) ^ 2 / (Nat.totient e : ℝ) ^ 4
  have hω₂_nn : ∀ e : ℕ, 0 ≤ ω₂ e := fun e => by
    dsimp [ω₂]
    refine div_nonneg (mul_nonneg ?_ (sq_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) 4)
    unfold totientMinusTwo
    exact Finset.prod_nonneg fun p hp =>
      sub_nonneg.mpr (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le)
  have h2_dvd_W : 2 ∣ W := by
    rw [hW_eq]
    refine Finset.dvd_prod_of_mem (fun p => p) ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩
  have hZ_dec := (s2MarginalZ_decomp_bounds m₀ hw hR hW_eq hkw1 hx hg_nn).2
  have hpt_u : ∀ u ∈ U_cop,
      (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) *
        (s2CellSliceSum k L R W m₀ x g u) ^ 2 -
      ((8 * (k : ℝ)) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ 2 *
        (∏ i ∈ Finset.univ.erase m₀, ω₂ (u i)) ≤
      (∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (u i)) *
        (s2MarginalZ k L R W m₀ x g u) ^ 2 := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_amb, hu_pair⟩
    have hu_m0 : u m₀ = 1 := by
      have hm := Fintype.mem_piFinset.mp hu_amb m₀
      rw [if_pos rfl, Finset.mem_singleton] at hm; exact hm
    have hu_SW : ∀ i : Fin k, i ≠ m₀ → u i ∈ S_W := fun i hi => by
      have hm := Fintype.mem_piFinset.mp hu_amb i
      rwa [if_neg hi] at hm
    let σ_u := ∏ i ∈ Finset.univ.erase m₀, ((ArithmeticFunction.moebius (u i) : ℤ) : ℝ)
    let P_u := ∏ i ∈ Finset.univ.erase m₀, ((u i : ℝ) / (Nat.totient (u i) : ℝ) ^ 2)
    let V_u := s2CellSliceSum k L R W m₀ x g u
    let L_u := σ_u * P_u * V_u
    let R_u := s2MarginalZ k L R W m₀ x g u - L_u
    have hσ_sq : σ_u ^ 2 = 1 := by
      dsimp [σ_u]; rw [← Finset.prod_pow]
      refine Finset.prod_eq_one fun i hi => ?_
      have hui := hu_SW i (Finset.mem_erase.mp hi).1
      have hsf_i : Squarefree (u i) := (Finset.mem_filter.mp hui).2.1
      have hsq_z : (ArithmeticFunction.moebius (u i)) ^ 2 = 1 :=
        ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf_i
      exact_mod_cast hsq_z
    have hPu_nn : 0 ≤ P_u :=
      Finset.prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    rcases s2CellSlice_bounds m₀ hR hx hg_nn u with ⟨hVu_nn, hVu_le1, hVu_le2⟩
    have hVu_le : V_u ≤ G ^ k * S_tot := le_trans hVu_le1 hVu_le2
    have hLu_sq : L_u ^ 2 = P_u ^ 2 * V_u ^ 2 := by
      calc (σ_u * P_u * V_u) ^ 2 = σ_u ^ 2 * P_u ^ 2 * V_u ^ 2 := by ring
        _ = P_u ^ 2 * V_u ^ 2 := by rw [hσ_sq, one_mul]
    have hLu_abs : |L_u| ≤ G ^ k * P_u * S_tot := by
      have habs_σ : |σ_u| = 1 := by
        have h1 : |σ_u| ^ 2 = 1 := by rw [sq_abs, hσ_sq]
        nlinarith [abs_nonneg σ_u]
      dsimp [L_u]
      rw [abs_mul, abs_mul, habs_σ, one_mul, abs_of_nonneg hPu_nn, abs_of_nonneg hVu_nn]
      calc P_u * V_u ≤ P_u * (G ^ k * S_tot) := mul_le_mul_of_nonneg_left hVu_le hPu_nn
        _ = G ^ k * P_u * S_tot := by ring
    have hRu_abs : |R_u| ≤ (4 * (k : ℝ) / Real.sqrt (w : ℝ)) * G ^ k * P_u * S_tot :=
      hZ_dec u hu_m0 hu_SW hu_pair
    have hZ_sq_lo :
        P_u ^ 2 * V_u ^ 2 -
          ((8 * (k : ℝ)) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * P_u ^ 2 * S_tot ^ 2 ≤
        (s2MarginalZ k L R W m₀ x g u) ^ 2 := by
      have h1 : s2MarginalZ k L R W m₀ x g u = L_u + R_u := by dsimp [R_u]; ring
      have h2 : L_u ^ 2 - 2 * (|L_u| * |R_u|) ≤ (L_u + R_u) ^ 2 := by
        have habs_lr : -( |L_u| * |R_u| ) ≤ L_u * R_u := by
          rw [← abs_mul]; exact neg_abs_le (L_u * R_u)
        nlinarith [sq_nonneg R_u]
      have h3 : 2 * (|L_u| * |R_u|) ≤
          ((8 * (k : ℝ)) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * P_u ^ 2 * S_tot ^ 2 := by
        have hm := mul_le_mul hLu_abs hRu_abs (abs_nonneg _)
          (mul_nonneg (mul_nonneg (pow_nonneg hG_nn k) hPu_nn) hStot_nn)
        have hG2k : G ^ k * G ^ k = G ^ (2 * k) := by rw [← pow_add, two_mul]
        calc 2 * (|L_u| * |R_u|)
            ≤ 2 * ((G ^ k * P_u * S_tot) *
                ((4 * (k : ℝ) / Real.sqrt (w : ℝ)) * G ^ k * P_u * S_tot)) := by linarith only [hm]
          _ = ((8 * (k : ℝ)) / Real.sqrt (w : ℝ)) * (G ^ k * G ^ k) * P_u ^ 2 * S_tot ^ 2 := by ring
          _ = _ := by rw [hG2k]
      rw [h1]
      linarith only [hLu_sq, h2, h3]
    have htot_Pu_eq :
        (∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (u i)) * P_u ^ 2 =
          ∏ i ∈ Finset.univ.erase m₀, ω₂ (u i) := by
      dsimp [P_u, ω₂]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by ring
    have htot_nn : 0 ≤ ∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (u i) :=
      Finset.prod_nonneg fun i hi =>
        (totientMinusTwo_kernel_bounds
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (hu_SW i (Finset.mem_erase.mp hi).1)).1).1
          (Finset.mem_filter.mp (hu_SW i (Finset.mem_erase.mp hi).1)).2.1).1
    have hω₂_ge_inv :
        (∏ i ∈ Finset.univ.erase m₀, (1 / (Nat.totient (u i) : ℝ))) ≤
          ∏ i ∈ Finset.univ.erase m₀, ω₂ (u i) := by
      refine Finset.prod_le_prod (fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)) fun i hi => ?_
      have hui := hu_SW i (Finset.mem_erase.mp hi).1
      rcases Finset.mem_filter.mp hui with ⟨hu_icc, hu_sf, hu_cpW⟩
      exact (totientMinusTwo_kernel_bounds (Finset.mem_Icc.mp hu_icc).1 hu_sf).2.1
        (hu_cpW.coprime_dvd_right h2_dvd_W)
    have hmul_tot := mul_le_mul_of_nonneg_left hZ_sq_lo htot_nn
    have h4 :
        (∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (u i)) *
          (P_u ^ 2 * V_u ^ 2 -
            ((8 * (k : ℝ)) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * P_u ^ 2 * S_tot ^ 2) =
        (∏ i ∈ Finset.univ.erase m₀, ω₂ (u i)) * V_u ^ 2 -
          ((8 * (k : ℝ)) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ 2 *
            (∏ i ∈ Finset.univ.erase m₀, ω₂ (u i)) := by
      calc (∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (u i)) * _
          = ((∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (u i)) * P_u ^ 2) * V_u ^ 2 -
              ((8 * (k : ℝ)) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ 2 *
                ((∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (u i)) * P_u ^ 2) := by ring
        _ = _ := by rw [htot_Pu_eq]
    rw [h4] at hmul_tot
    have h5 := mul_le_mul_of_nonneg_right hω₂_ge_inv (sq_nonneg V_u)
    dsimp [V_u] at hmul_tot h5
    linarith only [hmul_tot, h5]
  have hsum_u := Finset.sum_le_sum hpt_u
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_u
  have hu_ω_le :
      (∑ u ∈ U_cop, ∏ i ∈ Finset.univ.erase m₀, ω₂ (u i)) ≤ (2 * S_tot) ^ (k - 1) := by
    have hsub_u :
        (∑ u ∈ U_cop, ∏ i ∈ Finset.univ.erase m₀, ω₂ (u i)) ≤
          ∑ u ∈ U_amb, ∏ i ∈ Finset.univ.erase m₀, ω₂ (u i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Finset.prod_nonneg fun _ _ => hω₂_nn _)
    refine le_trans hsub_u ?_
    have hpt_amb : ∀ u ∈ U_amb,
        (∏ i ∈ Finset.univ.erase m₀, ω₂ (u i)) = ∏ i : Fin k, ω₂ (u i) := by
      intro u hu
      have hm := Fintype.mem_piFinset.mp hu m₀
      rw [if_pos rfl, Finset.mem_singleton] at hm
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ω₂ (u i)) (Finset.mem_univ m₀), hm]
      have hω1 : ω₂ 1 = 1 := by simp [ω₂, totientMinusTwo]
      rw [hω1, one_mul]
    rw [Finset.sum_congr rfl hpt_amb,
      (Finset.prod_univ_sum (fun i : Fin k => if i = m₀ then ({1} : Finset ℕ) else S_W)
        (fun _ e => ω₂ e)).symm,
      ← Finset.mul_prod_erase Finset.univ
        (fun i : Fin k => ∑ e ∈ (if i = m₀ then ({1} : Finset ℕ) else S_W), ω₂ e)
        (Finset.mem_univ m₀)]
    have hm0_s : (∑ e ∈ (if m₀ = m₀ then ({1} : Finset ℕ) else S_W), ω₂ e) = 1 := by
      simp [ω₂, totientMinusTwo]
    rw [hm0_s, one_mul]
    calc (∏ i ∈ Finset.univ.erase m₀, (∑ e ∈ (if i = m₀ then ({1} : Finset ℕ) else S_W), ω₂ e))
        ≤ ∏ _i ∈ Finset.univ.erase m₀, (2 * S_tot) := by
          refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => hω₂_nn _) fun i hi => ?_
          rw [if_neg (Finset.mem_erase.mp hi).1]
          exact sum_sqfreeCoprimeFinset_totientMinusTwo_kernel_le hw hR hW_eq
      _ = (2 * S_tot) ^ (k - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ m₀),
            Finset.card_univ, Fintype.card_fin]
  have hk_add : (k - 1) + 2 = k + 1 := by omega
  have hpow2 : 8 * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k + 2) := by
    have he : k + 2 = (k - 1) + 3 := by omega
    rw [he, pow_add]; ring
  have hk_le_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have herr_diag :
      ((8 * (k : ℝ)) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ 2 *
        (∑ u ∈ U_cop, ∏ i ∈ Finset.univ.erase m₀, ω₂ (u i)) ≤
      ((2 ^ (k + 2) * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1) := by
    calc ((8 * (k : ℝ)) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ 2 * _
        ≤ ((8 * (k : ℝ)) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ 2 * (2 * S_tot) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left hu_ω_le
            (mul_nonneg (mul_nonneg
              (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
              (pow_nonneg hG_nn _)) (sq_nonneg _))
      _ = ((8 * (2 : ℝ) ^ (k - 1) * (k : ℝ)) / Real.sqrt (w : ℝ)) * G ^ (2 * k) *
            (S_tot ^ (k - 1) * S_tot ^ 2) := by
          rw [mul_pow]; ring
      _ = (((2 : ℝ) ^ (k + 2) * (k : ℝ)) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1) := by
          rw [hpow2, ← pow_add, hk_add]
      _ ≤ ((2 ^ (k + 2) * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hk_le_sq (pow_nonneg (by norm_num) _))
                (Real.sqrt_nonneg _))
              (pow_nonneg hG_nn _))
            (pow_nonneg hStot_nn _)
  dsimp only
  linarith only [hsum_u, herr_diag]

/-- **Multidimensional `S₂` Coordinate Simplex Box Lower Bound**:
For `1 ≤ k`, `1 ≤ L`, `1 ≤ R`, `w ≥ 7`, `W = ∏_{p ≤ w} p` with `2 * (k : ℝ)^2 / √w ≤ 1 / 2`,
`IsSimplexPartition L T x`, `∀ j, 0 ≤ g j`, and relative bin tolerance `0 < δ ≤ 1` satisfying
`2 * totientAsymptoticConst W ≤ δ * M_log * simplexMinBinWidth hL x` (`M_log = (φ(W) / W) * ln R`),
every coordinate `m₀ : Fin k` satisfies:
`(1 - ((k + 1 : ℕ) : ℝ) * δ) * M_log ^ (k + 1) * maynardBoxIntegralJCoord k L x g m₀ -
  ((2 ^ (k + 4) * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * (∑ j, g j)^(2 * k) * S_tot^(k + 1) ≤
  maynardS2CoordQuadraticForm k R W m₀ (maynardSimplexLambda k L R W x g)`. -/
theorem maynardS2CoordQuadraticForm_simplex_lower_bound {k L R w W : ℕ} {T δ : ℝ}
    {x : Fin (L + 1) → ℝ} {g : Fin L → ℝ} (m₀ : Fin k)
    (hk : 1 ≤ k) (hL : 1 ≤ L) (hR : 1 ≤ R) (hw : 7 ≤ w)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p)
    (hkw : 2 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ) ≤ 1 / 2)
    (hx : IsSimplexPartition L T x) (hg_nn : ∀ j : Fin L, 0 ≤ g j)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hδ_bin :
      2 * totientAsymptoticConst W ≤
        δ * (((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) * simplexMinBinWidth hL x) :
    (1 - ((k + 1 : ℕ) : ℝ) * δ) *
        (((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) ^ (k + 1) *
        maynardBoxIntegralJCoord k L x g m₀ -
      ((2 ^ (k + 4) * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) *
        (∑ j : Fin L, g j) ^ (2 * k) * (sqfreeCoprimeTotientSum W (R : ℝ)) ^ (k + 1) ≤
    maynardS2CoordQuadraticForm k R W m₀ (maynardSimplexLambda k L R W x g) := by
  let S_W := sqfreeCoprimeFinset R W
  let G := ∑ j : Fin L, g j
  let S_tot := sqfreeCoprimeTotientSum W (R : ℝ)
  have hW_pos : 1 ≤ W := by
    rw [hW_eq]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun j _ => hg_nn j
  have hSW_sum : (∑ v ∈ S_W, (1 / (Nat.totient v : ℝ))) = S_tot :=
    sum_sqfreeCoprimeFinset_eq_totientSum R W
  have hStot_nn : 0 ≤ S_tot := by
    rw [← hSW_sum]; exact Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)
  have hkw1 : 2 * (k : ℝ) / Real.sqrt (w : ℝ) ≤ 1 / 2 := by
    have hk_le_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hdiv_nn : (0 : ℝ) ≤ 2 / Real.sqrt (w : ℝ) :=
      div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hm := mul_le_mul_of_nonneg_right hk_le_sq hdiv_nn
    linarith only [hkw, hm,
      show (k : ℝ) * (2 / Real.sqrt (w : ℝ)) = 2 * (k : ℝ) / Real.sqrt (w : ℝ) by ring,
      show (k : ℝ) ^ 2 * (2 / Real.sqrt (w : ℝ)) = 2 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ) by ring]
  let F_s2 : (Fin k → ℕ) × (Fin k × Fin k → ℕ) → ℝ := fun c =>
    (∏ i : Fin k, totientMinusTwo (c.1 i)) *
      (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)) *
      s2MarginalZ k L R W m₀ x g (s1LeftTuple c) *
      s2MarginalZ k L R W m₀ x g (s1RightTuple c)
  let C_diag := (s2ConfigSet k R W m₀).filter (fun c => ∀ p : Fin k × Fin k, c.2 p = 1)
  let C_off := (s2ConfigSet k R W m₀).filter (fun c => ¬ ∀ p : Fin k × Fin k, c.2 p = 1)
  have hQ₂_split :
      maynardS2CoordQuadraticForm k R W m₀ (maynardSimplexLambda k L R W x g) =
        (∑ c ∈ C_diag, F_s2 c) + (∑ c ∈ C_off, F_s2 c) := by
    rw [maynardS2CoordQuadraticForm_diagonalization]
    exact (Finset.sum_filter_add_sum_filter_not (s2ConfigSet k R W m₀)
      (fun c => ∀ p : Fin k × Fin k, c.2 p = 1) F_s2).symm
  have hoff_lo := (abs_le.mp
    (maynardS2CoordQuadraticForm_offDiag_bound m₀ hk hw hR hW_eq hkw hx hg_nn)).1
  let U_amb := Fintype.piFinset (fun i : Fin k => if i = m₀ then ({1} : Finset ℕ) else S_W)
  let U_cop := U_amb.filter (fun u => ∀ i j : Fin k, i ≠ j → Nat.Coprime (u i) (u j))
  have hdiag_eq :
      (∑ c ∈ C_diag, F_s2 c) =
        ∑ u ∈ U_cop,
          (∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (u i)) *
            (s2MarginalZ k L R W m₀ x g u) ^ 2 := by
    symm
    refine Finset.sum_bij (fun u _ => (u, fun _ => 1)) ?_ ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_amb, hpair_u⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hpair_u, ?_, ?_⟩, fun _ => rfl⟩
      · refine Finset.mem_product.mpr ⟨hu_amb, Fintype.mem_piFinset.mpr fun p => ?_⟩
        by_cases hp : p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀
        · rw [if_pos hp]; exact Finset.mem_singleton_self 1
        · rw [if_neg hp]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one, Nat.coprime_one_left W⟩
      · exact fun _ _ => Nat.coprime_one_right _
      · exact fun _ _ _ => Nat.coprime_one_left _
    · intro u₁ _ u₂ _ h; exact (Prod.mk.inj h).1
    · intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hc_cfg, hs1⟩
      rcases Finset.mem_filter.mp hc_cfg with ⟨hc_amb, hpair_u, _, _⟩
      exact ⟨c.1, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hc_amb).1, hpair_u⟩,
        Prod.ext rfl (funext fun p => (hs1 p).symm)⟩
    · intro u hu
      have hm := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1 m₀
      rw [if_pos rfl, Finset.mem_singleton] at hm
      dsimp [F_s2]
      have hL1 : s1LeftTuple (u, fun _ : Fin k × Fin k => 1) = u := by funext i; simp [s1LeftTuple]
      have hR1 : s1RightTuple (u, fun _ : Fin k × Fin k => 1) = u := by funext j; simp [s1RightTuple]
      have htot_m0 :
          (∏ i : Fin k, totientMinusTwo (u i)) =
            ∏ i ∈ Finset.univ.erase m₀, totientMinusTwo (u i) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i => totientMinusTwo (u i))
          (Finset.mem_univ m₀), hm, totientMinusTwo_one, one_mul]
      have hs1_mu : (∏ _p : Fin k × Fin k, ((ArithmeticFunction.moebius 1 : ℤ) : ℝ)) = 1 := by simp
      rw [hL1, hR1, htot_m0, hs1_mu, mul_one]
      ring
  have hdiag_lo := maynardS2CoordQuadraticForm_diag_lower_bound m₀ hk hw hR hW_eq hkw1 hx hg_nn
  have hs1 := s2CellSliceFull_to_sum_drop m₀ hR hw hW_eq hx hg_nn
  have hs2 := s2CellSliceFull_coprime_drop m₀ hk hR hw hW_eq hx hg_nn
  have hs3 := s2CellSliceFull_simplex_box_lower_bound m₀ hk hL hR hW_pos hx hg_nn hδ_pos hδ_le1 hδ_bin
  dsimp only at hdiag_lo hs1 hs2
  have h6_le : (6 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [h8]
  have herr_6_le :
      ((6 * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1) ≤
      ((2 ^ (k + 2) * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h6_le (sq_nonneg _))
          (Real.sqrt_nonneg _))
        (pow_nonneg hG_nn _))
      (pow_nonneg hStot_nn _)
  have hcomb_42 :
      ((4 * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1) +
        ((2 * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1) =
      ((6 * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1) := by ring
  have hcomb_err :
      ((2 ^ (k + 4) * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1) =
      ((2 ^ (k + 2) * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1) +
        ((2 ^ (k + 2) * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1) +
        ((2 ^ (k + 3) * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1) := by
    have hsum_coeff :
        (2 : ℝ) ^ (k + 2) + (2 : ℝ) ^ (k + 2) + (2 : ℝ) ^ (k + 3) = (2 : ℝ) ^ (k + 4) := by
      have h1 : k + 3 = (k + 2) + 1 := by omega
      have h2 : k + 4 = (k + 2) + 2 := by omega
      rw [h1, h2, pow_add, pow_add]; ring
    rw [← hsum_coeff]; ring
  rw [hQ₂_split, hdiag_eq]
  change _ ≤ (∑ u ∈ U_cop, _) + (∑ c ∈ C_off, F_s2 c)
  linarith only [hs1, hs2, hs3, hcomb_42, herr_6_le, hdiag_lo, hoff_lo, hcomb_err]

/-!
## 2. Elementary Log-vs-Power Bounds & Asymptotic `W`-Tricked Sieve Transfer from `PrimeThetaDistributionLevel θ`
-/

/-- Elementary two-line logarithm-vs-power bound `Real.log z ≤ (1 / α) * z ^ α` for all `z > 0, α > 0`. -/
lemma log_le_inv_mul_rpow {z α : ℝ} (hz : 0 < z) (hα : 0 < α) :
    Real.log z ≤ (1 / α) * z ^ α := by
  have hzα_pos : 0 < z ^ α := Real.rpow_pos_of_pos hz α
  have h1 : Real.log (z ^ α) ≤ z ^ α - 1 := Real.log_le_sub_one_of_pos hzα_pos
  rw [Real.log_rpow hz α] at h1
  have h2 : α * Real.log z ≤ z ^ α := by linarith only [h1]
  have hα_ne : α ≠ 0 := ne_of_gt hα
  calc Real.log z = (1 / α) * (α * Real.log z) := by field_simp
    _ ≤ (1 / α) * z ^ α := mul_le_mul_of_nonneg_left h2 (one_div_nonneg.mpr (le_of_lt hα))

/-- Constructive calculus-free polylogarithmic dominance: for every `B ≥ 0` and `η > 0`, there exists
`C > 0` such that `(1 + Real.log z) ^ B ≤ C * z ^ η` for all `z ≥ 1`. -/
lemma one_add_log_rpow_le_const_mul_rpow {B η : ℝ} (_hB : 0 ≤ B) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 1 ≤ z → (1 + Real.log z) ^ B ≤ C * z ^ η := by
  let N : ℕ := Nat.floor B + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    dsimp [N]; push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.floor B)]
  have hB_le_N : B ≤ (N : ℝ) := by
    dsimp [N]; push_cast; exact le_of_lt (Nat.lt_floor_add_one B)
  let α : ℝ := min 1 (η / (N : ℝ))
  have hα_pos : 0 < α := lt_min zero_lt_one (div_pos hη hN_pos)
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hNα_le : α * (N : ℝ) ≤ η :=
    calc α * (N : ℝ) ≤ (η / (N : ℝ)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hN_pos)
      _ = η := div_mul_cancel₀ η (ne_of_gt hN_pos)
  refine ⟨(2 / α) ^ N, pow_pos (div_pos (by norm_num) hα_pos) N, fun z hz1 => ?_⟩
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  have h1_le_log : 1 ≤ 1 + Real.log z := le_add_of_nonneg_right (Real.log_nonneg hz1)
  have hpow_B : (1 + Real.log z) ^ B ≤ (1 + Real.log z) ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1_le_log hB_le_N
  have h1_le_inv : 1 ≤ 1 / α := (one_le_div hα_pos).mpr hα_le1
  have h1_le_zα : 1 ≤ z ^ α := Real.one_le_rpow hz1 (le_of_lt hα_pos)
  have h1_le_prod : 1 ≤ (1 / α) * z ^ α := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 / α) * z ^ α :=
          mul_le_mul h1_le_inv h1_le_zα zero_le_one (le_trans zero_le_one h1_le_inv)
  have hlog_le := log_le_inv_mul_rpow hz_pos hα_pos
  have h1add : 1 + Real.log z ≤ (2 / α) * z ^ α := by
    have htwo : (1 / α) * z ^ α + (1 / α) * z ^ α = (2 / α) * z ^ α := by ring
    linarith only [h1_le_prod, hlog_le, htwo]
  calc (1 + Real.log z) ^ B
      ≤ (1 + Real.log z) ^ N := hpow_B
    _ ≤ ((2 / α) * z ^ α) ^ N :=
        pow_le_pow_left₀ (le_trans zero_le_one h1_le_log) h1add N
    _ = (2 / α) ^ N * (z ^ α) ^ N := mul_pow _ _ _
    _ = (2 / α) ^ N * z ^ (α * (N : ℝ)) := by
        rw [← Real.rpow_natCast (z ^ α) N, ← Real.rpow_mul (le_of_lt hz_pos)]
    _ ≤ (2 / α) ^ N * z ^ η :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz1 hNα_le)
          (le_of_lt (pow_pos (div_pos (by norm_num) hα_pos) N))

/-- Strict positivity of both `maynardBoxIntegralI` and `maynardBoxIntegralJ` whenever
`IsSimplexPartition L T x` and `0 < maynardBoxRayleighQuotient k L x g`. -/
lemma maynardBoxIntegral_pos_of_rayleigh_pos {k L : ℕ} {T : ℝ}
    {x : Fin (L + 1) → ℝ} {g : Fin L → ℝ}
    (hx : IsSimplexPartition L T x)
    (hM : 0 < maynardBoxRayleighQuotient k L x g) :
    0 < maynardBoxIntegralI k L x g ∧ 0 < maynardBoxIntegralJ k L x g := by
  have hI_nn : 0 ≤ maynardBoxIntegralI k L x g := by
    unfold maynardBoxIntegralI
    refine Finset.sum_nonneg fun a _ => ?_
    split_ifs
    · exact Finset.prod_nonneg fun i _ =>
        mul_nonneg (le_of_lt (simplexBinWidth_pos hx (a i))) (sq_nonneg _)
    · exact le_rfl
  have hJ_nn : 0 ≤ maynardBoxIntegralJ k L x g := by
    unfold maynardBoxIntegralJ maynardBoxIntegralJCoord
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (Finset.prod_nonneg fun r _ => le_of_lt (simplexBinWidth_pos hx (b r))) (sq_nonneg _)
  have hI_ne : maynardBoxIntegralI k L x g ≠ 0 := by
    intro h0
    unfold maynardBoxRayleighQuotient at hM
    rw [h0, div_zero] at hM
    exact lt_irrefl 0 hM
  have hJ_ne : maynardBoxIntegralJ k L x g ≠ 0 := by
    intro h0
    unfold maynardBoxRayleighQuotient at hM
    rw [h0, zero_div] at hM
    exact lt_irrefl 0 hM
  exact ⟨lt_of_le_of_ne hI_nn (Ne.symm hI_ne), lt_of_le_of_ne hJ_nn (Ne.symm hJ_ne)⟩

/-- Single-scale quadratic-form Rayleigh ratio comparison between `maynardS1QuadraticForm` and
`∑_{m₀ : Fin k} maynardS2CoordQuadraticForm` on `maynardSimplexLambda`. -/
lemma maynard_singleScale_s1_s2_rayleigh_bound {k L R w W : ℕ} {T ρ δ : ℝ}
    {x : Fin (L + 1) → ℝ} {g : Fin L → ℝ}
    (hk : 1 ≤ k) (hL : 1 ≤ L) (hR : 1 ≤ R) (hw : 7 ≤ w)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p)
    (hkw : 2 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ) ≤ 1 / 2)
    (hx : IsSimplexPartition L T x) (hg_nn : ∀ j : Fin L, 0 ≤ g j)
    (hI_pos : 0 < maynardBoxIntegralI k L x g)
    (hJ_pos : 0 < maynardBoxIntegralJ k L x g)
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1 / 8)
    (hδ_pos : 0 < δ) (hk1δ : ((k + 1 : ℕ) : ℝ) * δ ≤ ρ / 4)
    (hδ_bin :
      2 * totientAsymptoticConst W ≤
        δ * (((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) * simplexMinBinWidth hL x)
    (hM_ge_const :
      totientAsymptoticConst W ≤ ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ))
    (hM_ge_one : 1 ≤ ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ))
    (hw_I :
      (6 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k * (∑ j : Fin L, g j) ^ (2 * k)) / Real.sqrt (w : ℝ) ≤
        (ρ / 4) * maynardBoxIntegralI k L x g)
    (hw_J :
      ((k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k + 5) * (∑ j : Fin L, g j) ^ (2 * k)) / Real.sqrt (w : ℝ) ≤
        (ρ / 4) * maynardBoxIntegralJ k L x g) :
    let lam := maynardSimplexLambda k L R W x g
    let M_log := ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ)
    (1 / 2) * maynardBoxIntegralI k L x g ≤ maynardS1QuadraticForm k R W lam ∧
    (1 - 2 * ρ) * maynardBoxRayleighQuotient k L x g * M_log *
        maynardS1QuadraticForm k R W lam ≤
      ∑ m₀ : Fin k, maynardS2CoordQuadraticForm k R W m₀ lam := by
  let lam := maynardSimplexLambda k L R W x g
  let M_log := ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ)
  let G := ∑ j : Fin L, g j
  let S_tot := sqfreeCoprimeTotientSum W (R : ℝ)
  have hW_pos : 1 ≤ W := by
    rw [hW_eq]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun j _ => hg_nn j
  have hSW_sum : (∑ v ∈ sqfreeCoprimeFinset R W, (1 / (Nat.totient v : ℝ))) = S_tot :=
    sum_sqfreeCoprimeFinset_eq_totientSum R W
  have hStot_nn : 0 ≤ S_tot := by
    rw [← hSW_sum]; exact Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)
  have hStot_le : S_tot ≤ 2 * M_log := by
    have happrox := (abs_le.mp
      (sqfree_coprime_inv_totient_log_approx hW_pos (by exact_mod_cast hR : (1 : ℝ) ≤ (R : ℝ)))).2
    change S_tot - M_log ≤ totientAsymptoticConst W at happrox
    linarith only [happrox, hM_ge_const]
  have hk_le_k1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hkδ_rho : (k : ℝ) * δ ≤ ρ / 4 :=
    le_trans (mul_le_mul_of_nonneg_right hk_le_k1 (le_of_lt hδ_pos)) hk1δ
  have h2kδ : 2 * (k : ℝ) * δ ≤ ρ / 2 := by linarith only [hkδ_rho]
  have hkδ_half : (k : ℝ) * δ ≤ 1 / 2 := by linarith only [hkδ_rho, hρ_lt]
  have hδ_le1 : δ ≤ 1 := by
    have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have h1δ : 1 * δ ≤ ((k + 1 : ℕ) : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hk1_ge1 (le_of_lt hδ_pos)
    linarith only [h1δ, hk1δ, hρ_lt]
  have hδ_bin' :
      2 * totientAsymptoticConst (∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p) ≤
        δ * (((Nat.totient (∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p) : ℝ) /
          ((∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p : ℕ) : ℝ)) * Real.log (R : ℝ)) *
          simplexMinBinWidth hL x := by
    rwa [← hW_eq]
  have hQ1_raw := maynardS1QuadraticForm_simplex_bounds hk hL hR hw hkw hx hg_nn hδ_pos hkδ_half hδ_bin'
  dsimp only at hQ1_raw
  rw [← hW_eq] at hQ1_raw
  have hM_pos : 0 < M_log := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hStot_k : S_tot ^ k ≤ (2 : ℝ) ^ k * M_log ^ k := by
    calc S_tot ^ k ≤ (2 * M_log) ^ k := pow_le_pow_left₀ hStot_nn hStot_le k
      _ = (2 : ℝ) ^ k * M_log ^ k := mul_pow _ _ _
  have hQ1_err6 :
      (6 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ k ≤
        (ρ / 4) * M_log ^ k * maynardBoxIntegralI k L x g := by
    calc (6 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ k
        ≤ (6 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) * G ^ (2 * k) * ((2 : ℝ) ^ k * M_log ^ k) :=
          mul_le_mul_of_nonneg_left hStot_k
            (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.sqrt_nonneg _))
              (pow_nonneg hG_nn _))
      _ = ((6 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k * G ^ (2 * k)) / Real.sqrt (w : ℝ)) * M_log ^ k := by ring
      _ ≤ ((ρ / 4) * maynardBoxIntegralI k L x g) * M_log ^ k :=
          mul_le_mul_of_nonneg_right hw_I (le_of_lt (pow_pos hM_pos k))
      _ = (ρ / 4) * M_log ^ k * maynardBoxIntegralI k L x g := by ring
  have hQ1_err4 :
      (4 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ k ≤
        (ρ / 4) * M_log ^ k * maynardBoxIntegralI k L x g := by
    refine le_trans ?_ hQ1_err6
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (k : ℝ)]) (Real.sqrt_nonneg _))
        (pow_nonneg hG_nn _))
      (pow_nonneg hStot_nn k)
  have hMI_pos : 0 < M_log ^ k * maynardBoxIntegralI k L x g :=
    mul_pos (pow_pos hM_pos k) hI_pos
  have hQ1_hi :
      maynardS1QuadraticForm k R W lam ≤
        (1 + (3 / 4) * ρ) * M_log ^ k * maynardBoxIntegralI k L x g := by
    have h1 : (1 + 2 * (k : ℝ) * δ) * (M_log ^ k * maynardBoxIntegralI k L x g) ≤
        (1 + ρ / 2) * (M_log ^ k * maynardBoxIntegralI k L x g) :=
      mul_le_mul_of_nonneg_right (by linarith only [h2kδ]) (le_of_lt hMI_pos)
    linarith only [hQ1_raw.1, hQ1_err4, h1,
      show (1 + 2 * (k : ℝ) * δ) * (M_log ^ k * maynardBoxIntegralI k L x g) =
        (1 + 2 * (k : ℝ) * δ) * M_log ^ k * maynardBoxIntegralI k L x g by ring,
      show (1 + ρ / 2) * (M_log ^ k * maynardBoxIntegralI k L x g) +
          (ρ / 4) * M_log ^ k * maynardBoxIntegralI k L x g =
        (1 + (3 / 4) * ρ) * M_log ^ k * maynardBoxIntegralI k L x g by ring]
  have hQ1_lo :
      (1 - ρ / 2) * M_log ^ k * maynardBoxIntegralI k L x g ≤
        maynardS1QuadraticForm k R W lam := by
    have h1 : (1 - ρ / 4) * (M_log ^ k * maynardBoxIntegralI k L x g) ≤
        (1 - (k : ℝ) * δ) * (M_log ^ k * maynardBoxIntegralI k L x g) :=
      mul_le_mul_of_nonneg_right (by linarith only [hkδ_rho]) (le_of_lt hMI_pos)
    linarith only [hQ1_raw.2, hQ1_err6, h1,
      show (1 - (k : ℝ) * δ) * (M_log ^ k * maynardBoxIntegralI k L x g) =
        (1 - (k : ℝ) * δ) * M_log ^ k * maynardBoxIntegralI k L x g by ring,
      show (1 - ρ / 4) * (M_log ^ k * maynardBoxIntegralI k L x g) -
          (ρ / 4) * M_log ^ k * maynardBoxIntegralI k L x g =
        (1 - ρ / 2) * M_log ^ k * maynardBoxIntegralI k L x g by ring]
  have hQ1_half : (1 / 2) * maynardBoxIntegralI k L x g ≤ maynardS1QuadraticForm k R W lam := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - ρ / 2 := by linarith only [hρ_lt]
    have h2 : (1 : ℝ) ≤ M_log ^ k := one_le_pow₀ hM_ge_one
    calc (1 / 2) * maynardBoxIntegralI k L x g
        = (1 / 2) * 1 * maynardBoxIntegralI k L x g := by ring
      _ ≤ (1 - ρ / 2) * M_log ^ k * maynardBoxIntegralI k L x g :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 zero_le_one (by linarith only [h1]))
            (le_of_lt hI_pos)
      _ ≤ maynardS1QuadraticForm k R W lam := hQ1_lo
  -- Sum `maynardS2CoordQuadraticForm_simplex_lower_bound` across `m₀ : Fin k`
  have hQ2_sum_raw :
      (1 - ((k + 1 : ℕ) : ℝ) * δ) * M_log ^ (k + 1) * maynardBoxIntegralJ k L x g -
        (k : ℝ) * (((2 ^ (k + 4) * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1)) ≤
      ∑ m₀ : Fin k, maynardS2CoordQuadraticForm k R W m₀ lam := by
    have hpt : ∀ m₀ ∈ (Finset.univ : Finset (Fin k)),
        (1 - ((k + 1 : ℕ) : ℝ) * δ) * M_log ^ (k + 1) * maynardBoxIntegralJCoord k L x g m₀ -
          ((2 ^ (k + 4) * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1) ≤
        maynardS2CoordQuadraticForm k R W m₀ lam := fun m₀ _ =>
      maynardS2CoordQuadraticForm_simplex_lower_bound m₀ hk hL hR hw hW_eq hkw hx hg_nn hδ_pos hδ_le1 hδ_bin
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    exact hsum
  have hStot_k1 : S_tot ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) * M_log ^ (k + 1) := by
    calc S_tot ^ (k + 1) ≤ (2 * M_log) ^ (k + 1) := pow_le_pow_left₀ hStot_nn hStot_le (k + 1)
      _ = (2 : ℝ) ^ (k + 1) * M_log ^ (k + 1) := mul_pow _ _ _
  have hQ2_err :
      (k : ℝ) * (((2 ^ (k + 4) * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1)) ≤
        (ρ / 4) * M_log ^ (k + 1) * maynardBoxIntegralJ k L x g := by
    have h2_pow : (2 : ℝ) ^ (k + 4) * (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (2 * k + 5) := by
      rw [← pow_add]
      congr 1
      omega
    calc (k : ℝ) * (((2 ^ (k + 4) * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ (k + 1))
        ≤ (k : ℝ) * (((2 ^ (k + 4) * (k : ℝ) ^ 2) / Real.sqrt (w : ℝ)) * G ^ (2 * k) *
            ((2 : ℝ) ^ (k + 1) * M_log ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hStot_k1
              (mul_nonneg
                (div_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg _)) (Real.sqrt_nonneg _))
                (pow_nonneg hG_nn _)))
            (Nat.cast_nonneg k)
      _ = (((k : ℝ) ^ 3 * ((2 : ℝ) ^ (k + 4) * (2 : ℝ) ^ (k + 1)) * G ^ (2 * k)) / Real.sqrt (w : ℝ)) *
            M_log ^ (k + 1) := by ring
      _ = (((k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k + 5) * G ^ (2 * k)) / Real.sqrt (w : ℝ)) *
            M_log ^ (k + 1) := by rw [h2_pow]
      _ ≤ ((ρ / 4) * maynardBoxIntegralJ k L x g) * M_log ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hw_J (le_of_lt (pow_pos hM_pos (k + 1)))
      _ = (ρ / 4) * M_log ^ (k + 1) * maynardBoxIntegralJ k L x g := by ring
  have hMJ_pos : 0 < M_log ^ (k + 1) * maynardBoxIntegralJ k L x g :=
    mul_pos (pow_pos hM_pos (k + 1)) hJ_pos
  have hQ2_lo :
      (1 - ρ / 2) * M_log ^ (k + 1) * maynardBoxIntegralJ k L x g ≤
        ∑ m₀ : Fin k, maynardS2CoordQuadraticForm k R W m₀ lam := by
    have h1 : (1 - ρ / 4) * (M_log ^ (k + 1) * maynardBoxIntegralJ k L x g) ≤
        (1 - ((k + 1 : ℕ) : ℝ) * δ) * (M_log ^ (k + 1) * maynardBoxIntegralJ k L x g) :=
      mul_le_mul_of_nonneg_right (by linarith only [hk1δ]) (le_of_lt hMJ_pos)
    linarith only [hQ2_sum_raw, hQ2_err, h1,
      show (1 - ((k + 1 : ℕ) : ℝ) * δ) * (M_log ^ (k + 1) * maynardBoxIntegralJ k L x g) =
        (1 - ((k + 1 : ℕ) : ℝ) * δ) * M_log ^ (k + 1) * maynardBoxIntegralJ k L x g by ring,
      show (1 - ρ / 4) * (M_log ^ (k + 1) * maynardBoxIntegralJ k L x g) -
          (ρ / 4) * M_log ^ (k + 1) * maynardBoxIntegralJ k L x g =
        (1 - ρ / 2) * M_log ^ (k + 1) * maynardBoxIntegralJ k L x g by ring]
  -- Compare `(1 - 2 * ρ) * (J / I) * M_log * Q₁` against `(1 - ρ / 2) * M_log^(k + 1) * J`
  have hratio_rho : (1 - 2 * ρ) * (1 + (3 / 4) * ρ) ≤ 1 - ρ / 2 := by
    have hdiff : (1 - ρ / 2) - (1 - 2 * ρ) * (1 + (3 / 4) * ρ) =
        (3 / 4) * ρ + (3 / 2) * ρ ^ 2 := by ring
    have hsq_nn := sq_nonneg ρ
    nlinarith only [hdiff, hρ_pos, hsq_nn]
  have h1m2ρ_nn : 0 ≤ 1 - 2 * ρ := by linarith only [hρ_lt]
  have hRay_pos : 0 ≤ maynardBoxRayleighQuotient k L x g :=
    div_nonneg (le_of_lt hJ_pos) (le_of_lt hI_pos)
  have hI_ne : maynardBoxIntegralI k L x g ≠ 0 := ne_of_gt hI_pos
  have hray_step :
      (1 - 2 * ρ) * maynardBoxRayleighQuotient k L x g * M_log *
          maynardS1QuadraticForm k R W lam ≤
        (1 - ρ / 2) * M_log ^ (k + 1) * maynardBoxIntegralJ k L x g := by
    calc (1 - 2 * ρ) * maynardBoxRayleighQuotient k L x g * M_log *
            maynardS1QuadraticForm k R W lam
        ≤ (1 - 2 * ρ) * maynardBoxRayleighQuotient k L x g * M_log *
            ((1 + (3 / 4) * ρ) * M_log ^ k * maynardBoxIntegralI k L x g) :=
          mul_le_mul_of_nonneg_left hQ1_hi
            (mul_nonneg (mul_nonneg h1m2ρ_nn hRay_pos) (le_of_lt hM_pos))
      _ = ((1 - 2 * ρ) * (1 + (3 / 4) * ρ)) *
            (M_log ^ (k + 1) * maynardBoxIntegralJ k L x g) := by
          unfold maynardBoxRayleighQuotient
          rw [pow_succ]
          field_simp
      _ ≤ (1 - ρ / 2) * (M_log ^ (k + 1) * maynardBoxIntegralJ k L x g) :=
          mul_le_mul_of_nonneg_right hratio_rho (le_of_lt hMJ_pos)
      _ = (1 - ρ / 2) * M_log ^ (k + 1) * maynardBoxIntegralJ k L x g := by ring
  exact ⟨hQ1_half, le_trans hray_step hQ2_lo⟩

/-- Single-scale `S₂` progression discrepancy bound after applying `PrimeThetaDistributionLevel θ`
at exponent `A = 2 ^ (4 * k) + 8 * k + 6`. -/
lemma maynard_singleScale_s2_progression_discrepancy_le {k L w b₀ R W X : ℕ} {T C_BV : ℝ}
    {h : Fin k → ℕ} {x : Fin (L + 1) → ℝ} {g : Fin L → ℝ} (m₀ : Fin k)
    (hR : 1 ≤ R) (hX4 : 4 ≤ X) (hw7 : 7 ≤ w) (hw_le_X : w ≤ X) (hb₀_lt : b₀ < W)
    (hR2_lt : R ^ 2 < X)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p)
    (hinj : Function.Injective h) (hdiam : ∀ i : Fin k, h i ≤ w)
    (havoid : ∀ m : ℕ, ∀ p ∈ (Finset.Icc 2 w).filter Nat.Prime, ∀ i : Fin k,
      ¬ (p ∣ (W * m + b₀ + h i)))
    (hx : IsSimplexPartition L T x) (hg_nn : ∀ j : Fin L, 0 ≤ g j)
    (hC_pos : 0 < C_BV)
    (hC1_le : totientAsymptoticConst 1 ≤ 1 + Real.log (X : ℝ))
    (hlogW_le : Real.log (4 * (W : ℝ)) ≤ 1 + Real.log (X : ℝ))
    (hBV_Y₂ :
      (∑ q ∈ Finset.Icc 1 (W * R ^ 2),
        maxChebyshevThetaAPError ((2 * W * X + b₀ + h m₀ : ℕ) : ℝ) q) ≤
      C_BV * ((2 * W * X + b₀ + h m₀ : ℕ) : ℝ) /
        (1 + Real.log ((2 * W * X + b₀ + h m₀ : ℕ) : ℝ)) ^ (2 ^ (4 * k) + 8 * k + 6))
    (hBV_Y₁ :
      (∑ q ∈ Finset.Icc 1 (W * R ^ 2),
        maxChebyshevThetaAPError ((W * X + b₀ + h m₀ - 1 : ℕ) : ℝ) q) ≤
      C_BV * ((W * X + b₀ + h m₀ - 1 : ℕ) : ℝ) /
        (1 + Real.log ((W * X + b₀ + h m₀ - 1 : ℕ) : ℝ)) ^ (2 ^ (4 * k) + 8 * k + 6)) :
    let lam := maynardSimplexLambda k L R W x g
    |(∑ m ∈ Finset.Icc X (2 * X),
        maynardTupleWeight k R h lam (W * m + b₀) *
          (if Nat.Prime (W * m + b₀ + h m₀) then
            Real.log ((W * m + b₀ + h m₀ : ℕ) : ℝ)
          else 0)) -
      (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) *
        maynardS2CoordQuadraticForm k R W m₀ lam| ≤
    (30 * ((2 : ℝ) ^ (4 * k)) * ((∑ j : Fin L, g j) ^ (2 * k)) *
      Real.sqrt (C_BV * (W : ℝ))) * (X : ℝ) / (1 + Real.log (X : ℝ)) := by
  let lam := maynardSimplexLambda k L R W x g
  let G := ∑ j : Fin L, g j
  let L_X := 1 + Real.log (X : ℝ)
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun j _ => hg_nn j
  have h2_dvd_W : 2 ∣ W := by
    rw [hW_eq]
    exact Finset.dvd_prod_of_mem (fun p => p)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩)
  have hW_pos : 1 ≤ W := by
    rw [hW_eq]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have hW_ge2 : 2 ≤ W := Nat.le_of_dvd hW_pos h2_dvd_W
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hLX_ge1 : 1 ≤ L_X := le_add_of_nonneg_right (Real.log_nonneg hX_ge1)
  have hLX_pos : 0 < L_X := lt_of_lt_of_le zero_lt_one hLX_ge1
  let Λ_max : ℝ := G ^ k * (totientAsymptoticConst 1 + Real.log (R : ℝ)) ^ (2 * k)
  have hΛ_nn : 0 ≤ Λ_max :=
    mul_nonneg (pow_nonneg hG_nn k)
      (pow_nonneg (add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl))
        (Real.log_nonneg (by exact_mod_cast hR))) _)
  have hsupp : ∀ d : Fin k → ℕ, d ∉ maynardSupportSet k R W → lam d = 0 := by
    intro d hd; unfold lam maynardSimplexLambda; exact if_neg hd
  have hcs := maynard_s2_progression_approx m₀ hR (by omega : 3 ≤ X) hR2_lt hW_eq hinj hdiam havoid
    hsupp hΛ_nn (fun d => abs_maynardSimplexLambda_le hR hx hg_nn d)
  dsimp only at hcs
  let Y₂ : ℝ := ((2 * W * X + b₀ + h m₀ : ℕ) : ℝ)
  let Y₁ : ℝ := ((W * X + b₀ + h m₀ - 1 : ℕ) : ℝ)
  have hY_nat_bds : X ≤ W * X + b₀ + h m₀ - 1 ∧
      W * X + b₀ + h m₀ - 1 ≤ 2 * W * X + b₀ + h m₀ ∧
      2 * W * X + b₀ + h m₀ ≤ 4 * W * X := by
    have hWX : 2 * X ≤ W * X := Nat.mul_le_mul_right X hW_ge2
    have h2WX : 2 * W * X = 2 * (W * X) := by ring
    have h4WX : 4 * W * X = 4 * (W * X) := by ring
    have hhm : h m₀ ≤ X := le_trans (hdiam m₀) hw_le_X
    have hhm_WX : h m₀ ≤ W * X := le_trans hhm (by omega)
    have hb_WX : b₀ ≤ W * X := le_trans (le_of_lt hb₀_lt) (Nat.le_mul_of_pos_right W (by omega))
    exact ⟨by omega, by omega, by omega⟩
  have hX_le_Y₁ : (X : ℝ) ≤ Y₁ := by dsimp [Y₁]; exact_mod_cast hY_nat_bds.1
  have hY₁_le_Y₂ : Y₁ ≤ Y₂ := by dsimp [Y₁, Y₂]; exact_mod_cast hY_nat_bds.2.1
  have hY₂_le_4WX : Y₂ ≤ 4 * (W : ℝ) * (X : ℝ) := by
    have h1 : Y₂ ≤ ((4 * W * X : ℕ) : ℝ) := by dsimp [Y₂]; exact_mod_cast hY_nat_bds.2.2
    push_cast at h1; exact h1
  have hR_le_X : (R : ℝ) ≤ (X : ℝ) := by
    have h1 : R ≤ R ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right R hR
    exact_mod_cast le_trans h1 (le_of_lt hR2_lt)
  have hR2_le_X : ((R ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast le_of_lt hR2_lt
  -- Bound each factor on the RHS of `hcs`
  have hΛ4_le : Λ_max ^ 4 ≤ G ^ (4 * k) * (2 : ℝ) ^ (8 * k) * L_X ^ (8 * k) := by
    have hlogR : Real.log (R : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hR) hR_le_X
    have hbase : totientAsymptoticConst 1 + Real.log (R : ℝ) ≤ 2 * L_X := by
      dsimp [L_X]; linarith only [hC1_le, hlogR]
    have hΛ_le : Λ_max ≤ G ^ k * (2 * L_X) ^ (2 * k) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀
          (add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl))
            (Real.log_nonneg (by exact_mod_cast hR)))
          hbase (2 * k))
        (pow_nonneg hG_nn k)
    calc Λ_max ^ 4 ≤ (G ^ k * (2 * L_X) ^ (2 * k)) ^ 4 := pow_le_pow_left₀ hΛ_nn hΛ_le 4
      _ = (G ^ k) ^ 4 * ((2 : ℝ) ^ (2 * k)) ^ 4 * (L_X ^ (2 * k)) ^ 4 := by
          rw [mul_pow, mul_pow]; ring
      _ = G ^ (4 * k) * (2 : ℝ) ^ (8 * k) * L_X ^ (8 * k) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul]
          congr 2 <;> ring
  have hR2_log_pow :
      (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (2 ^ (4 * k)) ≤ L_X ^ (2 ^ (4 * k)) := by
    have hR2_pos : 1 ≤ R ^ 2 := by rw [sq]; exact Nat.mul_pos hR hR
    have hl : 1 + Real.log ((R ^ 2 : ℕ) : ℝ) ≤ L_X := by
      dsimp [L_X]
      linarith [Real.log_le_log (Nat.cast_pos.mpr hR2_pos) hR2_le_X]
    exact pow_le_pow_left₀
      (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hR2_pos))) hl _
  have hY₂_div_W : Y₂ / (W : ℝ) ≤ 4 * (X : ℝ) := by
    have hW_pos_r : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW_pos
    rw [div_le_iff₀ hW_pos_r]
    linarith only [hY₂_le_4WX]
  have hY₂_pos : 0 < Y₂ := lt_of_lt_of_le hX_pos (le_trans hX_le_Y₁ hY₁_le_Y₂)
  have h4W_pos : (0 : ℝ) < 4 * (W : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hW_pos)
  have hC1_3log : totientAsymptoticConst 1 + 3 * Real.log Y₂ ≤ 7 * L_X := by
    have hlogY2 : Real.log Y₂ ≤ 2 * L_X := by
      have h1 : Real.log Y₂ ≤ Real.log (4 * (W : ℝ) * (X : ℝ)) :=
        Real.log_le_log hY₂_pos hY₂_le_4WX
      rw [Real.log_mul (ne_of_gt h4W_pos) (ne_of_gt hX_pos)] at h1
      dsimp [L_X] at hlogW_le ⊢
      linarith only [h1, hlogW_le]
    linarith only [hC1_le, hlogY2]
  let A_nat : ℕ := 2 ^ (4 * k) + 8 * k + 6
  have hE_sum_le :
      (∑ q ∈ Finset.Icc 1 (W * R ^ 2), maxChebyshevThetaAPError Y₂ q) +
        (∑ q ∈ Finset.Icc 1 (W * R ^ 2), maxChebyshevThetaAPError Y₁ q) ≤
      (8 * C_BV * (W : ℝ) * (X : ℝ)) / L_X ^ A_nat := by
    have hLY1 : L_X ≤ 1 + Real.log Y₁ := by
      dsimp [L_X]
      linarith [Real.log_le_log hX_pos hX_le_Y₁]
    have hLY2 : L_X ≤ 1 + Real.log Y₂ := by
      dsimp [L_X]
      linarith [Real.log_le_log hX_pos (le_trans hX_le_Y₁ hY₁_le_Y₂)]
    have hY₁_le_4WX : Y₁ ≤ 4 * (W : ℝ) * (X : ℝ) := le_trans hY₁_le_Y₂ hY₂_le_4WX
    have h2_le :
        C_BV * Y₂ / (1 + Real.log Y₂) ^ A_nat ≤ (4 * C_BV * (W : ℝ) * (X : ℝ)) / L_X ^ A_nat := by
      calc C_BV * Y₂ / (1 + Real.log Y₂) ^ A_nat
          ≤ C_BV * (4 * (W : ℝ) * (X : ℝ)) / (1 + Real.log Y₂) ^ A_nat :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hY₂_le_4WX (le_of_lt hC_pos))
              (pow_nonneg (le_trans (le_of_lt hLX_pos) hLY2) A_nat)
        _ = (4 * C_BV * (W : ℝ) * (X : ℝ)) / (1 + Real.log Y₂) ^ A_nat := by ring
        _ ≤ (4 * C_BV * (W : ℝ) * (X : ℝ)) / L_X ^ A_nat :=
            div_le_div_of_nonneg_left
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hC_pos))
                (Nat.cast_nonneg W)) (le_of_lt hX_pos))
              (pow_pos hLX_pos A_nat)
              (pow_le_pow_left₀ (le_of_lt hLX_pos) hLY2 A_nat)
    have h1_le :
        C_BV * Y₁ / (1 + Real.log Y₁) ^ A_nat ≤ (4 * C_BV * (W : ℝ) * (X : ℝ)) / L_X ^ A_nat := by
      calc C_BV * Y₁ / (1 + Real.log Y₁) ^ A_nat
          ≤ C_BV * (4 * (W : ℝ) * (X : ℝ)) / (1 + Real.log Y₁) ^ A_nat :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hY₁_le_4WX (le_of_lt hC_pos))
              (pow_nonneg (le_trans (le_of_lt hLX_pos) hLY1) A_nat)
        _ = (4 * C_BV * (W : ℝ) * (X : ℝ)) / (1 + Real.log Y₁) ^ A_nat := by ring
        _ ≤ (4 * C_BV * (W : ℝ) * (X : ℝ)) / L_X ^ A_nat :=
            div_le_div_of_nonneg_left
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hC_pos))
                (Nat.cast_nonneg W)) (le_of_lt hX_pos))
              (pow_pos hLX_pos A_nat)
              (pow_le_pow_left₀ (le_of_lt hLX_pos) hLY1 A_nat)
    have hsum8 :
        (4 * C_BV * (W : ℝ) * (X : ℝ)) / L_X ^ A_nat +
          (4 * C_BV * (W : ℝ) * (X : ℝ)) / L_X ^ A_nat =
        (8 * C_BV * (W : ℝ) * (X : ℝ)) / L_X ^ A_nat := by ring
    linarith only [hBV_Y₂, hBV_Y₁, h2_le, h1_le, hsum8]
  -- Multiply all 5 non-negative inequalities and cancel `L_X ^ (2^(4 k) + 8 k + 1)`
  let B_target : ℝ :=
    (30 * ((2 : ℝ) ^ (4 * k)) * (G ^ (2 * k)) * Real.sqrt (C_BV * (W : ℝ))) * (X : ℝ) / L_X
  have hB_nn : 0 ≤ B_target :=
    div_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
          (pow_nonneg hG_nn _)) (Real.sqrt_nonneg _))
        (le_of_lt hX_pos))
      (le_of_lt hLX_pos)
  have hprod12 :
      4 * Λ_max ^ 4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (2 ^ (4 * k)) ≤
        4 * (G ^ (4 * k) * (2 : ℝ) ^ (8 * k) * L_X ^ (8 * k)) * L_X ^ (2 ^ (4 * k)) := by
    have hR2_pos : 1 ≤ R ^ 2 := by rw [sq]; exact Nat.mul_pos hR hR
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hΛ4_le (by norm_num))
      hR2_log_pow
      (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hR2_pos))) _)
      (mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg (pow_nonneg hG_nn _) (pow_nonneg (by norm_num) _))
          (pow_nonneg (le_of_lt hLX_pos) _)))
  have hprod34 :
      (Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) ≤
        (4 * (X : ℝ)) * (7 * L_X) :=
    mul_le_mul hY₂_div_W hC1_3log
      (add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl))
        (mul_nonneg (by norm_num) (Real.log_nonneg (le_trans hX_ge1 (le_trans hX_le_Y₁ hY₁_le_Y₂)))))
      (mul_nonneg (by norm_num) (le_of_lt hX_pos))
  have hprod1234 :
      4 * Λ_max ^ 4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (2 ^ (4 * k)) *
        (Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) ≤
      (112 * G ^ (4 * k) * (2 : ℝ) ^ (8 * k) * (X : ℝ)) * L_X ^ (2 ^ (4 * k) + 8 * k + 1) := by
    have hlhs_assoc :
        4 * Λ_max ^ 4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (2 ^ (4 * k)) *
          (Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) =
        (4 * Λ_max ^ 4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (2 ^ (4 * k))) *
          ((Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂)) := by ring
    rw [hlhs_assoc]
    have hm := mul_le_mul hprod12 hprod34
      (mul_nonneg (div_nonneg (le_of_lt hY₂_pos) (Nat.cast_nonneg W))
        (add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl))
          (mul_nonneg (by norm_num) (Real.log_nonneg (le_trans hX_ge1 (le_trans hX_le_Y₁ hY₁_le_Y₂))))))
      (mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg (pow_nonneg hG_nn _) (pow_nonneg (by norm_num) _))
          (pow_nonneg (le_of_lt hLX_pos) _))) (pow_nonneg (le_of_lt hLX_pos) _))
    refine le_trans hm (le_of_eq ?_)
    have hexp_L : L_X ^ (8 * k) * L_X ^ (2 ^ (4 * k)) * L_X = L_X ^ (2 ^ (4 * k) + 8 * k + 1) := by
      rw [← pow_add, ← pow_succ]
      congr 1; omega
    calc (4 * (G ^ (4 * k) * (2 : ℝ) ^ (8 * k) * L_X ^ (8 * k)) * L_X ^ (2 ^ (4 * k))) *
            ((4 * (X : ℝ)) * (7 * L_X))
        = (112 * G ^ (4 * k) * (2 : ℝ) ^ (8 * k) * (X : ℝ)) *
            (L_X ^ (8 * k) * L_X ^ (2 ^ (4 * k)) * L_X) := by ring
      _ = _ := by rw [hexp_L]
  have hE_nn :
      0 ≤ (∑ q ∈ Finset.Icc 1 (W * R ^ 2), maxChebyshevThetaAPError Y₂ q) +
        (∑ q ∈ Finset.Icc 1 (W * R ^ 2), maxChebyshevThetaAPError Y₁ q) :=
    add_nonneg
      (Finset.sum_nonneg fun _ _ => maxChebyshevThetaAPError_nonneg Y₂ _)
      (Finset.sum_nonneg fun _ _ => maxChebyshevThetaAPError_nonneg Y₁ _)
  have hRHS_le_B2 :
      4 * Λ_max ^ 4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (2 ^ (4 * k)) *
        (Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) *
        ((∑ q ∈ Finset.Icc 1 (W * R ^ 2), maxChebyshevThetaAPError Y₂ q) +
          (∑ q ∈ Finset.Icc 1 (W * R ^ 2), maxChebyshevThetaAPError Y₁ q)) ≤
      B_target ^ 2 := by
    have hm5 := mul_le_mul hprod1234 hE_sum_le hE_nn
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hG_nn _))
          (pow_nonneg (by norm_num) _)) (le_of_lt hX_pos))
        (pow_nonneg (le_of_lt hLX_pos) _))
    refine le_trans hm5 ?_
    have hA_split : L_X ^ A_nat = L_X ^ (2 ^ (4 * k) + 8 * k + 1) * L_X ^ 5 := by
      dsimp [A_nat]; rw [← pow_add]
    have hLP_ne : L_X ^ (2 ^ (4 * k) + 8 * k + 1) ≠ 0 := ne_of_gt (pow_pos hLX_pos _)
    have hL5_ne : L_X ^ 5 ≠ 0 := ne_of_gt (pow_pos hLX_pos 5)
    have hL2_ne : L_X ^ 2 ≠ 0 := ne_of_gt (pow_pos hLX_pos 2)
    have hcancel :
        ((112 * G ^ (4 * k) * (2 : ℝ) ^ (8 * k) * (X : ℝ)) * L_X ^ (2 ^ (4 * k) + 8 * k + 1)) *
          ((8 * C_BV * (W : ℝ) * (X : ℝ)) / L_X ^ A_nat) =
        (896 * ((2 : ℝ) ^ (8 * k)) * G ^ (4 * k) * (C_BV * (W : ℝ)) * (X : ℝ) ^ 2) / L_X ^ 5 := by
      rw [hA_split]
      field_simp
      ring
    rw [hcancel]
    have hL2_le_L5 : L_X ^ 2 ≤ L_X ^ 5 := pow_le_pow_right₀ hLX_ge1 (by omega)
    have hB2_eq :
        B_target ^ 2 =
          (900 * ((2 : ℝ) ^ (8 * k)) * G ^ (4 * k) * (C_BV * (W : ℝ)) * (X : ℝ) ^ 2) / L_X ^ 2 := by
      dsimp [B_target]
      rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg (le_of_lt hC_pos) (Nat.cast_nonneg W)),
        ← pow_mul, ← pow_mul]
      congr 1
      have h8 : 4 * k * 2 = 8 * k := by omega
      have h4 : 2 * k * 2 = 4 * k := by omega
      rw [h8, h4]
      ring
    rw [hB2_eq]
    have h896_le_900 :
        896 * ((2 : ℝ) ^ (8 * k)) * G ^ (4 * k) * (C_BV * (W : ℝ)) * (X : ℝ) ^ 2 ≤
          900 * ((2 : ℝ) ^ (8 * k)) * G ^ (4 * k) * (C_BV * (W : ℝ)) * (X : ℝ) ^ 2 := by
      have hfac_nn : 0 ≤ ((2 : ℝ) ^ (8 * k)) * G ^ (4 * k) * (C_BV * (W : ℝ)) * (X : ℝ) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hG_nn _))
          (mul_nonneg (le_of_lt hC_pos) (Nat.cast_nonneg W))) (sq_nonneg _)
      nlinarith only [hfac_nn]
    exact le_trans
      (div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
          (pow_nonneg hG_nn _)) (mul_nonneg (le_of_lt hC_pos) (Nat.cast_nonneg W))) (sq_nonneg _))
        (pow_pos hLX_pos 2) hL2_le_L5)
      (div_le_div_of_nonneg_right h896_le_900 (pow_nonneg (le_of_lt hLX_pos) 2))
  dsimp only
  let D_err : ℝ :=
    (∑ m ∈ Finset.Icc X (2 * X),
      maynardTupleWeight k R h lam (W * m + b₀) *
        (if Nat.Prime (W * m + b₀ + h m₀) then
          Real.log ((W * m + b₀ + h m₀ : ℕ) : ℝ)
        else 0)) -
    (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) * maynardS2CoordQuadraticForm k R W m₀ lam
  have hsq_final : |D_err| ^ 2 ≤ B_target ^ 2 := by
    rw [sq_abs]
    exact le_trans hcs hRHS_le_B2
  change |D_err| ≤ B_target
  by_contra hgt
  push_neg at hgt
  have hstrict : B_target ^ 2 < |D_err| ^ 2 := by nlinarith only [hgt, hB_nn]
  linarith only [hsq_final, hstrict]

/-- Opaque-`W` Rayleigh assembly from coordinate `S₂` lower bounds and `S₁` upper bound:
summing the `k` coordinate `S₂` bounds, dividing by `Real.log (4 * W * X) ≥ 1`, and combining with
`S₁ ≤ (1 + η₁) * X * Q₁` yields `(c₃ * M_k) * S₁ ≤ ∑_{m ∈ [X, 2X]} ν_n * (∑_i 1_{Prime(W m + b₀ + h_i)})`. -/
lemma maynard_s2_prime_rayleigh_from_coord_bounds
    {k w b₀ R W X : ℕ} {c₁ c₂ c₃ η₁ ρ M_k I_k Q₁ K_E2 L_X S₁_sum : ℝ}
    {h : Fin k → ℕ} {lam : (Fin k → ℕ) → ℝ}
    (hX4 : 4 ≤ X) (hw_le_X : w ≤ X) (hW_pos : 1 ≤ W) (hW_ge2 : 2 ≤ W)
    (hb₀_lt : b₀ < W) (hR_ge1 : 1 ≤ R)
    (hdiam : ∀ i : Fin k, h i ≤ w)
    (hc₃_pos : 0 < c₃) (hc₂_gt : c₃ < c₂)
    (hη₁_pos : 0 < η₁) (hη₁_bound : η₁ ≤ (c₂ - c₃) / (4 * (c₃ + 1)))
    (hρ_lt : ρ < 1 / 8) (hc₂_le_c₁ρ : c₂ ≤ c₁ * (1 - 2 * ρ))
    (hM_pos : 0 < M_k) (hI_pos : 0 < I_k)
    (hQ1_half : (1 / 2) * I_k ≤ Q₁)
    (hKE2_nn : 0 ≤ K_E2) (hLX_pos : 0 < L_X)
    (hL_S2 : ((k : ℝ) * K_E2) / (((c₂ - c₃) / 2) * M_k * ((1 / 2) * I_k)) ≤ L_X)
    (hlogR_c₁ : c₁ * Real.log ((4 * W * X : ℕ) : ℝ) ≤ Real.log (R : ℝ))
    (hQ2_vs_Q1 :
      (1 - 2 * ρ) * M_k * (((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) * Q₁ ≤
        ∑ m₀ : Fin k, maynardS2CoordQuadraticForm k R W m₀ lam)
    (hS1_hi : S₁_sum ≤ (1 + η₁) * ((X : ℝ) * Q₁))
    (hs2_coord_lo : ∀ m₀ : Fin k,
      (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) * maynardS2CoordQuadraticForm k R W m₀ lam -
        K_E2 * (X : ℝ) / L_X ≤
      ∑ m ∈ Finset.Icc X (2 * X),
        maynardTupleWeight k R h lam (W * m + b₀) *
          (if Nat.Prime (W * m + b₀ + h m₀) then
            Real.log ((W * m + b₀ + h m₀ : ℕ) : ℝ)
          else 0)) :
    (c₃ * M_k) * S₁_sum ≤
      ∑ m ∈ Finset.Icc X (2 * X),
        maynardTupleWeight k R h lam (W * m + b₀) *
          (∑ i : Fin k, if Nat.Prime (W * m + b₀ + h i) then (1 : ℝ) else 0) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ1_pos : 0 < Q₁ := lt_of_lt_of_le (mul_pos (by norm_num) hI_pos) hQ1_half
  have hXQ1_pos : 0 < (X : ℝ) * Q₁ := mul_pos hX_pos hQ1_pos
  let S₂_log : Fin k → ℝ := fun m₀ =>
    ∑ m ∈ Finset.Icc X (2 * X),
      maynardTupleWeight k R h lam (W * m + b₀) *
        (if Nat.Prime (W * m + b₀ + h m₀) then
          Real.log ((W * m + b₀ + h m₀ : ℕ) : ℝ)
        else 0)
  let M_log : ℝ := ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ)
  have h4WX_ge16 : (16 : ℝ) ≤ ((4 * W * X : ℕ) : ℝ) := by
    have hWX8 : 8 ≤ W * X := le_trans (by omega : 8 ≤ 2 * 4) (Nat.mul_le_mul hW_ge2 hX4)
    have h4 : 4 * W * X = 4 * (W * X) := by ring
    have h16 : 16 ≤ 4 * W * X := by omega
    exact_mod_cast h16
  have hlog4WX_ge1 : (1 : ℝ) ≤ Real.log ((4 * W * X : ℕ) : ℝ) := by
    have he1 : Real.exp 1 ≤ ((4 * W * X : ℕ) : ℝ) :=
      le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith only [h4WX_ge16])
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he1
  have hlog4WX_pos : 0 < Real.log ((4 * W * X : ℕ) : ℝ) :=
    lt_of_lt_of_le zero_lt_one hlog4WX_ge1
  have hWX_Mlog :
      (X : ℝ) * Real.log (R : ℝ) ≤
        (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) * M_log := by
    dsimp [M_log]
    have htotW_ne : (Nat.totient W : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hW_pos))
    have hW_ne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsimpl :
        (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) * (((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) =
          ((X : ℝ) + 1 / (W : ℝ)) * Real.log (R : ℝ) := by
      push_cast
      field_simp
    rw [hsimpl]
    have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR_ge1)
    have hinvW_nn : 0 ≤ 1 / (W : ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg W)
    nlinarith only [hlogR_nn, hinvW_nn]
  have hmain_c₂ :
      c₂ * M_k * ((X : ℝ) * Q₁) ≤
        ((((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) *
          (∑ m₀ : Fin k, maynardS2CoordQuadraticForm k R W m₀ lam)) /
          Real.log ((4 * W * X : ℕ) : ℝ) := by
    have h1m2ρ_nn : 0 ≤ 1 - 2 * ρ := by linarith only [hρ_lt]
    rw [le_div_iff₀ hlog4WX_pos]
    calc c₂ * M_k * ((X : ℝ) * Q₁) * Real.log ((4 * W * X : ℕ) : ℝ)
        ≤ (c₁ * (1 - 2 * ρ)) * M_k * ((X : ℝ) * Q₁) * Real.log ((4 * W * X : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc₂_le_c₁ρ (le_of_lt hM_pos))
              (le_of_lt hXQ1_pos))
            (le_of_lt hlog4WX_pos)
      _ = ((1 - 2 * ρ) * M_k * Q₁) * ((X : ℝ) * (c₁ * Real.log ((4 * W * X : ℕ) : ℝ))) := by ring
      _ ≤ ((1 - 2 * ρ) * M_k * Q₁) * ((X : ℝ) * Real.log (R : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlogR_c₁ (le_of_lt hX_pos))
            (mul_nonneg (mul_nonneg h1m2ρ_nn (le_of_lt hM_pos)) (le_of_lt hQ1_pos))
      _ ≤ ((1 - 2 * ρ) * M_k * Q₁) * ((((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) * M_log) :=
          mul_le_mul_of_nonneg_left hWX_Mlog
            (mul_nonneg (mul_nonneg h1m2ρ_nn (le_of_lt hM_pos)) (le_of_lt hQ1_pos))
      _ = (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) * ((1 - 2 * ρ) * M_k * M_log * Q₁) := by ring
      _ ≤ (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) *
            (∑ m₀ : Fin k, maynardS2CoordQuadraticForm k R W m₀ lam) :=
          mul_le_mul_of_nonneg_left hQ2_vs_Q1
            (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have herr_c₂₃ :
      (((k : ℝ) * K_E2 * (X : ℝ) / L_X)) / Real.log ((4 * W * X : ℕ) : ℝ) ≤
        ((c₂ - c₃) / 2) * M_k * ((X : ℝ) * Q₁) := by
    have hnum_nn : 0 ≤ (k : ℝ) * K_E2 * (X : ℝ) / L_X :=
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hKE2_nn) (le_of_lt hX_pos)) (le_of_lt hLX_pos)
    have hdiv1 : (((k : ℝ) * K_E2 * (X : ℝ) / L_X)) / Real.log ((4 * W * X : ℕ) : ℝ) ≤
        ((k : ℝ) * K_E2 * (X : ℝ)) / L_X := by
      calc (((k : ℝ) * K_E2 * (X : ℝ) / L_X)) / Real.log ((4 * W * X : ℕ) : ℝ)
          ≤ (((k : ℝ) * K_E2 * (X : ℝ) / L_X)) / 1 :=
            div_le_div_of_nonneg_left hnum_nn zero_lt_one hlog4WX_ge1
        _ = ((k : ℝ) * K_E2 * (X : ℝ)) / L_X := by ring
    have hden_pos : 0 < ((c₂ - c₃) / 2) * M_k * ((1 / 2) * I_k) :=
      mul_pos (mul_pos (by linarith only [hc₂_gt]) hM_pos) (mul_pos (by norm_num) hI_pos)
    have hmul_S2 : (k : ℝ) * K_E2 ≤ L_X * (((c₂ - c₃) / 2) * M_k * ((1 / 2) * I_k)) :=
      (div_le_iff₀ hden_pos).mp hL_S2
    have hquot_le : ((k : ℝ) * K_E2) / L_X ≤ ((c₂ - c₃) / 2) * M_k * ((1 / 2) * I_k) :=
      (div_le_iff₀ hLX_pos).mpr
        (by linarith only [hmul_S2, mul_comm L_X (((c₂ - c₃) / 2) * M_k * ((1 / 2) * I_k))])
    calc (((k : ℝ) * K_E2 * (X : ℝ) / L_X)) / Real.log ((4 * W * X : ℕ) : ℝ)
        ≤ (((k : ℝ) * K_E2) / L_X) * (X : ℝ) := by
          linarith only [hdiv1, show ((k : ℝ) * K_E2 * (X : ℝ)) / L_X = (((k : ℝ) * K_E2) / L_X) * (X : ℝ) by ring]
      _ ≤ (((c₂ - c₃) / 2) * M_k * ((1 / 2) * I_k)) * (X : ℝ) :=
          mul_le_mul_of_nonneg_right hquot_le (le_of_lt hX_pos)
      _ = ((c₂ - c₃) / 2) * M_k * ((X : ℝ) * ((1 / 2) * I_k)) := by ring
      _ ≤ ((c₂ - c₃) / 2) * M_k * ((X : ℝ) * Q₁) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hQ1_half (le_of_lt hX_pos))
            (mul_nonneg (by linarith only [hc₂_gt]) (le_of_lt hM_pos))
  have hS2_prime_ge_log :
      (∑ m₀ : Fin k, S₂_log m₀) / Real.log ((4 * W * X : ℕ) : ℝ) ≤
        ∑ m ∈ Finset.Icc X (2 * X),
          maynardTupleWeight k R h lam (W * m + b₀) *
            (∑ i : Fin k, if Nat.Prime (W * m + b₀ + h i) then (1 : ℝ) else 0) := by
    have hswap_sum :
        (∑ m₀ : Fin k, S₂_log m₀) =
          ∑ m ∈ Finset.Icc X (2 * X),
            maynardTupleWeight k R h lam (W * m + b₀) *
              (∑ m₀ : Fin k,
                if Nat.Prime (W * m + b₀ + h m₀) then
                  Real.log ((W * m + b₀ + h m₀ : ℕ) : ℝ)
                else 0) := by
      dsimp [S₂_log]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
    rw [hswap_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_hi : m ≤ 2 * X := (Finset.mem_Icc.mp hm).2
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (maynardTupleWeight_nonneg k R h lam _)
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun m₀ _ => ?_
    by_cases hpr : Nat.Prime (W * m + b₀ + h m₀)
    · rw [if_pos hpr, if_pos hpr]
      have hWX : 2 * X ≤ W * X := Nat.mul_le_mul_right X hW_ge2
      have h2WX : 2 * W * X = 2 * (W * X) := by ring
      have h4WX : 4 * W * X = 4 * (W * X) := by ring
      have hhm : h m₀ ≤ X := le_trans (hdiam m₀) hw_le_X
      have hhm_WX : h m₀ ≤ W * X := le_trans hhm (by omega)
      have hb_WX : b₀ ≤ W * X := le_trans (le_of_lt hb₀_lt) (Nat.le_mul_of_pos_right W (by omega))
      have hWm : W * m ≤ 2 * W * X := by
        calc W * m ≤ W * (2 * X) := Nat.mul_le_mul_left W hm_hi
          _ = 2 * W * X := by ring
      have hle_4WX : ((W * m + b₀ + h m₀ : ℕ) : ℝ) ≤ ((4 * W * X : ℕ) : ℝ) := by
        exact_mod_cast (by omega : W * m + b₀ + h m₀ ≤ 4 * W * X)
      exact (div_le_one hlog4WX_pos).mpr
        (Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hle_4WX)
    · rw [if_neg hpr, if_neg hpr, zero_div]
  have hsum_s2_lo :
      ((((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) *
        (∑ m₀ : Fin k, maynardS2CoordQuadraticForm k R W m₀ lam) -
        ((k : ℝ) * K_E2 * (X : ℝ) / L_X)) / Real.log ((4 * W * X : ℕ) : ℝ) ≤
      (∑ m₀ : Fin k, S₂_log m₀) / Real.log ((4 * W * X : ℕ) : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog4WX_pos)
    have hsum_m := Finset.sum_le_sum (fun m₀ (_ : m₀ ∈ (Finset.univ : Finset (Fin k))) => hs2_coord_lo m₀)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum_m
    linarith only [hsum_m, show (k : ℝ) * (K_E2 * (X : ℝ) / L_X) = (k : ℝ) * K_E2 * (X : ℝ) / L_X by ring]
  have hc3_eta : c₃ * (1 + η₁) ≤ c₂ - (c₂ - c₃) / 2 := by
    have h2 : c₃ * η₁ ≤ (c₃ + 1) * ((c₂ - c₃) / (4 * (c₃ + 1))) := by
      calc c₃ * η₁ ≤ (c₃ + 1) * η₁ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (le_of_lt hη₁_pos)
        _ ≤ (c₃ + 1) * ((c₂ - c₃) / (4 * (c₃ + 1))) :=
            mul_le_mul_of_nonneg_left hη₁_bound (by linarith only [hc₃_pos])
    have hc31_ne : c₃ + 1 ≠ 0 := ne_of_gt (by linarith only [hc₃_pos])
    have h3 : (c₃ + 1) * ((c₂ - c₃) / (4 * (c₃ + 1))) = (c₂ - c₃) / 4 := by
      field_simp
    rw [h3] at h2
    linarith only [h2, hc₂_gt, show c₃ * (1 + η₁) = c₃ + c₃ * η₁ by ring]
  have hsub_div :
      ((((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) *
        (∑ m₀ : Fin k, maynardS2CoordQuadraticForm k R W m₀ lam) -
        ((k : ℝ) * K_E2 * (X : ℝ) / L_X)) / Real.log ((4 * W * X : ℕ) : ℝ) =
      ((((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) *
        (∑ m₀ : Fin k, maynardS2CoordQuadraticForm k R W m₀ lam)) /
        Real.log ((4 * W * X : ℕ) : ℝ) -
      (((k : ℝ) * K_E2 * (X : ℝ) / L_X)) / Real.log ((4 * W * X : ℕ) : ℝ) :=
    sub_div _ _ _
  have hmid_lo :
      (c₂ - (c₂ - c₃) / 2) * M_k * ((X : ℝ) * Q₁) ≤
        (∑ m₀ : Fin k, S₂_log m₀) / Real.log ((4 * W * X : ℕ) : ℝ) := by
    rw [hsub_div] at hsum_s2_lo
    linarith only [hmain_c₂, herr_c₂₃, hsum_s2_lo,
      show (c₂ - (c₂ - c₃) / 2) * M_k * ((X : ℝ) * Q₁) =
        c₂ * M_k * ((X : ℝ) * Q₁) - ((c₂ - c₃) / 2) * M_k * ((X : ℝ) * Q₁) by ring]
  calc (c₃ * M_k) * S₁_sum
      ≤ (c₃ * M_k) * ((1 + η₁) * ((X : ℝ) * Q₁)) :=
        mul_le_mul_of_nonneg_left hS1_hi (mul_nonneg (le_of_lt hc₃_pos) (le_of_lt hM_pos))
    _ = (c₃ * (1 + η₁)) * M_k * ((X : ℝ) * Q₁) := by ring
    _ ≤ (c₂ - (c₂ - c₃) / 2) * M_k * ((X : ℝ) * Q₁) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc3_eta (le_of_lt hM_pos))
          (le_of_lt hXQ1_pos)
    _ ≤ _ := le_trans hmid_lo hS2_prime_ge_log

/-- **End-to-End Asymptotic `W`-Tricked Sieve Transfer from `PrimeThetaDistributionLevel θ`**:
For any dimension `k ≥ 2`, bin count `L ≥ 1`, positive distribution level `0 < θ ≤ 1 / 2`, tolerance
`0 < ε < θ / 2`, admissible `k`-tuple `h : Fin k → ℕ`, simplex partition `IsSimplexPartition L T x`,
and nonnegative step profile `g : Fin L → ℝ` with `0 < maynardBoxRayleighQuotient k L x g`:
assuming `PrimeThetaDistributionLevel θ`, there exist a pre-sieve prime cutoff `w ≥ 7`,
`W = ∏_{p ≤ w} p`, an admissible `W`-trick residue `b₀ < W`, and a scale threshold `X₀ ≥ 4` such
that for **every** `X ≥ X₀`, setting `R := Nat.floor ((X : ℝ) ^ (θ / 2 - ε / 4))` and
`lam := maynardSimplexLambda k L R W x g`:
1. `(R : ℝ) ^ 2 ≤ (X : ℝ) ^ θ` and `R ^ 2 < X`;
2. `0 < ∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀)`;
3. `((θ / 2 - ε) * maynardBoxRayleighQuotient k L x g) *
      (∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀)) ≤
    ∑ m ∈ Finset.Icc X (2 * X),
      maynardTupleWeight k R h lam (W * m + b₀) *
        (∑ i : Fin k, if Nat.Prime (W * m + b₀ + h i) then (1 : ℝ) else 0)`. -/
theorem maynard_asymptotic_wTrick_transfer_of_primeThetaDistributionLevel
    {k L : ℕ} {θ ε T : ℝ} {h : Fin k → ℕ} {x : Fin (L + 1) → ℝ} {g : Fin L → ℝ}
    (hk : 2 ≤ k) (hL : 1 ≤ L)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 2)
    (hε_pos : 0 < ε) (hε_lt : ε < θ / 2)
    (hadm : IsAdmissibleTuple k h)
    (hx : IsSimplexPartition L T x) (hg_nn : ∀ j : Fin L, 0 ≤ g j)
    (hM_pos : 0 < maynardBoxRayleighQuotient k L x g)
    (hDist : PrimeThetaDistributionLevel θ) :
    ∃ (w W b₀ X₀ : ℕ),
      W = (∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p) ∧
      4 ≤ X₀ ∧
      (∀ m : ℕ, ∀ p ∈ (Finset.Icc 2 w).filter Nat.Prime, ∀ i : Fin k,
        ¬ (p ∣ (W * m + b₀ + h i))) ∧
      ∀ X : ℕ, X₀ ≤ X →
        ∃ (R : ℕ) (lam : (Fin k → ℕ) → ℝ),
          (R : ℝ) ^ 2 ≤ (X : ℝ) ^ θ ∧
          R ^ 2 < X ∧
          0 < (∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀)) ∧
          ((θ / 2 - ε) * maynardBoxRayleighQuotient k L x g) *
              (∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀)) ≤
            ∑ m ∈ Finset.Icc X (2 * X),
              maynardTupleWeight k R h lam (W * m + b₀) *
                (∑ i : Fin k, if Nat.Prime (W * m + b₀ + h i) then (1 : ℝ) else 0) := by
  have hk1 : 1 ≤ k := by omega
  rcases maynardBoxIntegral_pos_of_rayleigh_pos hx hM_pos with ⟨hI_pos, hJ_pos⟩
  let I_k := maynardBoxIntegralI k L x g
  let J_k := maynardBoxIntegralJ k L x g
  let M_k := maynardBoxRayleighQuotient k L x g
  let G := ∑ j : Fin L, g j
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun j _ => hg_nn j
  -- Step 1: Rungs `c₃ = θ / 2 - ε < c₂ < c₁ < c < θ / 2`, relative gap `ρ = ε / (4 * θ)`, and `δ`
  let c : ℝ := θ / 2 - ε / 4
  let c₁ : ℝ := θ / 2 - ε / 2
  let c₂ : ℝ := θ / 2 - (3 / 4) * ε
  let c₃ : ℝ := θ / 2 - ε
  have hc₃_pos : 0 < c₃ := by dsimp [c₃]; linarith only [hε_lt]
  have hc₂_gt : c₃ < c₂ := by dsimp [c₂, c₃]; linarith only [hε_pos]
  have hc₁_gt : c₂ < c₁ := by dsimp [c₁, c₂]; linarith only [hε_pos]
  have hc_gt : c₁ < c := by dsimp [c, c₁]; linarith only [hε_pos]
  have hc_pos : 0 < c := lt_trans (lt_trans (lt_trans hc₃_pos hc₂_gt) hc₁_gt) hc_gt
  have h2c_le_θ : 2 * c ≤ θ := by dsimp [c]; linarith only [hε_pos]
  have h2c_le_half : 2 * c ≤ 1 / 2 := le_trans h2c_le_θ hθ_le
  let ρ : ℝ := ε / (4 * θ)
  have hρ_pos : 0 < ρ := div_pos hε_pos (by linarith only [hθ_pos])
  have hρ_lt : ρ < 1 / 8 := by
    dsimp [ρ]
    rw [div_lt_div_iff₀ (by linarith only [hθ_pos]) (by norm_num)]
    linarith only [hε_lt]
  have hc₂_le_c₁ρ : c₂ ≤ c₁ * (1 - 2 * ρ) := by
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ_pos
    have hid : c₁ * (1 - 2 * ρ) - c₂ = ε ^ 2 / (4 * θ) := by
      dsimp [c₁, c₂, ρ]
      field_simp
      ring
    have hsq_pos : 0 ≤ ε ^ 2 / (4 * θ) := div_nonneg (sq_nonneg ε) (by linarith only [hθ_pos])
    linarith only [hid, hsq_pos]
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := min (1 / (4 * ((k + 1 : ℕ) : ℝ))) (ρ / (4 * ((k + 1 : ℕ) : ℝ)))
  have hδ_pos : 0 < δ :=
    lt_min (div_pos one_pos (by linarith only [hk1_pos]))
      (div_pos hρ_pos (by linarith only [hk1_pos]))
  have hk1δ : ((k + 1 : ℕ) : ℝ) * δ ≤ ρ / 4 := by
    calc ((k + 1 : ℕ) : ℝ) * δ
        ≤ ((k + 1 : ℕ) : ℝ) * (ρ / (4 * ((k + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hk1_pos)
      _ = ρ / 4 := by have hne := ne_of_gt hk1_pos; field_simp
  -- Step 2: Fix `w`, `W`, and `b₀ < W` independent of `X`!
  let h_sup : ℕ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ h
  let w_req₁ : ℝ := (4 * (k : ℝ) ^ 2) ^ 2
  let w_req₂ : ℝ := ((6 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k * G ^ (2 * k)) / ((ρ / 4) * I_k)) ^ 2
  let w_req₃ : ℝ := (((k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k + 5) * G ^ (2 * k)) / ((ρ / 4) * J_k)) ^ 2
  obtain ⟨w_raw, hw_raw⟩ := exists_nat_gt
    (max (max (7 : ℝ) (h_sup : ℝ)) (max w_req₁ (max w_req₂ w_req₃)))
  let w : ℕ := max w_raw (max 7 h_sup)
  have hw7 : 7 ≤ w := le_trans (le_max_left 7 h_sup) (le_max_right w_raw _)
  have hdiam : ∀ i : Fin k, h i ≤ w := fun i =>
    le_trans (Finset.le_sup' h (Finset.mem_univ i))
      (le_trans (le_max_right 7 h_sup) (le_max_right w_raw _))
  have hw_gt_reqs : max w_req₁ (max w_req₂ w_req₃) < (w : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _)
      (lt_of_lt_of_le hw_raw (by exact_mod_cast le_max_left w_raw (max 7 h_sup)))
  have hw_sqrt_pos : 0 < Real.sqrt (w : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hkw : 2 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ) ≤ 1 / 2 := by
    have h1 : (4 * (k : ℝ) ^ 2) ^ 2 ≤ (w : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_max_left _ _) hw_gt_reqs)
    have h2 : 4 * (k : ℝ) ^ 2 ≤ Real.sqrt (w : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * (k : ℝ) ^ 2)]
      exact Real.sqrt_le_sqrt h1
    rw [div_le_iff₀ hw_sqrt_pos]
    linarith only [h2]
  have hw_I :
      (6 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k * G ^ (2 * k)) / Real.sqrt (w : ℝ) ≤ (ρ / 4) * I_k := by
    have hden_pos : 0 < (ρ / 4) * I_k := mul_pos (by linarith only [hρ_pos]) hI_pos
    have h1 : w_req₂ ≤ (w : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hw_gt_reqs)
    have hnum_nn : 0 ≤ 6 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k * G ^ (2 * k) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (by norm_num) _))
        (pow_nonneg hG_nn _)
    have h2 : (6 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k * G ^ (2 * k)) / ((ρ / 4) * I_k) ≤ Real.sqrt (w : ℝ) := by
      rw [← Real.sqrt_sq (div_nonneg hnum_nn (le_of_lt hden_pos))]
      exact Real.sqrt_le_sqrt h1
    rw [div_le_iff₀ hw_sqrt_pos]
    have h3 := (div_le_iff₀ hden_pos).mp h2
    linarith only [h3, mul_comm ((ρ / 4) * I_k) (Real.sqrt (w : ℝ))]
  have hw_J :
      ((k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k + 5) * G ^ (2 * k)) / Real.sqrt (w : ℝ) ≤ (ρ / 4) * J_k := by
    have hden_pos : 0 < (ρ / 4) * J_k := mul_pos (by linarith only [hρ_pos]) hJ_pos
    have h1 : w_req₃ ≤ (w : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hw_gt_reqs)
    have hnum_nn : 0 ≤ (k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k + 5) * G ^ (2 * k) :=
      mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg k) 3) (pow_nonneg (by norm_num) _))
        (pow_nonneg hG_nn _)
    have h2 : ((k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k + 5) * G ^ (2 * k)) / ((ρ / 4) * J_k) ≤
        Real.sqrt (w : ℝ) := by
      rw [← Real.sqrt_sq (div_nonneg hnum_nn (le_of_lt hden_pos))]
      exact Real.sqrt_le_sqrt h1
    rw [div_le_iff₀ hw_sqrt_pos]
    have h3 := (div_le_iff₀ hden_pos).mp h2
    linarith only [h3, mul_comm ((ρ / 4) * J_k) (Real.sqrt (w : ℝ))]
  let P_w := (Finset.Icc 2 w).filter Nat.Prime
  let W : ℕ := ∏ p ∈ P_w, p
  have hP_w_pr : ∀ p ∈ P_w, Nat.Prime p := fun _ hp => (Finset.mem_filter.mp hp).2
  obtain ⟨_, b₀, hb₀_lt, havoid⟩ := exists_wTrick_admissible_progression hadm P_w hP_w_pr
  have hW_pos : 1 ≤ W :=
    Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (hP_w_pr p hp).pos)
  have h2_dvd_W : 2 ∣ W :=
    Finset.dvd_prod_of_mem (fun p => p)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩)
  have hW_ge2 : 2 ≤ W := Nat.le_of_dvd hW_pos h2_dvd_W
  -- Step 3: Invoke `PrimeThetaDistributionLevel θ` at `A_nat = 2 ^ (4 * k) + 8 * k + 6`
  let A_nat : ℕ := 2 ^ (4 * k) + 8 * k + 6
  have hA_pos : (0 : ℝ) < (A_nat : ℝ) :=
    Nat.cast_pos.mpr (Nat.add_pos_right (2 ^ (4 * k) + 8 * k) (by omega))
  obtain ⟨B_BV, hB_nn, C_BV, hC_pos, hBV_all⟩ := hDist (A_nat : ℝ) hA_pos
  obtain ⟨C_B, hCB_pos, hCB_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow hB_nn (by linarith only [hε_pos] : 0 < ε / 4)
  obtain ⟨C_L1, hCL1_pos, hCL1_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow (B := ((6 * k : ℕ) : ℝ)) (Nat.cast_nonneg _)
      (by norm_num : (0 : ℝ) < 1 / 4)
  -- Step 4: Assemble the single master `Real.log (X : ℝ) ≥ L_thresh` threshold!
  have htotW_ratio_pos : 0 < (Nat.totient W : ℝ) / (W : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hW_pos)) (Nat.cast_pos.mpr hW_pos)
  have hw_min_pos : 0 < simplexMinBinWidth hL x := (simplexMinBinWidth_bounds hL hx).1
  let M_req : ℝ :=
    max 1 (max (totientAsymptoticConst W)
      ((2 * totientAsymptoticConst W) / (δ * simplexMinBinWidth hL x)))
  let L_req_M : ℝ :=
    (M_req / ((Nat.totient W : ℝ) / (W : ℝ)) + Real.log 2) / c
  let L_req_c₁ : ℝ :=
    (Real.log 2 + c₁ * Real.log (4 * (W : ℝ))) / (ε / 4)
  let K_mod : ℝ := (W : ℝ) * C_B * (4 * (W : ℝ)) ^ (ε / 4)
  have hK_mod_pos : 0 < K_mod :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hW_pos) hCB_pos)
      (Real.rpow_pos_of_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hW_pos)) _)
  let L_req_mod : ℝ := Real.log K_mod / (ε / 4)
  let η₁ : ℝ := min (1 / 2) ((c₂ - c₃) / (4 * (c₃ + 1)))
  have hη₁_pos : 0 < η₁ :=
    lt_min (by norm_num)
      (div_pos (by linarith only [hc₂_gt]) (by linarith only [hc₃_pos]))
  let K_S1 : ℝ :=
    (2 * (G ^ (2 * k) + 1) * (2 : ℝ) ^ (4 * k) * C_L1) / (η₁ * ((1 / 2) * I_k))
  have hKS1_pos : 0 < K_S1 :=
    div_pos
      (mul_pos (mul_pos (mul_pos (by norm_num)
        (add_pos_of_nonneg_of_pos (pow_nonneg hG_nn (2 * k)) zero_lt_one))
        (pow_pos (by norm_num) _)) hCL1_pos)
      (mul_pos hη₁_pos (mul_pos (by norm_num) hI_pos))
  let L_req_S1 : ℝ := 4 * Real.log K_S1
  let K_E2 : ℝ := 30 * ((2 : ℝ) ^ (4 * k)) * (G ^ (2 * k)) * Real.sqrt (C_BV * (W : ℝ))
  let L_req_S2 : ℝ :=
    ((k : ℝ) * K_E2) / (((c₂ - c₃) / 2) * M_k * ((1 / 2) * I_k))
  let L_req_aux : ℝ := max (totientAsymptoticConst 1) (Real.log (4 * (W : ℝ)))
  let L_thresh : ℝ :=
    max (max L_req_M L_req_c₁) (max (max L_req_mod L_req_S1) (max L_req_S2 L_req_aux))
  obtain ⟨X₀_raw, hX₀_raw⟩ :=
    exists_nat_gt (max ((max 4 w : ℕ) : ℝ) (Real.exp L_thresh))
  let X₀ : ℕ := max X₀_raw (max 4 w)
  have hX₀4 : 4 ≤ X₀ := le_trans (le_max_left 4 w) (le_max_right X₀_raw _)
  refine ⟨w, W, b₀, X₀, rfl, hX₀4, havoid, fun X hX_ge => ?_⟩
  have hX4 : 4 ≤ X := le_trans hX₀4 hX_ge
  have hw_le_X : w ≤ X :=
    le_trans (le_trans (le_max_right 4 w) (le_max_right X₀_raw _)) hX_ge
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_gt : L_thresh < Real.log (X : ℝ) := by
    have hexp_lt : Real.exp L_thresh < (X : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _)
        (lt_of_lt_of_le hX₀_raw (by exact_mod_cast le_trans (le_max_left X₀_raw _) hX_ge))
    rw [← Real.log_exp L_thresh]
    exact Real.log_lt_log (Real.exp_pos L_thresh) hexp_lt
  have hL_M : L_req_M ≤ Real.log (X : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlogX_gt)
  have hL_c₁ : L_req_c₁ ≤ Real.log (X : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlogX_gt)
  have hL_mod : L_req_mod ≤ Real.log (X : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hlogX_gt)
  have hL_S1 : L_req_S1 ≤ Real.log (X : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hlogX_gt)
  have hL_S2 : L_req_S2 ≤ Real.log (X : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hlogX_gt)
  have hL_aux : L_req_aux ≤ Real.log (X : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hlogX_gt)
  -- Define `R := Nat.floor ((X : ℝ) ^ c)` and `lam := maynardSimplexLambda k L R W x g`
  let R : ℕ := Nat.floor ((X : ℝ) ^ c)
  let lam := maynardSimplexLambda k L R W x g
  refine ⟨R, lam, ?_, ?_, ?_⟩
  · -- (1a) `(R : ℝ) ^ 2 ≤ (X : ℝ) ^ θ`
    have hR_le : (R : ℝ) ≤ (X : ℝ) ^ c :=
      Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hX_pos c))
    calc (R : ℝ) ^ 2 ≤ ((X : ℝ) ^ c) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le 2
      _ = (X : ℝ) ^ (c * (2 : ℝ)) := by
          rw [← Real.rpow_natCast ((X : ℝ) ^ c) 2, ← Real.rpow_mul (le_of_lt hX_pos)]
          norm_num
      _ ≤ (X : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [h2c_le_θ])
  · -- (1b) `R ^ 2 < X`
    have hR_le : (R : ℝ) ≤ (X : ℝ) ^ c :=
      Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hX_pos c))
    have hR2_le_sqrt : ((R ^ 2 : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Nat.cast_pow, Real.sqrt_eq_rpow]
      calc (R : ℝ) ^ 2 ≤ ((X : ℝ) ^ c) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le 2
        _ = (X : ℝ) ^ (c * (2 : ℝ)) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ c) 2, ← Real.rpow_mul (le_of_lt hX_pos)]
            norm_num
        _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [h2c_le_half])
    have hsqrt_lt_X : Real.sqrt (X : ℝ) < (X : ℝ) := by
      have hs2 : (2 : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hX4)
      have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hX_pos)
      nlinarith only [hs2, hsq]
    exact Nat.cast_lt.mp (lt_of_le_of_lt hR2_le_sqrt hsqrt_lt_X)
  · -- (2) & (3): Positivity and discrete Rayleigh lower bound `((θ / 2 - ε) * M_k) * S₁_sum ≤ S₂_prime`
    -- First deduce `(X : ℝ) ^ c ≥ 2`, `1 ≤ R`, `Real.log R ≥ c * Real.log X - Real.log 2`, and `M_log ≥ M_req`
    have hc_logX : M_req / ((Nat.totient W : ℝ) / (W : ℝ)) + Real.log 2 ≤ c * Real.log (X : ℝ) := by
      have h1 := (div_le_iff₀ hc_pos).mp hL_M
      linarith only [h1, mul_comm (Real.log (X : ℝ)) c]
    have hMreq_ge1 : 1 ≤ M_req := le_max_left 1 _
    have hXc_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ c := by
      have hlog2_le : Real.log 2 ≤ Real.log (X : ℝ) * c := by
        have hpos_q : 0 ≤ M_req / ((Nat.totient W : ℝ) / (W : ℝ)) :=
          div_nonneg (le_trans zero_le_one hMreq_ge1) (le_of_lt htotW_ratio_pos)
        linarith only [hc_logX, hpos_q, mul_comm c (Real.log (X : ℝ))]
      rw [Real.rpow_def_of_pos hX_pos, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr hlog2_le
    have hR_ge1 : 1 ≤ R := by
      dsimp [R]
      exact (Nat.one_le_floor_iff ((X : ℝ) ^ c)).mpr (le_trans (by norm_num) hXc_ge2)
    have hR_half_Xc : (1 / 2) * (X : ℝ) ^ c ≤ (R : ℝ) := by
      have hlt : (X : ℝ) ^ c - 1 < (R : ℝ) := Nat.sub_one_lt_floor ((X : ℝ) ^ c)
      linarith only [hlt, hXc_ge2]
    have hlogR_lo : c * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (R : ℝ) := by
      have hhalf_pos : 0 < (1 / 2 : ℝ) * (X : ℝ) ^ c :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos hX_pos c)
      have h1 := Real.log_le_log hhalf_pos hR_half_Xc
      rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hX_pos c)),
        Real.log_rpow hX_pos c, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h1
      linarith only [h1]
    let M_log : ℝ := ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ)
    have hM_ge_req : M_req ≤ M_log := by
      have h1 : M_req / ((Nat.totient W : ℝ) / (W : ℝ)) ≤ Real.log (R : ℝ) := by
        linarith only [hc_logX, hlogR_lo]
      have h2 := (div_le_iff₀ htotW_ratio_pos).mp h1
      dsimp [M_log]
      linarith only [h2, mul_comm (Real.log (R : ℝ)) ((Nat.totient W : ℝ) / (W : ℝ))]
    have hM_ge_one : 1 ≤ M_log := le_trans (le_max_left 1 _) hM_ge_req
    have hM_ge_const : totientAsymptoticConst W ≤ M_log :=
      le_trans (le_trans (le_max_left _ _) (le_max_right 1 _)) hM_ge_req
    have hδ_bin : 2 * totientAsymptoticConst W ≤ δ * M_log * simplexMinBinWidth hL x := by
      have h1 : (2 * totientAsymptoticConst W) / (δ * simplexMinBinWidth hL x) ≤ M_log :=
        le_trans (le_trans (le_max_right _ _) (le_max_right 1 _)) hM_ge_req
      have h2 := (div_le_iff₀ (mul_pos hδ_pos hw_min_pos)).mp h1
      linarith only [h2, show M_log * (δ * simplexMinBinWidth hL x) =
        δ * M_log * simplexMinBinWidth hL x by ring]
    rcases maynard_singleScale_s1_s2_rayleigh_bound hk1 hL hR_ge1 hw7 rfl hkw hx hg_nn
      hI_pos hJ_pos hρ_pos hρ_lt hδ_pos hk1δ hδ_bin hM_ge_const hM_ge_one hw_I hw_J with
      ⟨hQ1_half, hQ2_vs_Q1⟩
    let Q₁ := maynardS1QuadraticForm k R W lam
    have hQ1_pos : 0 < Q₁ := lt_of_lt_of_le (mul_pos (by norm_num) hI_pos) hQ1_half
    have hXQ1_pos : 0 < (X : ℝ) * Q₁ := mul_pos hX_pos hQ1_pos
    -- Bound `S₁` progression discrepancy `Err₁ ≤ η₁ * ((X : ℝ) * Q₁)`
    have hR2_lt : R ^ 2 < X := by
      have hR_le : (R : ℝ) ≤ (X : ℝ) ^ c :=
        Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hX_pos c))
      have hR2_le_sqrt : ((R ^ 2 : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Nat.cast_pow, Real.sqrt_eq_rpow]
        calc (R : ℝ) ^ 2 ≤ ((X : ℝ) ^ c) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le 2
          _ = (X : ℝ) ^ (c * (2 : ℝ)) := by
              rw [← Real.rpow_natCast ((X : ℝ) ^ c) 2, ← Real.rpow_mul (le_of_lt hX_pos)]; norm_num
          _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [h2c_le_half])
      have hs2 : (2 : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hX4)
      have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hX_pos)
      exact Nat.cast_lt.mp (lt_of_le_of_lt hR2_le_sqrt (by nlinarith only [hs2, hsq]))
    have hsupp : ∀ d : Fin k → ℕ, d ∉ maynardSupportSet k R W → lam d = 0 := by
      intro d hd; unfold lam maynardSimplexLambda; exact if_neg hd
    have hs1_approx := abs_le.mp
      (maynard_s1_interval_approx hadm.1 hdiam havoid hsupp (X := X))
    let S₁_sum := ∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀)
    let L_X : ℝ := 1 + Real.log (X : ℝ)
    have hLX_pos : 0 < L_X :=
      add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hX_ge1)
    have hC1_le_LX : totientAsymptoticConst 1 ≤ L_X := by
      have h1 : totientAsymptoticConst 1 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hL_aux
      dsimp [L_X]
      linarith only [h1]
    have hlogW_le_LX : Real.log (4 * (W : ℝ)) ≤ L_X := by
      have h1 : Real.log (4 * (W : ℝ)) ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hL_aux
      dsimp [L_X]
      linarith only [h1]
    have hErr1_le : 2 * (∑ d ∈ maynardSupportSet k R W, |lam d|) ^ 2 ≤ η₁ * ((X : ℝ) * Q₁) := by
      have hR_le_X : (R : ℝ) ≤ (X : ℝ) := by
        have h1 : R ≤ R ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right R hR_ge1
        exact_mod_cast le_trans h1 (le_of_lt hR2_lt)
      have hlogR_le : Real.log (R : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hR_ge1) hR_le_X
      have h1R_le : 1 + Real.log (R : ℝ) ≤ L_X := by dsimp [L_X]; linarith only [hlogR_le]
      have hCR_le : totientAsymptoticConst 1 + Real.log (R : ℝ) ≤ 2 * L_X := by
        dsimp [L_X]; linarith only [hC1_le_LX, hlogR_le]
      have h1Rk : (1 + Real.log (R : ℝ)) ^ k ≤ L_X ^ k :=
        pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hR_ge1))) h1R_le k
      have hcard_LX : ((maynardSupportSet k R W).card : ℝ) ≤ (R : ℝ) * L_X ^ k :=
        le_trans (card_maynardSupportSet_le (k := k) (W := W) hR_ge1)
          (mul_le_mul_of_nonneg_left h1Rk (Nat.cast_nonneg R))
      have hsum_lam :
          (∑ d ∈ maynardSupportSet k R W, |lam d|) ≤
            G ^ k * (2 : ℝ) ^ (2 * k) * (R : ℝ) * L_X ^ (3 * k) := by
        calc (∑ d ∈ maynardSupportSet k R W, |lam d|)
            ≤ ∑ _d ∈ maynardSupportSet k R W,
                (G ^ k * (totientAsymptoticConst 1 + Real.log (R : ℝ)) ^ (2 * k)) :=
              Finset.sum_le_sum fun d _ => abs_maynardSimplexLambda_le hR_ge1 hx hg_nn d
          _ = ((maynardSupportSet k R W).card : ℝ) *
                (G ^ k * (totientAsymptoticConst 1 + Real.log (R : ℝ)) ^ (2 * k)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((R : ℝ) * L_X ^ k) * (G ^ k * (2 * L_X) ^ (2 * k)) :=
              mul_le_mul hcard_LX
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀
                    (add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl))
                      (Real.log_nonneg (by exact_mod_cast hR_ge1)))
                    hCR_le (2 * k))
                  (pow_nonneg hG_nn k))
                (mul_nonneg (pow_nonneg hG_nn k)
                  (pow_nonneg (add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl))
                    (Real.log_nonneg (by exact_mod_cast hR_ge1))) _))
                (mul_nonneg (Nat.cast_nonneg R) (pow_nonneg (le_of_lt hLX_pos) k))
          _ = G ^ k * (2 : ℝ) ^ (2 * k) * (R : ℝ) * (L_X ^ k * L_X ^ (2 * k)) := by
              rw [mul_pow]; ring
          _ = G ^ k * (2 : ℝ) ^ (2 * k) * (R : ℝ) * L_X ^ (3 * k) := by
              have hk3 : k + 2 * k = 3 * k := by omega
              rw [← pow_add, hk3]
      have hsq_lam :
          2 * (∑ d ∈ maynardSupportSet k R W, |lam d|) ^ 2 ≤
            2 * (G ^ (2 * k) + 1) * (2 : ℝ) ^ (4 * k) * ((R : ℝ) ^ 2 * L_X ^ (6 * k)) := by
        have h1 : (∑ d ∈ maynardSupportSet k R W, |lam d|) ^ 2 ≤
            (G ^ k * (2 : ℝ) ^ (2 * k) * (R : ℝ) * L_X ^ (3 * k)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum_lam 2
        have h2 : (G ^ k * (2 : ℝ) ^ (2 * k) * (R : ℝ) * L_X ^ (3 * k)) ^ 2 =
            G ^ (2 * k) * (2 : ℝ) ^ (4 * k) * ((R : ℝ) ^ 2 * L_X ^ (6 * k)) := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          have e1 : k * 2 = 2 * k := by omega
          have e2 : 2 * k * 2 = 4 * k := by omega
          have e3 : 3 * k * 2 = 6 * k := by omega
          rw [e1, e2, e3]; ring
        have h3 : G ^ (2 * k) ≤ G ^ (2 * k) + 1 := le_add_of_nonneg_right zero_le_one
        have hfac_nn : 0 ≤ (2 : ℝ) ^ (4 * k) * ((R : ℝ) ^ 2 * L_X ^ (6 * k)) :=
          mul_nonneg (pow_nonneg (by norm_num) _)
            (mul_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hLX_pos) _))
        have h4 := mul_le_mul_of_nonneg_right h3 hfac_nn
        rw [h2] at h1
        linarith only [h1, h4]
      have hR2_half : (R : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
        have hR_le : (R : ℝ) ≤ (X : ℝ) ^ c :=
          Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hX_pos c))
        calc (R : ℝ) ^ 2 ≤ ((X : ℝ) ^ c) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le 2
          _ = (X : ℝ) ^ (c * (2 : ℝ)) := by
              rw [← Real.rpow_natCast ((X : ℝ) ^ c) 2, ← Real.rpow_mul (le_of_lt hX_pos)]; norm_num
          _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [h2c_le_half])
      have hLX_6k : L_X ^ (6 * k) ≤ C_L1 * (X : ℝ) ^ (1 / 4 : ℝ) := by
        have h := hCL1_bound (X : ℝ) hX_ge1
        rwa [Real.rpow_natCast] at h
      have hR2_LX : (R : ℝ) ^ 2 * L_X ^ (6 * k) ≤ C_L1 * (X : ℝ) ^ (3 / 4 : ℝ) := by
        calc (R : ℝ) ^ 2 * L_X ^ (6 * k)
            ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (C_L1 * (X : ℝ) ^ (1 / 4 : ℝ)) :=
              mul_le_mul hR2_half hLX_6k (pow_nonneg (le_of_lt hLX_pos) _)
                (le_of_lt (Real.rpow_pos_of_pos hX_pos _))
          _ = C_L1 * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = C_L1 * (X : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hX_pos]; norm_num
      have hKS1_le : K_S1 ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
        have hlogK : Real.log K_S1 ≤ Real.log (X : ℝ) * (1 / 4 : ℝ) := by
          dsimp [L_req_S1] at hL_S1
          linarith only [hL_S1]
        rw [Real.rpow_def_of_pos hX_pos, ← Real.exp_log hKS1_pos]
        exact Real.exp_le_exp.mpr hlogK
      have hKS1_X : K_S1 * (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) := by
        calc K_S1 * (X : ℝ) ^ (3 / 4 : ℝ)
            ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right hKS1_le (le_of_lt (Real.rpow_pos_of_pos hX_pos _))
          _ = (X : ℝ) ^ ((1 / 4 : ℝ) + (3 / 4 : ℝ)) := (Real.rpow_add hX_pos _ _).symm
          _ = (X : ℝ) := by norm_num
      have hK_def :
          2 * (G ^ (2 * k) + 1) * (2 : ℝ) ^ (4 * k) * C_L1 =
            (η₁ * ((1 / 2) * I_k)) * K_S1 := by
        have hne : η₁ * ((1 / 2) * I_k) ≠ 0 :=
          ne_of_gt (mul_pos hη₁_pos (mul_pos (by norm_num) hI_pos))
        exact (mul_div_cancel₀ _ hne).symm
      calc 2 * (∑ d ∈ maynardSupportSet k R W, |lam d|) ^ 2
          ≤ 2 * (G ^ (2 * k) + 1) * (2 : ℝ) ^ (4 * k) * ((R : ℝ) ^ 2 * L_X ^ (6 * k)) := hsq_lam
        _ ≤ 2 * (G ^ (2 * k) + 1) * (2 : ℝ) ^ (4 * k) * (C_L1 * (X : ℝ) ^ (3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hR2_LX
              (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (pow_nonneg hG_nn (2 * k)) zero_le_one))
                (pow_nonneg (by norm_num) _))
        _ = (2 * (G ^ (2 * k) + 1) * (2 : ℝ) ^ (4 * k) * C_L1) * (X : ℝ) ^ (3 / 4 : ℝ) := by ring
        _ = (η₁ * ((1 / 2) * I_k)) * (K_S1 * (X : ℝ) ^ (3 / 4 : ℝ)) := by rw [hK_def]; ring
        _ ≤ (η₁ * ((1 / 2) * I_k)) * (X : ℝ) :=
            mul_le_mul_of_nonneg_left hKS1_X
              (mul_nonneg (le_of_lt hη₁_pos) (mul_nonneg (by norm_num) (le_of_lt hI_pos)))
        _ = η₁ * ((X : ℝ) * ((1 / 2) * I_k)) := by ring
        _ ≤ η₁ * ((X : ℝ) * Q₁) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ1_half (le_of_lt hX_pos))
              (le_of_lt hη₁_pos)
    have hS1_lo : (1 - η₁) * ((X : ℝ) * Q₁) ≤ S₁_sum := by
      have h1 := hs1_approx.1
      change -(2 * (∑ d ∈ maynardSupportSet k R W, |lam d|) ^ 2) ≤ S₁_sum - (X : ℝ) * Q₁ at h1
      linarith only [h1, hErr1_le,
        show (1 - η₁) * ((X : ℝ) * Q₁) = (X : ℝ) * Q₁ - η₁ * ((X : ℝ) * Q₁) by ring]
    have hS1_hi : S₁_sum ≤ (1 + η₁) * ((X : ℝ) * Q₁) := by
      have h2 := hs1_approx.2
      change S₁_sum - (X : ℝ) * Q₁ ≤ 2 * (∑ d ∈ maynardSupportSet k R W, |lam d|) ^ 2 at h2
      linarith only [h2, hErr1_le,
        show (1 + η₁) * ((X : ℝ) * Q₁) = (X : ℝ) * Q₁ + η₁ * ((X : ℝ) * Q₁) by ring]
    have hS1_pos : 0 < S₁_sum := by
      have hη₁_half : η₁ ≤ 1 / 2 := min_le_left _ _
      have hhalf_le : (1 / 2) * ((X : ℝ) * Q₁) ≤ (1 - η₁) * ((X : ℝ) * Q₁) :=
        mul_le_mul_of_nonneg_right (by linarith only [hη₁_half]) (le_of_lt hXQ1_pos)
      exact lt_of_lt_of_le (mul_pos (by norm_num) hXQ1_pos) (le_trans hhalf_le hS1_lo)
    -- Verify modulus inclusion `W * R ^ 2 ≤ Nat.floor (Y ^ θ / (1 + Real.log Y) ^ B_BV)` for any `Y ∈ [X, 4 * W * X]`
    have hBV_at_Y : ∀ Y : ℝ, (X : ℝ) ≤ Y → Y ≤ 4 * (W : ℝ) * (X : ℝ) →
        (∑ q ∈ Finset.Icc 1 (W * R ^ 2), maxChebyshevThetaAPError Y q) ≤
          C_BV * Y / (1 + Real.log Y) ^ A_nat := by
      intro Y hXY hY4WX
      have hY_ge2 : (2 : ℝ) ≤ Y := le_trans (by exact_mod_cast (by omega : 2 ≤ X)) hXY
      have hY_ge1 : (1 : ℝ) ≤ Y := le_trans (by norm_num) hY_ge2
      have h4W_pos : (0 : ℝ) < 4 * (W : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hW_pos)
      have hlogY_B : (1 + Real.log Y) ^ B_BV ≤ C_B * (4 * (W : ℝ)) ^ (ε / 4) * (X : ℝ) ^ (ε / 4) := by
        calc (1 + Real.log Y) ^ B_BV
            ≤ C_B * Y ^ (ε / 4) := hCB_bound Y hY_ge1
          _ ≤ C_B * (4 * (W : ℝ) * (X : ℝ)) ^ (ε / 4) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (le_trans zero_le_one hY_ge1) hY4WX (by linarith only [hε_pos]))
                (le_of_lt hCB_pos)
          _ = C_B * (4 * (W : ℝ)) ^ (ε / 4) * (X : ℝ) ^ (ε / 4) := by
              rw [Real.mul_rpow (le_of_lt h4W_pos) (le_of_lt hX_pos)]; ring
      have hR2_2c : (R : ℝ) ^ 2 ≤ (X : ℝ) ^ (θ - ε / 2) := by
        have hR_le : (R : ℝ) ≤ (X : ℝ) ^ c :=
          Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hX_pos c))
        calc (R : ℝ) ^ 2 ≤ ((X : ℝ) ^ c) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le 2
          _ = (X : ℝ) ^ (c * (2 : ℝ)) := by
              rw [← Real.rpow_natCast ((X : ℝ) ^ c) 2, ← Real.rpow_mul (le_of_lt hX_pos)]; norm_num
          _ = (X : ℝ) ^ (θ - ε / 2) := by congr 1; dsimp [c]; ring
      have hKmod_le : K_mod ≤ (X : ℝ) ^ (ε / 4) := by
        have hlogK : Real.log K_mod ≤ Real.log (X : ℝ) * (ε / 4) := by
          have h1 := (div_le_iff₀ (by linarith only [hε_pos] : 0 < ε / 4)).mp hL_mod
          linarith only [h1]
        rw [Real.rpow_def_of_pos hX_pos, ← Real.exp_log hK_mod_pos]
        exact Real.exp_le_exp.mpr hlogK
      have hWR2_prod : ((W * R ^ 2 : ℕ) : ℝ) * (1 + Real.log Y) ^ B_BV ≤ Y ^ θ := by
        have hcast : ((W * R ^ 2 : ℕ) : ℝ) = (W : ℝ) * (R : ℝ) ^ 2 := by push_cast; rfl
        rw [hcast]
        calc (W : ℝ) * (R : ℝ) ^ 2 * (1 + Real.log Y) ^ B_BV
            ≤ ((W : ℝ) * (X : ℝ) ^ (θ - ε / 2)) *
                (C_B * (4 * (W : ℝ)) ^ (ε / 4) * (X : ℝ) ^ (ε / 4)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hR2_2c (Nat.cast_nonneg W)) hlogY_B
                (Real.rpow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hY_ge1)) _)
                (mul_nonneg (Nat.cast_nonneg W) (le_of_lt (Real.rpow_pos_of_pos hX_pos _)))
          _ = K_mod * ((X : ℝ) ^ (θ - ε / 2) * (X : ℝ) ^ (ε / 4)) := by dsimp [K_mod]; ring
          _ = K_mod * (X : ℝ) ^ (θ - ε / 4) := by
              rw [← Real.rpow_add hX_pos]; congr 2; ring
          _ ≤ (X : ℝ) ^ (ε / 4) * (X : ℝ) ^ (θ - ε / 4) :=
              mul_le_mul_of_nonneg_right hKmod_le (le_of_lt (Real.rpow_pos_of_pos hX_pos _))
          _ = (X : ℝ) ^ θ := by rw [← Real.rpow_add hX_pos]; congr 1; ring
          _ ≤ Y ^ θ := Real.rpow_le_rpow (le_of_lt hX_pos) hXY (le_of_lt hθ_pos)
      have hlogY_B_pos : 0 < (1 + Real.log Y) ^ B_BV :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Real.log_nonneg hY_ge1))) _
      have hWR2_div : ((W * R ^ 2 : ℕ) : ℝ) ≤ Y ^ θ / (1 + Real.log Y) ^ B_BV :=
        (le_div_iff₀ hlogY_B_pos).mpr hWR2_prod
      have hWR2_fl : W * R ^ 2 ≤ Nat.floor (Y ^ θ / (1 + Real.log Y) ^ B_BV) :=
        Nat.le_floor hWR2_div
      have hsub_q : Finset.Icc 1 (W * R ^ 2) ⊆
          Finset.Icc 1 (Nat.floor (Y ^ θ / (1 + Real.log Y) ^ B_BV)) :=
        fun q hq => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, le_trans (Finset.mem_Icc.mp hq).2 hWR2_fl⟩
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_q
        (fun q _ _ => maxChebyshevThetaAPError_nonneg Y q)
      have h2 := hBV_all Y hY_ge2
      rw [Real.rpow_natCast] at h2
      exact le_trans h1 h2
    -- Apply `maynard_singleScale_s2_progression_discrepancy_le` across all `m₀ : Fin k`
    let S₂_log : Fin k → ℝ := fun m₀ =>
      ∑ m ∈ Finset.Icc X (2 * X),
        maynardTupleWeight k R h lam (W * m + b₀) *
          (if Nat.Prime (W * m + b₀ + h m₀) then
            Real.log ((W * m + b₀ + h m₀ : ℕ) : ℝ)
          else 0)
    have hs2_coord_lo : ∀ m₀ : Fin k,
        (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) * maynardS2CoordQuadraticForm k R W m₀ lam -
          K_E2 * (X : ℝ) / L_X ≤ S₂_log m₀ := by
      intro m₀
      have hWX : 2 * X ≤ W * X := Nat.mul_le_mul_right X hW_ge2
      have h2WX : 2 * W * X = 2 * (W * X) := by ring
      have h4WX : 4 * W * X = 4 * (W * X) := by ring
      have hhm : h m₀ ≤ X := le_trans (hdiam m₀) hw_le_X
      have hhm_WX : h m₀ ≤ W * X := le_trans hhm (by omega)
      have hb_WX : b₀ ≤ W * X := le_trans (le_of_lt hb₀_lt) (Nat.le_mul_of_pos_right W (by omega))
      have hY1_lo : (X : ℝ) ≤ ((W * X + b₀ + h m₀ - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : X ≤ W * X + b₀ + h m₀ - 1)
      have hY1_hi : ((W * X + b₀ + h m₀ - 1 : ℕ) : ℝ) ≤ 4 * (W : ℝ) * (X : ℝ) := by
        calc ((W * X + b₀ + h m₀ - 1 : ℕ) : ℝ)
            ≤ ((4 * W * X : ℕ) : ℝ) := by exact_mod_cast (by omega : W * X + b₀ + h m₀ - 1 ≤ 4 * W * X)
          _ = 4 * (W : ℝ) * (X : ℝ) := by push_cast; ring
      have hY2_lo : (X : ℝ) ≤ ((2 * W * X + b₀ + h m₀ : ℕ) : ℝ) := by
        exact_mod_cast (by omega : X ≤ 2 * W * X + b₀ + h m₀)
      have hY2_hi : ((2 * W * X + b₀ + h m₀ : ℕ) : ℝ) ≤ 4 * (W : ℝ) * (X : ℝ) := by
        calc ((2 * W * X + b₀ + h m₀ : ℕ) : ℝ)
            ≤ ((4 * W * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * W * X + b₀ + h m₀ ≤ 4 * W * X)
          _ = 4 * (W : ℝ) * (X : ℝ) := by push_cast; ring
      have hdisc1 := (abs_le.mp (maynard_singleScale_s2_progression_discrepancy_le m₀
        hR_ge1 hX4 hw7 hw_le_X hb₀_lt hR2_lt rfl hadm.1 hdiam havoid hx hg_nn hC_pos
        hC1_le_LX hlogW_le_LX
        (hBV_at_Y _ hY2_lo hY2_hi) (hBV_at_Y _ hY1_lo hY1_hi))).1
      change -(K_E2 * (X : ℝ) / L_X) ≤ S₂_log m₀ -
        (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) * maynardS2CoordQuadraticForm k R W m₀ lam at hdisc1
      linarith only [hdisc1]
    have hlogR_c₁ : c₁ * Real.log ((4 * W * X : ℕ) : ℝ) ≤ Real.log (R : ℝ) := by
      have h4W_pos : (0 : ℝ) < 4 * (W : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hW_pos)
      have hcast_4WX : ((4 * W * X : ℕ) : ℝ) = (4 * (W : ℝ)) * (X : ℝ) := by push_cast; ring
      rw [hcast_4WX, Real.log_mul (ne_of_gt h4W_pos) (ne_of_gt hX_pos)]
      have h1 := (div_le_iff₀ (by linarith only [hε_pos] : 0 < ε / 4)).mp hL_c₁
      have hc_sub : c - c₁ = ε / 4 := by dsimp [c, c₁]; ring
      linarith only [hlogR_lo, h1, hc_sub,
        show Real.log (X : ℝ) * (ε / 4) = (c - c₁) * Real.log (X : ℝ) by rw [hc_sub]; ring,
        show c₁ * (Real.log (4 * (W : ℝ)) + Real.log (X : ℝ)) =
          c₁ * Real.log (4 * (W : ℝ)) + c₁ * Real.log (X : ℝ) by ring]
    have hKE2_nn : 0 ≤ K_E2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
        (pow_nonneg hG_nn _)) (Real.sqrt_nonneg _)
    have hLS2_LX : L_req_S2 ≤ L_X := by dsimp [L_X]; linarith only [hL_S2]
    have hrayleigh :
        ((θ / 2 - ε) * M_k) * S₁_sum ≤
          ∑ m ∈ Finset.Icc X (2 * X),
            maynardTupleWeight k R h lam (W * m + b₀) *
              (∑ i : Fin k, if Nat.Prime (W * m + b₀ + h i) then (1 : ℝ) else 0) :=
      maynard_s2_prime_rayleigh_from_coord_bounds
        hX4 hw_le_X hW_pos hW_ge2 hb₀_lt hR_ge1 hdiam
        hc₃_pos hc₂_gt hη₁_pos (min_le_right _ _) hρ_lt hc₂_le_c₁ρ
        hM_pos hI_pos hQ1_half hKE2_nn hLX_pos hLS2_LX hlogR_c₁
        hQ2_vs_Q1 hS1_hi hs2_coord_lo
    exact ⟨hS1_pos, hrayleigh⟩

/-!
## 3. Clearing Auxiliary Sieve Hypotheses on `BoundedPrimeGaps Δ` & `BoundedPrimeClusters r Δ`
-/

/-- Downward monotonicity of `PrimeThetaDistributionLevel` in `θ`: if primes in progressions have
level of distribution `θ₂` and `0 < θ₁ ≤ θ₂`, they automatically have level of distribution `θ₁`. -/
lemma primeThetaDistributionLevel_anti {θ₁ θ₂ : ℝ} (_hθ₁ : 0 < θ₁) (hle : θ₁ ≤ θ₂)
    (hDist : PrimeThetaDistributionLevel θ₂) :
    PrimeThetaDistributionLevel θ₁ := by
  intro A hA
  obtain ⟨B, hB_nn, C, hC_pos, hbound⟩ := hDist A hA
  refine ⟨B, hB_nn, C, hC_pos, fun Y hY => ?_⟩
  have hY1 : (1 : ℝ) ≤ Y := le_trans (by norm_num) hY
  have hrpow : Y ^ θ₁ ≤ Y ^ θ₂ := Real.rpow_le_rpow_of_exponent_le hY1 hle
  have hden_nn : 0 ≤ (1 + Real.log Y) ^ B :=
    Real.rpow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hY1)) B
  have hfl : Nat.floor (Y ^ θ₁ / (1 + Real.log Y) ^ B) ≤
      Nat.floor (Y ^ θ₂ / (1 + Real.log Y) ^ B) :=
    Nat.floor_mono (div_le_div_of_nonneg_right hrpow hden_nn)
  have hsub : Finset.Icc 1 (Nat.floor (Y ^ θ₁ / (1 + Real.log Y) ^ B)) ⊆
      Finset.Icc 1 (Nat.floor (Y ^ θ₂ / (1 + Real.log Y) ^ B)) :=
    fun q hq => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, le_trans (Finset.mem_Icc.mp hq).2 hfl⟩
  exact le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => maxChebyshevThetaAPError_nonneg Y q))
    (hbound Y hY)

/-- Asymptotic `X ≥ X₀` progression Rayleigh reducer to `BoundedPrimeClusters r Δ` via our unsieved
`shtukaReciprocalResolvent` ceiling. -/
theorem boundedPrimeClusters_of_asymptotic_wTrick_rayleigh {r k Δ w W b₀ X₀ : ℕ} {gain : ℝ}
    (_hr : 2 ≤ r) (hkr : r ≤ k) (hW_pos : 1 ≤ W) (hX₀4 : 4 ≤ X₀)
    (hgain : ((r - 1 : ℕ) : ℝ) < gain)
    {h : Fin k → ℕ} (hinj : Function.Injective h) (hdiam : ∀ i j : Fin k, h i ≤ h j + Δ)
    (hAsymp : ∀ X : ℕ, X₀ ≤ X →
      ∃ (R : ℕ) (lam : (Fin k → ℕ) → ℝ),
        0 < (∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀)) ∧
        gain * (∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀)) ≤
          ∑ m ∈ Finset.Icc X (2 * X),
            maynardTupleWeight k R h lam (W * m + b₀) *
              (∑ i : Fin k, if Nat.Prime (W * m + b₀ + h i) then (1 : ℝ) else 0)) :
    BoundedPrimeClusters r Δ := by
  let _ := w
  intro N₀
  let H : Finset ℕ := Finset.univ.image h
  have hH_card : H.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let gap : ℝ := gain - ((r - 1 : ℕ) : ℝ)
  have hgap_pos : 0 < gap := sub_pos.mpr hgain
  obtain ⟨u, hu_gt⟩ := exists_nat_gt
    (max ((max N₀ X₀ : ℕ) : ℝ) (((k - (r - 1) : ℕ) : ℝ) / gap))
  let X : ℕ := u ^ 2
  have hu_ge : max N₀ X₀ ≤ u := by
    have hr' : ((max N₀ X₀ : ℕ) : ℝ) < (u : ℝ) := lt_of_le_of_lt (le_max_left _ _) hu_gt
    exact_mod_cast le_of_lt hr'
  have hu_le_X : u ≤ X := by dsimp [X]; nlinarith
  have hX_ge : max N₀ X₀ ≤ X := le_trans hu_ge hu_le_X
  have hX_ge_X₀ : X₀ ≤ X := le_trans (le_max_right N₀ X₀) hX_ge
  have hX4 : 4 ≤ X := le_trans hX₀4 hX_ge_X₀
  have hceil_lt :
      ((r - 1 : ℕ) : ℝ) + ((k - (r - 1) : ℕ) : ℝ) / (Real.sqrt (X : ℝ) + 1) < gain := by
    have hsqrtX : Real.sqrt (X : ℝ) = (u : ℝ) := by
      dsimp [X]; push_cast; exact Real.sqrt_sq (Nat.cast_nonneg u)
    have hu_gap : ((k - (r - 1) : ℕ) : ℝ) / gap < (u : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hu_gt
    have hdiv_lt : ((k - (r - 1) : ℕ) : ℝ) / (Real.sqrt (X : ℝ) + 1) < gap := by
      rw [hsqrtX, div_lt_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) u] : (0 : ℝ) < (u : ℝ) + 1)]
      have h1 : ((k - (r - 1) : ℕ) : ℝ) < (u : ℝ) * gap := (div_lt_iff₀ hgap_pos).mp hu_gap
      linarith only [h1, hgap_pos]
    dsimp [gap] at hdiv_lt
    linarith only [hdiv_lt]
  obtain ⟨R, lam, hmass_pos, hrayleigh⟩ := hAsymp X hX_ge_X₀
  have hrm1_le_H : r - 1 ≤ H.card := by rw [hH_card]; omega
  have hsum_resolvent :
      gain * (∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀)) ≤
        ∑ m ∈ Finset.Icc X (2 * X),
          maynardTupleWeight k R h lam (W * m + b₀) *
            (∑ hv ∈ H, shtukaReciprocalResolvent (W * m + b₀ + hv)) := by
    refine le_trans hrayleigh (Finset.sum_le_sum fun m hm => ?_)
    have hmX : X ≤ m := (Finset.mem_Icc.mp hm).1
    have hnX : X ≤ W * m + b₀ := by
      have hWX : X ≤ W * m := le_trans hmX (Nat.le_mul_of_pos_left m hW_pos)
      omega
    have himg :
        (∑ i : Fin k, if Nat.Prime (W * m + b₀ + h i) then (1 : ℝ) else 0) =
          ∑ hv ∈ H, (if Nat.Prime (W * m + b₀ + hv) then (1 : ℝ) else 0) :=
      (Finset.sum_image (f := fun hv : ℕ => if Nat.Prime (W * m + b₀ + hv) then (1 : ℝ) else 0)
        (fun i _ j _ hij => hinj hij)).symm
    rw [himg]
    exact mul_le_mul_of_nonneg_left
      (constellation_unsieved_reciprocal_shtuka_ceiling H hrm1_le_H (by omega : 2 ≤ X) hnX).1
      (maynardTupleWeight_nonneg k R h lam (W * m + b₀))
  obtain ⟨m_hit, hm_icc, hr_primes⟩ :
      ∃ m_hit ∈ Finset.Icc X (2 * X),
        r ≤ (H.filter (fun hv => Nat.Prime (W * m_hit + b₀ + hv))).card := by
    by_contra hall_lt
    push_neg at hall_lt
    have hupper :
        (∑ m ∈ Finset.Icc X (2 * X),
          maynardTupleWeight k R h lam (W * m + b₀) *
            (∑ hv ∈ H, shtukaReciprocalResolvent (W * m + b₀ + hv))) ≤
        (((r - 1 : ℕ) : ℝ) + ((k - (r - 1) : ℕ) : ℝ) / (Real.sqrt (X : ℝ) + 1)) *
          (∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀)) := by
      calc (∑ m ∈ Finset.Icc X (2 * X),
              maynardTupleWeight k R h lam (W * m + b₀) *
                (∑ hv ∈ H, shtukaReciprocalResolvent (W * m + b₀ + hv)))
          ≤ ∑ m ∈ Finset.Icc X (2 * X),
              maynardTupleWeight k R h lam (W * m + b₀) *
                (((r - 1 : ℕ) : ℝ) + ((k - (r - 1) : ℕ) : ℝ) / (Real.sqrt (X : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmX : X ≤ m := (Finset.mem_Icc.mp hm).1
            have hnX : X ≤ W * m + b₀ := by
              have hWX : X ≤ W * m := le_trans hmX (Nat.le_mul_of_pos_left m hW_pos)
              omega
            have hle_rm1 :
                (H.filter (fun hv => Nat.Prime (W * m + b₀ + hv))).card ≤ r - 1 := by
              have := hall_lt m hm; omega
            have hce := (constellation_unsieved_reciprocal_shtuka_ceiling H
              hrm1_le_H (by omega : 2 ≤ X) hnX).2 hle_rm1
            rw [hH_card] at hce
            exact mul_le_mul_of_nonneg_left hce (maynardTupleWeight_nonneg k R h lam _)
        _ = (((r - 1 : ℕ) : ℝ) + ((k - (r - 1) : ℕ) : ℝ) / (Real.sqrt (X : ℝ) + 1)) *
              (∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hstrict := mul_lt_mul_of_pos_right hceil_lt hmass_pos
    linarith only [hsum_resolvent, hupper, hstrict]
  obtain ⟨H_sub, hH_sub, hcard_r⟩ := Finset.exists_subset_card_eq hr_primes
  let S : Finset ℕ := H_sub.image (fun hv => W * m_hit + b₀ + hv)
  have hshift_inj : Function.Injective (fun hv : ℕ => W * m_hit + b₀ + hv) :=
    fun _ _ heq => Nat.add_left_cancel heq
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hshift_inj, hcard_r]
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨hv, hhv_sub, rfl⟩
    have hhv := hH_sub hhv_sub
    have h1 : N₀ ≤ X := le_trans (le_max_left N₀ X₀) hX_ge
    have h2 : X ≤ m_hit := (Finset.mem_Icc.mp hm_icc).1
    have h3 : m_hit ≤ W * m_hit := Nat.le_mul_of_pos_left m_hit hW_pos
    exact ⟨by omega, (Finset.mem_filter.mp hhv).2⟩
  · intro p hp q hq
    rcases Finset.mem_image.mp hp with ⟨hv₁, hhv₁, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨hv₂, hhv₂, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp (hH_sub hhv₁)).1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp (hH_sub hhv₂)).1 with ⟨j, _, rfl⟩
    have hd := hdiam i j
    omega

/-- General tuple-level theorem: whenever `PrimeThetaDistributionLevel θ` (`0 < θ`) holds and a
simplex box profile `(x, g)` satisfies
`((r - 1 : ℕ) : ℝ) < ((min θ (1 / 2)) / 2) * maynardBoxRayleighQuotient k L x g`, every admissible
`k`-tuple `h` of diameter `≤ Δ` contains `r`-prime clusters infinitely often (`BoundedPrimeClusters r Δ`). -/
theorem boundedPrimeClusters_of_primeThetaDistributionLevel_tuple
    {r k L Δ : ℕ} {θ T : ℝ} {h : Fin k → ℕ} {x : Fin (L + 1) → ℝ} {g : Fin L → ℝ}
    (hr : 2 ≤ r) (hkr : r ≤ k) (hL : 1 ≤ L)
    (hθ : 0 < θ) (hDist : PrimeThetaDistributionLevel θ)
    (hadm : IsAdmissibleTuple k h) (hdiam : ∀ i j : Fin k, h i ≤ h j + Δ)
    (hx : IsSimplexPartition L T x) (hg_nn : ∀ j : Fin L, 0 ≤ g j)
    (hRay : ((r - 1 : ℕ) : ℝ) < ((min θ (1 / 2)) / 2) * maynardBoxRayleighQuotient k L x g) :
    BoundedPrimeClusters r Δ := by
  let θ₀ : ℝ := min θ (1 / 2)
  have hθ₀_pos : 0 < θ₀ := lt_min hθ (by norm_num)
  have hθ₀_le : θ₀ ≤ 1 / 2 := min_le_right _ _
  have hDist₀ : PrimeThetaDistributionLevel θ₀ :=
    primeThetaDistributionLevel_anti hθ₀_pos (min_le_left _ _) hDist
  let M_k := maynardBoxRayleighQuotient k L x g
  have hM_pos : 0 < M_k := by
    by_contra hle
    push_neg at hle
    have hprod_le0 : (θ₀ / 2) * M_k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hθ₀_pos]) hle
    have hrm1_nn : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith only [hRay, hprod_le0, hrm1_nn]
  let ε : ℝ := min (θ₀ / 4) (((θ₀ / 2) * M_k - ((r - 1 : ℕ) : ℝ)) / (2 * M_k))
  have hε_pos : 0 < ε :=
    lt_min (by linarith only [hθ₀_pos])
      (div_pos (sub_pos.mpr hRay) (by linarith only [hM_pos]))
  have hε_lt : ε < θ₀ / 2 :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith only [hθ₀_pos])
  have hgain_gt : ((r - 1 : ℕ) : ℝ) < (θ₀ / 2 - ε) * M_k := by
    have h1 : ε ≤ ((θ₀ / 2) * M_k - ((r - 1 : ℕ) : ℝ)) / (2 * M_k) := min_le_right _ _
    have h2 : ε * M_k ≤ ((θ₀ / 2) * M_k - ((r - 1 : ℕ) : ℝ)) / 2 := by
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt hM_pos)
      have hne : M_k ≠ 0 := ne_of_gt hM_pos
      have hsimpl : (((θ₀ / 2) * M_k - ((r - 1 : ℕ) : ℝ)) / (2 * M_k)) * M_k =
          ((θ₀ / 2) * M_k - ((r - 1 : ℕ) : ℝ)) / 2 := by field_simp
      rwa [hsimpl] at hm
    linarith only [hRay, h2, show (θ₀ / 2 - ε) * M_k = (θ₀ / 2) * M_k - ε * M_k by ring]
  obtain ⟨w, W, b₀, X₀, hW_eq, hX₀4, _havoid, hAsymp⟩ :=
    maynard_asymptotic_wTrick_transfer_of_primeThetaDistributionLevel
      (le_trans hr hkr) hL hθ₀_pos hθ₀_le hε_pos hε_lt hadm hx hg_nn hM_pos hDist₀
  have hW_pos : 1 ≤ W := by
    rw [hW_eq]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  exact boundedPrimeClusters_of_asymptotic_wTrick_rayleigh (w := w) hr hkr hW_pos hX₀4
    hgain_gt hadm.1 hdiam
    (fun X hX => by
      obtain ⟨R, lam, _, _, hpos, hray⟩ := hAsymp X hX
      exact ⟨R, lam, hpos, hray⟩)

/-- **Bounded Prime Gaps from Textbook `BombieriVinogradovTheorem` on Any Admissible `1400`-Tuple**:
With **zero** auxiliary `hTransfer`, `lam`, or `W`-trick hypotheses, for **every** admissible
`1400`-tuple `h : Fin 1400 → ℕ` of diameter `≤ Δ`, the textbook 1965 unweighted
`BombieriVinogradovTheorem` (`PrimeThetaDistributionLevel (1 / 2)`) implies `BoundedPrimeGaps Δ`. -/
theorem boundedPrimeGaps_of_bombieriVinogradov_admissible1400
    {h : Fin 1400 → ℕ} {Δ : ℕ}
    (hadm : IsAdmissibleTuple 1400 h) (hdiam : ∀ i j : Fin 1400, h i ≤ h j + Δ)
    (hBV : BombieriVinogradovTheorem) :
    BoundedPrimeGaps Δ := by
  rcases maynardBoxRayleigh_exceeds_four_at_1400 with ⟨hpart, hstep_pos, _, hgt4⟩
  have hmin_eq : min (1 / 2 : ℝ) (1 / 2) = 1 / 2 := min_self _
  have hRay : ((2 - 1 : ℕ) : ℝ) <
      ((min (1 / 2 : ℝ) (1 / 2)) / 2) *
        maynardBoxRayleighQuotient 1400 24 maynard24Grid maynard24Step := by
    rw [hmin_eq]
    norm_num
    linarith only [hgt4]
  have hclust : BoundedPrimeClusters 2 Δ :=
    boundedPrimeClusters_of_primeThetaDistributionLevel_tuple
      le_rfl (by omega) (by omega) (by norm_num : (0 : ℝ) < 1 / 2) hBV hadm hdiam
      hpart (fun j => le_of_lt (hstep_pos j)) hRay
  exact (boundedPrimeClusters_two_iff_boundedPrimeGaps Δ).mp hclust

/-- **Single-Hypothesis Bounded Prime Gaps from `BombieriVinogradovTheorem`**:
Combining `exists_admissibleTuple_for_all_k 1400`, `maynardBoxRayleigh_exceeds_four_at_1400`,
and our end-to-end multidimensional sieve transfer + `shtukaReciprocalResolvent` ceiling:
`BombieriVinogradovTheorem → ∃ Δ : ℕ, BoundedPrimeGaps Δ` with **zero** other hypotheses. -/
theorem exists_boundedPrimeGaps_of_bombieriVinogradov
    (hBV : BombieriVinogradovTheorem) :
    ∃ Δ : ℕ, BoundedPrimeGaps Δ := by
  obtain ⟨h, hsm, _, hadm⟩ := exists_admissibleTuple_for_all_k 1400
  let Δ : ℕ := h ⟨1399, by omega⟩
  have hdiam : ∀ i j : Fin 1400, h i ≤ h j + Δ := by
    intro i j
    have hi_le : h i ≤ Δ := by
      dsimp [Δ]
      rcases eq_or_lt_of_le (by omega : i.1 ≤ 1399) with heq | hlt
      · have hfin : i = ⟨1399, by omega⟩ := Fin.ext heq
        rw [hfin]
        exact le_rfl
      · exact le_of_lt (hsm hlt)
    omega
  exact ⟨Δ, boundedPrimeGaps_of_bombieriVinogradov_admissible1400 hadm hdiam hBV⟩

/-- **Arbitrary `r`-Prime Clusters (`∃ Δ, BoundedPrimeClusters r Δ`) from Any Positive Distribution Level `θ > 0`**:
With **zero** auxiliary sieve hypotheses, for **every** positive distribution level `0 < θ`
(`PrimeThetaDistributionLevel θ`) and **every** cluster multiplicity `r ≥ 2`, there exists `Δ : ℕ`
such that `BoundedPrimeClusters r Δ` holds. -/
theorem boundedPrimeClusters_of_primeThetaDistributionLevel
    {θ : ℝ} (hθ : 0 < θ) (hDist : PrimeThetaDistributionLevel θ)
    (r : ℕ) (hr : 2 ≤ r) :
    ∃ Δ : ℕ, BoundedPrimeClusters r Δ := by
  let θ₀ : ℝ := min θ (1 / 2)
  have hθ₀_pos : 0 < θ₀ := lt_min hθ (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt (max 3 ((32 * ((r - 1 : ℕ) : ℝ)) / θ₀))
  let L : ℕ := max (max K 3) r
  have hL3 : 3 ≤ L := le_trans (le_max_right K 3) (le_max_left _ r)
  have hLr : r ≤ L := le_max_right _ r
  have hr_le_2L : r ≤ 2 ^ L := by
    have hlt : L < 2 ^ L := Nat.lt_two_pow_self
    omega
  rcases maynardBoxRayleigh_dyadic_unbounded_growth.1 hL3 with ⟨hpart, hg_pos, hdyad⟩
  have hKL : K ≤ L := le_trans (le_max_left K 3) (le_max_left _ r)
  have h32_lt : (32 * ((r - 1 : ℕ) : ℝ)) / θ₀ < ((L + 1 : ℕ) : ℝ) := by
    have h1 : (32 * ((r - 1 : ℕ) : ℝ)) / θ₀ < (L : ℝ) :=
      lt_of_le_of_lt (le_max_right 3 _) (lt_of_lt_of_le hK (by exact_mod_cast hKL))
    push_cast
    linarith only [h1]
  have hRay :
      ((r - 1 : ℕ) : ℝ) <
        ((min θ (1 / 2)) / 2) *
          maynardBoxRayleighQuotient (2 ^ L) L (maynardDyadicGrid L) (maynardDyadicStep L) := by
    change ((r - 1 : ℕ) : ℝ) < (θ₀ / 2) * _
    have h1 : 32 * ((r - 1 : ℕ) : ℝ) < ((L + 1 : ℕ) : ℝ) * θ₀ := (div_lt_iff₀ hθ₀_pos).mp h32_lt
    have h2 : ((r - 1 : ℕ) : ℝ) < (θ₀ / 2) * (((L + 1 : ℕ) : ℝ) / 16) := by linarith only [h1]
    exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left hdyad (by linarith only [hθ₀_pos]))
  obtain ⟨h, hsm, _, hadm⟩ := exists_admissibleTuple_for_all_k (2 ^ L)
  let Δ : ℕ := h ⟨2 ^ L - 1, Nat.sub_lt (pow_pos (by omega) L) (by omega)⟩
  have hdiam : ∀ i j : Fin (2 ^ L), h i ≤ h j + Δ := by
    intro i j
    have hi_le : h i ≤ Δ := by
      dsimp [Δ]
      rcases eq_or_lt_of_le (by omega : i.1 ≤ 2 ^ L - 1) with heq | hlt
      · have hfin : i = ⟨2 ^ L - 1, Nat.sub_lt (pow_pos (by omega) L) (by omega)⟩ := Fin.ext heq
        rw [hfin]
      · exact le_of_lt (hsm hlt)
    omega
  exact ⟨Δ, boundedPrimeClusters_of_primeThetaDistributionLevel_tuple
    hr hr_le_2L (by omega) hθ hDist hadm hdiam hpart (fun j => le_of_lt (hg_pos j)) hRay⟩

/-- **Arbitrary `r`-Prime Clusters (`∃ Δ, BoundedPrimeClusters r Δ`) from Textbook `BombieriVinogradovTheorem`**:
For **every** `r ≥ 2`, `BombieriVinogradovTheorem` alone implies `∃ Δ : ℕ, BoundedPrimeClusters r Δ`. -/
theorem boundedPrimeClusters_of_bombieriVinogradov
    (hBV : BombieriVinogradovTheorem) (r : ℕ) (hr : 2 ≤ r) :
    ∃ Δ : ℕ, BoundedPrimeClusters r Δ :=
  boundedPrimeClusters_of_primeThetaDistributionLevel (by norm_num) hBV r hr

/-!
## 4. Unconditional Sub-`√N` Global Composite Leakage of `shtukaReciprocalResolvent`
-/

/-- Pointwise composite telescope bound `shtukaReciprocalResolvent m ≤ 2 * (√m - √(m - 1))` (`m ≥ 2`, `¬ Prime m`). -/
lemma composite_shtukaReciprocalResolvent_le_two_sqrt_diff {m : ℕ}
    (hm : 2 ≤ m) (hnp : ¬ Nat.Prime m) :
    shtukaReciprocalResolvent m ≤
      2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
  have hc := (shtukaReciprocalResolvent_characterization hm).2.2.2 hnp
  let v := Real.sqrt (m : ℝ)
  let u := Real.sqrt ((m - 1 : ℕ) : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_nn : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hm_pos
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_le_v : u ≤ v := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
  have hv2_sub_u2 : (v + u) * (v - u) = 1 := by
    have hv2 : v ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
    have hu2 : u ^ 2 = ((m - 1 : ℕ) : ℝ) := Real.sq_sqrt hm1_nn
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    calc (v + u) * (v - u) = v ^ 2 - u ^ 2 := by ring
      _ = (m : ℝ) - ((m : ℝ) - 1) := by rw [hv2, hu2, hcast]
      _ = 1 := by ring
  have hsum_le : v + u ≤ 2 * (v + 1) := by linarith only [hu_le_v]
  have hdiv_le : 1 / (v + 1) ≤ 2 / (v + u) := by
    calc 1 / (v + 1) = 2 / (2 * (v + 1)) := by
          have hne : v + 1 ≠ 0 := ne_of_gt (by linarith only [hv_pos])
          field_simp
      _ ≤ 2 / (v + u) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith only [hv_pos, hu_nn]) hsum_le
  have hquot_eq : 2 / (v + u) = 2 * (v - u) := by
    have hne : v + u ≠ 0 := ne_of_gt (by linarith only [hv_pos, hu_nn])
    apply (div_eq_iff hne).mpr
    calc (2 : ℝ) = 2 * ((v + u) * (v - u)) := by rw [hv2_sub_u2]; ring
      _ = 2 * (v - u) * (v + u) := by ring
  rw [hquot_eq] at hdiv_le
  exact le_trans hc hdiv_le

/-- **Unconditional Sub-`√N` Global Composite Leakage of `shtukaReciprocalResolvent`**:
For **every** `N ≥ 1`, the unsieved total composite contribution of `shtukaReciprocalResolvent` up
to `N` is strictly sublinear of order `O(√N)`:
`∑_{m ∈ (Icc 2 N).filter (¬ Prime ·)} shtukaReciprocalResolvent m ≤ 2 * (Real.sqrt (N : ℝ) - 1)`. -/
theorem sum_composite_shtukaReciprocalResolvent_le_two_sqrt {N : ℕ} (hN : 1 ≤ N) :
    (∑ m ∈ (Finset.Icc 2 N).filter (fun m => ¬ Nat.Prime m), shtukaReciprocalResolvent m) ≤
      2 * (Real.sqrt (N : ℝ) - 1) := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have hempty : (Finset.Icc 2 1).filter (fun m => ¬ Nat.Prime m) = ∅ := by decide
    rw [hempty, Finset.sum_empty, Nat.cast_one, Real.sqrt_one, sub_self, mul_zero]
  · have hsub : (Finset.Icc 2 N).filter (fun m => ¬ Nat.Prime m) ⊆ Finset.Icc 2 N :=
      Finset.filter_subset _ _
    have hdiff_nn : ∀ m ∈ Finset.Icc 2 N,
        0 ≤ 2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
      intro m _
      have hle : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
      linarith only [hle]
    have htele :
        (∑ m ∈ Finset.Icc 2 N, 2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ))) =
          2 * (Real.sqrt (N : ℝ) - 1) := by
      rw [← Finset.mul_sum]
      have hbij :
          (∑ m ∈ Finset.Icc 2 N, (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ))) =
            ∑ j ∈ Finset.range (N - 1),
              (Real.sqrt ((j + 1 + 1 : ℕ) : ℝ) - Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
        symm
        refine Finset.sum_bij (fun j _ => j + 2) ?_ ?_ ?_ ?_
        · intro j hj
          dsimp only
          have hj_lt := Finset.mem_range.mp hj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j₁ _ j₂ _ h; dsimp only at h; omega
        · intro m hm
          rcases Finset.mem_Icc.mp hm with ⟨hm2, hmN⟩
          exact ⟨m - 2, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro j _
          dsimp only
          have h1 : j + 1 + 1 = j + 2 := by omega
          have h2 : (j + 2) - 1 = j + 1 := by omega
          rw [h1, h2]
      rw [hbij, Finset.sum_range_sub (fun j : ℕ => Real.sqrt ((j + 1 : ℕ) : ℝ)) (N - 1)]
      have htop : (N - 1) + 1 = N := by omega
      rw [htop]
      simp
    calc (∑ m ∈ (Finset.Icc 2 N).filter (fun m => ¬ Nat.Prime m), shtukaReciprocalResolvent m)
        ≤ ∑ m ∈ (Finset.Icc 2 N).filter (fun m => ¬ Nat.Prime m),
            2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun m hm =>
            composite_shtukaReciprocalResolvent_le_two_sqrt_diff
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
              (Finset.mem_filter.mp hm).2
      _ ≤ ∑ m ∈ Finset.Icc 2 N, 2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hdiff_nn m hm)
      _ = 2 * (Real.sqrt (N : ℝ) - 1) := htele

/-- **Unconditional Sub-`√X` Dyadic Twin-Prime Defect of `shtukaReciprocalResolvent`**:
For every `X ≥ 2`, the unsieved twin-shifted product observable
`∑_{n ∈ Icc X (2 * X)} shtukaReciprocalResolvent n * shtukaReciprocalResolvent (n + 2)`
approximates the exact dyadic twin-prime count `((Finset.Icc X (2 * X)).filter TwinPrimePair).card`
from above with global unsieved composite defect at most `4 * Real.sqrt (X : ℝ)`. -/
theorem dyadic_twinPrime_shtukaReciprocalResolvent_defect_le_four_sqrt {X : ℕ} (hX : 2 ≤ X) :
    (((Finset.Icc X (2 * X)).filter TwinPrimePair).card : ℝ) ≤
      (∑ n ∈ Finset.Icc X (2 * X),
        shtukaReciprocalResolvent n * shtukaReciprocalResolvent (n + 2)) ∧
    (∑ n ∈ Finset.Icc X (2 * X),
        shtukaReciprocalResolvent n * shtukaReciprocalResolvent (n + 2)) -
      (((Finset.Icc X (2 * X)).filter TwinPrimePair).card : ℝ) ≤
      4 * Real.sqrt (X : ℝ) := by
  let I := Finset.Icc X (2 * X)
  let I_tp := I.filter TwinPrimePair
  let I_comp := I.filter (fun n => ¬ TwinPrimePair n)
  have htp_eq :
      (∑ n ∈ I_tp, shtukaReciprocalResolvent n * shtukaReciprocalResolvent (n + 2)) =
        (I_tp.card : ℝ) := by
    have hpt : ∀ n ∈ I_tp, shtukaReciprocalResolvent n * shtukaReciprocalResolvent (n + 2) = 1 := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hp1, hp2⟩
      have hn2 : 2 ≤ n := le_trans hX (Finset.mem_Icc.mp hnI).1
      rw [(shtukaReciprocalResolvent_characterization hn2).2.1.2.2.mpr hp1,
        (shtukaReciprocalResolvent_characterization (by omega : 2 ≤ n + 2)).2.1.2.2.mpr hp2,
        mul_one]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsplit :
      (∑ n ∈ I, shtukaReciprocalResolvent n * shtukaReciprocalResolvent (n + 2)) =
        (I_tp.card : ℝ) +
          (∑ n ∈ I_comp, shtukaReciprocalResolvent n * shtukaReciprocalResolvent (n + 2)) := by
    rw [← htp_eq]
    exact (Finset.sum_filter_add_sum_filter_not I TwinPrimePair
      (fun n => shtukaReciprocalResolvent n * shtukaReciprocalResolvent (n + 2))).symm
  have hcomp_nn :
      0 ≤ ∑ n ∈ I_comp, shtukaReciprocalResolvent n * shtukaReciprocalResolvent (n + 2) :=
    Finset.sum_nonneg fun n hn => by
      have hn2 : 2 ≤ n := le_trans hX (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      exact mul_nonneg
        (le_of_lt (shtukaReciprocalResolvent_characterization hn2).2.1.1)
        (le_of_lt (shtukaReciprocalResolvent_characterization (by omega : 2 ≤ n + 2)).2.1.1)
  -- On `n ∈ I_comp`, either `¬ Prime n` or `¬ Prime (n + 2)`, so `ρ(n) ρ(n + 2) ≤ (if ¬ Prime n then ρ(n) else 0) + (if ¬ Prime (n + 2) then ρ(n + 2) else 0)`
  have hpt_comp : ∀ n ∈ I_comp,
      shtukaReciprocalResolvent n * shtukaReciprocalResolvent (n + 2) ≤
        (if ¬ Nat.Prime n then shtukaReciprocalResolvent n else 0) +
          (if ¬ Nat.Prime (n + 2) then shtukaReciprocalResolvent (n + 2) else 0) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnot_tp⟩
    have hn2 : 2 ≤ n := le_trans hX (Finset.mem_Icc.mp hnI).1
    have hr1_nn : 0 ≤ shtukaReciprocalResolvent n :=
      le_of_lt (shtukaReciprocalResolvent_characterization hn2).2.1.1
    have hr1_le1 : shtukaReciprocalResolvent n ≤ 1 :=
      (shtukaReciprocalResolvent_characterization hn2).2.1.2.1
    have hr2_nn : 0 ≤ shtukaReciprocalResolvent (n + 2) :=
      le_of_lt (shtukaReciprocalResolvent_characterization (by omega : 2 ≤ n + 2)).2.1.1
    have hr2_le1 : shtukaReciprocalResolvent (n + 2) ≤ 1 :=
      (shtukaReciprocalResolvent_characterization (by omega : 2 ≤ n + 2)).2.1.2.1
    by_cases hp1 : Nat.Prime n
    · have hnp2 : ¬ Nat.Prime (n + 2) := fun hp2 => hnot_tp ⟨hp1, hp2⟩
      rw [if_neg (not_not.mpr hp1), if_pos hnp2, zero_add]
      calc shtukaReciprocalResolvent n * shtukaReciprocalResolvent (n + 2)
          ≤ 1 * shtukaReciprocalResolvent (n + 2) := mul_le_mul_of_nonneg_right hr1_le1 hr2_nn
        _ = shtukaReciprocalResolvent (n + 2) := one_mul _
    · rw [if_pos hp1]
      have h2_term_nn : 0 ≤ (if ¬ Nat.Prime (n + 2) then shtukaReciprocalResolvent (n + 2) else 0) := by
        by_cases hnp2 : ¬ Nat.Prime (n + 2)
        · rw [if_pos hnp2]; exact hr2_nn
        · rw [if_neg hnp2]
      have hm1 : shtukaReciprocalResolvent n * shtukaReciprocalResolvent (n + 2) ≤
          shtukaReciprocalResolvent n := by
        calc shtukaReciprocalResolvent n * shtukaReciprocalResolvent (n + 2)
            ≤ shtukaReciprocalResolvent n * 1 := mul_le_mul_of_nonneg_left hr2_le1 hr1_nn
          _ = shtukaReciprocalResolvent n := mul_one _
      linarith only [hm1, h2_term_nn]
  -- Bound each of the two composite sums on `Icc X (2 * X)` by `2 * Real.sqrt (X : ℝ)`!
  have htele_window : ∀ c : ℕ,
      (∑ n ∈ I, if ¬ Nat.Prime (n + c) then shtukaReciprocalResolvent (n + c) else 0) ≤
        2 * Real.sqrt (X : ℝ) := by
    intro c
    have hpt_n : ∀ n ∈ I,
        (if ¬ Nat.Prime (n + c) then shtukaReciprocalResolvent (n + c) else 0) ≤
          2 * (Real.sqrt ((n + c : ℕ) : ℝ) - Real.sqrt ((n + c - 1 : ℕ) : ℝ)) := by
      intro n hn
      have hn2 : 2 ≤ n + c := by have := (Finset.mem_Icc.mp hn).1; omega
      have hdiff_nn : 0 ≤ 2 * (Real.sqrt ((n + c : ℕ) : ℝ) - Real.sqrt ((n + c - 1 : ℕ) : ℝ)) := by
        have hle : Real.sqrt ((n + c - 1 : ℕ) : ℝ) ≤ Real.sqrt ((n + c : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le (n + c) 1)
        linarith only [hle]
      by_cases hnp : ¬ Nat.Prime (n + c)
      · rw [if_pos hnp]
        exact composite_shtukaReciprocalResolvent_le_two_sqrt_diff hn2 hnp
      · rw [if_neg hnp]; exact hdiff_nn
    have htele :
        (∑ n ∈ I, 2 * (Real.sqrt ((n + c : ℕ) : ℝ) - Real.sqrt ((n + c - 1 : ℕ) : ℝ))) =
          2 * (Real.sqrt ((2 * X + c : ℕ) : ℝ) - Real.sqrt ((X + c - 1 : ℕ) : ℝ)) := by
      rw [← Finset.mul_sum]
      have hbij :
          (∑ n ∈ I, (Real.sqrt ((n + c : ℕ) : ℝ) - Real.sqrt ((n + c - 1 : ℕ) : ℝ))) =
            ∑ j ∈ Finset.range (X + 1),
              (Real.sqrt ((X + c + j : ℕ) : ℝ) - Real.sqrt ((X + c - 1 + j : ℕ) : ℝ)) := by
        symm
        refine Finset.sum_bij (fun j _ => X + j) ?_ ?_ ?_ ?_
        · intro j hj
          dsimp only
          have hj_lt := Finset.mem_range.mp hj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j₁ _ j₂ _ h; dsimp only at h; omega
        · intro n hn
          rcases Finset.mem_Icc.mp hn with ⟨hlo, hhi⟩
          exact ⟨n - X, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro j _
          dsimp only
          have e1 : X + j + c = X + c + j := by omega
          have e2 : X + c + j - 1 = X + c - 1 + j := by omega
          rw [e1, e2]
      have hstep_fn : ∀ j : ℕ,
          Real.sqrt ((X + c + j : ℕ) : ℝ) - Real.sqrt ((X + c - 1 + j : ℕ) : ℝ) =
            Real.sqrt ((X + c - 1 + (j + 1) : ℕ) : ℝ) - Real.sqrt ((X + c - 1 + j : ℕ) : ℝ) := by
        intro j
        have e : X + c + j = X + c - 1 + (j + 1) := by omega
        rw [e]
      simp_rw [hbij, hstep_fn,
        Finset.sum_range_sub (fun j : ℕ => Real.sqrt ((X + c - 1 + j : ℕ) : ℝ)) (X + 1)]
      have htop : X + c - 1 + (X + 1) = 2 * X + c := by omega
      have hbot : X + c - 1 + 0 = X + c - 1 := by omega
      rw [htop, hbot]
    -- Show `Real.sqrt (2 * X + c) - Real.sqrt (X + c - 1) ≤ Real.sqrt X` by squaring!
    have hgap_sqrt :
        Real.sqrt ((2 * X + c : ℕ) : ℝ) - Real.sqrt ((X + c - 1 : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
      let a := Real.sqrt ((X + c - 1 : ℕ) : ℝ)
      let b := Real.sqrt (X : ℝ)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hb_pos : 0 < b := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have ha2 : a ^ 2 = ((X + c - 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have hb2 : b ^ 2 = (X : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have hab_ge1 : (1 : ℝ) ≤ 2 * a * b := by
        have ha1 : (1 : ℝ) ≤ a := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ X + c - 1))
        have hb1 : (1 : ℝ) ≤ b := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ X))
        nlinarith only [ha1, hb1]
      have hsum_sq : ((2 * X + c : ℕ) : ℝ) ≤ (a + b) ^ 2 := by
        have hcast_eq : ((2 * X + c : ℕ) : ℝ) = ((X + c - 1 : ℕ) : ℝ) + (X : ℝ) + 1 := by
          have hn : 2 * X + c = (X + c - 1) + X + 1 := by omega
          exact_mod_cast hn
        calc ((2 * X + c : ℕ) : ℝ)
            = a ^ 2 + b ^ 2 + 1 := by rw [hcast_eq, ha2, hb2]
          _ ≤ a ^ 2 + b ^ 2 + 2 * a * b := by linarith only [hab_ge1]
          _ = (a + b) ^ 2 := by ring
      have hsqrt_le : Real.sqrt ((2 * X + c : ℕ) : ℝ) ≤ a + b := by
        calc Real.sqrt ((2 * X + c : ℕ) : ℝ)
            ≤ Real.sqrt ((a + b) ^ 2) := Real.sqrt_le_sqrt hsum_sq
          _ = a + b := Real.sqrt_sq (by linarith only [ha_pos, hb_pos])
      dsimp [a, b] at hsqrt_le
      linarith only [hsqrt_le]
    calc (∑ n ∈ I, if ¬ Nat.Prime (n + c) then shtukaReciprocalResolvent (n + c) else 0)
        ≤ ∑ n ∈ I, 2 * (Real.sqrt ((n + c : ℕ) : ℝ) - Real.sqrt ((n + c - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hpt_n
      _ = 2 * (Real.sqrt ((2 * X + c : ℕ) : ℝ) - Real.sqrt ((X + c - 1 : ℕ) : ℝ)) := htele
      _ ≤ 2 * Real.sqrt (X : ℝ) := by linarith only [hgap_sqrt]
  refine ⟨by linarith only [hsplit, hcomp_nn], ?_⟩
  have hcomp_le :
      (∑ n ∈ I_comp, shtukaReciprocalResolvent n * shtukaReciprocalResolvent (n + 2)) ≤
        4 * Real.sqrt (X : ℝ) := by
    calc (∑ n ∈ I_comp, shtukaReciprocalResolvent n * shtukaReciprocalResolvent (n + 2))
        ≤ ∑ n ∈ I_comp,
            ((if ¬ Nat.Prime n then shtukaReciprocalResolvent n else 0) +
              (if ¬ Nat.Prime (n + 2) then shtukaReciprocalResolvent (n + 2) else 0)) :=
          Finset.sum_le_sum hpt_comp
      _ ≤ ∑ n ∈ I,
            ((if ¬ Nat.Prime n then shtukaReciprocalResolvent n else 0) +
              (if ¬ Nat.Prime (n + 2) then shtukaReciprocalResolvent (n + 2) else 0)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ => by
            have hn2 : 2 ≤ n := le_trans hX (Finset.mem_Icc.mp hn).1
            have h1 : 0 ≤ (if ¬ Nat.Prime n then shtukaReciprocalResolvent n else 0) := by
              by_cases hnp1 : ¬ Nat.Prime n
              · rw [if_pos hnp1]; exact le_of_lt (shtukaReciprocalResolvent_characterization hn2).2.1.1
              · rw [if_neg hnp1]
            have h2 : 0 ≤ (if ¬ Nat.Prime (n + 2) then shtukaReciprocalResolvent (n + 2) else 0) := by
              by_cases hnp2 : ¬ Nat.Prime (n + 2)
              · rw [if_pos hnp2]; exact le_of_lt (shtukaReciprocalResolvent_characterization (by omega)).2.1.1
              · rw [if_neg hnp2]
            linarith only [h1, h2]
      _ = (∑ n ∈ I, if ¬ Nat.Prime (n + 0) then shtukaReciprocalResolvent (n + 0) else 0) +
            (∑ n ∈ I, if ¬ Nat.Prime (n + 2) then shtukaReciprocalResolvent (n + 2) else 0) := by
          rw [Finset.sum_add_distrib]
          simp only [Nat.add_zero]
      _ ≤ 2 * Real.sqrt (X : ℝ) + 2 * Real.sqrt (X : ℝ) :=
          add_le_add (htele_window 0) (htele_window 2)
      _ = 4 * Real.sqrt (X : ℝ) := by ring
  linarith only [hsplit, hcomp_le]

end

end F1.ThetaLinkModel
