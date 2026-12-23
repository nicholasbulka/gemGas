import ShtukaMultiplicity.HadamardSpectralMultiplicity_candidate

/-!
# Carry-Sum Conservation, Horner Carry-Transfer Semigroups, Hyperbolic-Pair Floor-Group Block Stabilization, & Paley–Zygmund Short-Seed Spanning Rank

> **STATUS: ACTIVE FRONTIER (Kummer / Du–Lagarias Carry Conservation, Horner State-Transfer Semigroup & Pure-Isometry Shell-Blindness No-Go, Hyperbolic-Pair Floor-Group Block Stabilization, & Paley–Zygmund Short-Seed `r`-Row Extraction — Zero Tensor Vocabulary)**

Building directly on `HadamardSpectralMultiplicity_candidate`, `ShtukaLocalToGlobalEndgame_candidate`,
and `CrossPrimeArtinHasseArakelovDegree_candidate`, this active-frontier module formalizes the four
multi-step carry, block-stabilization, and short-seed spanning-rank mechanisms connecting our
Spectral-Hadamard shtuka chain to the hyperbolic-pair / second-moment architecture:

1. **Kummer Binomial Carry Identity, Du–Lagarias Digit-Sum Carry Conservation, Horner Carry-Transfer
   Semigroup, & the Pure-Isometry Shell-Blindness No-Go Theorem (Section 1)**:
   - Proves the exact **Kummer Binomial Digit-Sum Carry Identity**
     (`kummer_binomial_digitSum_carry_identity`):
     `(p - 1) * padicValNat p (n.choose k) + (p.digits n).sum = (p.digits k).sum + (p.digits (n - k)).sum`
     for every prime `p` and `k ≤ n`, together with **Du–Lagarias's Pascal-Row Digit-Sum Formula**
     (`duLagarias_pascalRowProduct_digitSum_carry_law`):
     `(p - 1) * padicValNat p (duLagariasPascalRowProd n) + (n - 1) * (p.digits n).sum =
     2 * ∑ k ∈ Finset.range n, (p.digits k).sum` (`n ≥ 1`), verified on `v_5(G_6) = 3`.
   - Formalizes the `(D + 1) × (D + 1)` **Horner–Taylor Carry-Transfer Matrix**
     `hornerCarryTransfer D b u` (`(T_{b, u})_{m, j} = (m.choose j) b^j u^(m - j)`), proves the exact
     two-stage carry semigroup law `T_{b₁, u₁} * T_{b₂, u₂} = T_{b₁ * b₂, u₁ + b₁ * u₂}`, and proves
     `k`-step bounded-digit power reconstruction from the unit seed vector `e_0 = (1, 0, …, 0)`
     (`hornerCarryTransfer_semigroup_and_unitSeed_powers`).
   - Proves the **Pure Square-Isometry Shell-Blindness No-Go Theorem**
     (`unitSeed_colOrthogonalChain_gramDet_eq_qPow_and_shellPrime_blind`): whenever `M₀` has
     orthonormal rows (`M₀ * M₀ᴴ = 1_r`) and every step `g t` is column-orthogonal (`(g t)ᴴ * (g t) = q • 1`),
     `gaussianIntGramDetNat (rawShtukaChainEval M₀ g) = q ^ (k * r)` has **zero** `p`-adic valuation
     at every shell prime `p ≠ q`—proving rigorously why nonzero Loewner compression defect (`D_t ≠ 0`)
     is indispensable for multi-step prime-divisibility accumulation.

2. **Hyperbolic-Pair Floor-Group Block-Diagonal Forcing & Loewner Spectral Closure Across
   Incompatible Coordinate Splits (Section 2)**:
   - Formalizes the split Hermitian hyperbolic-pair form `J_{X ⊕ H} = fromBlocks J_X 0 0 ![![0, 1], ![1, 0]]`
     on `(Fin n ⊕ Fin 2) → ℂ`, proves stretch-and-shrink isotropic invariance `e ↦ α e, f ↦ (star α)⁻¹ f`,
     and proves the **Floor-Group Block-Diagonal Forcing Theorem**
     (`hyperbolicPair_floorGroup_forces_blockDiagonal`): an operator `M = fromBlocks A B C D`
     preserving `J_{X ⊕ H}` fixes the hyperbolic pair `(e, f)` individually **if and only if**
     `B = 0 ∧ C = 0 ∧ D = 1 ∧ Aᴴ * J_X * A = J_X` (`M = fromBlocks A 0 0 1`).
   - Proves **Zero-Cost Floor-Group Identity-Block Extension, Kronecker-Identity Stage Routing, &
     Multi-Split Composition Closure** for `IsLoewnerSpectralBounded`
     (`loewnerSpectralBounded_floorGroup_blockDiag_kroneckerId_and_comp`):
     * `fromBlocks g₁ 0 0 g₂` (reindexed to `Fin`) satisfies `IsLoewnerSpectralBounded _ (max Λ₁ Λ₂)`,
       so locking `L_fix` already-processed coordinates via `fromBlocks 1_{L_fix} 0 0 g` adds **zero**
       spectral cost whenever `1 ≤ Λ`;
     * `gaussianMatrixKronecker 1_m g` and `gaussianMatrixKronecker g 1_m` preserve the **exact**
       bound `IsLoewnerSpectralBounded _ Λ` for every `m ≥ 1`;
     * Composing `g₂ * g₁` across **arbitrary incompatible coordinate splits** satisfies
       `IsLoewnerSpectralBounded (g₂ * g₁) (Λ₂ * Λ₁)`.

3. **Constructive Gram–Schmidt Factorization, Cauchy–Schwarz Second-Moment Trace Rank Lower Bound,
   & Automatic Short-Seed `r`-Row Extraction (Section 3)**:
   - Proves an explicit constructive Gram–Schmidt factorization (`complex_matrix_gramSchmidt_factorization`)
     producing `k ≤ N`, `U : Matrix (Fin k) (Fin L) ℂ` (`U * Uᴴ = 1_k`), `C : Matrix (Fin N) (Fin k) ℂ`
     (`A = C * U`), and an injective selection `sel : Fin k → Fin N` whose `r × L` prefix slice has
     strictly positive Gram determinant for **every** `r ≤ k`.
   - Proves the **Hermitian Cauchy–Schwarz Second-Moment Trace Inequality**
     (`hermitianGram_trace_sq_and_paleyZygmund_rowSlice_extraction`) with zero spectral-theorem
     prerequisites: whenever `(r - 1 : ℝ) * (((A * Aᴴ) * (A * Aᴴ)).trace).re < (((A * Aᴴ).trace).re) ^ 2`
     (`1 ≤ r`), there **unconditionally exists** an injective `r`-row selection `sel : Fin r → Fin N`
     with `0 < (((A.submatrix sel id) * (A.submatrix sel id)ᴴ).det).re`.

4. **Short-Seed Paley–Zygmund Pool Witness (`CMPaleyZygmundPoolChainWitness`), Worked Unit-Seed
   `1₄ → 4 × 3` `F₄` Pool Benchmark, & Polylog-Loss GRH Reducers (Section 4)**:
   - Verifies on the `4 × 4` unit-indicator seed pool `M_pool = 1_4` (`H_seed = 1`, `log H_seed = 0`)
     compressed through `G₃₄` (`3 × 4` partial-Hadamard `F₄` slice) that `Tr(Q_pool) = 12`,
     `Tr(Q_pool²) = 48`, `(3 - 1) * 48 = 96 < 144 = 12²`, automatically extracting `r = 3` unit-seed
     rows with positive terminal Gram determinant (`= 64 > 0`,
     `concrete_paleyZygmund_unitSeed_F4_pool_benchmark`).
   - Formalizes `CMPaleyZygmundPoolChainWitness W u`, proves automatic extraction into
     `CMSpectralHadamardChainWitness W u` (`cmPaleyZygmundPoolChain_exists_spectralHadamardChain`) with
     unchanged short seed height `H_seed`, and proves polylog-loss reducers for standalone `β`-GRH,
     standalone `ζ`-RH, and coupled `ζ_ℚ(i)`-GRH (`polylog_paleyZygmundPoolChain_implies_RH_and_betaGRH`).
-/

namespace F1.ThetaLinkModel

noncomputable section

open Complex Filter Topology MeasureTheory Set Finset Matrix

/-! ## Section 1. Kummer / Du–Lagarias Carry Conservation, Horner Carry-Transfer Semigroup, & Isometry No-Go -/

/-- **Kummer Binomial Digit-Sum Carry Conservation Identity**:
For every prime `p` and `k ≤ n`, `(p - 1) * v_p(n.choose k) + s_p(n) = s_p(k) + s_p(n - k)`. -/
theorem kummer_binomial_digitSum_carry_identity {p n k : ℕ}
    (hp : Nat.Prime p) (hkn : k ≤ n) :
    (p - 1) * padicValNat p (n.choose k) + (p.digits n).sum =
      (p.digits k).sum + (p.digits (n - k)).sum := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hfac := Nat.choose_mul_factorial_mul_factorial hkn
  have hc_ne : n.choose k ≠ 0 := (Nat.choose_pos hkn).ne'
  have hk_ne : k.factorial ≠ 0 := (Nat.factorial_pos k).ne'
  have hnk_ne : (n - k).factorial ≠ 0 := (Nat.factorial_pos (n - k)).ne'
  have hck_ne : n.choose k * k.factorial ≠ 0 := mul_ne_zero hc_ne hk_ne
  have hval := congrArg (padicValNat p) hfac
  rw [padicValNat.mul hck_ne hnk_ne, padicValNat.mul hc_ne hk_ne] at hval
  have hleg_n := sub_one_mul_padicValNat_factorial (p := p) n
  have hleg_k := sub_one_mul_padicValNat_factorial (p := p) k
  have hleg_nk := sub_one_mul_padicValNat_factorial (p := p) (n - k)
  have hle_n : (p.digits n).sum ≤ n := Nat.digit_sum_le p n
  have hle_k : (p.digits k).sum ≤ k := Nat.digit_sum_le p k
  have hle_nk : (p.digits (n - k)).sum ≤ n - k := Nat.digit_sum_le p (n - k)
  have hmul :
      (p - 1) * padicValNat p (n.choose k) +
        (p - 1) * padicValNat p k.factorial +
        (p - 1) * padicValNat p (n - k).factorial =
      (p - 1) * padicValNat p n.factorial := by
    calc (p - 1) * padicValNat p (n.choose k) +
            (p - 1) * padicValNat p k.factorial +
            (p - 1) * padicValNat p (n - k).factorial
        = (p - 1) * (padicValNat p (n.choose k) + padicValNat p k.factorial +
            padicValNat p (n - k).factorial) := by ring
      _ = (p - 1) * padicValNat p n.factorial := by rw [hval]
  omega

/-- **Du–Lagarias Pascal-Row Product Digit-Sum Carry Law & Worked `G_6, p = 5` Verification**:
1. For every prime `p` and `n ≥ 1`,
   `(p - 1) * padicValNat p (duLagariasPascalRowProd n) + (n - 1) * (p.digits n).sum =
   2 * ∑ k ∈ Finset.range n, (p.digits k).sum`;
2. Worked benchmark at `n = 6, p = 5`: `duLagariasPascalRowProd 6 = 162000` and
   `padicValNat 5 (duLagariasPascalRowProd 6) = 3` (`(2 * 11 - 5 * 2) / 4 = 3`). -/
theorem duLagarias_pascalRowProduct_digitSum_carry_law :
    (∀ {p n : ℕ}, Nat.Prime p → 1 ≤ n →
      (p - 1) * padicValNat p (duLagariasPascalRowProd n) + (n - 1) * (p.digits n).sum =
        2 * ∑ k ∈ Finset.range n, (p.digits k).sum) ∧
    (duLagariasPascalRowProd 6 = 162000 ∧ padicValNat 5 (duLagariasPascalRowProd 6) = 3) := by
  refine ⟨?_, ?_⟩
  · intro p n hp hn1
    haveI : Fact p.Prime := ⟨hp⟩
    have hrow := duLagarias_pascalRowProduct_valuation_and_shell_blind.1 (q := p) n
    have hmul :
        (p - 1) * padicValNat p (duLagariasPascalRowProd n) +
          2 * (∑ k ∈ Finset.range (n + 1), (p - 1) * padicValNat p k.factorial) =
        (n + 1) * ((p - 1) * padicValNat p n.factorial) := by
      calc (p - 1) * padicValNat p (duLagariasPascalRowProd n) +
              2 * (∑ k ∈ Finset.range (n + 1), (p - 1) * padicValNat p k.factorial)
          = (p - 1) * (padicValNat p (duLagariasPascalRowProd n) +
              2 * ∑ k ∈ Finset.range (n + 1), padicValNat p k.factorial) := by
              rw [← Finset.mul_sum]; ring
        _ = (p - 1) * ((n + 1) * padicValNat p n.factorial) := by rw [hrow]
        _ = (n + 1) * ((p - 1) * padicValNat p n.factorial) := by ring
    have hsum_leg :
        (∑ k ∈ Finset.range (n + 1), (p - 1) * padicValNat p k.factorial) +
          (∑ k ∈ Finset.range (n + 1), (p.digits k).sum) =
        ∑ k ∈ Finset.range (n + 1), k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 := sub_one_mul_padicValNat_factorial (p := p) k
      have h2 := Nat.digit_sum_le p k
      omega
    have hgauss : 2 * (∑ k ∈ Finset.range (n + 1), k) = n * (n + 1) := by
      clear hmul hsum_leg hrow hn1
      induction n with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          ring
    have hleg_n : (p - 1) * padicValNat p n.factorial + (p.digits n).sum = n := by
      have h1 := sub_one_mul_padicValNat_factorial (p := p) n
      have h2 := Nat.digit_sum_le p n
      omega
    have hrhs_expand :
        (n + 1) * ((p - 1) * padicValNat p n.factorial) + (n + 1) * (p.digits n).sum =
          n * (n + 1) := by
      calc (n + 1) * ((p - 1) * padicValNat p n.factorial) + (n + 1) * (p.digits n).sum
          = (n + 1) * ((p - 1) * padicValNat p n.factorial + (p.digits n).sum) := by ring
        _ = (n + 1) * n := by rw [hleg_n]
        _ = n * (n + 1) := mul_comm _ _
    have hfull_range :
        (p - 1) * padicValNat p (duLagariasPascalRowProd n) + (n + 1) * (p.digits n).sum =
          2 * ∑ k ∈ Finset.range (n + 1), (p.digits k).sum := by
      omega
    rw [Finset.sum_range_succ, mul_add] at hfull_range
    have hsplit_n :
        (n + 1) * (p.digits n).sum = (n - 1) * (p.digits n).sum + 2 * (p.digits n).sum := by
      rcases n with _ | m
      · omega
      · simp only [Nat.add_sub_cancel]
        ring
    omega
  · haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hd : duLagariasPascalRowProd 6 = 162000 := by
      unfold duLagariasPascalRowProd; decide
    refine ⟨hd, ?_⟩
    rw [hd]
    have hfac : (162000 : ℕ) = 5 ^ 3 * 1296 := by decide
    rw [hfac, padicValNat.mul (by decide) (by decide), padicValNat.prime_pow 3]
    have hnot : padicValNat 5 1296 = 0 :=
      padicValNat.eq_zero_of_not_dvd (by decide)
    omega

private lemma choose_mul_sub_identity {m j l : ℕ} (hlj : l ≤ j) (hjm : j ≤ m) :
    m.choose j * j.choose l = m.choose l * (m - l).choose (j - l) := by
  have hmj := Nat.choose_mul_factorial_mul_factorial hjm
  have hjl := Nat.choose_mul_factorial_mul_factorial hlj
  have hml := Nat.choose_mul_factorial_mul_factorial (hlj.trans hjm)
  have hsub := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hjm l)
  have hsub_eq : m - l - (j - l) = m - j := by omega
  rw [hsub_eq] at hsub
  have hpos : 0 < l.factorial * (j - l).factorial * (m - j).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  apply Nat.mul_right_cancel hpos
  have hlhs :
      m.choose j * j.choose l * (l.factorial * (j - l).factorial * (m - j).factorial) =
        m.factorial := by
    calc m.choose j * j.choose l * (l.factorial * (j - l).factorial * (m - j).factorial)
        = m.choose j * (j.choose l * l.factorial * (j - l).factorial) * (m - j).factorial := by
            ring
      _ = m.choose j * j.factorial * (m - j).factorial := by rw [hjl]
      _ = m.factorial := hmj
  have hrhs :
      m.choose l * (m - l).choose (j - l) *
          (l.factorial * (j - l).factorial * (m - j).factorial) =
        m.factorial := by
    calc m.choose l * (m - l).choose (j - l) *
            (l.factorial * (j - l).factorial * (m - j).factorial)
        = m.choose l * l.factorial *
            ((m - l).choose (j - l) * (j - l).factorial * (m - j).factorial) := by
            ring
      _ = m.choose l * l.factorial * (m - l).factorial := by rw [hsub]
      _ = m.factorial := hml
  rw [hlhs, hrhs]

/-- **`(D + 1) × (D + 1)` Lower-Triangular Horner–Taylor Carry-Transfer Matrix**:
Represents the affine carry-step substitution `x ↦ u + b x` on the monomial state basis
`(1, x, …, x^D)ᵀ` via `(T_{b, u})_{m, j} = (m.choose j) * b^j * u^(m - j)` for `j ≤ m`. -/
def hornerCarryTransfer (D : ℕ) (b u : ℤ) : Matrix (Fin (D + 1)) (Fin (D + 1)) ℤ :=
  Matrix.of fun m j =>
    if j.1 ≤ m.1 then (m.1.choose j.1 : ℤ) * b ^ j.1 * u ^ (m.1 - j.1) else 0

/-- **Exact Horner Carry-Transfer Semigroup & `k`-Step Unit-Seed Power Reconstruction**:
1. *Two-Stage Carry Semigroup Law*:
   `hornerCarryTransfer D b₁ u₁ * hornerCarryTransfer D b₂ u₂ =
   hornerCarryTransfer D (b₁ * b₂) (u₁ + b₁ * u₂)`;
2. *Zero-Step Identity*: `hornerCarryTransfer D 1 0 = 1`;
3. *`k`-Step Bounded-Digit Reconstruction from Unit Seed `e_0 = Pi.single 0 1`*:
   Iterating `k` single-digit matrices `T_{b, u_0} * T_{b, u_1} * ⋯ * T_{b, u_{k-1}}` (whose
   entries depend only on bounded single digits `u_t`, independent of `k`) on the unit seed vector
   `e_0` (`‖e_0‖₂ = 1`) reconstructs `((∑_{t < k} u_t * b^t)^m)_{0 ≤ m ≤ D}` exactly. -/
theorem hornerCarryTransfer_semigroup_and_unitSeed_powers (D : ℕ) :
    (∀ b₁ u₁ b₂ u₂ : ℤ,
      hornerCarryTransfer D b₁ u₁ * hornerCarryTransfer D b₂ u₂ =
        hornerCarryTransfer D (b₁ * b₂) (u₁ + b₁ * u₂)) ∧
    hornerCarryTransfer D 1 0 = 1 ∧
    (∀ (k : ℕ) (b : ℤ) (u : Fin k → ℤ),
      ((List.ofFn fun t : Fin k => hornerCarryTransfer D b (u t)).prod *ᵥ
        (Pi.single (0 : Fin (D + 1)) (1 : ℤ))) =
      fun m : Fin (D + 1) => (∑ t : Fin k, u t * b ^ (t : ℕ)) ^ m.1) := by
  have hmul :
      ∀ b₁ u₁ b₂ u₂ : ℤ,
        hornerCarryTransfer D b₁ u₁ * hornerCarryTransfer D b₂ u₂ =
          hornerCarryTransfer D (b₁ * b₂) (u₁ + b₁ * u₂) := by
    intro b₁ u₁ b₂ u₂
    refine Matrix.ext fun m l => ?_
    simp only [Matrix.mul_apply, hornerCarryTransfer, Matrix.of_apply]
    by_cases hlm : l.1 ≤ m.1
    · rw [if_pos hlm]
      have hfin_to_range :
          (∑ j : Fin (D + 1),
              (if j.1 ≤ m.1 then (m.1.choose j.1 : ℤ) * b₁ ^ j.1 * u₁ ^ (m.1 - j.1) else 0) *
                (if l.1 ≤ j.1 then (j.1.choose l.1 : ℤ) * b₂ ^ l.1 * u₂ ^ (j.1 - l.1) else 0)) =
            ∑ j ∈ Finset.range (D + 1),
              (if j ≤ m.1 then (m.1.choose j : ℤ) * b₁ ^ j * u₁ ^ (m.1 - j) else 0) *
                (if l.1 ≤ j then (j.choose l.1 : ℤ) * b₂ ^ l.1 * u₂ ^ (j - l.1) else 0) :=
        Fin.sum_univ_eq_sum_range
          (fun j =>
            (if j ≤ m.1 then (m.1.choose j : ℤ) * b₁ ^ j * u₁ ^ (m.1 - j) else 0) *
              (if l.1 ≤ j then (j.choose l.1 : ℤ) * b₂ ^ l.1 * u₂ ^ (j - l.1) else 0))
          (D + 1)
      rw [hfin_to_range]
      have hsub_ico : Finset.Ico l.1 (m.1 + 1) ⊆ Finset.range (D + 1) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        rw [Finset.mem_range]
        omega
      have hrestrict :
          (∑ j ∈ Finset.range (D + 1),
              (if j ≤ m.1 then (m.1.choose j : ℤ) * b₁ ^ j * u₁ ^ (m.1 - j) else 0) *
                (if l.1 ≤ j then (j.choose l.1 : ℤ) * b₂ ^ l.1 * u₂ ^ (j - l.1) else 0)) =
            ∑ j ∈ Finset.Ico l.1 (m.1 + 1),
              ((m.1.choose j : ℤ) * b₁ ^ j * u₁ ^ (m.1 - j)) *
                ((j.choose l.1 : ℤ) * b₂ ^ l.1 * u₂ ^ (j - l.1)) := by
        rw [← Finset.sum_subset hsub_ico]
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          have hjm : j ≤ m.1 := by omega
          rw [if_pos hjm, if_pos hj.1]
        · intro j _ hj_not
          rw [Finset.mem_Ico] at hj_not
          by_cases hlj : l.1 ≤ j
          · have hgt : ¬(j ≤ m.1) := by omega
            rw [if_neg hgt, zero_mul]
          · rw [if_neg hlj, mul_zero]
      rw [hrestrict]
      have hshift :
          (∑ j ∈ Finset.Ico l.1 (m.1 + 1),
              ((m.1.choose j : ℤ) * b₁ ^ j * u₁ ^ (m.1 - j)) *
                ((j.choose l.1 : ℤ) * b₂ ^ l.1 * u₂ ^ (j - l.1))) =
            ∑ s ∈ Finset.range (m.1 - l.1 + 1),
              (m.1.choose l.1 : ℤ) * (b₁ * b₂) ^ l.1 *
                (((m.1 - l.1).choose s : ℤ) * (b₁ * u₂) ^ s * u₁ ^ ((m.1 - l.1) - s)) := by
        have hlen : m.1 + 1 - l.1 = m.1 - l.1 + 1 := by omega
        rw [Finset.sum_Ico_eq_sum_range, hlen]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mem_range] at hs
        have hls_le : l.1 + s ≤ m.1 := by omega
        have hchoose := choose_mul_sub_identity (Nat.le_add_right l.1 s) hls_le
        have hchoose_Z :
            ((m.1.choose (l.1 + s) : ℤ) * ((l.1 + s).choose l.1 : ℤ)) =
              (m.1.choose l.1 : ℤ) * ((m.1 - l.1).choose s : ℤ) := by
          have h1 : l.1 + s - l.1 = s := by omega
          rw [h1] at hchoose
          exact_mod_cast hchoose
        have hsub1 : m.1 - (l.1 + s) = (m.1 - l.1) - s := by omega
        have hsub2 : l.1 + s - l.1 = s := by omega
        rw [hsub1, hsub2, pow_add b₁ l.1 s, mul_pow b₁ b₂ l.1, mul_pow b₁ u₂ s]
        linear_combination (b₁ ^ l.1 * b₂ ^ l.1 * b₁ ^ s * u₂ ^ s * u₁ ^ (m.1 - l.1 - s)) *
          hchoose_Z
      rw [hshift, ← Finset.mul_sum]
      have hbinom :
          (∑ s ∈ Finset.range (m.1 - l.1 + 1),
              ((m.1 - l.1).choose s : ℤ) * (b₁ * u₂) ^ s * u₁ ^ ((m.1 - l.1) - s)) =
            (u₁ + b₁ * u₂) ^ (m.1 - l.1) := by
        rw [add_comm u₁ (b₁ * u₂), add_pow]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hbinom]
    · rw [if_neg hlm]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hlj : l.1 ≤ j.1
      · have hgt : ¬(j.1 ≤ m.1) := by omega
        rw [if_neg hgt, zero_mul]
      · rw [if_neg hlj, mul_zero]
  have hid : hornerCarryTransfer D 1 0 = 1 := by
    refine Matrix.ext fun m j => ?_
    simp only [hornerCarryTransfer, Matrix.of_apply, Matrix.one_apply, one_pow, mul_one]
    by_cases hmj : m = j
    · subst hmj
      simp [pow_zero]
    · have hjm : j ≠ m := fun h => hmj h.symm
      rw [if_neg hmj]
      by_cases hle : j.1 ≤ m.1
      · have hne_val : j.1 ≠ m.1 := fun h => hjm (Fin.ext h)
        have hpos_sub : m.1 - j.1 ≠ 0 := by omega
        rw [if_pos hle, zero_pow hpos_sub, mul_zero]
      · rw [if_neg hle]
  refine ⟨hmul, hid, ?_⟩
  have hprod_eq :
      ∀ (k : ℕ) (b : ℤ) (u : Fin k → ℤ),
        (List.ofFn fun t : Fin k => hornerCarryTransfer D b (u t)).prod =
          hornerCarryTransfer D (b ^ k) (∑ t : Fin k, u t * b ^ (t : ℕ)) := by
    intro k
    induction k with
    | zero =>
        intro b u
        simp [hid]
    | succ k ih =>
        intro b u
        rw [List.ofFn_succ, List.prod_cons, ih b (fun t => u t.succ), hmul]
        congr 1
        · ring
        · rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun t _ => by ring
  intro k b u
  rw [hprod_eq]
  ext m
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hornerCarryTransfer, Matrix.of_apply,
    Fin.val_zero, Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, pow_zero,
    one_mul, Nat.sub_zero]

/-- **Pure Square-Isometry Shell-Blindness No-Go Theorem**:
If `M₀ : Matrix (Fin r) (Fin (L 0)) ℤ[i]` has orthonormal rows (`M₀ * M₀ᴴ = 1_r`, e.g., unit
indicator rows `H_seed = 1`) and every step `g t` is column-orthogonal at scale `q`
(`(g t)ᴴ * (g t) = (q : ℤ[i]) • 1`), then:
1. `A_raw * A_rawᴴ = ((q ^ k : ℕ) : ℤ[i]) • 1_r` and `gaussianIntGramDetNat A_raw = q ^ (k * r)`;
2. For **every** prime `p` with `p ≠ q` (in particular every shell prime `p ∈ W.primes`),
   `padicValNat p (gaussianIntGramDetNat A_raw) = 0`.
Consequently, multi-step `W.primes`-divisibility accumulation mathematically requires nonzero
Loewner compression defect (`D_t ≠ 0`, i.e., staged partial-Hadamard / floor-group restriction). -/
theorem unitSeed_colOrthogonalChain_gramDet_eq_qPow_and_shellPrime_blind
    {r k q : ℕ} (hq : Nat.Prime q) {L : Fin (k + 1) → ℕ}
    (M₀ : Matrix (Fin r) (Fin (L 0)) GaussianInt)
    (hM₀ : M₀ * M₀.conjTranspose = (1 : Matrix (Fin r) (Fin r) GaussianInt))
    (g : ∀ t : Fin k, Matrix (Fin (L t.succ)) (Fin (L t.castSucc)) GaussianInt)
    (horth : ∀ t : Fin k,
      (g t).conjTranspose * (g t) =
        (q : GaussianInt) • (1 : Matrix (Fin (L t.castSucc)) (Fin (L t.castSucc)) GaussianInt)) :
    let A_raw := rawShtukaChainEval M₀ g
    A_raw * A_raw.conjTranspose =
        ((q ^ k : ℕ) : GaussianInt) • (1 : Matrix (Fin r) (Fin r) GaussianInt) ∧
      gaussianIntGramDetNat A_raw = q ^ (k * r) ∧
      (∀ {p : ℕ}, Nat.Prime p → p ≠ q → padicValNat p (gaussianIntGramDetNat A_raw) = 0) := by
  intro A_raw
  have hgt_orth :
      ∀ {m n : ℕ} (G : Matrix (Fin m) (Fin n) GaussianInt),
        G.conjTranspose * G = (q : GaussianInt) • (1 : Matrix (Fin n) (Fin n) GaussianInt) →
        G.transpose * G.transpose.conjTranspose =
          (q : GaussianInt) • (1 : Matrix (Fin n) (Fin n) GaussianInt) := by
    intro m n G hG
    have htr := congrArg Matrix.transpose hG
    have h1 : (G.conjTranspose * G).transpose = G.transpose * G.transpose.conjTranspose := by
      refine Matrix.ext fun i j => ?_
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, mul_comm]
    have h2 : ((q : GaussianInt) • (1 : Matrix (Fin n) (Fin n) GaussianInt)).transpose =
        (q : GaussianInt) • (1 : Matrix (Fin n) (Fin n) GaussianInt) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; rfl
      · have hji : j ≠ i := fun h => hij h.symm
        simp [hij, hji]
    rw [h1, h2] at htr
    exact htr
  have hgram :
      A_raw * A_raw.conjTranspose =
        ((q ^ k : ℕ) : GaussianInt) • (1 : Matrix (Fin r) (Fin r) GaussianInt) := by
    dsimp [A_raw]
    induction k with
    | zero =>
        simpa [rawShtukaChainEval] using hM₀
    | succ k ih =>
        let A_prev :=
          rawShtukaChainEval (k := k) (L := fun s => L s.castSucc) M₀ (fun t : Fin k => g t.castSucc)
        have hprev :
            A_prev * A_prev.conjTranspose =
              ((q ^ k : ℕ) : GaussianInt) • (1 : Matrix (Fin r) (Fin r) GaussianInt) :=
          @ih (fun s => L s.castSucc) M₀ hM₀ (fun t => g t.castSucc)
            (fun t => horth t.castSucc)
        have hlast := hgt_orth (g (Fin.last k)) (horth (Fin.last k))
        change (A_prev * (g (Fin.last k)).transpose) *
            (A_prev * (g (Fin.last k)).transpose).conjTranspose = _
        calc (A_prev * (g (Fin.last k)).transpose) *
                (A_prev * (g (Fin.last k)).transpose).conjTranspose
            = A_prev * ((g (Fin.last k)).transpose *
                (g (Fin.last k)).transpose.conjTranspose) * A_prev.conjTranspose := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = A_prev *
                ((q : GaussianInt) •
                  (1 : Matrix (Fin (L (Fin.last k).castSucc))
                    (Fin (L (Fin.last k).castSucc)) GaussianInt)) *
                A_prev.conjTranspose := by rw [hlast]
          _ = (q : GaussianInt) • (A_prev * A_prev.conjTranspose) := by
                rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
          _ = (q : GaussianInt) •
                (((q ^ k : ℕ) : GaussianInt) • (1 : Matrix (Fin r) (Fin r) GaussianInt)) := by
                rw [hprev]
          _ = ((q ^ (k + 1) : ℕ) : GaussianInt) • (1 : Matrix (Fin r) (Fin r) GaussianInt) := by
                rw [smul_smul, pow_succ', Nat.cast_mul]
  have hdet_nat : gaussianIntGramDetNat A_raw = q ^ (k * r) := by
    unfold gaussianIntGramDetNat
    rw [hgram, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    have hpow_cast : (((q ^ k : ℕ) : GaussianInt) ^ r) = ((q ^ (k * r) : ℕ) : GaussianInt) := by
      rw [pow_mul, Nat.cast_pow (q ^ k) r]
    rw [hpow_cast]
    change (((q ^ (k * r) : ℕ) : ℤ)).natAbs = q ^ (k * r)
    exact Int.natAbs_natCast (q ^ (k * r))
  refine ⟨hgram, hdet_nat, ?_⟩
  intro p hp hpq
  rw [hdet_nat]
  apply padicValNat.eq_zero_of_not_dvd
  intro hdvd
  have hp_dvd_q : p ∣ q := hp.dvd_of_dvd_pow hdvd
  rcases hq.eq_one_or_self_of_dvd p hp_dvd_q with hp1 | heq
  · exact hp.ne_one hp1
  · exact hpq heq

/-! ## Section 2. Hyperbolic-Pair Floor-Group Block Forcing & Loewner Spectral Multi-Split Closure -/

/-- The `2 × 2` Hermitian hyperbolic-pair form `H₂ = ![![0, 1], ![1, 0]]`
(`h(e, e) = h(f, f) = 0`, `h(e, f) = 1`). -/
def hyperbolicPairForm2 : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![0, 1], ![1, 0]]

/-- **Hyperbolic-Pair Polarization, Stretch-Shrink Invariance, & Floor-Group Block-Diagonal Forcing**:
For any `J_X : Matrix (Fin n) (Fin n) ℂ` and the enlarged split Hermitian form
`J_tot = Matrix.fromBlocks J_X 0 0 hyperbolicPairForm2` on `Fin n ⊕ Fin 2`:
1. *Hyperbolic-Pair Isotropic Stretch-and-Shrink*: For every `α : ℂ` (`α ≠ 0`),
   `Matrix.fromBlocks 1 0 0 ![![α, 0], ![0, (star α)⁻¹]]` preserves `J_tot`;
2. *Floor-Group Block-Diagonal Forcing*: A `J_tot`-preserving transformation
   `M = Matrix.fromBlocks A B C D` fixes `e = Sum.inr 0` and `f = Sum.inr 1` individually
   (`M *ᵥ Pi.single (Sum.inr 0) 1 = Pi.single (Sum.inr 0) 1` and
   `M *ᵥ Pi.single (Sum.inr 1) 1 = Pi.single (Sum.inr 1) 1`) **if and only if**
   `B = 0 ∧ C = 0 ∧ D = 1 ∧ A.conjTranspose * J_X * A = J_X` (forcing `M = fromBlocks A 0 0 1`). -/
theorem hyperbolicPair_floorGroup_forces_blockDiagonal {n : ℕ}
    (J_X : Matrix (Fin n) (Fin n) ℂ) :
    let J_tot := Matrix.fromBlocks J_X 0 0 hyperbolicPairForm2
    (∀ {α : ℂ}, α ≠ 0 →
      let S_α := Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0
        (![![α, 0], ![0, (star α)⁻¹]] : Matrix (Fin 2) (Fin 2) ℂ)
      S_α.conjTranspose * J_tot * S_α = J_tot) ∧
    (∀ (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin 2) ℂ)
        (C : Matrix (Fin 2) (Fin n) ℂ) (D : Matrix (Fin 2) (Fin 2) ℂ),
      let M := Matrix.fromBlocks A B C D
      M.conjTranspose * J_tot * M = J_tot →
        ((M *ᵥ Pi.single (Sum.inr (0 : Fin 2)) (1 : ℂ) =
            Pi.single (Sum.inr (0 : Fin 2)) (1 : ℂ) ∧
          M *ᵥ Pi.single (Sum.inr (1 : Fin 2)) (1 : ℂ) =
            Pi.single (Sum.inr (1 : Fin 2)) (1 : ℂ)) ↔
          (B = 0 ∧ C = 0 ∧ D = 1 ∧ A.conjTranspose * J_X * A = J_X))) := by
  intro J_tot
  have hH_sq : hyperbolicPairForm2 * hyperbolicPairForm2 = 1 := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [hyperbolicPairForm2, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · intro α hα S_α
    have hconj_ne : (starRingEnd ℂ) α ≠ 0 := by
      rw [← Complex.star_def]
      exact star_ne_zero.mpr hα
    let D_α : Matrix (Fin 2) (Fin 2) ℂ := ![![α, 0], ![0, (star α)⁻¹]]
    have h22 : D_α.conjTranspose * hyperbolicPairForm2 * D_α = hyperbolicPairForm2 := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [D_α, hyperbolicPairForm2, Matrix.mul_apply, Fin.sum_univ_two, hα, hconj_ne]
    change (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 D_α).conjTranspose * J_tot *
        (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 D_α) = J_tot
    dsimp [J_tot]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, h22]
  · intro A B C D M hpres
    constructor
    · rintro ⟨he, hf⟩
      have hB : B = 0 := by
        refine Matrix.ext fun i b => ?_
        fin_cases b
        · have h0 := congrFun he (Sum.inl i)
          simpa [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h0
        · have h1 := congrFun hf (Sum.inl i)
          simpa [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h1
      have hD : D = 1 := by
        refine Matrix.ext fun a b => ?_
        fin_cases b
        · have h0 := congrFun he (Sum.inr a)
          simpa [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply,
            eq_comm] using h0
        · have h1 := congrFun hf (Sum.inr a)
          simpa [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply,
            eq_comm] using h1
      have hpres' :
          (Matrix.fromBlocks A 0 C 1).conjTranspose * J_tot * (Matrix.fromBlocks A 0 C 1) =
            J_tot := by
        simpa [M, hB, hD] using hpres
      dsimp [J_tot] at hpres'
      rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_one,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hpres'
      simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
        add_zero, zero_add] at hpres'
      have h21 : hyperbolicPairForm2 * C = 0 := by
        refine Matrix.ext fun a j => ?_
        have h := congrFun (congrFun hpres' (Sum.inr a)) (Sum.inl j)
        simpa [Matrix.fromBlocks_apply₂₁] using h
      have hC : C = 0 := by
        calc C = (1 : Matrix (Fin 2) (Fin 2) ℂ) * C := (Matrix.one_mul C).symm
          _ = (hyperbolicPairForm2 * hyperbolicPairForm2) * C := by rw [hH_sq]
          _ = hyperbolicPairForm2 * (hyperbolicPairForm2 * C) := Matrix.mul_assoc _ _ _
          _ = 0 := by rw [h21, Matrix.mul_zero]
      have hA : A.conjTranspose * J_X * A = J_X := by
        rw [hC] at hpres'
        simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero] at hpres'
        refine Matrix.ext fun i j => ?_
        have h := congrFun (congrFun hpres' (Sum.inl i)) (Sum.inl j)
        simpa [Matrix.fromBlocks_apply₁₁] using h
      exact ⟨hB, hC, hD, hA⟩
    · rintro ⟨hB, hC, hD, _⟩
      have hM : M = Matrix.fromBlocks A 0 0 1 := by simp [M, hB, hC, hD]
      rw [hM]
      constructor
      · ext s
        rcases s with i | a
        · simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        · fin_cases a <;> simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      · ext s
        rcases s with i | a
        · simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        · fin_cases a <;> simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Block-diagonal Gaussian-integer matrix reindexed onto `Fin (L₁' + L₂') × Fin (L₁ + L₂)`. -/
def gaussianBlockDiag {L₁' L₁ L₂' L₂ : ℕ}
    (g₁ : Matrix (Fin L₁') (Fin L₁) GaussianInt)
    (g₂ : Matrix (Fin L₂') (Fin L₂) GaussianInt) :
    Matrix (Fin (L₁' + L₂')) (Fin (L₁ + L₂)) GaussianInt :=
  (Matrix.fromBlocks g₁ 0 0 g₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- **Floor-Group Block-Diagonal Stabilization, Kronecker-Identity Routing, & Multi-Split
Composition Closure for `IsLoewnerSpectralBounded`**:
1. *Block-Diagonal Max-Closure*: If `IsLoewnerSpectralBounded g₁ Λ₁` and
   `IsLoewnerSpectralBounded g₂ Λ₂`, then `IsLoewnerSpectralBounded (gaussianBlockDiag g₁ g₂) (max Λ₁ Λ₂)`.
2. *Zero-Cost Floor-Group Identity Stabilization*: Whenever `1 ≤ Λ` and `IsLoewnerSpectralBounded g Λ`,
   locking `L_fix` coordinates via `gaussianBlockDiag (1 : Matrix (Fin L_fix) (Fin L_fix) ℤ[i]) g`
   satisfies `IsLoewnerSpectralBounded _ Λ` with **zero** increase in `Λ`!
3. *Kronecker-Identity Stage Routing*: Whenever `IsLoewnerSpectralBounded g Λ` (`m ≥ 1`), both
   `gaussianMatrixKronecker 1_m g` and `gaussianMatrixKronecker g 1_m` satisfy
   `IsLoewnerSpectralBounded _ Λ`.
4. *Multi-Split Composition Closure*: For any composable `g₁ : L₁ × L₀` and `g₂ : L₂ × L₁`
   (even across incompatible coordinate splits), `IsLoewnerSpectralBounded g₁ Λ₁` and
   `IsLoewnerSpectralBounded g₂ Λ₂` imply `IsLoewnerSpectralBounded (g₂ * g₁) (Λ₂ * Λ₁)`. -/
theorem loewnerSpectralBounded_floorGroup_blockDiag_kroneckerId_and_comp :
    (∀ {L₁' L₁ L₂' L₂ : ℕ}
        {g₁ : Matrix (Fin L₁') (Fin L₁) GaussianInt}
        {g₂ : Matrix (Fin L₂') (Fin L₂) GaussianInt} {Λ₁ Λ₂ : ℝ},
      IsLoewnerSpectralBounded g₁ Λ₁ → IsLoewnerSpectralBounded g₂ Λ₂ →
        IsLoewnerSpectralBounded (gaussianBlockDiag g₁ g₂) (max Λ₁ Λ₂)) ∧
    (∀ (L_fix : ℕ) {L' L : ℕ} {g : Matrix (Fin L') (Fin L) GaussianInt} {Λ : ℝ},
      1 ≤ Λ → IsLoewnerSpectralBounded g Λ →
        IsLoewnerSpectralBounded
          (gaussianBlockDiag (1 : Matrix (Fin L_fix) (Fin L_fix) GaussianInt) g) Λ) ∧
    (∀ (m : ℕ) {L' L : ℕ} {g : Matrix (Fin L') (Fin L) GaussianInt} {Λ : ℝ},
      IsLoewnerSpectralBounded g Λ →
        IsLoewnerSpectralBounded
          (gaussianMatrixKronecker (1 : Matrix (Fin m) (Fin m) GaussianInt) g) Λ ∧
        IsLoewnerSpectralBounded
          (gaussianMatrixKronecker g (1 : Matrix (Fin m) (Fin m) GaussianInt)) Λ) ∧
    (∀ {L₂ L₁ L₀ : ℕ}
        {g₂ : Matrix (Fin L₂) (Fin L₁) GaussianInt}
        {g₁ : Matrix (Fin L₁) (Fin L₀) GaussianInt} {Λ₂ Λ₁ : ℝ},
      IsLoewnerSpectralBounded g₂ Λ₂ → IsLoewnerSpectralBounded g₁ Λ₁ →
        IsLoewnerSpectralBounded (g₂ * g₁) (Λ₂ * Λ₁)) := by
  have hblock :
      ∀ {L₁' L₁ L₂' L₂ : ℕ}
          {g₁ : Matrix (Fin L₁') (Fin L₁) GaussianInt}
          {g₂ : Matrix (Fin L₂') (Fin L₂) GaussianInt} {Λ₁ Λ₂ : ℝ},
        IsLoewnerSpectralBounded g₁ Λ₁ → IsLoewnerSpectralBounded g₂ Λ₂ →
          IsLoewnerSpectralBounded (gaussianBlockDiag g₁ g₂) (max Λ₁ Λ₂) := by
    intro L₁' L₁ L₂' L₂ g₁ g₂ Λ₁ Λ₂ ⟨hΛ₁_pos, N₁, D₁, h₁⟩ ⟨hΛ₂_pos, N₂, D₂, h₂⟩
    let Λ := max Λ₁ Λ₂
    have hΛ_pos : 0 < Λ := lt_of_lt_of_le hΛ₁_pos (le_max_left _ _)
    have hδ₁ : 0 ≤ Λ - Λ₁ := sub_nonneg.mpr (le_max_left _ _)
    have hδ₂ : 0 ≤ Λ - Λ₂ := sub_nonneg.mpr (le_max_right _ _)
    let s₁ : ℂ := ((Real.sqrt (Λ - Λ₁) : ℝ) : ℂ)
    let s₂ : ℂ := ((Real.sqrt (Λ - Λ₂) : ℝ) : ℂ)
    have hs₁_sq : s₁ * (starRingEnd ℂ) s₁ = ((Λ - Λ₁ : ℝ) : ℂ) := by
      dsimp [s₁]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hδ₁]
    have hs₂_sq : s₂ * (starRingEnd ℂ) s₂ = ((Λ - Λ₂ : ℝ) : ℂ) := by
      dsimp [s₂]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hδ₂]
    let E₁ : Matrix (Fin L₁) (Fin (N₁ + L₁)) ℂ :=
      (Matrix.fromCols D₁ (s₁ • (1 : Matrix (Fin L₁) (Fin L₁) ℂ))).submatrix id finSumFinEquiv.symm
    let E₂ : Matrix (Fin L₂) (Fin (N₂ + L₂)) ℂ :=
      (Matrix.fromCols D₂ (s₂ • (1 : Matrix (Fin L₂) (Fin L₂) ℂ))).submatrix id finSumFinEquiv.symm
    have hE₁ :
        (g₁.map GaussianInt.toComplex).transpose *
            (g₁.map GaussianInt.toComplex).transpose.conjTranspose +
          E₁ * E₁.conjTranspose =
        (Λ : ℂ) • (1 : Matrix (Fin L₁) (Fin L₁) ℂ) := by
      have hEE : E₁ * E₁.conjTranspose =
          D₁ * D₁.conjTranspose + ((Λ - Λ₁ : ℝ) : ℂ) • (1 : Matrix (Fin L₁) (Fin L₁) ℂ) := by
        refine Matrix.ext fun i j => ?_
        simp only [E₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
          id_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        simp only [Equiv.symm_apply_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]
        congr 1
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, star_mul']
        by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, mul_one, map_one, Complex.star_def]
            exact hs₁_sq
          · intro k _ hki; simp [hki.symm]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · rw [if_neg hij, mul_zero]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hik : i = k
          · subst hik
            have hji : j ≠ i := fun h => hij h.symm
            simp [hji]
          · simp [hik]
      rw [hEE, ← add_assoc, ← h₁]
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      push_cast
      ring
    have hE₂ :
        (g₂.map GaussianInt.toComplex).transpose *
            (g₂.map GaussianInt.toComplex).transpose.conjTranspose +
          E₂ * E₂.conjTranspose =
        (Λ : ℂ) • (1 : Matrix (Fin L₂) (Fin L₂) ℂ) := by
      have hEE : E₂ * E₂.conjTranspose =
          D₂ * D₂.conjTranspose + ((Λ - Λ₂ : ℝ) : ℂ) • (1 : Matrix (Fin L₂) (Fin L₂) ℂ) := by
        refine Matrix.ext fun i j => ?_
        simp only [E₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
          id_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        simp only [Equiv.symm_apply_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]
        congr 1
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, star_mul']
        by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, mul_one, map_one, Complex.star_def]
            exact hs₂_sq
          · intro k _ hki; simp [hki.symm]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · rw [if_neg hij, mul_zero]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hik : i = k
          · subst hik
            have hji : j ≠ i := fun h => hij h.symm
            simp [hji]
          · simp [hik]
      rw [hEE, ← add_assoc, ← h₂]
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      push_cast
      ring
    refine ⟨hΛ_pos, (N₁ + L₁) + (N₂ + L₂),
      (Matrix.fromBlocks E₁ 0 0 E₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm, ?_⟩
    refine Matrix.ext fun i j => ?_
    simp only [gaussianBlockDiag, Matrix.smul_apply, Matrix.one_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.submatrix_apply, smul_eq_mul]
    rw [← Equiv.sum_comp finSumFinEquiv, ← Equiv.sum_comp finSumFinEquiv,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply]
    rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;>
      rcases hj : finSumFinEquiv.symm j with j₁ | j₂
    · have hij_iff : (i = j) ↔ (i₁ = j₁) := by
        constructor
        · intro h; subst h; rw [hi] at hj; exact Sum.inl.inj hj
        · intro h; subst h; exact finSumFinEquiv.symm.injective (hi.trans hj.symm)
      have h1_entry := congrFun (congrFun hE₁ i₁) j₁
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at h1_entry
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, map_zero, star_zero, mul_zero, Finset.sum_const_zero,
        add_zero, hij_iff]
      exact h1_entry.symm
    · have hij_ne : i ≠ j := by
        intro h; subst h; rw [hi] at hj; cases hj
      rw [if_neg hij_ne, mul_zero]
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂]
    · have hij_ne : i ≠ j := by
        intro h; subst h; rw [hi] at hj; cases hj
      rw [if_neg hij_ne, mul_zero]
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂]
    · have hij_iff : (i = j) ↔ (i₂ = j₂) := by
        constructor
        · intro h; subst h; rw [hi] at hj; exact Sum.inr.inj hj
        · intro h; subst h; exact finSumFinEquiv.symm.injective (hi.trans hj.symm)
      have h2_entry := congrFun (congrFun hE₂ i₂) j₂
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at h2_entry
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, map_zero, star_zero, mul_zero, Finset.sum_const_zero,
        zero_add, hij_iff]
      exact h2_entry.symm
  have hfloor :
      ∀ (L_fix : ℕ) {L' L : ℕ} {g : Matrix (Fin L') (Fin L) GaussianInt} {Λ : ℝ},
        1 ≤ Λ → IsLoewnerSpectralBounded g Λ →
          IsLoewnerSpectralBounded
            (gaussianBlockDiag (1 : Matrix (Fin L_fix) (Fin L_fix) GaussianInt) g) Λ := by
    intro L_fix L' L g Λ hΛ1 hg
    have hid_orth :
        (1 : Matrix (Fin L_fix) (Fin L_fix) GaussianInt) *
          (1 : Matrix (Fin L_fix) (Fin L_fix) GaussianInt).conjTranspose =
        ((1 : ℕ) : GaussianInt) • (1 : Matrix (Fin L_fix) (Fin L_fix) GaussianInt) := by
      simp [Matrix.conjTranspose_one]
    have hid_spec :
        IsLoewnerSpectralBounded (1 : Matrix (Fin L_fix) (Fin L_fix) GaussianInt) 1 := by
      simpa using loewnerSpectralBounded_of_partialHadamard_rowOrthogonal
        (1 : Matrix (Fin L_fix) (Fin L_fix) GaussianInt) le_rfl hid_orth
    have hcomb := hblock hid_spec hg
    rwa [max_eq_right hΛ1] at hcomb
  have hkron :
      ∀ (m : ℕ) {L' L : ℕ} {g : Matrix (Fin L') (Fin L) GaussianInt} {Λ : ℝ},
        IsLoewnerSpectralBounded g Λ →
          IsLoewnerSpectralBounded
            (gaussianMatrixKronecker (1 : Matrix (Fin m) (Fin m) GaussianInt) g) Λ ∧
          IsLoewnerSpectralBounded
            (gaussianMatrixKronecker g (1 : Matrix (Fin m) (Fin m) GaussianInt)) Λ := by
    intro m L' L g Λ ⟨hΛ_pos, N_D, D, hD⟩
    constructor
    · let D_left : Matrix (Fin (m * L)) (Fin (m * N_D)) ℂ :=
        Matrix.of fun i k =>
          if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm k).1 then
            D (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm k).2
          else 0
      refine ⟨hΛ_pos, m * N_D, D_left, ?_⟩
      refine Matrix.ext fun i j => ?_
      let pi := finProdFinEquiv.symm i
      let pj := finProdFinEquiv.symm j
      have hpi_eq : finProdFinEquiv.symm i = pi := rfl
      have hpj_eq : finProdFinEquiv.symm j = pj := rfl
      simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.map_apply, smul_eq_mul]
      rw [← Equiv.sum_comp finProdFinEquiv, ← Equiv.sum_comp finProdFinEquiv,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [gaussianMatrixKronecker, D_left, Matrix.of_apply, Equiv.symm_apply_apply,
        Matrix.one_apply]
      rw [hpi_eq, hpj_eq]
      by_cases hp1 : pi.1 = pj.1
      · have hij_iff : (i = j) ↔ (pi.2 = pj.2) := by
          constructor
          · intro h; subst h; rfl
          · intro h2; exact finProdFinEquiv.symm.injective (Prod.ext hp1 h2)
        have h_entry := congrFun (congrFun hD pi.2) pj.2
        simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
          smul_eq_mul] at h_entry
        have hlhs_if : ((Λ : ℂ) * if i = j then 1 else 0) =
            (Λ : ℂ) * if pi.2 = pj.2 then 1 else 0 := by
          by_cases h2 : pi.2 = pj.2
          · rw [if_pos (hij_iff.mpr h2), if_pos h2]
          · rw [if_neg (fun h => h2 (hij_iff.mp h)), if_neg h2]
        rw [hlhs_if, h_entry]
        congr 1
        · symm
          rw [Finset.sum_eq_single pi.1]
          · simp only [← hp1, ↓reduceIte, one_mul]
          · intro q₁ _ hq₁
            simp only [hq₁, ↓reduceIte, zero_mul, map_zero, Finset.sum_const_zero]
          · intro h_abs; exact (h_abs (Finset.mem_univ pi.1)).elim
        · symm
          rw [Finset.sum_eq_single pi.1]
          · simp only [← hp1, ↓reduceIte]
          · intro k₁ _ hk₁
            have hne : pi.1 ≠ k₁ := hk₁.symm
            simp only [hne, ↓reduceIte, zero_mul, Finset.sum_const_zero]
          · intro h_abs; exact (h_abs (Finset.mem_univ pi.1)).elim
      · have hij_ne : i ≠ j := fun h => hp1 (by subst h; rfl)
        rw [if_neg hij_ne, mul_zero]
        have hs1 :
            (∑ x : Fin m, ∑ y : Fin L',
              GaussianInt.toComplex ((if x = pi.1 then 1 else 0) * g y pi.2) *
                star (GaussianInt.toComplex ((if x = pj.1 then 1 else 0) * g y pj.2))) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hx : x = pi.1
          · rw [hx, if_pos rfl, if_neg hp1]
            simp
          · rw [if_neg hx]
            simp
        have hs2 :
            (∑ x : Fin m, ∑ y : Fin N_D,
              (if pi.1 = x then D pi.2 y else 0) *
                star (if pj.1 = x then D pj.2 y else 0)) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hx : pi.1 = x
          · have hxj : pj.1 ≠ x := by rw [← hx]; exact fun h => hp1 h.symm
            simp only [hx, hxj, ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero]
          · simp only [hx, ↓reduceIte, zero_mul, Finset.sum_const_zero]
        change 0 = _ + _
        rw [hs1, hs2, add_zero]
    · let D_right : Matrix (Fin (L * m)) (Fin (N_D * m)) ℂ :=
        Matrix.of fun i k =>
          if (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm k).2 then
            D (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm k).1
          else 0
      refine ⟨hΛ_pos, N_D * m, D_right, ?_⟩
      refine Matrix.ext fun i j => ?_
      let pi := finProdFinEquiv.symm i
      let pj := finProdFinEquiv.symm j
      have hpi_eq : finProdFinEquiv.symm i = pi := rfl
      have hpj_eq : finProdFinEquiv.symm j = pj := rfl
      simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.map_apply, smul_eq_mul]
      rw [← Equiv.sum_comp finProdFinEquiv, ← Equiv.sum_comp finProdFinEquiv,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [gaussianMatrixKronecker, D_right, Matrix.of_apply, Equiv.symm_apply_apply,
        Matrix.one_apply]
      rw [hpi_eq, hpj_eq]
      by_cases hp2 : pi.2 = pj.2
      · have hij_iff : (i = j) ↔ (pi.1 = pj.1) := by
          constructor
          · intro h; subst h; rfl
          · intro h1; exact finProdFinEquiv.symm.injective (Prod.ext h1 hp2)
        have h_entry := congrFun (congrFun hD pi.1) pj.1
        simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
          smul_eq_mul] at h_entry
        have hlhs_if : ((Λ : ℂ) * if i = j then 1 else 0) =
            (Λ : ℂ) * if pi.1 = pj.1 then 1 else 0 := by
          by_cases h1 : pi.1 = pj.1
          · rw [if_pos (hij_iff.mpr h1), if_pos h1]
          · rw [if_neg (fun h => h1 (hij_iff.mp h)), if_neg h1]
        rw [hlhs_if, h_entry]
        congr 1
        · symm
          rw [Finset.sum_comm, Finset.sum_eq_single pi.2]
          · simp only [← hp2, ↓reduceIte, mul_one]
          · intro q₂ _ hq₂
            simp only [hq₂, ↓reduceIte, mul_zero, map_zero, zero_mul, Finset.sum_const_zero]
          · intro h_abs; exact (h_abs (Finset.mem_univ pi.2)).elim
        · symm
          rw [Finset.sum_comm, Finset.sum_eq_single pi.2]
          · simp only [← hp2, ↓reduceIte]
          · intro k₂ _ hk₂
            have hne : pi.2 ≠ k₂ := hk₂.symm
            simp only [hne, ↓reduceIte, zero_mul, Finset.sum_const_zero]
          · intro h_abs; exact (h_abs (Finset.mem_univ pi.2)).elim
      · have hij_ne : i ≠ j := fun h => hp2 (by subst h; rfl)
        rw [if_neg hij_ne, mul_zero]
        have hs1 :
            (∑ x : Fin L', ∑ y : Fin m,
              GaussianInt.toComplex (g x pi.1 * (if y = pi.2 then 1 else 0)) *
                star (GaussianInt.toComplex (g x pj.1 * (if y = pj.2 then 1 else 0)))) = 0 := by
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
          by_cases hy : y = pi.2
          · rw [hy, if_pos rfl, if_neg hp2]
            simp
          · rw [if_neg hy]
            simp
        have hs2 :
            (∑ x : Fin N_D, ∑ y : Fin m,
              (if pi.2 = y then D pi.1 x else 0) *
                star (if pj.2 = y then D pj.1 x else 0)) = 0 := by
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
          by_cases hy : pi.2 = y
          · have hyj : pj.2 ≠ y := by rw [← hy]; exact fun h => hp2 h.symm
            simp only [hy, hyj, ↓reduceIte, star_zero, mul_zero]
          · simp only [hy, ↓reduceIte, zero_mul]
        change 0 = _ + _
        rw [hs1, hs2, add_zero]
  refine ⟨hblock, hfloor, hkron, ?_⟩
  intro L₂ L₁ L₀ g₂ g₁ Λ₂ Λ₁ ⟨hΛ₂_pos, N₂, D₂, h₂⟩ ⟨hΛ₁_pos, N₁, D₁, h₁⟩
  let G₁ : Matrix (Fin L₁) (Fin L₀) ℂ := g₁.map GaussianInt.toComplex
  let G₂ : Matrix (Fin L₂) (Fin L₁) ℂ := g₂.map GaussianInt.toComplex
  let s₂ : ℂ := ((Real.sqrt Λ₂ : ℝ) : ℂ)
  have hs₂_sq : s₂ * (starRingEnd ℂ) s₂ = (Λ₂ : ℂ) := by
    dsimp [s₂]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hΛ₂_pos.le]
  let D_comp : Matrix (Fin L₀) (Fin (N₂ + N₁)) ℂ :=
    (Matrix.fromCols (G₁.transpose * D₂) (s₂ • D₁)).submatrix id finSumFinEquiv.symm
  refine ⟨mul_pos hΛ₂_pos hΛ₁_pos, N₂ + N₁, D_comp, ?_⟩
  have hDD :
      D_comp * D_comp.conjTranspose =
        (G₁.transpose * D₂) * (G₁.transpose * D₂).conjTranspose +
          (Λ₂ : ℂ) • (D₁ * D₁.conjTranspose) := by
    refine Matrix.ext fun i j => ?_
    simp only [D_comp, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.mul_apply]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, star_mul', Complex.star_def]
    linear_combination (D₁ i k * (starRingEnd ℂ) (D₁ j k)) * hs₂_sq
  have hmap_tr :
      ((g₂ * g₁).map GaussianInt.toComplex).transpose = G₁.transpose * G₂.transpose := by
    have hm : (g₂ * g₁).map GaussianInt.toComplex = G₂ * G₁ := by
      dsimp [G₁, G₂]; rw [Matrix.map_mul]
    rw [hm, Matrix.transpose_mul]
  rw [hmap_tr, hDD]
  calc ((Λ₂ * Λ₁ : ℝ) : ℂ) • (1 : Matrix (Fin L₀) (Fin L₀) ℂ)
      = (Λ₂ : ℂ) • ((Λ₁ : ℂ) • (1 : Matrix (Fin L₀) (Fin L₀) ℂ)) := by
          rw [Complex.ofReal_mul, smul_smul]
    _ = (Λ₂ : ℂ) • (G₁.transpose * G₁.transpose.conjTranspose + D₁ * D₁.conjTranspose) := by
          rw [h₁]
    _ = (Λ₂ : ℂ) • (G₁.transpose * G₁.transpose.conjTranspose) +
          (Λ₂ : ℂ) • (D₁ * D₁.conjTranspose) := smul_add _ _ _
    _ = G₁.transpose * ((Λ₂ : ℂ) • (1 : Matrix (Fin L₁) (Fin L₁) ℂ)) *
          G₁.transpose.conjTranspose + (Λ₂ : ℂ) • (D₁ * D₁.conjTranspose) := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    _ = G₁.transpose * (G₂.transpose * G₂.transpose.conjTranspose + D₂ * D₂.conjTranspose) *
          G₁.transpose.conjTranspose + (Λ₂ : ℂ) • (D₁ * D₁.conjTranspose) := by
          rw [h₂]
    _ = (G₁.transpose * G₂.transpose) * (G₁.transpose * G₂.transpose).conjTranspose +
          ((G₁.transpose * D₂) * (G₁.transpose * D₂).conjTranspose +
            (Λ₂ : ℂ) • (D₁ * D₁.conjTranspose)) := by
          rw [Matrix.mul_add, Matrix.add_mul, add_assoc]
          congr 1
          · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          · congr 1
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-! ## Section 3. Constructive Gram–Schmidt Factorization, Cauchy–Schwarz Trace Rank, & `r`-Row Extraction -/

private def complexVecInner {L : ℕ} (x y : Fin L → ℂ) : ℂ :=
  ∑ l : Fin L, star (x l) * y l

private lemma complexVecInner_self_eq_normSq {L : ℕ} (x : Fin L → ℂ) :
    complexVecInner x x = ((∑ l : Fin L, Complex.normSq (x l) : ℝ) : ℂ) := by
  unfold complexVecInner
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

private lemma complexVecInner_conj_symm {L : ℕ} (x y : Fin L → ℂ) :
    star (complexVecInner x y) = complexVecInner y x := by
  unfold complexVecInner
  rw [star_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [star_mul', star_star, mul_comm]

/-- **Constructive Matrix Gram–Schmidt Factorization & Prefix Nonsingular Row-Slice Theorem**:
Every complex matrix `A : Matrix (Fin N) (Fin L) ℂ` admits an integer `k ≤ N`, an orthonormal row
matrix `U : Matrix (Fin k) (Fin L) ℂ` (`U * Uᴴ = 1_k`), a coefficient matrix
`C : Matrix (Fin N) (Fin k) ℂ` with `A = C * U`, an injective selection `sel : Fin k → Fin N`,
and positive pivots `ν : Fin k → ℝ` (`0 < ν a`) such that `C (sel a) b = 0` for `a.1 < b.1`,
`C (sel a) a = (ν a : ℂ)`, and for **every** `r ≤ k`, the `r`-row prefix slice
`sel_r := fun i : Fin r => sel (Fin.castLE hrk i)` is injective with
`0 < (((A.submatrix sel_r id) * (A.submatrix sel_r id)ᴴ).det).re`. -/
theorem complex_matrix_gramSchmidt_factorization {N L : ℕ}
    (A : Matrix (Fin N) (Fin L) ℂ) :
    ∃ (k : ℕ) (_ : k ≤ N)
      (U : Matrix (Fin k) (Fin L) ℂ)
      (C : Matrix (Fin N) (Fin k) ℂ)
      (sel : Fin k → Fin N)
      (ν : Fin k → ℝ),
      U * U.conjTranspose = (1 : Matrix (Fin k) (Fin k) ℂ) ∧
      A = C * U ∧
      Function.Injective sel ∧
      (∀ a : Fin k, 0 < ν a) ∧
      (∀ a b : Fin k, a.1 < b.1 → C (sel a) b = 0) ∧
      (∀ a : Fin k, C (sel a) a = (ν a : ℂ)) ∧
      (∀ {r : ℕ} (hrk : r ≤ k),
        let sel_r : Fin r → Fin N := fun i => sel (Fin.castLE hrk i)
        Function.Injective sel_r ∧
          0 < (((A.submatrix sel_r id) * (A.submatrix sel_r id).conjTranspose).det).re) := by
  have hcore :
      ∃ (k : ℕ) (_ : k ≤ N)
        (U : Matrix (Fin k) (Fin L) ℂ)
        (C : Matrix (Fin N) (Fin k) ℂ)
        (sel : Fin k → Fin N)
        (ν : Fin k → ℝ),
        U * U.conjTranspose = (1 : Matrix (Fin k) (Fin k) ℂ) ∧
        A = C * U ∧
        Function.Injective sel ∧
        (∀ a : Fin k, 0 < ν a) ∧
        (∀ a b : Fin k, a.1 < b.1 → C (sel a) b = 0) ∧
        (∀ a : Fin k, C (sel a) a = (ν a : ℂ)) := by
    induction N with
    | zero =>
        refine ⟨0, le_rfl, 0, 0, Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · refine Matrix.ext fun i => Fin.elim0 i
        · refine Matrix.ext fun i => Fin.elim0 i
        · intro a; exact Fin.elim0 a
        · intro a; exact Fin.elim0 a
        · intro a; exact Fin.elim0 a
        · intro a; exact Fin.elim0 a
    | succ N ih =>
        let A_init : Matrix (Fin N) (Fin L) ℂ := Matrix.of fun i l => A i.castSucc l
        rcases ih A_init with ⟨k, hkN, U, C, sel, ν, hUU, hA_init, hsel_inj, hν_pos, htri, hdiag⟩
        let w : Fin L → ℂ := fun l => A (Fin.last N) l
        let coeff : Fin k → ℂ := fun a => complexVecInner (fun l => U a l) w
        let res : Fin L → ℂ := fun l => w l - ∑ a : Fin k, coeff a * U a l
        have hU_orth : ∀ a b : Fin k,
            complexVecInner (fun l => U a l) (fun l => U b l) = if a = b then 1 else 0 := by
          intro a b
          have hentry := congrFun (congrFun hUU b) a
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hentry
          unfold complexVecInner
          calc ∑ l : Fin L, star (U a l) * U b l
              = ∑ l : Fin L, U b l * star (U a l) := by
                  refine Finset.sum_congr rfl fun l _ => mul_comm _ _
            _ = if b = a then 1 else 0 := hentry
            _ = if a = b then 1 else 0 := by
                  by_cases hab : a = b
                  · subst hab; simp
                  · have hba : b ≠ a := fun h => hab h.symm
                    simp [hab, hba]
        have hres_orth : ∀ b : Fin k, complexVecInner (fun l => U b l) res = 0 := by
          intro b
          change (∑ l : Fin L, star (U b l) * (w l - ∑ a : Fin k, coeff a * U a l)) = 0
          have hsub :
              (∑ l : Fin L, star (U b l) * (w l - ∑ a : Fin k, coeff a * U a l)) =
                (∑ l : Fin L, star (U b l) * w l) -
                  ∑ a : Fin k, coeff a * (∑ l : Fin L, star (U b l) * U a l) := by
            simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            refine Finset.sum_congr rfl fun l _ => by ring
          rw [hsub]
          have hcollapse :
              (∑ a : Fin k, coeff a * (∑ l : Fin L, star (U b l) * U a l)) = coeff b := by
            have h1 : ∀ a : Fin k,
                (∑ l : Fin L, star (U b l) * U a l) = if b = a then 1 else 0 := hU_orth b
            simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
              ↓reduceIte]
          rw [hcollapse]
          change complexVecInner (fun l => U b l) w - coeff b = 0
          exact sub_self _
        by_cases hres0 : res = 0
        · let C' : Matrix (Fin (N + 1)) (Fin k) ℂ :=
            Matrix.of (Fin.snoc (fun i a => C i a) coeff)
          let sel' : Fin k → Fin (N + 1) := fun a => (sel a).castSucc
          refine ⟨k, Nat.le_succ_of_le hkN, U, C', sel', ν, hUU, ?_, ?_, hν_pos, ?_, ?_⟩
          · refine Matrix.ext fun i l => ?_
            refine Fin.lastCases ?_ (fun i₀ => ?_) i
            · simp only [C', Matrix.mul_apply, Matrix.of_apply, Fin.snoc_last]
              have hrl : res l = 0 := congrFun hres0 l
              dsimp [res, w] at hrl
              linear_combination hrl
            · simp only [C', Matrix.mul_apply, Matrix.of_apply, Fin.snoc_castSucc]
              have h0 := congrFun (congrFun hA_init i₀) l
              simpa [A_init, Matrix.mul_apply] using h0
          · intro a₁ a₂ h
            exact hsel_inj (Fin.castSucc_inj.mp h)
          · intro a b hab
            dsimp [C', sel']
            rw [Fin.snoc_castSucc]
            exact htri a b hab
          · intro a
            dsimp [C', sel']
            rw [Fin.snoc_castSucc]
            exact hdiag a
        · have hex_nz : ∃ l₀ : Fin L, res l₀ ≠ 0 := by
            by_contra hall
            push_neg at hall
            exact hres0 (funext hall)
          rcases hex_nz with ⟨l₀, hl₀⟩
          let normSqRes : ℝ := ∑ l : Fin L, Complex.normSq (res l)
          have hnorm_pos : 0 < normSqRes := by
            have hl₀_pos : 0 < Complex.normSq (res l₀) := Complex.normSq_pos.mpr hl₀
            have hle_sum :
                Complex.normSq (res l₀) ≤ ∑ l : Fin L, Complex.normSq (res l) :=
              Finset.single_le_sum (fun l _ => Complex.normSq_nonneg (res l))
                (Finset.mem_univ l₀)
            exact lt_of_lt_of_le hl₀_pos hle_sum
          let ν_last : ℝ := Real.sqrt normSqRes
          have hν_last_pos : 0 < ν_last := Real.sqrt_pos.mpr hnorm_pos
          let u_last : Fin L → ℂ := fun l => ((1 / ν_last : ℝ) : ℂ) * res l
          let U' : Matrix (Fin (k + 1)) (Fin L) ℂ :=
            Matrix.of (Fin.snoc (fun a l => U a l) u_last)
          let C' : Matrix (Fin (N + 1)) (Fin (k + 1)) ℂ :=
            Matrix.of
              (Fin.snoc
                (fun i => Fin.snoc (fun a => C i a) (0 : ℂ))
                (Fin.snoc coeff (ν_last : ℂ)))
          let sel' : Fin (k + 1) → Fin (N + 1) :=
            Fin.snoc (fun a => (sel a).castSucc) (Fin.last N)
          let ν' : Fin (k + 1) → ℝ := Fin.snoc ν ν_last
          have hu_norm1 : complexVecInner u_last u_last = 1 := by
            rw [complexVecInner_self_eq_normSq]
            have hsum_ulast :
                (∑ l : Fin L, Complex.normSq (u_last l)) =
                  (1 / ν_last) ^ 2 * normSqRes := by
              dsimp [u_last, normSqRes]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [map_mul, Complex.normSq_ofReal]
              ring
            rw [hsum_ulast]
            have hsq : ν_last * ν_last = normSqRes := Real.mul_self_sqrt hnorm_pos.le
            have hne : ν_last ≠ 0 := hν_last_pos.ne'
            have hreal : (1 / ν_last) ^ 2 * normSqRes = 1 := by
              field_simp [hne]
              nlinarith
            rw [hreal, Complex.ofReal_one]
          have hU'_orth : U' * U'.conjTranspose = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) := by
            refine Matrix.ext fun p q => ?_
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
            refine Fin.lastCases ?_ (fun p₀ => ?_) p
            · refine Fin.lastCases ?_ (fun q₀ => ?_) q
              · simp only [U', Matrix.of_apply, Fin.snoc_last, if_true]
                calc ∑ l : Fin L, u_last l * star (u_last l)
                    = complexVecInner u_last u_last := by
                        unfold complexVecInner
                        refine Finset.sum_congr rfl fun l _ => mul_comm _ _
                  _ = 1 := hu_norm1
              · have hne : Fin.last k ≠ q₀.castSucc := by
                  intro h
                  have hv := congrArg Fin.val h
                  have hq2 := q₀.2
                  simp at hv
                  omega
                simp only [U', Matrix.of_apply, Fin.snoc_last, Fin.snoc_castSucc, hne, if_false]
                calc ∑ l : Fin L, u_last l * star (U q₀ l)
                    = complexVecInner (fun l => U q₀ l) u_last := by
                        unfold complexVecInner
                        refine Finset.sum_congr rfl fun l _ => mul_comm _ _
                  _ = ((1 / ν_last : ℝ) : ℂ) * complexVecInner (fun l => U q₀ l) res := by
                        unfold complexVecInner
                        dsimp [u_last]
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun l _ => by ring
                  _ = 0 := by rw [hres_orth q₀, mul_zero]
            · refine Fin.lastCases ?_ (fun q₀ => ?_) q
              · have hne : p₀.castSucc ≠ Fin.last k := by
                  intro h
                  have hv := congrArg Fin.val h
                  have hp2 := p₀.2
                  simp at hv
                  omega
                simp only [U', Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, hne, if_false]
                have hz : complexVecInner (fun l => U p₀ l) u_last = 0 := by
                  calc complexVecInner (fun l => U p₀ l) u_last
                      = ((1 / ν_last : ℝ) : ℂ) * complexVecInner (fun l => U p₀ l) res := by
                          unfold complexVecInner
                          dsimp [u_last]
                          rw [Finset.mul_sum]
                          refine Finset.sum_congr rfl fun l _ => by ring
                    _ = 0 := by rw [hres_orth p₀, mul_zero]
                calc ∑ l : Fin L, U p₀ l * star (u_last l)
                    = complexVecInner u_last (fun l => U p₀ l) := by
                        unfold complexVecInner
                        refine Finset.sum_congr rfl fun l _ => mul_comm _ _
                  _ = star (complexVecInner (fun l => U p₀ l) u_last) :=
                        (complexVecInner_conj_symm _ _).symm
                  _ = 0 := by rw [hz, star_zero]
              · simp only [U', Matrix.of_apply, Fin.snoc_castSucc, Fin.castSucc_inj]
                have h0 := congrFun (congrFun hUU p₀) q₀
                simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h0
          refine ⟨k + 1, Nat.succ_le_succ hkN, U', C', sel', ν', hU'_orth, ?_, ?_, ?_, ?_, ?_⟩
          · refine Matrix.ext fun i l => ?_
            simp only [Matrix.mul_apply, Fin.sum_univ_castSucc]
            refine Fin.lastCases ?_ (fun i₀ => ?_) i
            · simp only [C', U', Matrix.of_apply, Fin.snoc_last, Fin.snoc_castSucc]
              dsimp [u_last]
              have hcancel :
                  ((ν_last : ℝ) : ℂ) * (((1 / ν_last : ℝ) : ℂ) * res l) = res l := by
                rw [← mul_assoc, ← Complex.ofReal_mul]
                have hr1 : ν_last * (1 / ν_last) = 1 := mul_one_div_cancel hν_last_pos.ne'
                rw [hr1, Complex.ofReal_one, one_mul]
              rw [hcancel]
              dsimp [res, w]
              ring
            · simp only [C', U', Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, zero_mul,
                add_zero]
              have h0 := congrFun (congrFun hA_init i₀) l
              simpa [A_init, Matrix.mul_apply] using h0
          · intro p q
            refine Fin.lastCases ?_ (fun p₀ => ?_) p
            · refine Fin.lastCases ?_ (fun q₀ => ?_) q
              · intro _; rfl
              · intro hpq
                exfalso
                have hv := congrArg Fin.val hpq
                have hq2 := q₀.2
                simp [sel'] at hv
                omega
            · refine Fin.lastCases ?_ (fun q₀ => ?_) q
              · intro hpq
                exfalso
                have hv := congrArg Fin.val hpq
                have hp2 := p₀.2
                simp [sel'] at hv
                omega
              · intro hpq
                simp only [sel', Fin.snoc_castSucc, Fin.castSucc_inj] at hpq
                exact congrArg Fin.castSucc (hsel_inj hpq)
          · intro p
            refine Fin.lastCases ?_ (fun p₀ => ?_) p
            · simp only [ν', Fin.snoc_last]; exact hν_last_pos
            · simp only [ν', Fin.snoc_castSucc]; exact hν_pos p₀
          · intro p q
            refine Fin.lastCases ?_ (fun p₀ => ?_) p
            · intro hpq
              exfalso
              have hle : q.1 ≤ k := Nat.lt_succ_iff.mp q.2
              simp only [Fin.val_last] at hpq
              omega
            · refine Fin.lastCases ?_ (fun q₀ => ?_) q
              · intro _
                simp only [C', sel', Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last]
              · intro hpq
                simp only [C', sel', Matrix.of_apply, Fin.snoc_castSucc]
                simp only [Fin.val_castSucc] at hpq
                exact htri p₀ q₀ hpq
          · intro p
            refine Fin.lastCases ?_ (fun p₀ => ?_) p
            · simp only [C', sel', ν', Matrix.of_apply, Fin.snoc_last]
            · simp only [C', sel', ν', Matrix.of_apply, Fin.snoc_castSucc]
              exact hdiag p₀
  rcases hcore with ⟨k, hkN, U, C, sel, ν, hUU, hA, hsel_inj, hν_pos, htri, hdiag⟩
  refine ⟨k, hkN, U, C, sel, ν, hUU, hA, hsel_inj, hν_pos, htri, hdiag, ?_⟩
  intro r hrk sel_r
  let e_r : Fin r → Fin k := Fin.castLE hrk
  have he_inj : Function.Injective e_r := fun i₁ i₂ h =>
    Fin.ext (by simpa [e_r] using congrArg Fin.val h)
  have hsel_r_inj : Function.Injective sel_r := hsel_inj.comp he_inj
  refine ⟨hsel_r_inj, ?_⟩
  let A_r : Matrix (Fin r) (Fin L) ℂ := A.submatrix sel_r id
  let C_r : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => C (sel (e_r i)) (e_r j)
  let U_r : Matrix (Fin r) (Fin L) ℂ := U.submatrix e_r id
  have hUr_orth : U_r * U_r.conjTranspose = (1 : Matrix (Fin r) (Fin r) ℂ) := by
    refine Matrix.ext fun i j => ?_
    have h0 := congrFun (congrFun hUU (e_r i)) (e_r j)
    simp only [U_r, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq, Matrix.one_apply] at h0 ⊢
    rw [h0]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : e_r i ≠ e_r j := fun h => hij (he_inj h)
      simp [hij, hne]
  have hAr_fac : A_r = C_r * U_r := by
    refine Matrix.ext fun i l => ?_
    have h0 := congrFun (congrFun hA (sel (e_r i))) l
    change A (sel (e_r i)) l = (C_r * U_r) i l
    rw [h0]
    simp only [Matrix.mul_apply, C_r, U_r, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    let f : ℕ → ℂ := fun b =>
      if hb : b < k then C (sel (e_r i)) ⟨b, hb⟩ * U ⟨b, hb⟩ l else 0
    have h1 : (∑ b : Fin k, C (sel (e_r i)) b * U b l) = ∑ b ∈ Finset.range k, f b := by
      rw [← Fin.sum_univ_eq_sum_range f k]
      refine Finset.sum_congr rfl fun b _ => by simp [f, b.2]
    have h2 :
        (∑ j : Fin r, C (sel (e_r i)) (e_r j) * U (e_r j) l) = ∑ j ∈ Finset.range r, f j := by
      rw [← Fin.sum_univ_eq_sum_range f r]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjk : j.1 < k := lt_of_lt_of_le j.2 hrk
      simp [f, hjk, e_r, Fin.castLE]
    rw [h1, h2]
    symm
    refine Finset.sum_subset (Finset.range_mono hrk) ?_
    intro b hb_k hb_not_r
    rw [Finset.mem_range] at hb_k hb_not_r
    dsimp only [f]
    rw [dif_pos hb_k]
    have hlt : (e_r i).1 < (⟨b, hb_k⟩ : Fin k).1 := by
      dsimp [e_r]
      have hi_lt : i.1 < r := i.2
      omega
    rw [htri (e_r i) ⟨b, hb_k⟩ hlt, zero_mul]
  have hAr_gram : A_r * A_r.conjTranspose = C_r * C_r.conjTranspose := by
    calc A_r * A_r.conjTranspose
        = (C_r * U_r) * (C_r * U_r).conjTranspose := by rw [hAr_fac]
      _ = C_r * (U_r * U_r.conjTranspose) * C_r.conjTranspose := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = C_r * C_r.conjTranspose := by rw [hUr_orth, Matrix.mul_one]
  have hCr_tr_upper : C_r.transpose.BlockTriangular id := by
    intro i j hji
    simp only [Matrix.transpose_apply, C_r, Matrix.of_apply]
    have hlt : (e_r j).1 < (e_r i).1 := hji
    exact htri (e_r j) (e_r i) hlt
  have hCr_det : C_r.det = ((∏ i : Fin r, ν (e_r i) : ℝ) : ℂ) := by
    rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular hCr_tr_upper]
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Matrix.transpose_apply, C_r, Matrix.of_apply]
    exact hdiag (e_r i)
  have hgram_det :
      (A_r * A_r.conjTranspose).det =
        ((∏ i : Fin r, (ν (e_r i)) ^ 2 : ℝ) : ℂ) := by
    rw [hAr_gram, Matrix.det_mul, Matrix.det_conjTranspose, hCr_det,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => (sq (ν (e_r i))).symm
  change 0 < ((A_r * A_r.conjTranspose).det).re
  rw [hgram_det, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ => pow_pos (hν_pos (e_r i)) 2

private lemma trace_mul_comm_complex {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℂ) (Y : Matrix (Fin n) (Fin m) ℂ) :
    (X * Y).trace = (Y * X).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma real_fin_sum_sq_cauchy_schwarz {k : ℕ} (x : Fin k → ℝ) :
    (∑ a : Fin k, x a) ^ 2 ≤ (k : ℝ) * ∑ a : Fin k, (x a) ^ 2 := by
  have hnn : 0 ≤ ∑ a : Fin k, ∑ b : Fin k, (x a - x b) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hexpand :
      (∑ a : Fin k, ∑ b : Fin k, (x a - x b) ^ 2) =
        2 * ((k : ℝ) * ∑ a : Fin k, (x a) ^ 2) - 2 * (∑ a : Fin k, x a) ^ 2 := by
    have hinner :
        ∀ a : Fin k,
          (∑ b : Fin k, (x a - x b) ^ 2) =
            (k : ℝ) * (x a) ^ 2 - 2 * (x a * ∑ b : Fin k, x b) + ∑ b : Fin k, (x b) ^ 2 := by
      intro a
      have h1 : ∀ b : Fin k, (x a - x b) ^ 2 = ((x a) ^ 2 - 2 * (x a * x b)) + (x b) ^ 2 :=
        fun b => by ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp only [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- **Hermitian Cauchy–Schwarz Second-Moment Gram Rank & Paley–Zygmund `r`-Row Extraction**:
For every complex matrix `A : Matrix (Fin N) (Fin L) ℂ` with Hermitian Gram matrix `Q = A * Aᴴ`:
1. `0 ≤ (Q.trace).re` and `0 ≤ ((Q * Q).trace).re`;
2. **Paley–Zygmund / Cauchy–Schwarz `r`-Row Nonsingular Submatrix Theorem**:
   Whenever `1 ≤ r` and `((r - 1 : ℕ) : ℝ) * ((Q * Q).trace).re < ((Q.trace).re) ^ 2`,
   there **unconditionally exists** an injective row selection `sel : Fin r → Fin N` such that
   `0 < (((A.submatrix sel id) * (A.submatrix sel id)ᴴ).det).re`! -/
theorem hermitianGram_trace_sq_and_paleyZygmund_rowSlice_extraction {N L : ℕ}
    (A : Matrix (Fin N) (Fin L) ℂ) :
    let Q := A * A.conjTranspose
    0 ≤ (Q.trace).re ∧
      0 ≤ ((Q * Q).trace).re ∧
      (∀ {r : ℕ}, 1 ≤ r →
        ((r - 1 : ℕ) : ℝ) * ((Q * Q).trace).re < ((Q.trace).re) ^ 2 →
        ∃ sel : Fin r → Fin N,
          Function.Injective sel ∧
          0 < (((A.submatrix sel id) * (A.submatrix sel id).conjTranspose).det).re) := by
  intro Q
  rcases complex_matrix_gramSchmidt_factorization A with
    ⟨k, _, U, C, sel, ν, hUU, hA, _, _, _, _, hprefix⟩
  have hQ_eq : Q = C * C.conjTranspose := by
    dsimp [Q]
    calc A * A.conjTranspose
        = (C * U) * (C * U).conjTranspose := by rw [hA]
      _ = C * (U * U.conjTranspose) * C.conjTranspose := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = C * C.conjTranspose := by rw [hUU, Matrix.mul_one]
  let P : Matrix (Fin k) (Fin k) ℂ := C.conjTranspose * C
  have hP_herm : P.conjTranspose = P := by
    dsimp [P]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hP_diag :
      ∀ a : Fin k, P a a = ((∑ i : Fin N, Complex.normSq (C i a) : ℝ) : ℂ) := by
    intro a
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have htrQ : Q.trace = ((∑ a : Fin k, (P a a).re : ℝ) : ℂ) := by
    rw [hQ_eq, trace_mul_comm_complex C C.conjTranspose]
    change P.trace = _
    simp only [Matrix.trace, Matrix.diag_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hP_diag a, Complex.ofReal_re]
  have htrQ2 :
      (Q * Q).trace =
        ((∑ a : Fin k, ∑ b : Fin k, Complex.normSq (P a b) : ℝ) : ℂ) := by
    have hQQ : Q * Q = C * (P * C.conjTranspose) := by
      dsimp [P]
      rw [hQ_eq]
      simp only [Matrix.mul_assoc]
    rw [hQQ, trace_mul_comm_complex C (P * C.conjTranspose), Matrix.mul_assoc]
    change (P * P).trace = _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hba : P b a = (starRingEnd ℂ) (P a b) := by
      have h1 := congrFun (congrFun hP_herm b) a
      simpa [Matrix.conjTranspose_apply] using h1.symm
    rw [hba, Complex.mul_conj]
  have hQ_re_nn : 0 ≤ (Q.trace).re := by
    rw [htrQ, Complex.ofReal_re]
    refine Finset.sum_nonneg fun a _ => ?_
    rw [hP_diag a, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hQ2_re_nn : 0 ≤ ((Q * Q).trace).re := by
    rw [htrQ2, Complex.ofReal_re]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _
  have hcs_k : ((Q.trace).re) ^ 2 ≤ (k : ℝ) * ((Q * Q).trace).re := by
    rw [htrQ, htrQ2, Complex.ofReal_re, Complex.ofReal_re]
    have hdiag_le :
        (∑ a : Fin k, ((P a a).re) ^ 2) ≤
          ∑ a : Fin k, ∑ b : Fin k, Complex.normSq (P a b) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have h1 : ((P a a).re) ^ 2 ≤ Complex.normSq (P a a) := by
        rw [Complex.normSq_apply]
        nlinarith [sq_nonneg (P a a).im]
      have h2 : Complex.normSq (P a a) ≤ ∑ b : Fin k, Complex.normSq (P a b) :=
        Finset.single_le_sum (fun b _ => Complex.normSq_nonneg (P a b)) (Finset.mem_univ a)
      exact h1.trans h2
    calc (∑ a : Fin k, (P a a).re) ^ 2
        ≤ (k : ℝ) * ∑ a : Fin k, ((P a a).re) ^ 2 :=
          real_fin_sum_sq_cauchy_schwarz (fun a => (P a a).re)
      _ ≤ (k : ℝ) * ∑ a : Fin k, ∑ b : Fin k, Complex.normSq (P a b) :=
          mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg k)
  refine ⟨hQ_re_nn, hQ2_re_nn, ?_⟩
  intro r hr1 hstrict
  have hrk : r ≤ k := by
    by_contra hnot
    have hle : k ≤ r - 1 := by omega
    have hle_R : (k : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hle
    have h1 : ((Q.trace).re) ^ 2 ≤ ((r - 1 : ℕ) : ℝ) * ((Q * Q).trace).re :=
      hcs_k.trans (mul_le_mul_of_nonneg_right hle_R hQ2_re_nn)
    linarith
  rcases hprefix hrk with ⟨hinj_r, hpos_r⟩
  exact ⟨fun i => sel (Fin.castLE hrk i), hinj_r, hpos_r⟩

/-! ## Section 4. Short-Seed Paley–Zygmund Pool Witness, Worked Unit-Seed Benchmark, & GRH Reducers -/

/-- Row-slicing commutes with `k`-step unfactored raw shtuka chain evaluation. -/
theorem rawShtukaChainEval_partialHadamardRowSlice {r N_pool k : ℕ}
    {L : Fin (k + 1) → ℕ}
    (sel : Fin r → Fin N_pool)
    (M_pool : Matrix (Fin N_pool) (Fin (L 0)) GaussianInt)
    (g : ∀ t : Fin k, Matrix (Fin (L t.succ)) (Fin (L t.castSucc)) GaussianInt) :
    rawShtukaChainEval (partialHadamardRowSlice sel M_pool) g =
      partialHadamardRowSlice sel (rawShtukaChainEval M_pool g) := by
  induction k with
  | zero =>
      rfl
  | succ k ih =>
      let prev_slice :=
        rawShtukaChainEval (k := k) (L := fun s => L s.castSucc)
          (partialHadamardRowSlice sel M_pool) (fun t : Fin k => g t.castSucc)
      let prev_pool :=
        rawShtukaChainEval (k := k) (L := fun s => L s.castSucc)
          M_pool (fun t : Fin k => g t.castSucc)
      have hprev : prev_slice = partialHadamardRowSlice sel prev_pool :=
        @ih (fun s => L s.castSucc) M_pool (fun t => g t.castSucc)
      change prev_slice * (g (Fin.last k)).transpose =
        partialHadamardRowSlice sel (prev_pool * (g (Fin.last k)).transpose)
      rw [hprev]
      refine Matrix.ext fun i l => ?_
      simp [partialHadamardRowSlice, Matrix.mul_apply]

/-- **Worked `1₄ → 4 × 3` Unit-Seed Paley–Zygmund Partial-Hadamard `F₄` Pool Benchmark**:
Starting from the `4 × 4` unit-indicator seed pool `M_pool = 1_4` (every row has Euclidean norm
`H_seed = 1`, so **`Real.log 1 = 0` — zero seed height!**) and compressing through the `3 × 4`
partial-Hadamard Lemniscatic Fourier slice `G₃₄ = partialHadamardRowSlice Fin.castSucc F₄`:
1. `Q_pool = (M_pool * G₃₄ᵀ)_ℂ * (M_pool * G₃₄ᵀ)_ℂᴴ` satisfies `(Q_pool.trace).re = 12` and
   `((Q_pool * Q_pool).trace).re = 48`, so `((3 - 1 : ℕ) : ℝ) * 48 = 96 < 144 = 12 ^ 2`;
2. `hermitianGram_trace_sq_and_paleyZygmund_rowSlice_extraction` **automatically extracts** an
   injective `3`-row unit-seed slice `sel : Fin 3 → Fin 4` (`‖row i‖₂² = 1`) whose compressed
   `3 × 3` image has strictly positive Gram determinant! -/
theorem concrete_paleyZygmund_unitSeed_F4_pool_benchmark :
    let G₃₄ : Matrix (Fin 3) (Fin 4) GaussianInt :=
      partialHadamardRowSlice Fin.castSucc cmLemniscateFourier4
    let M_pool : Matrix (Fin 4) (Fin 4) GaussianInt := 1
    let A_pool : Matrix (Fin 4) (Fin 3) GaussianInt := M_pool * G₃₄.transpose
    let Q_pool : Matrix (Fin 4) (Fin 4) ℂ :=
      (A_pool.map GaussianInt.toComplex) * (A_pool.map GaussianInt.toComplex).conjTranspose
    (∀ i : Fin 4, (∑ j : Fin 4, ‖GaussianInt.toComplex (M_pool i j)‖ ^ 2) = 1) ∧
    (Q_pool.trace).re = 12 ∧
    ((Q_pool * Q_pool).trace).re = 48 ∧
    ((3 - 1 : ℕ) : ℝ) * ((Q_pool * Q_pool).trace).re < ((Q_pool.trace).re) ^ 2 ∧
    (∃ sel : Fin 3 → Fin 4,
      Function.Injective sel ∧
      (∀ i : Fin 3,
        (∑ j : Fin 4, ‖GaussianInt.toComplex ((partialHadamardRowSlice sel M_pool) i j)‖ ^ 2) ≤
          (1 : ℝ) ^ 2) ∧
      0 < (((((partialHadamardRowSlice sel M_pool) * G₃₄.transpose).map GaussianInt.toComplex) *
        (((partialHadamardRowSlice sel M_pool) * G₃₄.transpose).map
          GaussianInt.toComplex).conjTranspose).det).re) := by
  intro G₃₄ M_pool A_pool Q_pool
  have hunit_rows : ∀ i : Fin 4,
      (∑ j : Fin 4, ‖GaussianInt.toComplex (M_pool i j)‖ ^ 2) = 1 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [M_pool]
    · intro j _ hji
      have hij : i ≠ j := hji.symm
      simp [M_pool, hij]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hconj_map :
      (A_pool.map GaussianInt.toComplex).conjTranspose =
        A_pool.conjTranspose.map GaussianInt.toComplex := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def]
    have hre : (star (A_pool j i)).re = (A_pool j i).re := rfl
    have him : (star (A_pool j i)).im = -(A_pool j i).im := rfl
    apply Complex.ext
    · rw [Complex.conj_re, ← GaussianInt.intCast_re, ← GaussianInt.intCast_re, hre]
    · rw [Complex.conj_im, ← GaussianInt.intCast_im, ← GaussianInt.intCast_im, him, Int.cast_neg]
  have hmap_Q :
      Q_pool = (A_pool * A_pool.conjTranspose).map GaussianInt.toComplex := by
    change (A_pool.map GaussianInt.toComplex) *
        (A_pool.map GaussianInt.toComplex).conjTranspose = _
    rw [hconj_map, ← Matrix.map_mul]
  have htrace_map :
      ∀ (X : Matrix (Fin 4) (Fin 4) GaussianInt),
        (X.map GaussianInt.toComplex).trace = GaussianInt.toComplex X.trace := by
    intro X
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.map_apply, map_sum]
  have htr1_gauss : (A_pool * A_pool.conjTranspose).trace = (12 : GaussianInt) := by
    dsimp only [A_pool, M_pool, G₃₄, partialHadamardRowSlice, cmLemniscateFourier4]
    decide
  have htr2_gauss :
      ((A_pool * A_pool.conjTranspose) * (A_pool * A_pool.conjTranspose)).trace =
        (48 : GaussianInt) := by
    dsimp only [A_pool, M_pool, G₃₄, partialHadamardRowSlice, cmLemniscateFourier4]
    decide
  have htr1 : (Q_pool.trace).re = 12 := by
    rw [hmap_Q, htrace_map, htr1_gauss, map_ofNat]
    norm_num
  have htr2 : ((Q_pool * Q_pool).trace).re = 48 := by
    have hQQ : Q_pool * Q_pool =
        (((A_pool * A_pool.conjTranspose) *
          (A_pool * A_pool.conjTranspose)).map GaussianInt.toComplex) := by
      rw [hmap_Q, ← Matrix.map_mul]
    rw [hQQ, htrace_map, htr2_gauss, map_ofNat]
    norm_num
  have hstrict :
      ((3 - 1 : ℕ) : ℝ) * ((Q_pool * Q_pool).trace).re < ((Q_pool.trace).re) ^ 2 := by
    rw [htr1, htr2]
    norm_num
  rcases (hermitianGram_trace_sq_and_paleyZygmund_rowSlice_extraction
    (A_pool.map GaussianInt.toComplex)).2.2 (by decide : 1 ≤ 3) hstrict with
    ⟨sel, hsel_inj, hpos⟩
  refine ⟨hunit_rows, htr1, htr2, hstrict, sel, hsel_inj, ?_, ?_⟩
  · intro i
    have h1 := hunit_rows (sel i)
    simp only [partialHadamardRowSlice, Matrix.of_apply]
    linarith
  · have hsub_eq :
        ((partialHadamardRowSlice sel M_pool) * G₃₄.transpose).map GaussianInt.toComplex =
          (A_pool.map GaussianInt.toComplex).submatrix sel id := by
      refine Matrix.ext fun i l => ?_
      simp [A_pool, partialHadamardRowSlice, Matrix.mul_apply, map_sum]
    rwa [hsub_eq]

/-- **Short-Seed Paley–Zygmund Pool Shtuka Chain Witness on `(W, u)`**:
Replaces the ad-hoc `r_rank`-row nonsingularity hypothesis `terminal_gram_pos` of
`CMSpectralHadamardChainWitness` with a short-seed candidate pool
`M_pool : Matrix (Fin N_pool) (Fin (L 0)) GaussianInt` (`‖row i‖₂ ≤ H_seed`) satisfying the
Paley–Zygmund second-moment dispersion inequality
`((r_rank - 1 : ℕ) : ℝ) * ((Q_pool * Q_pool).trace).re < ((Q_pool.trace).re) ^ 2`
together with pool-level `R_p`-filtered shell divisibility across `W.primes`. -/
structure CMPaleyZygmundPoolChainWitness
    (W : ScaleCalibratedCMShtukaWindow) (u : ℕ) where
  N_pool : ℕ
  r_rank : ℕ
  r_rank_pos : 1 ≤ r_rank
  L : Fin (W.q ^ u + 1) → ℕ
  M_pool : Matrix (Fin N_pool) (Fin (L 0)) GaussianInt
  g : ∀ t : Fin (W.q ^ u), Matrix (Fin (L t.succ)) (Fin (L t.castSucc)) GaussianInt
  Λ_max : Fin (W.q ^ u) → ℝ
  spectral_le : ∀ t : Fin (W.q ^ u), IsLoewnerSpectralBounded (g t) (Λ_max t)
  paley_zygmund_trace_lt :
    let A_pool := rawShtukaChainEval M_pool g
    let Q_pool := (A_pool.map GaussianInt.toComplex) *
      (A_pool.map GaussianInt.toComplex).conjTranspose
    ((r_rank - 1 : ℕ) : ℝ) * ((Q_pool * Q_pool).trace).re < ((Q_pool.trace).re) ^ 2
  H_seed : ℝ
  H_seed_ge_one : 1 ≤ H_seed
  pool_row_l2_le :
    ∀ i : Fin N_pool,
      (∑ j : Fin (L 0), ‖GaussianInt.toComplex (M_pool i j)‖ ^ 2) ≤ H_seed ^ 2
  R_p : ℕ → Matrix (Fin (L (Fin.last (W.q ^ u)))) (Fin (L (Fin.last (W.q ^ u)))) GaussianInt
  e_pool : ℕ → ℕ
  coprime_R : ∀ p ∈ W.primes, Nat.Coprime p (Zsqrtd.norm (R_p p).det).natAbs
  pool_shell_dvd :
    ∀ p ∈ W.primes, ∀ (i : Fin N_pool) (l : Fin (L (Fin.last (W.q ^ u)))),
      (p : GaussianInt) ^ (e_pool p) ∣ ((rawShtukaChainEval M_pool g) * (R_p p)) i l
  slopeDeficit : ℝ
  spectralExcess : ℝ
  slope_lower :
    ((W.q ^ u : ℕ) : ℝ) * (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) -
        slopeDeficit ≤
      ∑ p ∈ W.primes, (e_pool p : ℝ) * Real.log (p : ℝ)
  net_spectral_budget :
    let hq2 : W.q ≠ 2 := by have := W.q_mod_four; omega
    ∀ (sel : Fin r_rank → Fin N_pool), Function.Injective sel →
      let A_sel := rawShtukaChainEval (partialHadamardRowSlice sel M_pool) g
      (∑ t : Fin (W.q ^ u), (1 / 2 : ℝ) * Real.log (Λ_max t)) -
        ((((r_rank - cmModAlphaRank W.q_prime hq2 W.cmEndo_norm A_sel) +
          (r_rank - cmModStarAlphaRank W.q_prime hq2 W.cmEndo_norm A_sel) : ℕ) : ℝ) /
            (r_rank : ℝ)) * (Real.log (W.q : ℝ) / 2) ≤
        ((W.q ^ u : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2) + spectralExcess

/-- Net one-time short-seed + slope deficit + spectral excess of `CMPaleyZygmundPoolChainWitness`. -/
def CMPaleyZygmundPoolChainWitness.netLoss
    {W : ScaleCalibratedCMShtukaWindow} {u : ℕ}
    (P : CMPaleyZygmundPoolChainWitness W u) : ℝ :=
  Real.log P.H_seed + P.slopeDeficit + P.spectralExcess

/-- **Automatic Short-Seed `r_rank`-Row Extraction
`CMPaleyZygmundPoolChainWitness → CMSpectralHadamardChainWitness` with Zero Seed-Height Loss**. -/
theorem cmPaleyZygmundPoolChain_exists_spectralHadamardChain
    {W : ScaleCalibratedCMShtukaWindow} {u : ℕ}
    (P : CMPaleyZygmundPoolChainWitness W u) :
    ∃ D : CMSpectralHadamardChainWitness W u, D.netLoss = P.netLoss := by
  let A_pool := rawShtukaChainEval P.M_pool P.g
  have hpz := P.paley_zygmund_trace_lt
  dsimp only at hpz
  rcases (hermitianGram_trace_sq_and_paleyZygmund_rowSlice_extraction
    (A_pool.map GaussianInt.toComplex)).2.2 P.r_rank_pos hpz with
    ⟨sel, hsel_inj, hpos_sub⟩
  let M₀ := partialHadamardRowSlice sel P.M_pool
  have hraw_slice :
      (rawShtukaChainEval M₀ P.g).map GaussianInt.toComplex =
        (A_pool.map GaussianInt.toComplex).submatrix sel id := by
    rw [rawShtukaChainEval_partialHadamardRowSlice sel P.M_pool P.g]
    refine Matrix.ext fun i l => rfl
  have hterm_pos :
      0 < (((((rawShtukaChainEval M₀ P.g).map GaussianInt.toComplex) *
        ((rawShtukaChainEval M₀ P.g).map GaussianInt.toComplex).conjTranspose).det).re) := by
    rwa [hraw_slice]
  have hr_pos_R : (0 : ℝ) < (P.r_rank : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one P.r_rank_pos)
  refine ⟨{
    r_rank := P.r_rank
    r_rank_pos := P.r_rank_pos
    L := P.L
    M₀ := M₀
    g := P.g
    Λ_max := P.Λ_max
    spectral_le := P.spectral_le
    terminal_gram_pos := hterm_pos
    H_seed := P.H_seed
    H_seed_ge_one := P.H_seed_ge_one
    seed_row_l2_le := fun i => by
      simpa [M₀, partialHadamardRowSlice] using P.pool_row_l2_le (sel i)
    L_p := fun _ => 1
    R_p := P.R_p
    e := fun p _ => P.e_pool p
    coprime_L := fun p _ => by simp
    coprime_R := P.coprime_R
    local_shell_dvd := fun p hp i l => by
      rw [Matrix.one_mul, rawShtukaChainEval_partialHadamardRowSlice sel P.M_pool P.g]
      have hmul_slice :
          (partialHadamardRowSlice sel A_pool * P.R_p p) i l =
            (A_pool * P.R_p p) (sel i) l := by
        simp [partialHadamardRowSlice, Matrix.mul_apply]
      rw [hmul_slice]
      exact P.pool_shell_dvd p hp (sel i) l
    slopeDeficit := P.slopeDeficit
    spectralExcess := P.spectralExcess
    slope_lower := by
      have havg :
          (∑ p ∈ W.primes,
              ((∑ _i : Fin P.r_rank, (P.e_pool p : ℝ)) / (P.r_rank : ℝ)) * Real.log (p : ℝ)) =
            ∑ p ∈ W.primes, (P.e_pool p : ℝ) * Real.log (p : ℝ) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_div_cancel_left₀ _ hr_pos_R.ne']
      rw [havg]
      exact P.slope_lower
    net_spectral_budget := P.net_spectral_budget sel hsel_inj
  }, rfl⟩

/-- **Polylog-Loss Short-Seed Paley–Zygmund Pool Reducer for Standalone Dirichlet `β`-GRH**. -/
theorem polylog_paleyZygmundPoolChain_implies_standalone_betaGRH
    (h_pool :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ K : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ P : CMPaleyZygmundPoolChainWitness W u,
              P.netLoss ≤ B₀ * (1 + Real.log W.scaleX) ^ K) :
    IntrinsicBetaCompletedRH := by
  apply polylog_spectralHadamardChain_implies_standalone_betaGRH
  intro ε hε_pos hε_lt
  rcases h_pool hε_pos hε_lt with ⟨q₀, K, B₀, hB₀_nn, hfam⟩
  refine ⟨q₀, K, B₀, hB₀_nn, fun W u hu hq hscale hlt_p => ?_⟩
  rcases hfam W u hu hq hscale hlt_p with ⟨P, hP_le⟩
  rcases cmPaleyZygmundPoolChain_exists_spectralHadamardChain P with ⟨D, hD_eq⟩
  exact ⟨D, hD_eq.le.trans hP_le⟩

/-- **Polylog-Loss Short-Seed Paley–Zygmund Pool Reducer for Standalone `RiemannHypothesis` (`ζ`-RH)**. -/
theorem polylog_paleyZygmundPoolChain_implies_standalone_zetaRH
    (h_pool :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ K : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ P : CMPaleyZygmundPoolChainWitness W u,
              P.netLoss ≤ B₀ * (1 + Real.log W.scaleX) ^ K) :
    RiemannHypothesis := by
  apply polylog_spectralHadamardChain_implies_standalone_zetaRH
  intro ε hε_pos hε_lt
  rcases h_pool hε_pos hε_lt with ⟨q₀, K, B₀, hB₀_nn, hfam⟩
  refine ⟨q₀, K, B₀, hB₀_nn, fun W u hu hq hscale hlt_p => ?_⟩
  rcases hfam W u hu hq hscale hlt_p with ⟨P, hP_le⟩
  rcases cmPaleyZygmundPoolChain_exists_spectralHadamardChain P with ⟨D, hD_eq⟩
  exact ⟨D, hD_eq.le.trans hP_le⟩

/-- **Polylog-Loss Short-Seed Paley–Zygmund Pool Reducer for Coupled Dedekind `ζ_ℚ(i)`-GRH**. -/
theorem polylog_paleyZygmundPoolChain_implies_RH_and_betaGRH
    (h_pool :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ K : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ P : CMPaleyZygmundPoolChainWitness W u,
              P.netLoss ≤ B₀ * (1 + Real.log W.scaleX) ^ K) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH :=
  ⟨polylog_paleyZygmundPoolChain_implies_standalone_zetaRH h_pool,
    polylog_paleyZygmundPoolChain_implies_standalone_betaGRH h_pool⟩

end
end F1.ThetaLinkModel

