import ShtukaMultiplicity.FloorGroupCarrySpanningRank_candidate

/-!
# Floor-Group Re-Blocked Unit-Seed Escape, Mod-`p` Right-Invertibility Full-Pool Obstruction, Inert `𝔽_{p²}` Codimension Reduction, & Fractional-Slope Pool Codimension GRH Reducers

> **STATUS: ACTIVE FRONTIER (2-Step Floor-Group Re-Blocked Unit-Seed Escape vs. Compatible-Split Power-of-2 Trap, Square `ℤ[i]` Norm Prime Dichotomy, Mod-`p` Right-Invertibility Full-Pool Obstruction, Inert `𝔽_{p²}` Subspace Codimension Reduction, & Fractional-Slope Codimension Pool GRH Reducers — Zero Tensor Vocabulary)**

Testing and formalizing the multi-step re-blocked unit-seed mechanism (`M_pool = 1_N`, `H_seed = 1`,
`log H_seed = 0`) on top of `FloorGroupCarrySpanningRank_candidate`, `HadamardSpectralMultiplicity_candidate`,
and `ModAlphaArakelovReduction_candidate`, this active-frontier module establishes **both** what pure
floor-group re-blocking achieves on unit seeds **and** the exact algebraic criterion required for
pool-wide prime-shell divisibility across Paley–Zygmund slices:

1. **Square `ℤ[i]`-Minor CM Norm Prime Dichotomy & 2-Step Floor-Group Re-Blocked Unit-Seed Escape
   (Section 1)**:
   - Proves the **Square `ℤ[i]`-Minor CM Norm Prime Dichotomy**
     (`square_gaussianInt_gramDet_eq_norm_det_and_inert_even_valuation`):
     * For every square `B : Matrix (Fin r) (Fin r) GaussianInt`,
       `gaussianIntGramDetNat B = (Zsqrtd.norm B.det).natAbs`;
     * Every rational prime `p ≡ 3 (mod 4)` is irreducible and prime in `ℤ[i]`
       (`gaussianInt_inert_prime_irreducible`), forcing `Even (padicValNat p (gaussianIntGramDetNat B))`
       whenever `B.det ≠ 0` — explaining rigorously why square terminal unit-seed compressions
       generate split primes `p ≡ 1 (mod 4)` (`5, 13, 17, 29, 41, …`) to odd powers and inert primes
       `p ≡ 3 (mod 4)` (`3², …`) exclusively to even powers.
   - Proves the **Worked 2-Step Floor-Group Interleaved `F₄` Unit-Seed Escape Benchmark (`5 → 4 → 2`)**
     (`twoStep_floorGroup_reblocked_F4_unitSeed_escape`):
     * Whereas the 2-step **compatible-split** chain `G₃₄ * P_{0213} * gaussianBlockDiag G₂₄ G₂₄`
       (`8 → 4 → 3`, equal block scale `4`) remains exact row-orthogonal at scale `16 = 2⁴`,
     * Combining Step 1 `g₁ = gaussianBlockDiag G₃₄ 1_1` (`4 × 5`, active scale `4` alongside a
       floor-group identity block of scale `1`, `IsLoewnerSpectralBounded g₁ 4`) with Step 2
       `g₂ = G₂₄ * P_{0312}` (`2 × 4`, interleaving the floor-locked coordinate into the active `F₄`
       slice, `IsLoewnerSpectralBounded g₂ 4`) on the **pure unit-seed pool** `M_pool = 1_5`
       (`H_seed = 1`, `log H_seed = 0`) satisfies `(Q_pool.trace).re = 26`,
       `((Q_pool * Q_pool).trace).re = 356`, `(2 - 1) * 356 < 26²` (Paley–Zygmund rank `r = 2`), and
       produces unit-seed `2 × 2` Gram determinants **`20 = 2² · 5`**, **`40 = 2³ · 5`**, and
       **`52 = 2² · 13`** (`v_5 = 1 > 0`, `v_13 = 1 > 0`), escaping powers of `2` in just two steps!

2. **The Mod-`p` Right-Invertibility Closure & Full Identity-Pool Obstruction Theorem (Section 2)**:
   - Defines `IsModGaussianNatRightInvertible p g` (`∃ h, g * h ≡ 1 (mod (p : ℤ[i]))`) and proves
     complete closure (`modGaussianNatRightInvertible_closure`) under:
     (i) partial-Hadamard row-orthogonal slices `g * gᴴ = d • 1` whenever `Nat.Coprime p d`,
     (ii) identity matrices, (iii) coordinate permutation matrices,
     (iv) `gaussianBlockDiag` (including floor-group `diag(g, 1)`),
     (v) `gaussianMatrixKronecker`, and (vi) multi-step composition `g₂ * g₁`.
   - Proves the **Full Identity-Pool Surjectivity Obstruction**
     (`fullIdentityPool_obstruction_of_modGaussianNatRightInvertible`):
     whenever `G_tot : Matrix (Fin r) (Fin L₀) GaussianInt` (`1 ≤ r`) is mod-`p` right-invertible,
     the full unit-seed image `A_id = 1_{L₀} * G_totᵀ` has **zero** row-uniform `p`-divisibility
     under any unimodular filter `R_p`, **and** at every split CM prime `p = N(α_p)` (`p ≠ 2`) has
     **full mod-`α_p` and mod-`ᾱ_p` rank `r`** (`r - ρ_{α_p}(A_id) = r - ρ_{ᾱ_p}(A_id) = 0`).
     Thus pool-wide prime-shell divisibility on `M_pool = 1_{L₀}` **mathematically requires** at least
     one non-right-invertible arithmetic correspondence step (or non-surjective short-seed filtering).

3. **Universal Submatrix Row-Span Monotonicity & Inert `𝔽_{p²} = ℤ[i] / (p)` Subspace Codimension
   Reduction (Section 3)**:
   - Proves `matrixRowSpan_submatrix_finrank_le` over **any** field `𝔽` and deduces
     `cmModAlphaRank_partialHadamardRowSlice_le`: every row slice `partialHadamardRowSlice sel A`
     (in particular whichever slice Paley–Zygmund extracts!) satisfies
     `cmModAlphaRank (A_sel) ≤ cmModAlphaRank A` and `cmModStarAlphaRank (A_sel) ≤ cmModStarAlphaRank A`.
   - Constructs the maximal ideal `cmInertIdeal p = ((p : ℤ[i]))` and quotient field
     `𝔽_{p²} = GaussianInt ⧸ cmInertIdeal p` at every inert prime `p ≡ 3 (mod 4)`, defines the
     basis-invariant inert mod-`p` row-space rank `cmInertModPRank hp hp3 M`, and proves
     submatrix monotonicity together with **unconditional inert codimension Gram divisibility**
     `p ^ (2 * (r - cmInertModPRank hp hp3 M)) ∣ gaussianIntGramDetNat M`
     (`cmInertModPRank_monotone_and_reduction_divisibility`).

4. **Worked `6 → 6 → 4` Paley-`C₆` Fractional-Slope Unit-Seed Benchmark & Filter-Free
   `CMPaleyZygmundCodimPoolChainWitness` GRH Reducers (Section 4)**:
   - Proves `concrete_paleyC6_fourier_codimPool_unitSeed_benchmark` on `M_pool = 1_6` (`H_seed = 1`,
     `log H_seed = 0`) propagated by `g₁ = paleyConferenceGaussian (q := 5)` (`Λ₁ = 5`, breaking
     mod-`5` right-invertibility via `C₆² ≡ 0 mod 5`) and `g₂ = gaussianBlockDiag G₃₄ G₁₂` (`Λ₂ = 4`):
     * `(Q_pool.trace).re = 70`, `((Q_pool * Q_pool).trace).re = 1300`, `3 * 1300 < 70²` (`r = 4`);
     * **Zero** individual rows of `A_pool` are divisible by `5` (`∀ i, ¬((5 : ℤ[i]) ∣ A_pool i 1)`),
       so row-uniform `e_pool 5 = 0`;
     * **Yet** `cmModAlphaRank A_pool ≤ 3` and `cmModStarAlphaRank A_pool ≤ 3`, forcing
       **`25 = 5² ∣ gaussianIntGramDetNat A_sel` for EVERY nonsingular `4`-row unit-seed slice `sel`**
       (including the Paley–Zygmund slice — fractional per-row `5`-adic slope `1 / 4 ∈ (0, 1)`!).
   - Formalizes the filter-free `CMPaleyZygmundCodimPoolChainWitness W u` (eliminating `L_p`, `R_p`,
     integer `e_pool`, and `∀ sel` quantifiers), proves `cmPaleyZygmundCodimPoolChain_margin_bound`,
     and proves polylog-loss reducers for standalone `β`-GRH, standalone `ζ`-RH, and coupled
     Dedekind `ζ_ℚ(i)`-GRH (`polylog_paleyZygmundCodimPoolChain_implies_RH_and_betaGRH`).
-/

namespace F1.ThetaLinkModel

noncomputable section

open Complex Filter Topology MeasureTheory Set Finset Matrix

/-! ## Section 1. Square `ℤ[i]`-Minor CM Norm Prime Dichotomy & 2-Step Floor-Group Unit-Seed Escape -/

private lemma gaussianInt_mul_star_re (z : GaussianInt) :
    (z * star z).re = Zsqrtd.norm z := by
  rcases z with ⟨a, b⟩
  simp [Zsqrtd.norm]

private lemma gaussianInt_mul_star_im (z : GaussianInt) :
    (z * star z).im = 0 := by
  rcases z with ⟨a, b⟩
  change a * (-b) + b * a = 0
  ring

private lemma gaussianInt_mul_star_eq_intCast_norm (z : GaussianInt) :
    z * star z = ((Zsqrtd.norm z : ℤ) : GaussianInt) := by
  ext
  · rw [gaussianInt_mul_star_re]; rfl
  · rw [gaussianInt_mul_star_im]; rfl

private lemma gaussianInt_norm_nonneg (z : GaussianInt) :
    0 ≤ Zsqrtd.norm z := by
  rcases z with ⟨a, b⟩
  change 0 ≤ a * a - (-1) * b * b
  nlinarith [sq_nonneg a, sq_nonneg b]

private lemma gaussianInt_norm_eq_zero_iff (z : GaussianInt) :
    Zsqrtd.norm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    rcases z with ⟨a, b⟩
    change a * a - (-1) * b * b = 0 at h
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst ha; subst hb; rfl
  · rintro rfl
    rfl

private lemma int_sq_emod_four (x : ℤ) :
    (x * x) % 4 = 0 ∨ (x * x) % 4 = 1 := by
  have h0 : 0 ≤ x % 4 := Int.emod_nonneg x (by decide : (4 : ℤ) ≠ 0)
  have h4 : x % 4 < 4 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 4)
  have hmul : (x * x) % 4 = ((x % 4) * (x % 4)) % 4 := Int.mul_emod x x 4
  have hcases : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hcases with h | h | h | h <;> rw [hmul, h] <;> decide

private lemma no_sum_two_sq_emod_four_eq_three (x y : ℤ) :
    (x * x + y * y) % 4 ≠ 3 := by
  have hadd : (x * x + y * y) % 4 = ((x * x) % 4 + (y * y) % 4) % 4 :=
    Int.add_emod (x * x) (y * y) 4
  rcases int_sq_emod_four x with hx | hx <;>
    rcases int_sq_emod_four y with hy | hy <;>
    rw [hadd, hx, hy] <;> decide

/-- Every rational prime `p ≡ 3 (mod 4)` is irreducible (and hence prime) in `ℤ[i]`. -/
theorem gaussianInt_inert_prime_irreducible {p : ℕ}
    (hp : Nat.Prime p) (hp3 : p % 4 = 3) :
    Irreducible (p : GaussianInt) := by
  have hp_ge3 : 3 ≤ p := by omega
  have hnorm_p : Zsqrtd.norm (p : GaussianInt) = (p : ℤ) * (p : ℤ) := by
    change (p : ℤ) * (p : ℤ) - (-1) * (0 * 0) = (p : ℤ) * (p : ℤ)
    ring
  have hnot_unit : ¬IsUnit (p : GaussianInt) := by
    rw [gaussianInt_isUnit_iff_norm_eq_one, hnorm_p]
    have hpZ : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp_ge3
    nlinarith
  refine ⟨hnot_unit, ?_⟩
  intro a b hab
  by_contra hneither
  push_neg at hneither
  rcases hneither with ⟨hna, hnb⟩
  rw [gaussianInt_isUnit_iff_norm_eq_one] at hna hnb
  have hnorm_ab : (p : ℤ) * (p : ℤ) = Zsqrtd.norm a * Zsqrtd.norm b := by
    rw [← hnorm_p, hab, Zsqrtd.norm_mul]
  have hna_nn := gaussianInt_norm_nonneg a
  have hnb_nn := gaussianInt_norm_nonneg b
  have hnat_ab : (Zsqrtd.norm a).natAbs * (Zsqrtd.norm b).natAbs = p ^ 2 := by
    have h1 := congrArg Int.natAbs hnorm_ab
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h1
    simpa [sq] using h1.symm
  have hdvd : (Zsqrtd.norm a).natAbs ∣ p ^ 2 := ⟨(Zsqrtd.norm b).natAbs, hnat_ab.symm⟩
  rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨k, hk_le, hk_eq⟩
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · simp only [pow_zero] at hk_eq
    have h1 : Zsqrtd.norm a = 1 := by omega
    exact hna h1
  · simp only [pow_one] at hk_eq
    have hp_eq : Zsqrtd.norm a = (p : ℤ) := by omega
    rcases a with ⟨x, y⟩
    change x * x - (-1) * y * y = (p : ℤ) at hp_eq
    have hsum : x * x + y * y = (p : ℤ) := by linarith
    have hmod : (p : ℤ) % 4 = 3 := by omega
    exact no_sum_two_sq_emod_four_eq_three x y (by rw [hsum, hmod])
  · rw [hk_eq] at hnat_ab
    have hp2_pos : 0 < p ^ 2 := Nat.pow_pos hp.pos
    have hb_nat : (Zsqrtd.norm b).natAbs = 1 := by nlinarith
    have hb1 : Zsqrtd.norm b = 1 := by omega
    exact hnb hb1

private lemma inert_prime_even_padicValNat_norm {p : ℕ}
    (hp : Nat.Prime p) (hp3 : p % 4 = 3) :
    ∀ (z : GaussianInt), z ≠ 0 → Even (padicValNat p (Zsqrtd.norm z).natAbs) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hprime_G : Prime (p : GaussianInt) :=
    irreducible_iff_prime.mp (gaussianInt_inert_prime_irreducible hp hp3)
  have haux : ∀ (M : ℕ) (z : GaussianInt),
      z ≠ 0 → (Zsqrtd.norm z).natAbs ≤ M → Even (padicValNat p (Zsqrtd.norm z).natAbs) := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
        intro z hz hle
        let Nz := (Zsqrtd.norm z).natAbs
        have hNz_pos : 0 < Nz := by
          have h0 : Zsqrtd.norm z ≠ 0 := fun h => hz ((gaussianInt_norm_eq_zero_iff z).mp h)
          have hnn := gaussianInt_norm_nonneg z
          dsimp [Nz]
          omega
        by_cases hdvd : p ∣ Nz
        · have hdvd_Z : (p : ℤ) ∣ Zsqrtd.norm z := by
            have hnn := gaussianInt_norm_nonneg z
            have hcast : ((Nz : ℕ) : ℤ) = Zsqrtd.norm z := Int.natAbs_of_nonneg hnn
            rw [← hcast]
            exact_mod_cast hdvd
          rcases hdvd_Z with ⟨m, hm⟩
          have hdvd_G : (p : GaussianInt) ∣ z * star z := by
            rw [gaussianInt_mul_star_eq_intCast_norm, hm]
            exact ⟨(m : GaussianInt), by push_cast; rfl⟩
          have hdvd_z : (p : GaussianInt) ∣ z := by
            rcases hprime_G.dvd_or_dvd hdvd_G with h1 | h2
            · exact h1
            · rcases h2 with ⟨w, hw⟩
              refine ⟨star w, ?_⟩
              have hst := congrArg star hw
              have hp_star : star (p : GaussianInt) = (p : GaussianInt) := by
                ext <;> simp
              simpa [star_mul', star_star, hp_star] using hst
          rcases hdvd_z with ⟨w, rfl⟩
          have hw_ne : w ≠ 0 := fun h => hz (by simp [h])
          let Nw := (Zsqrtd.norm w).natAbs
          have hNw_pos : 0 < Nw := by
            have h0 : Zsqrtd.norm w ≠ 0 := fun h => hw_ne ((gaussianInt_norm_eq_zero_iff w).mp h)
            have hnn := gaussianInt_norm_nonneg w
            dsimp [Nw]
            omega
          have hNz_eq : Nz = p ^ 2 * Nw := by
            dsimp [Nz, Nw]
            rw [Zsqrtd.norm_mul, Int.natAbs_mul]
            have hp_norm : (Zsqrtd.norm (p : GaussianInt)).natAbs = p ^ 2 := by
              have h1 : Zsqrtd.norm (p : GaussianInt) = (p : ℤ) * (p : ℤ) := by
                change (p : ℤ) * (p : ℤ) - (-1) * (0 * 0) = (p : ℤ) * (p : ℤ); ring
              rw [h1, Int.natAbs_mul, Int.natAbs_natCast, sq]
            rw [hp_norm]
          have hp2_gt1 : 1 < p ^ 2 := by
            have hp3_le : 3 ≤ p := by omega
            nlinarith
          have hNw_lt : Nw < M := by
            have h1 : Nw < p ^ 2 * Nw := lt_mul_of_one_lt_left hNw_pos hp2_gt1
            omega
          have heven_w : Even (padicValNat p Nw) := ih Nw hNw_lt w hw_ne le_rfl
          change Even (padicValNat p Nz)
          rw [hNz_eq, padicValNat.mul (Nat.pow_pos hp.pos).ne' hNw_pos.ne',
            padicValNat.prime_pow 2]
          rcases heven_w with ⟨t, ht⟩
          exact ⟨t + 1, by omega⟩
        · change Even (padicValNat p Nz)
          rw [padicValNat.eq_zero_of_not_dvd hdvd]
          exact ⟨0, rfl⟩
  intro z hz
  exact haux (Zsqrtd.norm z).natAbs z hz le_rfl

/-- **Square `ℤ[i]`-Minor CM Norm Prime Dichotomy**:
For every square `B : Matrix (Fin r) (Fin r) GaussianInt`:
1. `gaussianIntGramDetNat B = (Zsqrtd.norm B.det).natAbs`;
2. Whenever `B.det ≠ 0` and `p ≡ 3 (mod 4)` is an inert rational prime,
   `Even (padicValNat p (gaussianIntGramDetNat B))` (inert primes can only divide square
   `ℤ[i]`-compressed Gram determinants to **even** powers `p^(2 e)`). -/
theorem square_gaussianInt_gramDet_eq_norm_det_and_inert_even_valuation {r : ℕ}
    (B : Matrix (Fin r) (Fin r) GaussianInt) :
    gaussianIntGramDetNat B = (Zsqrtd.norm B.det).natAbs ∧
      (B.det ≠ 0 → ∀ {p : ℕ}, Nat.Prime p → p % 4 = 3 →
        Even (padicValNat p (gaussianIntGramDetNat B))) := by
  have heq : gaussianIntGramDetNat B = (Zsqrtd.norm B.det).natAbs := by
    unfold gaussianIntGramDetNat
    rw [Matrix.det_mul, Matrix.det_conjTranspose, gaussianInt_mul_star_re]
  refine ⟨heq, ?_⟩
  intro hdet p hp hp3
  rw [heq]
  exact inert_prime_even_padicValNat_norm hp hp3 B.det hdet

/-- Coordinate-permutation matrix over `ℤ[i]` sending output row `i` to input coordinate `σ i`. -/
def gaussianPermMatrix {L : ℕ} (σ : Equiv.Perm (Fin L)) : Matrix (Fin L) (Fin L) GaussianInt :=
  Matrix.of fun i j => if j = σ i then 1 else 0

/-- **Worked 2-Step Floor-Group Interleaved `F₄` Unit-Seed Escape vs. Compatible-Split Power-of-2 Trap**:
1. *Compatible-Split Non-Floor-Group Trap (`8 → 4 → 3`)*:
   Composing `g₁_compat = gaussianBlockDiag G₂₄ G₂₄` (two equal-scale-`4` slices) with
   `g₂_compat = G₃₄ * P_{0213}` stays exact row-orthogonal at scale `16 = 2⁴`:
   `(g₂_compat * g₁_compat) * (g₂_compat * g₁_compat)ᴴ = (16 : ℤ[i]) • 1_3`;
2. *2-Step Floor-Group Interleaved `F₄` Escape (`5 → 4 → 2`, `M_pool = 1_5`, `H_seed = 1`, `log H_seed = 0`)*:
   Composing Step 1 `g₁ = gaussianBlockDiag G₃₄ 1_1` (`4 × 5`, mixing active `F₄` scale `4` with
   floor-group identity scale `1`, `IsLoewnerSpectralBounded g₁ 4`) and Step 2
   `g₂ = G₂₄ * P_{0312}` (`2 × 4`, `IsLoewnerSpectralBounded g₂ 4`) on `M_pool = 1_5`:
   - Composite Loewner spectral bound `IsLoewnerSpectralBounded (g₂ * g₁) 16`;
   - Exact Paley–Zygmund rank-`2` certification: `(Q_pool.trace).re = 26`,
     `((Q_pool * Q_pool).trace).re = 356`, `((2 - 1 : ℕ) : ℝ) * 356 < 26 ^ 2`;
   - Explicit unit-seed `2`-row slices escape `{2^m}`, hitting split CM primes `5` and `13`:
     `gaussianIntGramDetNat (A_pool_{2, 3}) = 20` (`padicValNat 5 20 = 1`),
     `gaussianIntGramDetNat (A_pool_{0, 2}) = 40` (`padicValNat 5 40 = 1`), and
     `gaussianIntGramDetNat (A_pool_{0, 3}) = 52` (`padicValNat 13 52 = 1`). -/
theorem twoStep_floorGroup_reblocked_F4_unitSeed_escape :
    let G₃₄ : Matrix (Fin 3) (Fin 4) GaussianInt :=
      partialHadamardRowSlice Fin.castSucc cmLemniscateFourier4
    let G₂₄ : Matrix (Fin 2) (Fin 4) GaussianInt :=
      partialHadamardRowSlice (Fin.castLE (by decide : 2 ≤ 4)) cmLemniscateFourier4
    let P₀₂₁₃ : Matrix (Fin 4) (Fin 4) GaussianInt :=
      Matrix.of fun i j => if j = (![(0 : Fin 4), 2, 1, 3] i) then 1 else 0
    let P₀₃₁₂ : Matrix (Fin 4) (Fin 4) GaussianInt :=
      Matrix.of fun i j => if j = (![(0 : Fin 4), 3, 1, 2] i) then 1 else 0
    let g₁_compat : Matrix (Fin 4) (Fin 8) GaussianInt := gaussianBlockDiag G₂₄ G₂₄
    let g₂_compat : Matrix (Fin 3) (Fin 4) GaussianInt := G₃₄ * P₀₂₁₃
    let g₁ : Matrix (Fin 4) (Fin 5) GaussianInt :=
      gaussianBlockDiag G₃₄ (1 : Matrix (Fin 1) (Fin 1) GaussianInt)
    let g₂ : Matrix (Fin 2) (Fin 4) GaussianInt := G₂₄ * P₀₃₁₂
    let M_pool : Matrix (Fin 5) (Fin 5) GaussianInt := 1
    let A_pool : Matrix (Fin 5) (Fin 2) GaussianInt := M_pool * g₁.transpose * g₂.transpose
    let Q_pool : Matrix (Fin 5) (Fin 5) ℂ :=
      (A_pool.map GaussianInt.toComplex) * (A_pool.map GaussianInt.toComplex).conjTranspose
    ((g₂_compat * g₁_compat) * (g₂_compat * g₁_compat).conjTranspose =
        (16 : GaussianInt) • (1 : Matrix (Fin 3) (Fin 3) GaussianInt)) ∧
    IsLoewnerSpectralBounded (g₂ * g₁) 16 ∧
    ((Q_pool.trace).re = 26 ∧
      ((Q_pool * Q_pool).trace).re = 356 ∧
      ((2 - 1 : ℕ) : ℝ) * ((Q_pool * Q_pool).trace).re < ((Q_pool.trace).re) ^ 2) ∧
    (gaussianIntGramDetNat (partialHadamardRowSlice ![(2 : Fin 5), 3] A_pool) = 20 ∧
      padicValNat 5
        (gaussianIntGramDetNat (partialHadamardRowSlice ![(2 : Fin 5), 3] A_pool)) = 1 ∧
      gaussianIntGramDetNat (partialHadamardRowSlice ![(0 : Fin 5), 2] A_pool) = 40 ∧
      gaussianIntGramDetNat (partialHadamardRowSlice ![(0 : Fin 5), 3] A_pool) = 52 ∧
      padicValNat 13
        (partialHadamardRowSlice ![(0 : Fin 5), 3] A_pool |> gaussianIntGramDetNat) = 1) := by
  intro G₃₄ G₂₄ P₀₂₁₃ P₀₃₁₂ g₁_compat g₂_compat g₁ g₂ M_pool A_pool Q_pool
  have hcompat :
      (g₂_compat * g₁_compat) * (g₂_compat * g₁_compat).conjTranspose =
        (16 : GaussianInt) • (1 : Matrix (Fin 3) (Fin 3) GaussianInt) := by
    dsimp only [g₂_compat, g₁_compat, G₃₄, G₂₄, P₀₂₁₃, gaussianBlockDiag,
      partialHadamardRowSlice, cmLemniscateFourier4]
    decide
  have hG₃₄_orth : G₃₄ * G₃₄.conjTranspose =
      ((4 : ℕ) : GaussianInt) • (1 : Matrix (Fin 3) (Fin 3) GaussianInt) := by
    dsimp only [G₃₄, partialHadamardRowSlice, cmLemniscateFourier4]; decide
  have hG₂₄_orth : G₂₄ * G₂₄.conjTranspose =
      ((4 : ℕ) : GaussianInt) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) := by
    dsimp only [G₂₄, partialHadamardRowSlice, cmLemniscateFourier4]; decide
  have hP_orth : P₀₃₁₂ * P₀₃₁₂.conjTranspose =
      ((1 : ℕ) : GaussianInt) • (1 : Matrix (Fin 4) (Fin 4) GaussianInt) := by
    dsimp only [P₀₃₁₂]; decide
  have h1_orth :
      (1 : Matrix (Fin 1) (Fin 1) GaussianInt) *
        (1 : Matrix (Fin 1) (Fin 1) GaussianInt).conjTranspose =
      ((1 : ℕ) : GaussianInt) • (1 : Matrix (Fin 1) (Fin 1) GaussianInt) := by
    decide
  have hG₃₄_spec : IsLoewnerSpectralBounded G₃₄ 4 := by
    simpa using loewnerSpectralBounded_of_partialHadamard_rowOrthogonal G₃₄
      (by decide : 1 ≤ 4) hG₃₄_orth
  have hG₂₄_spec : IsLoewnerSpectralBounded G₂₄ 4 := by
    simpa using loewnerSpectralBounded_of_partialHadamard_rowOrthogonal G₂₄
      (by decide : 1 ≤ 4) hG₂₄_orth
  have hP_spec : IsLoewnerSpectralBounded P₀₃₁₂ 1 := by
    simpa using loewnerSpectralBounded_of_partialHadamard_rowOrthogonal P₀₃₁₂ le_rfl hP_orth
  have h1_spec : IsLoewnerSpectralBounded (1 : Matrix (Fin 1) (Fin 1) GaussianInt) 1 := by
    simpa using loewnerSpectralBounded_of_partialHadamard_rowOrthogonal
      (1 : Matrix (Fin 1) (Fin 1) GaussianInt) le_rfl h1_orth
  have hg₁_spec : IsLoewnerSpectralBounded g₁ 4 := by
    have hb := loewnerSpectralBounded_floorGroup_blockDiag_kroneckerId_and_comp.1
      hG₃₄_spec h1_spec
    have hmax : max (4 : ℝ) 1 = 4 := max_eq_left (by norm_num)
    rwa [hmax] at hb
  have hg₂_spec : IsLoewnerSpectralBounded g₂ 4 := by
    have hc := loewnerSpectralBounded_floorGroup_blockDiag_kroneckerId_and_comp.2.2.2
      hG₂₄_spec hP_spec
    have hmul1 : (4 : ℝ) * 1 = 4 := mul_one 4
    rwa [hmul1] at hc
  have hcomp_spec : IsLoewnerSpectralBounded (g₂ * g₁) 16 := by
    have hc := loewnerSpectralBounded_floorGroup_blockDiag_kroneckerId_and_comp.2.2.2
      hg₂_spec hg₁_spec
    have hmul16 : (4 : ℝ) * 4 = 16 := by norm_num
    rwa [hmul16] at hc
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
      ∀ (X : Matrix (Fin 5) (Fin 5) GaussianInt),
        (X.map GaussianInt.toComplex).trace = GaussianInt.toComplex X.trace := by
    intro X
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.map_apply, map_sum]
  have htr1_gauss : (A_pool * A_pool.conjTranspose).trace = (26 : GaussianInt) := by
    dsimp only [A_pool, M_pool, g₁, g₂, G₃₄, G₂₄, P₀₃₁₂, gaussianBlockDiag,
      partialHadamardRowSlice, cmLemniscateFourier4]
    decide
  have htr2_gauss :
      ((A_pool * A_pool.conjTranspose) * (A_pool * A_pool.conjTranspose)).trace =
        (356 : GaussianInt) := by
    dsimp only [A_pool, M_pool, g₁, g₂, G₃₄, G₂₄, P₀₃₁₂, gaussianBlockDiag,
      partialHadamardRowSlice, cmLemniscateFourier4]
    decide
  have htr1 : (Q_pool.trace).re = 26 := by
    rw [hmap_Q, htrace_map, htr1_gauss, map_ofNat]
    norm_num
  have htr2 : ((Q_pool * Q_pool).trace).re = 356 := by
    have hQQ : Q_pool * Q_pool =
        (((A_pool * A_pool.conjTranspose) *
          (A_pool * A_pool.conjTranspose)).map GaussianInt.toComplex) := by
      rw [hmap_Q, ← Matrix.map_mul]
    rw [hQQ, htrace_map, htr2_gauss, map_ofNat]
    norm_num
  have hstrict :
      ((2 - 1 : ℕ) : ℝ) * ((Q_pool * Q_pool).trace).re < ((Q_pool.trace).re) ^ 2 := by
    rw [htr1, htr2]; norm_num
  have hd20 : gaussianIntGramDetNat (partialHadamardRowSlice ![(2 : Fin 5), 3] A_pool) = 20 := by
    dsimp only [gaussianIntGramDetNat, A_pool, M_pool, g₁, g₂, G₃₄, G₂₄, P₀₃₁₂,
      gaussianBlockDiag, partialHadamardRowSlice, cmLemniscateFourier4]
    decide
  have hd40 : gaussianIntGramDetNat (partialHadamardRowSlice ![(0 : Fin 5), 2] A_pool) = 40 := by
    dsimp only [gaussianIntGramDetNat, A_pool, M_pool, g₁, g₂, G₃₄, G₂₄, P₀₃₁₂,
      gaussianBlockDiag, partialHadamardRowSlice, cmLemniscateFourier4]
    decide
  have hd52 : gaussianIntGramDetNat (partialHadamardRowSlice ![(0 : Fin 5), 3] A_pool) = 52 := by
    dsimp only [gaussianIntGramDetNat, A_pool, M_pool, g₁, g₂, G₃₄, G₂₄, P₀₃₁₂,
      gaussianBlockDiag, partialHadamardRowSlice, cmLemniscateFourier4]
    decide
  have hv20 : padicValNat 5 20 = 1 := by
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hf : (20 : ℕ) = 5 ^ 1 * 4 := by decide
    rw [hf, padicValNat.mul (by decide) (by decide), padicValNat.prime_pow 1]
    have h0 : padicValNat 5 4 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    omega
  have hv52 : padicValNat 13 52 = 1 := by
    haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
    have hf : (52 : ℕ) = 13 ^ 1 * 4 := by decide
    rw [hf, padicValNat.mul (by decide) (by decide), padicValNat.prime_pow 1]
    have h0 : padicValNat 13 4 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    omega
  refine ⟨hcompat, hcomp_spec, ⟨htr1, htr2, hstrict⟩, hd20, ?_, hd40, hd52, ?_⟩
  · rw [hd20]; exact hv20
  · change padicValNat 13 (gaussianIntGramDetNat (partialHadamardRowSlice ![(0 : Fin 5), 3] A_pool)) = 1
    rw [hd52]; exact hv52

/-! ## Section 2. Mod-`p` Right-Invertibility Closure & Full Identity-Pool Surjectivity Obstruction -/

/-- A step `g : Matrix (Fin L') (Fin L) GaussianInt` is **mod-`p` right-invertible over `ℤ[i]`**
if there exists `h : Matrix (Fin L) (Fin L') GaussianInt` such that `(p : GaussianInt)` divides
every entry of `g * h - 1`. -/
def IsModGaussianNatRightInvertible (p : ℕ) {L' L : ℕ}
    (g : Matrix (Fin L') (Fin L) GaussianInt) : Prop :=
  ∃ h : Matrix (Fin L) (Fin L') GaussianInt,
    ∀ i j : Fin L', (p : GaussianInt) ∣ (g * h - (1 : Matrix (Fin L') (Fin L') GaussianInt)) i j

/-- **Complete Closure of `IsModGaussianNatRightInvertible p`**:
1. *Partial-Hadamard Row-Orthogonal Slices*: If `g * gᴴ = (d : ℤ[i]) • 1` and `Nat.Coprime p d`,
   then `IsModGaussianNatRightInvertible p g`;
2. *Identity & Coordinate Permutations*: `1_L` and `gaussianPermMatrix σ` are mod-`p` right-invertible;
3. *Block-Diagonal & Floor-Group Stabilization*: `gaussianBlockDiag g₁ g₂` preserves mod-`p` right-invertibility;
4. *Kronecker Nesting*: `gaussianMatrixKronecker g₁ g₂` preserves mod-`p` right-invertibility;
5. *Multi-Step Composition*: `g₂ * g₁` preserves mod-`p` right-invertibility. -/
theorem modGaussianNatRightInvertible_closure (p : ℕ) :
    (∀ {L' L d : ℕ} (g : Matrix (Fin L') (Fin L) GaussianInt),
      Nat.Coprime p d →
      g * g.conjTranspose = (d : GaussianInt) • (1 : Matrix (Fin L') (Fin L') GaussianInt) →
        IsModGaussianNatRightInvertible p g) ∧
    (∀ (L : ℕ), IsModGaussianNatRightInvertible p (1 : Matrix (Fin L) (Fin L) GaussianInt)) ∧
    (∀ {L : ℕ} (σ : Equiv.Perm (Fin L)),
      IsModGaussianNatRightInvertible p (gaussianPermMatrix σ)) ∧
    (∀ {L₁' L₁ L₂' L₂ : ℕ}
        {g₁ : Matrix (Fin L₁') (Fin L₁) GaussianInt}
        {g₂ : Matrix (Fin L₂') (Fin L₂) GaussianInt},
      IsModGaussianNatRightInvertible p g₁ →
      IsModGaussianNatRightInvertible p g₂ →
        IsModGaussianNatRightInvertible p (gaussianBlockDiag g₁ g₂)) ∧
    (∀ {m₁ n₁ m₂ n₂ : ℕ}
        {g₁ : Matrix (Fin m₁) (Fin n₁) GaussianInt}
        {g₂ : Matrix (Fin m₂) (Fin n₂) GaussianInt},
      IsModGaussianNatRightInvertible p g₁ →
      IsModGaussianNatRightInvertible p g₂ →
        IsModGaussianNatRightInvertible p (gaussianMatrixKronecker g₁ g₂)) ∧
    (∀ {L₂ L₁ L₀ : ℕ}
        {g₂ : Matrix (Fin L₂) (Fin L₁) GaussianInt}
        {g₁ : Matrix (Fin L₁) (Fin L₀) GaussianInt},
      IsModGaussianNatRightInvertible p g₂ →
      IsModGaussianNatRightInvertible p g₁ →
        IsModGaussianNatRightInvertible p (g₂ * g₁)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L' L d g hcop horth
    have hbez : ((p.gcd d : ℕ) : ℤ) = (p : ℤ) * Nat.gcdA p d + (d : ℤ) * Nat.gcdB p d :=
      Nat.gcd_eq_gcd_ab p d
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    let uZ : GaussianInt := (Nat.gcdB p d : GaussianInt)
    refine ⟨uZ • g.conjTranspose, ?_⟩
    intro i j
    have hmul : g * (uZ • g.conjTranspose) =
        (uZ * (d : GaussianInt)) • (1 : Matrix (Fin L') (Fin L') GaussianInt) := by
      rw [Matrix.mul_smul, horth, smul_smul]
    rw [hmul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      refine ⟨(-(Nat.gcdA p d) : GaussianInt), ?_⟩
      dsimp [uZ]
      have hZ : (Nat.gcdB p d : ℤ) * (d : ℤ) - 1 = (p : ℤ) * (-(Nat.gcdA p d)) := by
        linarith
      exact_mod_cast hZ
    · simp [hij]
  · intro L
    refine ⟨(1 : Matrix (Fin L) (Fin L) GaussianInt), fun i j => ?_⟩
    rw [Matrix.mul_one, sub_self, Matrix.zero_apply]
    exact dvd_zero _
  · intro L σ
    refine ⟨(gaussianPermMatrix σ).transpose, fun i j => ?_⟩
    have h1 : gaussianPermMatrix σ * (gaussianPermMatrix σ).transpose = 1 := by
      refine Matrix.ext fun a b => ?_
      simp only [gaussianPermMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.one_apply]
      by_cases hab : a = b
      · subst hab
        rw [Finset.sum_eq_single (σ a)]
        · simp
        · intro k _ hk; simp [hk]
        · intro h_abs; exact (h_abs (Finset.mem_univ (σ a))).elim
      · rw [if_neg hab]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hka : k = σ a
        · have hkb : k ≠ σ b := by rw [hka]; exact fun h => hab (σ.injective h)
          rw [if_pos hka, if_neg hkb, mul_zero]
        · rw [if_neg hka, zero_mul]
    rw [h1, sub_self, Matrix.zero_apply]
    exact dvd_zero _
  · intro L₁' L₁ L₂' L₂ g₁ g₂ ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
    refine ⟨(Matrix.fromBlocks h₁ 0 0 h₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm, ?_⟩
    intro i j
    have hprod :
        gaussianBlockDiag g₁ g₂ *
          ((Matrix.fromBlocks h₁ 0 0 h₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) =
        (Matrix.fromBlocks (g₁ * h₁) 0 0 (g₂ * h₂)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
      refine Matrix.ext fun a b => ?_
      simp only [gaussianBlockDiag, Matrix.mul_apply, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp finSumFinEquiv]
      simp only [Equiv.symm_apply_apply]
      rcases finSumFinEquiv.symm a with a₁ | a₂ <;>
        rcases finSumFinEquiv.symm b with b₁ | b₂ <;>
        simp [Fintype.sum_sum_type, Matrix.mul_apply]
    rw [hprod]
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rcases ha : finSumFinEquiv.symm i with i₁ | i₂ <;>
      rcases hb : finSumFinEquiv.symm j with j₁ | j₂
    · have hij : (i = j) ↔ (i₁ = j₁) := by
        constructor
        · intro h; subst h; rw [ha] at hb; exact Sum.inl.inj hb
        · intro h; subst h; exact finSumFinEquiv.symm.injective (ha.trans hb.symm)
      have h_entry := hh₁ i₁ j₁
      simp only [Matrix.sub_apply, Matrix.one_apply] at h_entry
      simpa [Matrix.fromBlocks_apply₁₁, hij] using h_entry
    · have hij : i ≠ j := by intro h; subst h; rw [ha] at hb; cases hb
      simp [hij]
    · have hij : i ≠ j := by intro h; subst h; rw [ha] at hb; cases hb
      simp [hij]
    · have hij : (i = j) ↔ (i₂ = j₂) := by
        constructor
        · intro h; subst h; rw [ha] at hb; exact Sum.inr.inj hb
        · intro h; subst h; exact finSumFinEquiv.symm.injective (ha.trans hb.symm)
      have h_entry := hh₂ i₂ j₂
      simp only [Matrix.sub_apply, Matrix.one_apply] at h_entry
      simpa [Matrix.fromBlocks_apply₂₂, hij] using h_entry
  · intro m₁ n₁ m₂ n₂ g₁ g₂ ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
    refine ⟨gaussianMatrixKronecker h₁ h₂, ?_⟩
    intro i j
    let pi := finProdFinEquiv.symm i
    let pj := finProdFinEquiv.symm j
    have hprod_entry :
        (gaussianMatrixKronecker g₁ g₂ * gaussianMatrixKronecker h₁ h₂) i j =
          (g₁ * h₁) pi.1 pj.1 * (g₂ * h₂) pi.2 pj.2 := by
      simp only [Matrix.mul_apply, gaussianMatrixKronecker, Matrix.of_apply]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      change g₁ pi.1 k₁ * g₂ pi.2 k₂ * (h₁ k₁ pj.1 * h₂ k₂ pj.2) =
        (g₁ pi.1 k₁ * h₁ k₁ pj.1) * (g₂ pi.2 k₂ * h₂ k₂ pj.2)
      ring
    have hone_entry :
        (1 : Matrix (Fin (m₁ * m₂)) (Fin (m₁ * m₂)) GaussianInt) i j =
          (1 : Matrix (Fin m₁) (Fin m₁) GaussianInt) pi.1 pj.1 *
            (1 : Matrix (Fin m₂) (Fin m₂) GaussianInt) pi.2 pj.2 := by
      simp only [Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [pi, pj]
      · by_cases h1 : pi.1 = pj.1
        · have h2 : pi.2 ≠ pj.2 := fun h2 =>
            hij (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
          simp [hij, h1, h2]
        · simp [hij, h1]
    simp only [Matrix.sub_apply]
    rw [hprod_entry, hone_entry]
    have hsplit :
        (g₁ * h₁) pi.1 pj.1 * (g₂ * h₂) pi.2 pj.2 -
            (1 : Matrix (Fin m₁) (Fin m₁) GaussianInt) pi.1 pj.1 *
              (1 : Matrix (Fin m₂) (Fin m₂) GaussianInt) pi.2 pj.2 =
          ((g₁ * h₁ - (1 : Matrix (Fin m₁) (Fin m₁) GaussianInt)) pi.1 pj.1) *
              (g₂ * h₂) pi.2 pj.2 +
            (1 : Matrix (Fin m₁) (Fin m₁) GaussianInt) pi.1 pj.1 *
              ((g₂ * h₂ - (1 : Matrix (Fin m₂) (Fin m₂) GaussianInt)) pi.2 pj.2) := by
      simp only [Matrix.sub_apply]
      ring
    rw [hsplit]
    exact dvd_add
      (dvd_mul_of_dvd_left (hh₁ pi.1 pj.1) _)
      (dvd_mul_of_dvd_right (hh₂ pi.2 pj.2) _)
  · intro L₂ L₁ L₀ g₂ g₁ ⟨h₂, hh₂⟩ ⟨h₁, hh₁⟩
    refine ⟨h₁ * h₂, ?_⟩
    intro i j
    have hdecomp :
        ((g₂ * g₁) * (h₁ * h₂) - (1 : Matrix (Fin L₂) (Fin L₂) GaussianInt)) i j =
          (g₂ * (g₁ * h₁ - (1 : Matrix (Fin L₁) (Fin L₁) GaussianInt)) * h₂) i j +
            (g₂ * h₂ - (1 : Matrix (Fin L₂) (Fin L₂) GaussianInt)) i j := by
      have hm : (g₂ * g₁) * (h₁ * h₂) - (1 : Matrix (Fin L₂) (Fin L₂) GaussianInt) =
          g₂ * (g₁ * h₁ - (1 : Matrix (Fin L₁) (Fin L₁) GaussianInt)) * h₂ +
            (g₂ * h₂ - (1 : Matrix (Fin L₂) (Fin L₂) GaussianInt)) := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
        simp only [Matrix.mul_assoc]
        abel
      rw [hm, Matrix.add_apply]
    rw [hdecomp]
    refine dvd_add ?_ (hh₂ i j)
    simp only [Matrix.mul_apply]
    refine Finset.dvd_sum fun b _ => ?_
    refine dvd_mul_of_dvd_left ?_ (h₂ b j)
    refine Finset.dvd_sum fun a _ => ?_
    exact dvd_mul_of_dvd_right (hh₁ a b) (g₂ i a)

/-- **Full Identity-Pool Surjectivity Obstruction Theorem**:
Whenever the `k`-step composite `G_tot : Matrix (Fin r) (Fin L₀) GaussianInt` (`1 ≤ r`) satisfies
`IsModGaussianNatRightInvertible p G_tot`, the full unit-seed pool image
`A_id = (1 : Matrix (Fin L₀) (Fin L₀) GaussianInt) * G_tot.transpose` satisfies:
1. *Row-Uniform `e_pool` Impossible (`∀ p` prime)*: For every prime `p`, every `e ≥ 1`, and every
   `R_p : Matrix (Fin r) (Fin r) GaussianInt` with `Nat.Coprime p (Zsqrtd.norm R_p.det).natAbs`,
   `¬(∀ (i : Fin L₀) (l : Fin r), (p : GaussianInt) ^ e ∣ (A_id * R_p) i l)`;
2. *Zero Split-Prime Mod-`(α_p, ᾱ_p)` Codimension Deficit*: For every split Gaussian prime `α_p`
   of odd prime norm `p = Zsqrtd.norm α_p` (`Nat.Prime p`, `p ≠ 2`),
   `cmModAlphaRank hp hp2 hnorm A_id = r ∧ cmModStarAlphaRank hp hp2 hnorm A_id = r`. -/
theorem fullIdentityPool_obstruction_of_modGaussianNatRightInvertible
    {r L₀ p : ℕ} (hr : 1 ≤ r)
    (G_tot : Matrix (Fin r) (Fin L₀) GaussianInt)
    (hright : IsModGaussianNatRightInvertible p G_tot) :
    let A_id : Matrix (Fin L₀) (Fin r) GaussianInt :=
      (1 : Matrix (Fin L₀) (Fin L₀) GaussianInt) * G_tot.transpose
    (Nat.Prime p →
      ∀ (R_p : Matrix (Fin r) (Fin r) GaussianInt) (e : ℕ),
        1 ≤ e → Nat.Coprime p (Zsqrtd.norm R_p.det).natAbs →
        ¬(∀ (i : Fin L₀) (l : Fin r), (p : GaussianInt) ^ e ∣ (A_id * R_p) i l)) ∧
    (∀ {α_p : GaussianInt} (hp : Nat.Prime p) (hp2 : p ≠ 2)
        (hnorm : Zsqrtd.norm α_p = (p : ℤ)),
      cmModAlphaRank hp hp2 hnorm A_id = r ∧
        cmModStarAlphaRank hp hp2 hnorm A_id = r) := by
  intro A_id
  rcases hright with ⟨H_tot, hGH⟩
  have hAid : A_id = G_tot.transpose := Matrix.one_mul _
  refine ⟨?_, ?_⟩
  · intro hp R_p e he hcop hall
    have hall1 : ∀ (i : Fin L₀) (l : Fin r), (p : GaussianInt) ∣ (G_tot.transpose * R_p) i l := by
      intro i l
      have hd := hall i l
      rw [hAid] at hd
      have hp1 : (p : GaussianInt) ∣ (p : GaussianInt) ^ e :=
        dvd_pow_self (p : GaussianInt) (by omega : e ≠ 0)
      exact dvd_trans hp1 hd
    have hR_dvd : ∀ (a l : Fin r), (p : GaussianInt) ∣ R_p a l := by
      intro a l
      have hprod_dvd :
          (p : GaussianInt) ∣ (H_tot.transpose * (G_tot.transpose * R_p)) a l := by
        simp only [Matrix.mul_apply]
        exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hall1 i l) _
      have hassoc :
          H_tot.transpose * (G_tot.transpose * R_p) = (G_tot * H_tot).transpose * R_p := by
        rw [← Matrix.mul_assoc, ← Matrix.transpose_mul]
      rw [hassoc] at hprod_dvd
      have hdiff_dvd :
          (p : GaussianInt) ∣ (((G_tot * H_tot - 1).transpose) * R_p) a l := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.dvd_sum fun b _ => dvd_mul_of_dvd_left (hGH b a) _
      have hm :
          (G_tot * H_tot).transpose * R_p - (G_tot * H_tot - 1).transpose * R_p = R_p := by
        rw [← Matrix.sub_mul, ← Matrix.transpose_sub, sub_sub_cancel,
          Matrix.transpose_one, Matrix.one_mul]
      rw [← hm, Matrix.sub_apply]
      exact dvd_sub hprod_dvd hdiff_dvd
    let a₀ : Fin r := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hr⟩
    have hdet_dvd : (p : GaussianInt) ∣ R_p.det := by
      rw [Matrix.det_apply]
      refine Finset.dvd_sum fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      refine dvd_mul_of_dvd_right ?_ _
      exact dvd_trans (hR_dvd (σ a₀) a₀)
        (Finset.dvd_prod_of_mem (fun a : Fin r => R_p (σ a) a) (Finset.mem_univ a₀))
    rcases hdet_dvd with ⟨w, hw⟩
    have hnorm_dvd : p ∣ (Zsqrtd.norm R_p.det).natAbs := by
      rw [hw, Zsqrtd.norm_mul, Int.natAbs_mul]
      have hp_norm : (Zsqrtd.norm (p : GaussianInt)).natAbs = p * p := by
        have h1 : Zsqrtd.norm (p : GaussianInt) = (p : ℤ) * (p : ℤ) := by
          change (p : ℤ) * (p : ℤ) - (-1) * (0 * 0) = (p : ℤ) * (p : ℤ); ring
        rw [h1, Int.natAbs_mul, Int.natAbs_natCast]
      rw [hp_norm]
      exact ⟨p * (Zsqrtd.norm w).natAbs, by ring⟩
    exact hp.not_dvd_one (Nat.dvd_gcd (dvd_refl p) hnorm_dvd |> fun hd => by
      rwa [hcop.gcd_eq_one] at hd)
  · intro α_p hp hp2 hnorm
    haveI : Fact p.Prime := ⟨hp⟩
    have hfull_for_hom :
        ∀ (θ : GaussianInt →+* ZMod p),
          θ (p : GaussianInt) = 0 →
          Module.finrank (ZMod p) (matrixRowSpanSubmodule (A_id.map θ)) = r := by
      intro θ hθp
      have hGH_mod : (G_tot.map θ) * (H_tot.map θ) = (1 : Matrix (Fin r) (Fin r) (ZMod p)) := by
        rw [← Matrix.map_mul]
        refine Matrix.ext fun i j => ?_
        rcases hGH i j with ⟨q_ij, hq_ij⟩
        have hsub : (G_tot * H_tot) i j = (1 : Matrix (Fin r) (Fin r) GaussianInt) i j +
            (p : GaussianInt) * q_ij := by
          have h1 : (G_tot * H_tot) i j - (1 : Matrix (Fin r) (Fin r) GaussianInt) i j =
              (p : GaussianInt) * q_ij := by
            simpa only [Matrix.sub_apply] using hq_ij
          linear_combination h1
        simp only [Matrix.map_apply, hsub, map_add, map_mul, hθp, zero_mul, add_zero]
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      have htop : matrixRowSpanSubmodule (A_id.map θ) = ⊤ := by
        rw [eq_top_iff]
        intro y _
        refine ⟨(H_tot.map θ).mulVec y, ?_⟩
        rw [hAid]
        have htr_map : (G_tot.transpose.map θ).transpose = G_tot.map θ := by
          refine Matrix.ext fun i j => rfl
        change (G_tot.transpose.map θ).transpose.mulVec ((H_tot.map θ).mulVec y) = y
        rw [htr_map, Matrix.mulVec_mulVec, hGH_mod, Matrix.one_mulVec]
      rw [htop, finrank_top, Module.finrank_pi]
      simp
    have hp_zero : ∀ (θ : GaussianInt →+* ZMod p), θ (p : GaussianInt) = 0 := by
      intro θ
      have hcast : (p : GaussianInt) = ((p : ℕ) : GaussianInt) := rfl
      rw [hcast, map_natCast, ZMod.natCast_self]
    exact ⟨hfull_for_hom (cmModAlphaRingHom hp hp2 hnorm) (hp_zero _),
      hfull_for_hom (cmModStarAlphaRingHom hp hp2 hnorm) (hp_zero _)⟩

/-! ## Section 3. Universal Submatrix Row-Span Monotonicity & Inert `𝔽_{p²}` Codimension Reduction -/

/-- Row-slicing a matrix over any field `𝔽` can only decrease (or preserve) its row-space dimension. -/
theorem matrixRowSpan_submatrix_finrank_le {𝔽 : Type*} [Field 𝔽] {r N L : ℕ}
    (sel : Fin r → Fin N) (A : Matrix (Fin N) (Fin L) 𝔽) :
    matrixRowSpanSubmodule (A.submatrix sel id) ≤ matrixRowSpanSubmodule A ∧
      Module.finrank 𝔽 (matrixRowSpanSubmodule (A.submatrix sel id)) ≤
        Module.finrank 𝔽 (matrixRowSpanSubmodule A) := by
  have hle : matrixRowSpanSubmodule (A.submatrix sel id) ≤ matrixRowSpanSubmodule A := by
    rw [matrixRowSpanSubmodule_eq_span_rows, matrixRowSpanSubmodule_eq_span_rows]
    apply Submodule.span_mono
    rintro v ⟨i, rfl⟩
    refine ⟨sel i, ?_⟩
    ext l
    rfl
  exact ⟨hle, Submodule.finrank_mono hle⟩

/-- Split-prime mod-`α` and mod-`ᾱ` row ranks are monotone under `partialHadamardRowSlice`. -/
theorem cmModAlphaRank_partialHadamardRowSlice_le
    {α : GaussianInt} {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hnorm : Zsqrtd.norm α = (q : ℤ))
    {r N L : ℕ} (sel : Fin r → Fin N)
    (A : Matrix (Fin N) (Fin L) GaussianInt) :
    cmModAlphaRank hq hq2 hnorm (partialHadamardRowSlice sel A) ≤
        cmModAlphaRank hq hq2 hnorm A ∧
      cmModStarAlphaRank hq hq2 hnorm (partialHadamardRowSlice sel A) ≤
        cmModStarAlphaRank hq hq2 hnorm A := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hmap_sub :
      ∀ (θ : GaussianInt →+* ZMod q),
        (partialHadamardRowSlice sel A).map θ = (A.map θ).submatrix sel id := by
    intro θ
    refine Matrix.ext fun i l => rfl
  constructor
  · unfold cmModAlphaRank cmModAlphaRowSpan
    rw [hmap_sub]
    exact (matrixRowSpan_submatrix_finrank_le sel _).2
  · unfold cmModStarAlphaRank cmModStarAlphaRowSpan
    rw [hmap_sub]
    exact (matrixRowSpan_submatrix_finrank_le sel _).2

/-- Maximal principal ideal `((p : ℤ[i]))` for an inert prime `p ≡ 3 (mod 4)`. -/
def cmInertIdeal (p : ℕ) : Ideal GaussianInt :=
  Ideal.span ({(p : GaussianInt)} : Set GaussianInt)

/-- `cmInertIdeal p` is a maximal ideal of `ℤ[i]` whenever `p` is prime with `p % 4 = 3`. -/
theorem cmInertIdeal_isMaximal {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3) :
    (cmInertIdeal p).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (gaussianInt_inert_prime_irreducible hp hp3)

/-- Basis-invariant inert mod-`p` row-space dimension over `𝔽_{p²} = ℤ[i] / (p)` for `p % 4 = 3`. -/
def cmInertModPRank {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3)
    {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt) : ℕ :=
  letI : (cmInertIdeal p).IsMaximal := cmInertIdeal_isMaximal hp hp3
  letI : Field (GaussianInt ⧸ cmInertIdeal p) := Ideal.Quotient.field (cmInertIdeal p)
  Module.finrank (GaussianInt ⧸ cmInertIdeal p)
    (matrixRowSpanSubmodule (M.map (Ideal.Quotient.mk (cmInertIdeal p))))

private lemma gaussianIntGramDetNat_leftMul_local {r L : ℕ}
    (C : Matrix (Fin r) (Fin r) GaussianInt)
    (M : Matrix (Fin r) (Fin L) GaussianInt) :
    gaussianIntGramDetNat (C * M) =
      (Zsqrtd.norm C.det).natAbs * gaussianIntGramDetNat M := by
  unfold gaussianIntGramDetNat
  have h1 : (C * M) * (C * M).conjTranspose = C * (M * M.conjTranspose) * C.conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  have hcomm :
      C.det * (M * M.conjTranspose).det * star C.det =
        (C.det * star C.det) * (M * M.conjTranspose).det := by ring
  rw [hcomm, gaussianInt_mul_star_eq_intCast_norm]
  have hre_mul :
      (((Zsqrtd.norm C.det : ℤ) : GaussianInt) * (M * M.conjTranspose).det).re =
        (Zsqrtd.norm C.det) * (M * M.conjTranspose).det.re := by
    rcases (M * M.conjTranspose).det with ⟨x, y⟩
    simp
  rw [hre_mul, Int.natAbs_mul]

/-- **Inert Prime `𝔽_{p²}` Subspace Codimension Monotonicity & `p^(2(r - ρ_p))` Gram Divisibility**:
For every inert prime `p ≡ 3 (mod 4)` (`Nat.Prime p`, `p % 4 = 3`):
1. `cmInertModPRank hp hp3 M ≤ r` and
   `cmInertModPRank hp hp3 (partialHadamardRowSlice sel M) ≤ cmInertModPRank hp hp3 M`;
2. For every nonsingular `M : Matrix (Fin r) (Fin L) GaussianInt`,
   `p ^ (2 * (r - cmInertModPRank hp hp3 M)) ∣ gaussianIntGramDetNat M` and
   `((r - cmInertModPRank hp hp3 M : ℕ) : ℝ) * Real.log (p : ℝ) ≤ -euclideanArakelovDegree M`. -/
theorem cmInertModPRank_monotone_and_reduction_divisibility
    {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3) :
    (∀ {r N L : ℕ} (sel : Fin r → Fin N) (A : Matrix (Fin N) (Fin L) GaussianInt),
      cmInertModPRank hp hp3 A ≤ N ∧
        cmInertModPRank hp hp3 (partialHadamardRowSlice sel A) ≤ cmInertModPRank hp hp3 A) ∧
    (∀ {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt),
      0 < ((((M.map GaussianInt.toComplex) *
        (M.map GaussianInt.toComplex).conjTranspose).det).re) →
      p ^ (2 * (r - cmInertModPRank hp hp3 M)) ∣ gaussianIntGramDetNat M ∧
        ((r - cmInertModPRank hp hp3 M : ℕ) : ℝ) * Real.log (p : ℝ) ≤
          -euclideanArakelovDegree M) := by
  letI : (cmInertIdeal p).IsMaximal := cmInertIdeal_isMaximal hp hp3
  letI : Field (GaussianInt ⧸ cmInertIdeal p) := Ideal.Quotient.field (cmInertIdeal p)
  let π_hom : GaussianInt →+* (GaussianInt ⧸ cmInertIdeal p) :=
    Ideal.Quotient.mk (cmInertIdeal p)
  refine ⟨?_, ?_⟩
  · intro r N L sel A
    have hleN : cmInertModPRank hp hp3 A ≤ N :=
      (exists_field_kernelFirst_invertible_rowMatrix (A.map π_hom)).1
    have hmap_sub : (partialHadamardRowSlice sel A).map π_hom = (A.map π_hom).submatrix sel id := by
      refine Matrix.ext fun i l => rfl
    have hmono : cmInertModPRank hp hp3 (partialHadamardRowSlice sel A) ≤
        cmInertModPRank hp hp3 A := by
      unfold cmInertModPRank
      change Module.finrank _ (matrixRowSpanSubmodule ((partialHadamardRowSlice sel A).map π_hom)) ≤
        Module.finrank _ (matrixRowSpanSubmodule (A.map π_hom))
      rw [hmap_sub]
      exact (matrixRowSpan_submatrix_finrank_le sel _).2
    exact ⟨hleN, hmono⟩
  · intro r L M hpos
    let ρ := cmInertModPRank hp hp3 M
    rcases exists_field_kernelFirst_invertible_rowMatrix (M.map π_hom) with
      ⟨hρ_le_r, _, U_bar, hU_det_ne, hU_ann⟩
    let U : Matrix (Fin r) (Fin r) GaussianInt := Matrix.of fun i j => Quotient.out (U_bar i j)
    have hU_map : U.map π_hom = U_bar := by
      refine Matrix.ext fun i j => Quotient.out_eq (U_bar i j)
    have hπ_Udet : π_hom U.det ≠ 0 := by
      rw [RingHom.map_det]
      change (U.map π_hom).det ≠ 0
      rw [hU_map]
      exact hU_det_ne
    have hp_not_dvd_Udet : ¬((p : GaussianInt) ∣ U.det) := by
      intro hdvd
      apply hπ_Udet
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    have hprime_G : Prime (p : GaussianInt) :=
      irreducible_iff_prime.mp (gaussianInt_inert_prime_irreducible hp hp3)
    have hU_cop : Nat.Coprime p (Zsqrtd.norm U.det).natAbs := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd_nat
      have hnn := gaussianInt_norm_nonneg U.det
      have hdvd_Z : (p : ℤ) ∣ Zsqrtd.norm U.det := by
        have hc : (((Zsqrtd.norm U.det).natAbs : ℕ) : ℤ) = Zsqrtd.norm U.det :=
          Int.natAbs_of_nonneg hnn
        rw [← hc]
        exact_mod_cast hdvd_nat
      rcases hdvd_Z with ⟨m, hm⟩
      have hdvd_G : (p : GaussianInt) ∣ U.det * star U.det := by
        rw [gaussianInt_mul_star_eq_intCast_norm, hm]
        exact ⟨(m : GaussianInt), by push_cast; rfl⟩
      rcases hprime_G.dvd_or_dvd hdvd_G with h1 | h2
      · exact hp_not_dvd_Udet h1
      · apply hp_not_dvd_Udet
        rcases h2 with ⟨w, hw⟩
        refine ⟨star w, ?_⟩
        have hst := congrArg star hw
        have hp_star : star (p : GaussianInt) = (p : GaussianInt) := by ext <;> simp
        simpa [star_mul', star_star, hp_star] using hst
    have hann_G : ∀ (i : Fin r), i.1 < r - ρ → ∀ l : Fin L, (p : GaussianInt) ∣ (U * M) i l := by
      intro i hi l
      have h0 : ((U * M).map π_hom) i l = 0 := by
        rw [Matrix.map_mul, hU_map]
        exact hU_ann i hi l
      simp only [Matrix.map_apply] at h0
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    let M' : Matrix (Fin r) (Fin L) GaussianInt :=
      Matrix.of fun i l =>
        if hi : i.1 < r - ρ then (hann_G i hi l).choose else (U * M) i l
    let D_p : Matrix (Fin r) (Fin r) GaussianInt :=
      Matrix.diagonal fun i : Fin r => if i.1 < r - ρ then (p : GaussianInt) else 1
    have hfac : U * M = D_p * M' := by
      refine Matrix.ext fun i l => ?_
      simp only [D_p, M', Matrix.diagonal_mul, Matrix.of_apply]
      by_cases hi : i.1 < r - ρ
      · rw [if_pos hi, dif_pos hi]
        exact (hann_G i hi l).choose_spec
      · rw [if_neg hi, dif_neg hi, one_mul]
    have hD_det_norm : (Zsqrtd.norm D_p.det).natAbs = p ^ (2 * (r - ρ)) := by
      dsimp [D_p]
      rw [Matrix.det_diagonal]
      have hfilter :
          (∏ i : Fin r, (if i.1 < r - ρ then (p : GaussianInt) else 1)) =
            (p : GaussianInt) ^ ((Finset.univ.filter fun i : Fin r => i.1 < r - ρ).card) := by
        rw [← Finset.prod_filter]
        simp [Finset.prod_const]
      have hcard : (Finset.univ.filter fun i : Fin r => i.1 < r - ρ).card = r - ρ := by
        let e : Fin (r - ρ) ≃ {i : Fin r // i.1 < r - ρ} :=
          { toFun := fun j => ⟨⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le r ρ)⟩, j.2⟩
            invFun := fun i => ⟨i.1.1, i.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have h1 := Fintype.card_congr e
        rw [Fintype.card_fin, Fintype.card_subtype] at h1
        exact h1.symm
      rw [hfilter, hcard]
      have hpow : ∀ d : ℕ, (Zsqrtd.norm ((p : GaussianInt) ^ d)).natAbs = p ^ (2 * d) := by
        intro d
        induction d with
        | zero => simp [Zsqrtd.norm]
        | succ d ih =>
            rw [pow_succ, Zsqrtd.norm_mul, Int.natAbs_mul, ih]
            have hp2 : (Zsqrtd.norm (p : GaussianInt)).natAbs = p ^ 2 := by
              have h1 : Zsqrtd.norm (p : GaussianInt) = (p : ℤ) * (p : ℤ) := by
                change (p : ℤ) * (p : ℤ) - (-1) * (0 * 0) = (p : ℤ) * (p : ℤ); ring
              rw [h1, Int.natAbs_mul, Int.natAbs_natCast, sq]
            rw [hp2]
            have hexp : 2 * d + 2 = 2 * (d + 1) := by ring
            rw [← pow_add, hexp]
      exact hpow (r - ρ)
    have hgram_eq := congrArg gaussianIntGramDetNat hfac
    rw [gaussianIntGramDetNat_leftMul_local U M,
      gaussianIntGramDetNat_leftMul_local D_p M', hD_det_norm] at hgram_eq
    have hdvd_prod : p ^ (2 * (r - ρ)) ∣ (Zsqrtd.norm U.det).natAbs * gaussianIntGramDetNat M :=
      ⟨gaussianIntGramDetNat M', hgram_eq⟩
    have hdvd_gram : p ^ (2 * (r - ρ)) ∣ gaussianIntGramDetNat M :=
      (hU_cop.pow_left _).dvd_of_dvd_mul_left hdvd_prod
    have hgram_pos : 0 < gaussianIntGramDetNat M :=
      (gaussianIntGramDetNat_cast_eq_re M).2.mpr hpos
    have hle_nat : p ^ (2 * (r - ρ)) ≤ gaussianIntGramDetNat M :=
      Nat.le_of_dvd hgram_pos hdvd_gram
    have hp_pos_R : (0 : ℝ) < ((p ^ (2 * (r - ρ)) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.pow_pos hp.pos : 0 < p ^ (2 * (r - ρ)))
    have hle_R : ((p ^ (2 * (r - ρ)) : ℕ) : ℝ) ≤ (gaussianIntGramDetNat M : ℝ) := by
      exact_mod_cast hle_nat
    have hlog := Real.log_le_log hp_pos_R hle_R
    rw [Nat.cast_pow, Real.log_pow, (gaussianIntGramDetNat_cast_eq_re M).1] at hlog
    have hdeg : ((r - ρ : ℕ) : ℝ) * Real.log (p : ℝ) ≤ -euclideanArakelovDegree M := by
      unfold euclideanArakelovDegree
      have hcast2 : ((2 * (r - ρ) : ℕ) : ℝ) = 2 * ((r - ρ : ℕ) : ℝ) := by push_cast; ring
      rw [hcast2] at hlog
      linarith
    exact ⟨hdvd_gram, hdeg⟩

/-! ## Section 4. Worked `6 → 6 → 4` Paley-`C₆` Fractional-Slope Benchmark & Filter-Free Codimension Pool GRH Reducers -/

private def paleyK63 : Matrix (Fin 6) (Fin 3) (ZMod 5) :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![2, 4, 2], ![1, 3, 3], ![2, 2, 4]]

private def paleyB36 : Matrix (Fin 3) (Fin 6) (ZMod 5) :=
  ![![0, 1, 1, 1, 1, 1], ![1, 0, 1, 4, 4, 1], ![1, 1, 0, 1, 4, 4]]

private lemma paleyConference5_zmod5_entry_eq (i j : Fin 6) :
    ((paleyConferenceMatrix (by decide : Nat.Prime 5)).transpose.map
      (Int.castRingHom (ZMod 5))) i j =
    (paleyK63 * paleyB36) i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- **Worked `6 → 6 → 4` Paley-`C₆` + Fourier Unit-Seed Fractional-Slope Codimension Benchmark**:
Starting from the `6 × 6` pure unit-seed pool `M_pool = 1_6` (`H_seed = 1`, `log H_seed = 0`) and
composing Step 1 `g₁ = paleyConferenceGaussian hp5` (`Λ₁ = 5`, breaking mod-`5` right-invertibility
via `C₆² ≡ 0 mod 5`) with Step 2 `g₂ = gaussianBlockDiag G₃₄ G₁₂` (`4 × 6`, `Λ₂ = 4`):
1. `IsLoewnerSpectralBounded (g₂ * g₁) 20`;
2. `(Q_pool.trace).re = 70`, `((Q_pool * Q_pool).trace).re = 1300`, and
   `((4 - 1 : ℕ) : ℝ) * 1300 < 70 ^ 2` (Paley–Zygmund extracts `r = 4` nonsingular unit-seed rows);
3. **Zero individual rows of `A_pool` are divisible by `5`**: `∀ i : Fin 6, ¬((5 : ℤ[i]) ∣ A_pool i 1)`
   (so row-uniform `e_pool 5 = 0`);
4. **Pool-wide mod-`(α₅, ᾱ₅)` rank ceiling `≤ 3 < 4`** (`α₅ = 2 + i`, `N(α₅) = 5`):
   `cmModAlphaRank A_pool ≤ 3` and `cmModStarAlphaRank A_pool ≤ 3`, so **for EVERY `4`-row selection
   `sel : Fin 4 → Fin 6` with positive Gram determinant — and in particular for the `4`-row unit-seed
   slice extracted by Paley–Zygmund — `25 ∣ gaussianIntGramDetNat (partialHadamardRowSlice sel A_pool)`**
   (achieving fractional per-row `5`-adic slope `1 / 4 ∈ (0, 1)` from pure unit seeds!). -/
theorem concrete_paleyC6_fourier_codimPool_unitSeed_benchmark :
    let hp5 : Nat.Prime 5 := by decide
    let hp5_ne2 : (5 : ℕ) ≠ 2 := by decide
    let α₅ : GaussianInt := ⟨2, 1⟩
    let hnorm5 : Zsqrtd.norm α₅ = (5 : ℤ) := by decide
    let G₃₄ : Matrix (Fin 3) (Fin 4) GaussianInt :=
      partialHadamardRowSlice Fin.castSucc cmLemniscateFourier4
    let G₁₂ : Matrix (Fin 1) (Fin 2) GaussianInt :=
      partialHadamardRowSlice (Fin.castLE (by decide : 1 ≤ 2)) cmHadamard2
    let g₁ : Matrix (Fin 6) (Fin 6) GaussianInt := paleyConferenceGaussian hp5
    let g₂ : Matrix (Fin 4) (Fin 6) GaussianInt := gaussianBlockDiag G₃₄ G₁₂
    let M_pool : Matrix (Fin 6) (Fin 6) GaussianInt := 1
    let A_pool : Matrix (Fin 6) (Fin 4) GaussianInt := M_pool * g₁.transpose * g₂.transpose
    let Q_pool : Matrix (Fin 6) (Fin 6) ℂ :=
      (A_pool.map GaussianInt.toComplex) * (A_pool.map GaussianInt.toComplex).conjTranspose
    IsLoewnerSpectralBounded (g₂ * g₁) 20 ∧
    ((Q_pool.trace).re = 70 ∧
      ((Q_pool * Q_pool).trace).re = 1300 ∧
      ((4 - 1 : ℕ) : ℝ) * ((Q_pool * Q_pool).trace).re < ((Q_pool.trace).re) ^ 2) ∧
    (∀ i : Fin 6, ¬((5 : GaussianInt) ∣ A_pool i 1)) ∧
    (cmModAlphaRank hp5 hp5_ne2 hnorm5 A_pool ≤ 3 ∧
      cmModStarAlphaRank hp5 hp5_ne2 hnorm5 A_pool ≤ 3) ∧
    (∀ (sel : Fin 4 → Fin 6),
      0 < (((((partialHadamardRowSlice sel A_pool).map GaussianInt.toComplex) *
        ((partialHadamardRowSlice sel A_pool).map
          GaussianInt.toComplex).conjTranspose).det).re) →
        25 ∣ gaussianIntGramDetNat (partialHadamardRowSlice sel A_pool)) ∧
    (∃ sel : Fin 4 → Fin 6,
      Function.Injective sel ∧
      0 < (((((partialHadamardRowSlice sel A_pool).map GaussianInt.toComplex) *
        ((partialHadamardRowSlice sel A_pool).map
          GaussianInt.toComplex).conjTranspose).det).re) ∧
      25 ∣ gaussianIntGramDetNat (partialHadamardRowSlice sel A_pool)) := by
  intro hp5 hp5_ne2 α₅ hnorm5 G₃₄ G₁₂ g₁ g₂ M_pool A_pool Q_pool
  haveI : Fact (Nat.Prime 5) := ⟨hp5⟩
  have hg₁_spec : IsLoewnerSpectralBounded g₁ 5 :=
    (paleyConferenceMatrix_symmetric_orthogonal_and_modQ_nilpotent hp5 (by decide : 5 % 4 = 1)).2.2.2.2.1
  have hG₃₄_orth : G₃₄ * G₃₄.conjTranspose =
      ((4 : ℕ) : GaussianInt) • (1 : Matrix (Fin 3) (Fin 3) GaussianInt) := by
    dsimp only [G₃₄, partialHadamardRowSlice, cmLemniscateFourier4]; decide
  have hG₁₂_orth : G₁₂ * G₁₂.conjTranspose =
      ((2 : ℕ) : GaussianInt) • (1 : Matrix (Fin 1) (Fin 1) GaussianInt) := by
    dsimp only [G₁₂, partialHadamardRowSlice, cmHadamard2]; decide
  have hG₃₄_spec : IsLoewnerSpectralBounded G₃₄ 4 := by
    simpa using loewnerSpectralBounded_of_partialHadamard_rowOrthogonal G₃₄
      (by decide : 1 ≤ 4) hG₃₄_orth
  have hG₁₂_spec : IsLoewnerSpectralBounded G₁₂ 2 := by
    simpa using loewnerSpectralBounded_of_partialHadamard_rowOrthogonal G₁₂
      (by decide : 1 ≤ 2) hG₁₂_orth
  have hg₂_spec : IsLoewnerSpectralBounded g₂ 4 := by
    have hb := loewnerSpectralBounded_floorGroup_blockDiag_kroneckerId_and_comp.1
      hG₃₄_spec hG₁₂_spec
    have hmax : max (4 : ℝ) 2 = 4 := max_eq_left (by norm_num)
    rwa [hmax] at hb
  have hcomp_spec : IsLoewnerSpectralBounded (g₂ * g₁) 20 := by
    have hc := loewnerSpectralBounded_floorGroup_blockDiag_kroneckerId_and_comp.2.2.2
      hg₂_spec hg₁_spec
    have hmul : (4 : ℝ) * 5 = 20 := by norm_num
    rwa [hmul] at hc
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
      ∀ (X : Matrix (Fin 6) (Fin 6) GaussianInt),
        (X.map GaussianInt.toComplex).trace = GaussianInt.toComplex X.trace := by
    intro X
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.map_apply, map_sum]
  have htr1_gauss : (A_pool * A_pool.conjTranspose).trace = (70 : GaussianInt) := by
    dsimp only [A_pool, M_pool, g₁, g₂, G₃₄, G₁₂, paleyConferenceGaussian,
      gaussianBlockDiag, partialHadamardRowSlice, cmLemniscateFourier4, cmHadamard2]
    decide
  have htr2_gauss :
      ((A_pool * A_pool.conjTranspose) * (A_pool * A_pool.conjTranspose)).trace =
        (1300 : GaussianInt) := by
    dsimp only [A_pool, M_pool, g₁, g₂, G₃₄, G₁₂, paleyConferenceGaussian,
      gaussianBlockDiag, partialHadamardRowSlice, cmLemniscateFourier4, cmHadamard2]
    decide
  have htr1 : (Q_pool.trace).re = 70 := by
    rw [hmap_Q, htrace_map, htr1_gauss, map_ofNat]; norm_num
  have htr2 : ((Q_pool * Q_pool).trace).re = 1300 := by
    have hQQ : Q_pool * Q_pool =
        (((A_pool * A_pool.conjTranspose) *
          (A_pool * A_pool.conjTranspose)).map GaussianInt.toComplex) := by
      rw [hmap_Q, ← Matrix.map_mul]
    rw [hQQ, htrace_map, htr2_gauss, map_ofNat]; norm_num
  have hstrict :
      ((4 - 1 : ℕ) : ℝ) * ((Q_pool * Q_pool).trace).re < ((Q_pool.trace).re) ^ 2 := by
    rw [htr1, htr2]; norm_num
  have hnot25 : ∀ i : Fin 6, ¬((25 : ℤ) ∣ Zsqrtd.norm (A_pool i 1)) := by
    dsimp only [A_pool, M_pool, g₁, g₂, G₃₄, G₁₂, paleyConferenceGaussian, hp5,
      gaussianBlockDiag, partialHadamardRowSlice, cmLemniscateFourier4, cmHadamard2]
    decide
  have hno_row_dvd : ∀ i : Fin 6, ¬((5 : GaussianInt) ∣ A_pool i 1) := by
    intro i hdvd
    rcases hdvd with ⟨w, hw⟩
    have hnorm_eq := congrArg Zsqrtd.norm hw
    rw [Zsqrtd.norm_mul] at hnorm_eq
    have hp5_norm : Zsqrtd.norm (5 : GaussianInt) = 25 := by decide
    rw [hp5_norm] at hnorm_eq
    exact hnot25 i ⟨Zsqrtd.norm w, hnorm_eq⟩
  -- Rank <= 3 over ZMod 5 for BOTH φ_{α₅} and ψ_{ᾱ₅} via rank-3 factorization of C₆ mod 5!
  let K₆₃ : Matrix (Fin 6) (Fin 3) (ZMod 5) := paleyK63
  let B₃₆ : Matrix (Fin 3) (Fin 6) (ZMod 5) := paleyB36
  have hC6_fac :
      ((paleyConferenceMatrix hp5).transpose.map (Int.castRingHom (ZMod 5))) = K₆₃ * B₃₆ := by
    have h1 : paleyConferenceMatrix hp5 = paleyConferenceMatrix (by decide : Nat.Prime 5) :=
      congrArg paleyConferenceMatrix (Subsingleton.elim _ _)
    rw [h1]
    refine Matrix.ext fun i j => paleyConference5_zmod5_entry_eq i j
  have hrank_le3 :
      ∀ (θ : GaussianInt →+* ZMod 5),
        Module.finrank (ZMod 5) (matrixRowSpanSubmodule (A_pool.map θ)) ≤ 3 := by
    intro θ
    have hg1_map :
        g₁.transpose.map θ =
          ((paleyConferenceMatrix hp5).transpose.map (Int.castRingHom (ZMod 5))) := by
      refine Matrix.ext fun i j => ?_
      simp only [g₁, paleyConferenceGaussian, Matrix.transpose_apply, Matrix.map_apply]
      change θ (((paleyConferenceMatrix hp5 j i : ℤ) : GaussianInt)) =
        ((paleyConferenceMatrix hp5 j i : ℤ) : ZMod 5)
      rw [map_intCast]
    have hA_fac : A_pool.map θ = K₆₃ * (B₃₆ * (g₂.transpose.map θ)) := by
      have hA_eq : A_pool = g₁.transpose * g₂.transpose := by
        dsimp [A_pool, M_pool]; rw [Matrix.one_mul]
      rw [hA_eq, Matrix.map_mul, hg1_map, hC6_fac, Matrix.mul_assoc]
    let B_out : Matrix (Fin 3) (Fin 4) (ZMod 5) := B₃₆ * (g₂.transpose.map θ)
    have hspan_le : matrixRowSpanSubmodule (A_pool.map θ) ≤ matrixRowSpanSubmodule B_out := by
      rw [matrixRowSpanSubmodule_eq_span_rows, Submodule.span_le]
      rintro v ⟨i, rfl⟩
      rw [matrixRowSpanSubmodule_eq_span_rows]
      have hv_eq : (A_pool.map θ) i = ∑ a : Fin 3, K₆₃ i a • B_out a := by
        ext l
        have h1 := congrFun (congrFun hA_fac i) l
        simpa [B_out, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
      dsimp only
      rw [hv_eq]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    exact (Submodule.finrank_mono hspan_le).trans
      (exists_field_kernelFirst_invertible_rowMatrix B_out).1
  have hα_le3 : cmModAlphaRank hp5 hp5_ne2 hnorm5 A_pool ≤ 3 :=
    hrank_le3 (cmModAlphaRingHom hp5 hp5_ne2 hnorm5)
  have hαbar_le3 : cmModStarAlphaRank hp5 hp5_ne2 hnorm5 A_pool ≤ 3 :=
    hrank_le3 (cmModStarAlphaRingHom hp5 hp5_ne2 hnorm5)
  have hall_sel_dvd :
      ∀ (sel : Fin 4 → Fin 6),
        0 < (((((partialHadamardRowSlice sel A_pool).map GaussianInt.toComplex) *
          ((partialHadamardRowSlice sel A_pool).map
            GaussianInt.toComplex).conjTranspose).det).re) →
          25 ∣ gaussianIntGramDetNat (partialHadamardRowSlice sel A_pool) := by
    intro sel hpos_sel
    let A_sel := partialHadamardRowSlice sel A_pool
    rcases cmModAlphaRank_partialHadamardRowSlice_le hp5 hp5_ne2 hnorm5 sel A_pool with
      ⟨h1_mono, h2_mono⟩
    have hρ1 : cmModAlphaRank hp5 hp5_ne2 hnorm5 A_sel ≤ 3 := h1_mono.trans hα_le3
    have hρ2 : cmModStarAlphaRank hp5 hp5_ne2 hnorm5 A_sel ≤ 3 := h2_mono.trans hαbar_le3
    have hdvd_pow :=
      (splitPrime_conjugatePair_reduction_doubling hp5 hp5_ne2 hnorm5 A_sel hpos_sel).1.1
    have hexp_ge : 2 ≤ (4 - cmModAlphaRank hp5 hp5_ne2 hnorm5 A_sel) +
        (4 - cmModStarAlphaRank hp5 hp5_ne2 hnorm5 A_sel) := by omega
    have h25_dvd : 25 ∣ 5 ^ ((4 - cmModAlphaRank hp5 hp5_ne2 hnorm5 A_sel) +
        (4 - cmModStarAlphaRank hp5 hp5_ne2 hnorm5 A_sel)) := by
      have h25 : (25 : ℕ) = 5 ^ 2 := by decide
      rw [h25]
      exact Nat.pow_dvd_pow 5 hexp_ge
    exact dvd_trans h25_dvd hdvd_pow
  rcases (hermitianGram_trace_sq_and_paleyZygmund_rowSlice_extraction
    (A_pool.map GaussianInt.toComplex)).2.2 (by decide : 1 ≤ 4) hstrict with
    ⟨sel, hsel_inj, hpos_sub⟩
  have hsub_eq :
      (partialHadamardRowSlice sel A_pool).map GaussianInt.toComplex =
        (A_pool.map GaussianInt.toComplex).submatrix sel id := by
    refine Matrix.ext fun i l => rfl
  have hpos_sel :
      0 < (((((partialHadamardRowSlice sel A_pool).map GaussianInt.toComplex) *
        ((partialHadamardRowSlice sel A_pool).map
          GaussianInt.toComplex).conjTranspose).det).re) := by
    rwa [hsub_eq]
  exact ⟨hcomp_spec, ⟨htr1, htr2, hstrict⟩, hno_row_dvd, ⟨hα_le3, hαbar_le3⟩,
    hall_sel_dvd, ⟨sel, hsel_inj, hpos_sel, hall_sel_dvd sel hpos_sel⟩⟩

/-- **Filter-Free Fractional-Slope Short-Seed Codimension Pool Shtuka Witness on `(W, u)`**:
Eliminates `L_p`, `R_p`, integer row-uniform `e_pool`, and `∀ sel` quantifiers:
- Propagates a short-seed pool `M_pool : Matrix (Fin N_pool) (Fin (L 0)) GaussianInt`
  (`‖row i‖₂ ≤ H_seed`) through `W.q ^ u` Loewner-bounded steps `g t`;
- Uses Paley–Zygmund second-moment dispersion `((r_rank - 1) : ℝ) * Tr(Q_pool²) < (Tr Q_pool)²`
  to extract `r_rank` nonsingular short-seed rows;
- Measures fractional rational per-row prime-shell valuation directly via pool-wide split-CM
  subspace codimension `((r_rank - ρ_{α_p}(A_pool)) + (r_rank - ρ_{ᾱ_p}(A_pool))) / (2 * r_rank)`
  across all `p ∈ W.primes` and at the CM base prime `W.q`. -/
structure CMPaleyZygmundCodimPoolChainWitness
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
  α_shell : ℕ → GaussianInt
  α_shell_norm : ∀ p ∈ W.primes, Zsqrtd.norm (α_shell p) = (p : ℤ)
  slopeDeficit : ℝ
  spectralExcess : ℝ
  codim_slope_lower :
    let A_pool := rawShtukaChainEval M_pool g
    ((W.q ^ u : ℕ) : ℝ) * (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) -
        slopeDeficit ≤
      ∑ p ∈ W.primes.attach,
        let hp : Nat.Prime p.1 := (W.primes_split_gt p.1 p.2).1
        let hp2 : p.1 ≠ 2 := by have := (W.primes_split_gt p.1 p.2).2.1; omega
        let hn : Zsqrtd.norm (α_shell p.1) = (p.1 : ℤ) := α_shell_norm p.1 p.2
        ((((r_rank - cmModAlphaRank hp hp2 hn A_pool) +
          (r_rank - cmModStarAlphaRank hp hp2 hn A_pool) : ℕ) : ℝ) /
            (2 * (r_rank : ℝ))) * Real.log (p.1 : ℝ)
  net_spectral_budget :
    let hq2 : W.q ≠ 2 := by have := W.q_mod_four; omega
    let A_pool := rawShtukaChainEval M_pool g
    (∑ t : Fin (W.q ^ u), (1 / 2 : ℝ) * Real.log (Λ_max t)) -
      ((((r_rank - cmModAlphaRank W.q_prime hq2 W.cmEndo_norm A_pool) +
        (r_rank - cmModStarAlphaRank W.q_prime hq2 W.cmEndo_norm A_pool) : ℕ) : ℝ) /
          (r_rank : ℝ)) * (Real.log (W.q : ℝ) / 2) ≤
      ((W.q ^ u : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2) + spectralExcess

/-- Net one-time short-seed + codimension slope deficit + spectral excess. -/
def CMPaleyZygmundCodimPoolChainWitness.netLoss
    {W : ScaleCalibratedCMShtukaWindow} {u : ℕ}
    (P : CMPaleyZygmundCodimPoolChainWitness W u) : ℝ :=
  Real.log P.H_seed + P.slopeDeficit + P.spectralExcess

/-- **Fractional-Slope Short-Seed Codimension Pool Margin Inequality**:
Every `P : CMPaleyZygmundCodimPoolChainWitness W u` forces
`((W.q ^ u : ℕ) : ℝ) * W.margin ≤ P.netLoss`. -/
theorem cmPaleyZygmundCodimPoolChain_margin_bound
    {W : ScaleCalibratedCMShtukaWindow} {u : ℕ}
    (P : CMPaleyZygmundCodimPoolChainWitness W u) :
    ((W.q ^ u : ℕ) : ℝ) * W.margin ≤ P.netLoss := by
  classical
  let A_pool := rawShtukaChainEval P.M_pool P.g
  have hpz := P.paley_zygmund_trace_lt
  dsimp only at hpz
  rcases (hermitianGram_trace_sq_and_paleyZygmund_rowSlice_extraction
    (A_pool.map GaussianInt.toComplex)).2.2 P.r_rank_pos hpz with
    ⟨sel, _, hpos_sub⟩
  let M₀ := partialHadamardRowSlice sel P.M_pool
  let A_sel := rawShtukaChainEval M₀ P.g
  have hAsel_eq : A_sel = partialHadamardRowSlice sel A_pool :=
    rawShtukaChainEval_partialHadamardRowSlice sel P.M_pool P.g
  have hmap_sub :
      A_sel.map GaussianInt.toComplex = (A_pool.map GaussianInt.toComplex).submatrix sel id := by
    rw [hAsel_eq]
    refine Matrix.ext fun i l => rfl
  have hpos_sel :
      0 < ((((A_sel.map GaussianInt.toComplex) *
        (A_sel.map GaussianInt.toComplex).conjTranspose).det).re) := by
    rwa [hmap_sub]
  have hH_pos : 0 < P.H_seed := lt_of_lt_of_le zero_lt_one P.H_seed_ge_one
  have hseed_rows :
      ∀ i : Fin P.r_rank,
        (∑ j : Fin (P.L 0), ‖GaussianInt.toComplex (M₀ i j)‖ ^ 2) ≤ P.H_seed ^ 2 := by
    intro i
    simpa [M₀, partialHadamardRowSlice] using P.pool_row_l2_le (sel i)
  have harch_upper :
      -euclideanArakelovDegree A_sel ≤
        (P.r_rank : ℝ) * Real.log P.H_seed +
          ∑ t : Fin (W.q ^ u), ((P.r_rank : ℝ) / 2) * Real.log (P.Λ_max t) :=
    (rawShtukaChainEval_loewnerSpectral_and_localToGlobal_modAlpha_bound P.r_rank_pos M₀ P.g
      P.Λ_max P.spectral_le hpos_sel).1.2.2 hH_pos hseed_rows
  have hq2 : W.q ≠ 2 := by have := W.q_mod_four; omega
  have hq_not_S : W.q ∉ W.primes := fun hmem =>
    Nat.lt_irrefl W.q (W.primes_split_gt W.q hmem).2.2
  let S_all : Finset ℕ := insert W.q W.primes
  let α_all : ℕ → GaussianInt := fun p => if p = W.q then W.cmEndo else P.α_shell p
  have hsplit_all :
      ∀ p ∈ S_all, ∃ (_ : Nat.Prime p) (_ : p ≠ 2), Zsqrtd.norm (α_all p) = (p : ℤ) := by
    intro p hp_mem
    rcases Finset.mem_insert.mp hp_mem with rfl | hpW
    · refine ⟨W.q_prime, hq2, ?_⟩
      simp [α_all, W.cmEndo_norm]
    · have hp_ne_q : p ≠ W.q := fun heq => hq_not_S (heq ▸ hpW)
      refine ⟨(W.primes_split_gt p hpW).1, ?_, ?_⟩
      · have := (W.primes_split_gt p hpW).2.1; omega
      · simp [α_all, hp_ne_q, P.α_shell_norm p hpW]
  let E_all : ℕ → ℕ := fun p =>
    if hp_mem : p ∈ S_all then
      let hp := (hsplit_all p hp_mem).choose
      let hp2 := (hsplit_all p hp_mem).choose_spec.choose
      let hn := (hsplit_all p hp_mem).choose_spec.choose_spec
      (P.r_rank - cmModAlphaRank hp hp2 hn A_sel) +
        (P.r_rank - cmModStarAlphaRank hp hp2 hn A_sel)
    else 0
  have hadelic :=
    (adelic_multiPrime_modAlpha_and_inert_reduction_bound A_sel hpos_sel
      S_all ∅ (Finset.disjoint_empty_right _) α_all hsplit_all
      (fun _ => ∅) (fun _ h => by simp at h)
      (fun _ h => by simp at h) E_all
      (fun p hp_mem => by simp [E_all, hp_mem])).2
  simp only [Finset.sum_empty, add_zero] at hadelic
  have hsum_insert :
      (∑ p ∈ S_all, (E_all p : ℝ) * Real.log (p : ℝ)) =
        (E_all W.q : ℝ) * Real.log (W.q : ℝ) +
          ∑ p ∈ W.primes, (E_all p : ℝ) * Real.log (p : ℝ) :=
    Finset.sum_insert hq_not_S
  rw [hsum_insert] at hadelic
  -- Proof-irrelevant invariance of `cmModAlphaRank` & `cmModStarAlphaRank` under identical `α`
  have hrank_congr :
      ∀ {p : ℕ} {α₁ α₂ : GaussianInt} (hα : α₁ = α₂)
        (hp₁ : Nat.Prime p) (hp₂₁ : p ≠ 2) (hn₁ : Zsqrtd.norm α₁ = (p : ℤ))
        (hp₂ : Nat.Prime p) (hp₂₂ : p ≠ 2) (hn₂ : Zsqrtd.norm α₂ = (p : ℤ))
        {m n : ℕ} (B : Matrix (Fin m) (Fin n) GaussianInt),
        cmModAlphaRank hp₁ hp₂₁ hn₁ B = cmModAlphaRank hp₂ hp₂₂ hn₂ B ∧
          cmModStarAlphaRank hp₁ hp₂₁ hn₁ B = cmModStarAlphaRank hp₂ hp₂₂ hn₂ B := by
    intro p α₁ α₂ hα hp₁ hp₂₁ hn₁ hp₂ hp₂₂ hn₂ m n B
    subst hα
    have h1 : hp₁ = hp₂ := Subsingleton.elim _ _
    have h2 : hp₂₁ = hp₂₂ := Subsingleton.elim _ _
    have h3 : hn₁ = hn₂ := Subsingleton.elim _ _
    subst h1; subst h2; subst h3
    exact ⟨rfl, rfl⟩
  have hEq_ge :
      (((P.r_rank - cmModAlphaRank W.q_prime hq2 W.cmEndo_norm A_pool) +
        (P.r_rank - cmModStarAlphaRank W.q_prime hq2 W.cmEndo_norm A_pool) : ℕ) : ℝ) ≤
        (E_all W.q : ℝ) := by
    have hmem_q : W.q ∈ S_all := Finset.mem_insert_self W.q W.primes
    dsimp only [E_all]
    rw [dif_pos hmem_q]
    have hα_q : α_all W.q = W.cmEndo := by simp [α_all]
    rcases hrank_congr hα_q _ _ _ W.q_prime hq2 W.cmEndo_norm A_sel with ⟨hc1, hc2⟩
    rw [hc1, hc2, hAsel_eq]
    rcases cmModAlphaRank_partialHadamardRowSlice_le W.q_prime hq2 W.cmEndo_norm sel A_pool with
      ⟨hm1, hm2⟩
    exact_mod_cast Nat.add_le_add (Nat.sub_le_sub_left hm1 _) (Nat.sub_le_sub_left hm2 _)
  have hEp_ge :
      (∑ p ∈ W.primes.attach,
          let hp : Nat.Prime p.1 := (W.primes_split_gt p.1 p.2).1
          let hp2 : p.1 ≠ 2 := by have := (W.primes_split_gt p.1 p.2).2.1; omega
          let hn : Zsqrtd.norm (P.α_shell p.1) = (p.1 : ℤ) := P.α_shell_norm p.1 p.2
          ((((P.r_rank - cmModAlphaRank hp hp2 hn A_pool) +
            (P.r_rank - cmModStarAlphaRank hp hp2 hn A_pool) : ℕ) : ℝ) * Real.log (p.1 : ℝ))) ≤
        ∑ p ∈ W.primes, (E_all p : ℝ) * Real.log (p : ℝ) := by
    rw [← Finset.sum_attach W.primes (fun p => (E_all p : ℝ) * Real.log (p : ℝ))]
    refine Finset.sum_le_sum fun p _ => ?_
    have hmem_p : p.1 ∈ S_all := Finset.mem_insert_of_mem p.2
    have hp_ne_q : p.1 ≠ W.q := fun heq => hq_not_S (heq ▸ p.2)
    have hlog_nn : 0 ≤ Real.log (p.1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (W.primes_split_gt p.1 p.2).1.pos)
    apply mul_le_mul_of_nonneg_right _ hlog_nn
    dsimp only [E_all]
    rw [dif_pos hmem_p]
    have hα_p : α_all p.1 = P.α_shell p.1 := by simp [α_all, hp_ne_q]
    let hp_w : Nat.Prime p.1 := (W.primes_split_gt p.1 p.2).1
    let hp2_w : p.1 ≠ 2 := by have := (W.primes_split_gt p.1 p.2).2.1; omega
    let hn_w : Zsqrtd.norm (P.α_shell p.1) = (p.1 : ℤ) := P.α_shell_norm p.1 p.2
    rcases hrank_congr hα_p _ _ _ hp_w hp2_w hn_w A_sel with ⟨hc1, hc2⟩
    rw [hc1, hc2, hAsel_eq]
    rcases cmModAlphaRank_partialHadamardRowSlice_le hp_w hp2_w hn_w sel A_pool with ⟨hm1, hm2⟩
    exact_mod_cast Nat.add_le_add (Nat.sub_le_sub_left hm1 _) (Nat.sub_le_sub_left hm2 _)
  have hr_pos : (0 : ℝ) < (P.r_rank : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one P.r_rank_pos)
  have hlogq_nn : 0 ≤ Real.log (W.q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast W.q_prime.pos)
  have htot_unscaled :
      (1 / 2 : ℝ) *
        ((((P.r_rank - cmModAlphaRank W.q_prime hq2 W.cmEndo_norm A_pool) +
          (P.r_rank - cmModStarAlphaRank W.q_prime hq2 W.cmEndo_norm A_pool) : ℕ) : ℝ) *
            Real.log (W.q : ℝ) +
          ∑ p ∈ W.primes.attach,
            let hp : Nat.Prime p.1 := (W.primes_split_gt p.1 p.2).1
            let hp2 : p.1 ≠ 2 := by have := (W.primes_split_gt p.1 p.2).2.1; omega
            let hn : Zsqrtd.norm (P.α_shell p.1) = (p.1 : ℤ) := P.α_shell_norm p.1 p.2
            ((((P.r_rank - cmModAlphaRank hp hp2 hn A_pool) +
              (P.r_rank - cmModStarAlphaRank hp hp2 hn A_pool) : ℕ) : ℝ) * Real.log (p.1 : ℝ))) ≤
        (P.r_rank : ℝ) * Real.log P.H_seed +
          ∑ t : Fin (W.q ^ u), ((P.r_rank : ℝ) / 2) * Real.log (P.Λ_max t) := by
    have hq_mul := mul_le_mul_of_nonneg_right hEq_ge hlogq_nn
    linarith [hadelic, harch_upper, hq_mul, hEp_ge]
  have hdiv := div_le_div_of_nonneg_right htot_unscaled hr_pos.le
  have hlhs_simp :
      ((1 / 2 : ℝ) *
        ((((P.r_rank - cmModAlphaRank W.q_prime hq2 W.cmEndo_norm A_pool) +
          (P.r_rank - cmModStarAlphaRank W.q_prime hq2 W.cmEndo_norm A_pool) : ℕ) : ℝ) *
            Real.log (W.q : ℝ) +
          ∑ p ∈ W.primes.attach,
            let hp : Nat.Prime p.1 := (W.primes_split_gt p.1 p.2).1
            let hp2 : p.1 ≠ 2 := by have := (W.primes_split_gt p.1 p.2).2.1; omega
            let hn : Zsqrtd.norm (P.α_shell p.1) = (p.1 : ℤ) := P.α_shell_norm p.1 p.2
            ((((P.r_rank - cmModAlphaRank hp hp2 hn A_pool) +
              (P.r_rank - cmModStarAlphaRank hp hp2 hn A_pool) : ℕ) : ℝ) * Real.log (p.1 : ℝ)))) /
        (P.r_rank : ℝ) =
      (((((P.r_rank - cmModAlphaRank W.q_prime hq2 W.cmEndo_norm A_pool) +
          (P.r_rank - cmModStarAlphaRank W.q_prime hq2 W.cmEndo_norm A_pool) : ℕ) : ℝ) /
            (P.r_rank : ℝ)) * (Real.log (W.q : ℝ) / 2)) +
        ∑ p ∈ W.primes.attach,
          let hp : Nat.Prime p.1 := (W.primes_split_gt p.1 p.2).1
          let hp2 : p.1 ≠ 2 := by have := (W.primes_split_gt p.1 p.2).2.1; omega
          let hn : Zsqrtd.norm (P.α_shell p.1) = (p.1 : ℤ) := P.α_shell_norm p.1 p.2
          (((((P.r_rank - cmModAlphaRank hp hp2 hn A_pool) +
            (P.r_rank - cmModStarAlphaRank hp hp2 hn A_pool) : ℕ) : ℝ) /
              (2 * (P.r_rank : ℝ))) * Real.log (p.1 : ℝ)) := by
    rw [mul_add, add_div, Finset.mul_sum, Finset.sum_div]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun p _ => by ring
  have hrhs_simp :
      ((P.r_rank : ℝ) * Real.log P.H_seed +
        ∑ t : Fin (W.q ^ u), ((P.r_rank : ℝ) / 2) * Real.log (P.Λ_max t)) / (P.r_rank : ℝ) =
      Real.log P.H_seed + ∑ t : Fin (W.q ^ u), (1 / 2 : ℝ) * Real.log (P.Λ_max t) := by
    rw [add_div, mul_div_cancel_left₀ _ hr_pos.ne', Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp [hr_pos.ne']
  rw [hlhs_simp, hrhs_simp] at hdiv
  have hslope := P.codim_slope_lower
  have hspec := P.net_spectral_budget
  dsimp only at hslope hspec
  have hdwork :
      ((W.q ^ u : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2 + W.margin) ≤
        ((W.q ^ u : ℕ) : ℝ) * (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) :=
    mul_le_mul_of_nonneg_left W.dworkWeightedSum_ge (Nat.cast_nonneg _)
  unfold CMPaleyZygmundCodimPoolChainWitness.netLoss
  linarith [hdiv, hslope, hspec, hdwork]

/-- **Polylog-Loss Fractional-Slope Codimension Pool Reducer for Standalone Dirichlet `β`-GRH**. -/
theorem polylog_paleyZygmundCodimPoolChain_implies_standalone_betaGRH
    (h_pool :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ K : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ P : CMPaleyZygmundCodimPoolChainWitness W u,
              P.netLoss ≤ B₀ * (1 + Real.log W.scaleX) ^ K) :
    IntrinsicBetaCompletedRH := by
  by_contra hnot
  rcases not_betaGRH_forces_powerAmplified_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_pool hε_pos hε_lt with ⟨q₀, K, B₀, hB₀_nn, hdw⟩
  let c : ℝ := min (ε / ((max K 1 : ℕ) : ℝ)) 1
  rcases polylog_majorized_by_rpow hε_pos K with ⟨_, hpoly_le⟩
  let R₀ : ℝ := B₀ * (c⁻¹) ^ K + 1
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, _, hscale, hlt_p, hsurp⟩
  rcases hdw W u hu hq hscale hlt_p with ⟨P, hP_le⟩
  have hmargin := cmPaleyZygmundCodimPoolChain_margin_bound P
  have hX_eps_pos : 0 < W.scaleX ^ ε :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one W.scaleX_ge_one) ε
  have hlt : P.netLoss < max R₀ 1 * W.scaleX ^ ε := by
    calc P.netLoss
        ≤ B₀ * (1 + Real.log W.scaleX) ^ K := hP_le
      _ ≤ B₀ * ((c⁻¹) ^ K * W.scaleX ^ ε) :=
          mul_le_mul_of_nonneg_left (hpoly_le W.scaleX_ge_one) hB₀_nn
      _ = (B₀ * (c⁻¹) ^ K) * W.scaleX ^ ε := by ring
      _ < R₀ * W.scaleX ^ ε :=
          mul_lt_mul_of_pos_right (by dsimp [R₀]; linarith) hX_eps_pos
      _ ≤ max R₀ 1 * W.scaleX ^ ε :=
          mul_le_mul_of_nonneg_right (le_max_left R₀ 1) hX_eps_pos.le
  linarith

/-- **Polylog-Loss Fractional-Slope Codimension Pool Reducer for Standalone `RiemannHypothesis` (`ζ`-RH)**. -/
theorem polylog_paleyZygmundCodimPoolChain_implies_standalone_zetaRH
    (h_pool :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ K : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ P : CMPaleyZygmundCodimPoolChainWitness W u,
              P.netLoss ≤ B₀ * (1 + Real.log W.scaleX) ^ K) :
    RiemannHypothesis := by
  by_contra hnot
  rcases not_zetaRH_forces_powerAmplified_splitPrime_cmShell_family hnot with
    ⟨ε, hε_pos, hε_lt, hfam⟩
  rcases h_pool hε_pos hε_lt with ⟨q₀, K, B₀, hB₀_nn, hdw⟩
  let c : ℝ := min (ε / ((max K 1 : ℕ) : ℝ)) 1
  rcases polylog_majorized_by_rpow hε_pos K with ⟨_, hpoly_le⟩
  let R₀ : ℝ := B₀ * (c⁻¹) ^ K + 1
  rcases hfam q₀ R₀ with ⟨W, u, hu, hq, _, hscale, hlt_p, hsurp⟩
  rcases hdw W u hu hq hscale hlt_p with ⟨P, hP_le⟩
  have hmargin := cmPaleyZygmundCodimPoolChain_margin_bound P
  have hX_eps_pos : 0 < W.scaleX ^ ε :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one W.scaleX_ge_one) ε
  have hlt : P.netLoss < max R₀ 1 * W.scaleX ^ ε := by
    calc P.netLoss
        ≤ B₀ * (1 + Real.log W.scaleX) ^ K := hP_le
      _ ≤ B₀ * ((c⁻¹) ^ K * W.scaleX ^ ε) :=
          mul_le_mul_of_nonneg_left (hpoly_le W.scaleX_ge_one) hB₀_nn
      _ = (B₀ * (c⁻¹) ^ K) * W.scaleX ^ ε := by ring
      _ < R₀ * W.scaleX ^ ε :=
          mul_lt_mul_of_pos_right (by dsimp [R₀]; linarith) hX_eps_pos
      _ ≤ max R₀ 1 * W.scaleX ^ ε :=
          mul_le_mul_of_nonneg_right (le_max_left R₀ 1) hX_eps_pos.le
  linarith

/-- **Polylog-Loss Fractional-Slope Codimension Pool Reducer for Coupled Dedekind `ζ_ℚ(i)`-GRH**. -/
theorem polylog_paleyZygmundCodimPoolChain_implies_RH_and_betaGRH
    (h_pool :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ (q₀ K : ℕ) (B₀ : ℝ), 0 ≤ B₀ ∧
          ∀ (W : ScaleCalibratedCMShtukaWindow) (u : ℕ),
            1 ≤ u → q₀ ≤ W.q →
            ((W.q ^ u : ℕ) : ℝ) ≤ W.scaleX ^ (1 / 2 - ε) →
            (∀ p ∈ W.primes, W.q ^ u < p) →
            ∃ P : CMPaleyZygmundCodimPoolChainWitness W u,
              P.netLoss ≤ B₀ * (1 + Real.log W.scaleX) ^ K) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH :=
  ⟨polylog_paleyZygmundCodimPoolChain_implies_standalone_zetaRH h_pool,
    polylog_paleyZygmundCodimPoolChain_implies_standalone_betaGRH h_pool⟩

end
end F1.ThetaLinkModel
