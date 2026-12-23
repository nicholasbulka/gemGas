import Mathlib.LinearAlgebra.Matrix.SchurComplement
import ShtukaMultiplicity.FilteredShtukaDegreeCovolume_candidate

/-!
# Cross-Prime Artin–Hasse Digit-Sum Multiplicity & Concrete Four-Law Euclidean Arakelov Degree

> **STATUS: ACTIVE FRONTIER (Du–Lagarias / Hankel Audit, Universal Odd-Prime Artin–Hasse Cross-Prime Law, & Concrete Four-Law Euclidean Arakelov Degree — Zero Tensor Vocabulary)**

Building on `FilteredShtukaDegreeCovolume_candidate` (which reduced Dedekind/Hurwitz GRH to the
four structural laws of `CanonicalCMShtukaFunctionalPair` with three-block carry dominance already
unconditionally discharged), this active-frontier module accomplishes two goals simultaneously:

1. **Four-Regime Partial-Factorization Audit (Section 1)**:
   - *Regime I (Du–Lagarias Pascal Row Products)* (`duLagariasPascalRowProd`,
     `duLagarias_pascalRowProduct_valuation_and_shell_blind`): proves the exact valuation identity
     `v_q(G_bar_n) + 2 ∑_{k ≤ n} v_q(k!) = (n + 1) v_q(n!)` and complete shell-prime blindness
     `v_ℓ(G_bar_n) = 0` for every prime `ℓ > n`.
   - *Regime II (Cayley Integer Rooted-Tree Hankel Determinants)* (`cayleyShiftedHankelMod`,
     `cayleySeq_mod_prime_euler_period_and_hankel_det_zero`): proves exact `q(q - 1)` Euler–Fermat
     mod-`q` periodicity of `(m + 1)^m` (`m ≥ 1`), forcing `det H_N ≡ 0 (mod q)` whenever
     `q(q - 1) < N` (explaining the `q = 2, 3` periodic core of `H_11` vs. non-collapse at large `q`).
   - *Regime IV (Otter Unlabeled-Tree Hankel Determinants & Borel–Dwork Escape)*
     (`otterShiftedHankel3`, `borelDwork_integral_hankel_productFormula_and_otter_escape`): verifies
     `det H_3(A / z) = 1` on `polyaTreeCount` and proves the general Hadamard–product-formula ceiling
     for integer Hankel matrices of analytic radius `ρ = 1 / ρ_inv < 1`.

2. **Universal Artin–Hasse Tree Cross-Prime Digit-Sum Law & Sharp `p = 2` Failure (Section 2)**:
   - Formalizes the Lagrange-inversion Artin–Hasse tree counts `τ_p(n) = (n - 1)! [w^(n - 1)] E_p(w)^n`
     via fixed-length weight partitions (`ahFixedLenPartitions`, `ahScaledTreeSum`, `ahLagrangeTreeRat`).
   - *Small-Prime Sieve (`q < p`)* (`artinHasse_smallPrime_sieve_clearedCoeff`): proves every
     non-Cayley partition satisfies `p - 1 ≤ (n - 1) - K`, so every prime `q < p` divides its cleared
     multinomial factor, leaving only the pure Cayley residue `n^(n - 1) (mod q)`.
   - *Exact Odd-Prime Cross-Prime Digit-Sum Valuation Law (`p ≥ 3` odd prime, `q > p` prime, `q ∣ n`)*
     (`artinHasse_oddPrime_crossPrime_borrow_bound`, `artinHasse_crossPrime_digitSum_valuation_law`):
     proves by strong induction on `M = n - 1` that every non-canonical weight partition strictly
     loses the valuation race (`∑ v_q(k_r!) < K - s_p(n - 1)` because `q ≥ p + 2 ⟹ q - 1 ≥ p + 1`),
     establishing the universal exact valuation formula
     `v_q(τ_p(n)) = v_q((n - 1)!) + s_p(n - 1) * v_q(n)` across **all** odd primes `p ≥ 3` and `q > p`.
   - *Sharp `p = 2, q = 3, n = 39` Parity Counterexample*
     (`artinHasse_evenPrime_two_three_thirtyNine_counterexample`): proves at `p = 2, q = 3, n = 39`
     (`M = 38`, `s_2(38) = 3`) that the canonical partition `[0, 1, 1, 0, 0, 1]` and single-borrow
     partition `[0, 3, 0, 0, 0, 1]` tie at `v_3 = 20` and cancel mod `3^21` (`2 + 13 = 15`), forcing
     `v_3(τ_2(39)) ≥ 21 ≠ 20` and proving oddness `p ≥ 3` is sharp (matching Otter-radius `p = 2`
     exclusion).

3. **Schur-Complement Gram Monotonicity, Zero-`log 2` Coordinate-Cut Submodularity, &
   Dimension-Independent Schur Sum-of-Squares Operator Bound (Section 3)**:
   - `complex_gram_add_psd_det_ge`: elementary block-Schur-complement proof (`det_fromBlocks_one₂₂`
     vs. `det_fromBlocks₁₁`) that `((A * Aᴴ).det).re ≤ ((A * Aᴴ + B * Bᴴ).det).re` without spectral
     theorems.
   - `complex_upperBlock_gram_cut_det_ge`: eliminates cross-block rows via `Submodule.starProjection`
     to prove `((A₁ * A₁ᴴ).det).re * ((B₂ * B₂ᴴ).det).re ≤ ((M * Mᴴ).det).re` on upper-block-adapted
     coordinate cuts `M = fromBlocks A₁ B₁ 0 B₂`.
   - `complex_schur_l1_linf_sos_defect`, `complex_gram_schur_operator_det_le`: constructs an explicit
     finite sum-of-squares defect matrix `D` with `(R_max * C_max) • 1 = gᵀ * gᵀᴴ + D * Dᴴ`, proving
     `(((M * gᵀ) * (M * gᵀ)ᴴ).det).re ≤ (R_max * C_max)^r * ((M * Mᴴ).det).re` independently of
     ambient dimensions `L, L'`.

4. **Concrete Characteristic-`0` Euclidean Arakelov Lattice Degree & Paired `(H, J)` Four-Law
   Realization (Section 4)**:
   - `euclideanArakelovDegree`, `gaussianInt_gram_det_re_ge_one_of_pos`,
     `euclideanArakelovDegree_four_laws`: proves unconditionally that
     `deg_Ar(M) = -(1 / 2) log ((M_ℂ * M_ℂᴴ).det).re` on nonsingular `ℤ[i]` row lattices satisfies
     nonpositivity (`≤ 0`), direct-sum additivity (`=`), coordinate-cut submodularity with **zero
     `log 2` loss** (`deg_Ar(M) ≤ deg_Ar(A₁) + deg_Ar(B₂)`), and multi-prime saturated image gain
     at dimension-independent Schur `ℓ¹-ℓ^∞` archimedean cost.
   - `paired_charZero_charQ_fourLaw_and_crossPrime_shtuka_bridge`: unifies characteristic-`0`
     `euclideanArakelovDegree` (`H`), characteristic-`q` `codimFilteredDegree (log W.q)` (`J`), and
     the odd-prime cross-prime Artin–Hasse law across every split CM shell `(W, u)` (`W.q < ℓ` for
     all `ℓ ∈ W.primes`).
-/

namespace F1.ThetaLinkModel

noncomputable section

open Complex Filter Topology MeasureTheory Set Finset Matrix

/-! ## Section 1. Four-Regime Partial-Factorization Audit -/

/-- Du–Lagarias (2022) Pascal row product `G_bar_n = ∏_{k = 0}^n n.choose k`. -/
def duLagariasPascalRowProd (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.range (n + 1), n.choose k

private lemma prime_not_dvd_factorial_of_gt {ℓ n : ℕ} (hℓ : Nat.Prime ℓ) (hgt : n < ℓ) :
    ¬(ℓ ∣ n.factorial) := by
  induction n with
  | zero =>
      rw [Nat.factorial_zero]
      exact hℓ.not_dvd_one
  | succ m ih =>
      rw [Nat.factorial_succ]
      intro hdvd
      rcases hℓ.dvd_mul.mp hdvd with h1 | h2
      · exact not_lt_of_ge (Nat.le_of_dvd (Nat.succ_pos m) h1) hgt
      · exact ih (Nat.lt_of_succ_lt hgt) h2

private lemma padicValNat_prod_finset {α : Type*} (q : ℕ) [Fact q.Prime]
    (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat q (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat q (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
      have hs_ne : (∏ x ∈ s, f x) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun x hx => hf x (Finset.mem_insert_of_mem hx)
      rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValNat.mul ha_ne hs_ne,
        ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

/-- **Du–Lagarias Pascal Row-Product Valuation Identity & Frobenius Shell Blindness**:
1. For every prime `q` and `n : ℕ`,
   `v_q(duLagariasPascalRowProd n) + 2 * ∑_{k ≤ n} v_q(k!) = (n + 1) * v_q(n!)`.
2. For every prime `ℓ > n`, `¬(ℓ ∣ duLagariasPascalRowProd n)` and
   `padicValNat ℓ (duLagariasPascalRowProd n) = 0`. -/
theorem duLagarias_pascalRowProduct_valuation_and_shell_blind :
    (∀ {q : ℕ} [Fact q.Prime] (n : ℕ),
      padicValNat q (duLagariasPascalRowProd n) +
        2 * (∑ k ∈ Finset.range (n + 1), padicValNat q k.factorial) =
        (n + 1) * padicValNat q n.factorial) ∧
    (∀ {ℓ n : ℕ}, Nat.Prime ℓ → n < ℓ →
      ¬(ℓ ∣ duLagariasPascalRowProd n) ∧ padicValNat ℓ (duLagariasPascalRowProd n) = 0) := by
  have hprod_id : ∀ n : ℕ,
      duLagariasPascalRowProd n *
        ((∏ k ∈ Finset.range (n + 1), k.factorial) *
          (∏ k ∈ Finset.range (n + 1), k.factorial)) =
        (n.factorial) ^ (n + 1) := by
    intro n
    have hrefl :
        (∏ k ∈ Finset.range (n + 1), (n - k).factorial) =
          ∏ k ∈ Finset.range (n + 1), k.factorial := by
      simpa only [Nat.add_sub_cancel] using
        Finset.prod_range_reflect (fun k => k.factorial) (n + 1)
    calc duLagariasPascalRowProd n *
          ((∏ k ∈ Finset.range (n + 1), k.factorial) *
            (∏ k ∈ Finset.range (n + 1), k.factorial))
        = duLagariasPascalRowProd n *
            ((∏ k ∈ Finset.range (n + 1), k.factorial) *
              (∏ k ∈ Finset.range (n + 1), (n - k).factorial)) := by
            rw [hrefl]
      _ = ∏ k ∈ Finset.range (n + 1),
            (n.choose k * k.factorial * (n - k).factorial) := by
            unfold duLagariasPascalRowProd
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ => ?_
            ring
      _ = ∏ _k ∈ Finset.range (n + 1), n.factorial := by
            refine Finset.prod_congr rfl fun k hk => ?_
            exact Nat.choose_mul_factorial_mul_factorial
              (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      _ = (n.factorial) ^ (n + 1) := by
            rw [Finset.prod_const, Finset.card_range]
  have hG_pos : ∀ n : ℕ, 0 < duLagariasPascalRowProd n := fun n =>
    Finset.prod_pos fun k hk =>
      Nat.choose_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  refine ⟨?_, ?_⟩
  · intro q _ n
    have hG_ne : duLagariasPascalRowProd n ≠ 0 := (hG_pos n).ne'
    have hF_ne : (∏ k ∈ Finset.range (n + 1), k.factorial) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => Nat.factorial_ne_zero k
    have hv_eq := congrArg (padicValNat q) (hprod_id n)
    rw [padicValNat.mul hG_ne (mul_ne_zero hF_ne hF_ne),
      padicValNat.mul hF_ne hF_ne,
      padicValNat_prod_finset q (Finset.range (n + 1)) Nat.factorial
        (fun k _ => Nat.factorial_ne_zero k),
      padicValNat.pow (n + 1) (Nat.factorial_ne_zero n)] at hv_eq
    omega
  · intro ℓ n hℓ hgt
    haveI : Fact ℓ.Prime := ⟨hℓ⟩
    have hnot_fac : ¬(ℓ ∣ n.factorial) := prime_not_dvd_factorial_of_gt hℓ hgt
    have hnot_G : ¬(ℓ ∣ duLagariasPascalRowProd n) := by
      intro hdvd
      have hdvd_pow : ℓ ∣ (n.factorial) ^ (n + 1) := by
        rw [← hprod_id n]
        exact dvd_mul_of_dvd_left hdvd _
      exact hnot_fac (hℓ.dvd_of_dvd_pow hdvd_pow)
    refine ⟨hnot_G, ?_⟩
    exact padicValNat.eq_zero_of_not_dvd hnot_G

/-- `1`-shifted `N × N` Cayley rooted-tree Hankel matrix modulo `q` with `(i, j)` entry
`c_{i + j + 1} = (i + j + 2)^(i + j + 1) ∈ ZMod q`. -/
def cayleyShiftedHankelMod (q N : ℕ) : Matrix (Fin N) (Fin N) (ZMod q) :=
  Matrix.of fun i j => ((i.1 + j.1 + 2 : ℕ) : ZMod q) ^ (i.1 + j.1 + 1)

/-- **Cayley Rooted-Tree Euler–Fermat Mod-`q` Periodicity & Hankel Rank Collapse**:
1. For every prime `q`, every `m ≥ 1`, and every `t : ℕ`,
   `((m + t * (q * (q - 1)) + 1 : ℕ) : ZMod q) ^ (m + t * (q * (q - 1))) = ((m + 1 : ℕ) : ZMod q) ^ m`.
2. Whenever `q` is prime and `q * (q - 1) < N`, `(cayleyShiftedHankelMod q N).det = 0`. -/
theorem cayleySeq_mod_prime_euler_period_and_hankel_det_zero :
    (∀ {q : ℕ}, Nat.Prime q → ∀ {m : ℕ}, 1 ≤ m → ∀ (t : ℕ),
      ((m + t * (q * (q - 1)) + 1 : ℕ) : ZMod q) ^ (m + t * (q * (q - 1))) =
        ((m + 1 : ℕ) : ZMod q) ^ m) ∧
    (∀ {q N : ℕ}, Nat.Prime q → q * (q - 1) < N →
      (cayleyShiftedHankelMod q N).det = 0) := by
  have hper : ∀ {q : ℕ}, Nat.Prime q → ∀ {m : ℕ}, 1 ≤ m → ∀ (t : ℕ),
      ((m + t * (q * (q - 1)) + 1 : ℕ) : ZMod q) ^ (m + t * (q * (q - 1))) =
        ((m + 1 : ℕ) : ZMod q) ^ m := by
    intro q hq m hm t
    haveI : Fact q.Prime := ⟨hq⟩
    let a : ZMod q := ((m + 1 : ℕ) : ZMod q)
    have hbase : ((m + t * (q * (q - 1)) + 1 : ℕ) : ZMod q) = a := by
      dsimp [a]
      push_cast
      have hq0 : (q : ZMod q) = 0 := CharP.cast_eq_zero (ZMod q) q
      rw [hq0]
      ring
    rw [hbase]
    change a ^ (m + t * (q * (q - 1))) = a ^ m
    by_cases ha : a = 0
    · rw [ha, zero_pow (by omega : m + t * (q * (q - 1)) ≠ 0), zero_pow (by omega : m ≠ 0)]
    · have hflt : a ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
      have hexp : m + t * (q * (q - 1)) = m + (q - 1) * (t * q) := by ring
      rw [hexp, pow_add, pow_mul, hflt, one_pow, mul_one]
  refine ⟨hper, ?_⟩
  intro q N hq hlt
  have hq2 : 2 ≤ q := hq.two_le
  have hper_pos : 0 < q * (q - 1) := Nat.mul_pos hq.pos (by omega)
  let r₀ : Fin N := ⟨0, lt_trans hper_pos hlt⟩
  let r₁ : Fin N := ⟨q * (q - 1), hlt⟩
  have hr_ne : r₀ ≠ r₁ := fun h => hper_pos.ne (congrArg Fin.val h)
  apply Matrix.det_zero_of_row_eq hr_ne
  funext j
  dsimp [cayleyShiftedHankelMod, r₀, r₁]
  have hm_ge1 : 1 ≤ j.1 + 1 := by omega
  have hstep := hper hq hm_ge1 1
  have h0a : 0 + j.1 + 2 = (j.1 + 1) + 1 := by omega
  have h0b : 0 + j.1 + 1 = j.1 + 1 := by omega
  have h1 : q * (q - 1) + j.1 + 2 = (j.1 + 1) + 1 * (q * (q - 1)) + 1 := by omega
  have h2 : q * (q - 1) + j.1 + 1 = (j.1 + 1) + 1 * (q * (q - 1)) := by omega
  rw [h0a, h0b, h1, h2]
  exact hstep.symm

/-- `3 × 3` shifted Hankel matrix `H_3(A / z)` of Otter's unlabeled tree counts
`[a_1, a_2, a_3, a_4, a_5] = [1, 1, 2, 4, 9]` (`polyaTreeCount`). -/
def otterShiftedHankel3 : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![1, 1, 2], ![1, 2, 4], ![2, 4, 9]]

/-- **Borel–Dwork Integral Hankel Product-Formula Ceiling & Otter Unlabeled Escape Benchmark**:
1. On Otter's unlabeled tree counts `polyaTreeCount 1..5 = [1, 1, 2, 4, 9]`,
   `otterShiftedHankel3.det = 1` (zero prime divisors at every prime).
2. For any nonsingular integer matrix `H : Matrix (Fin N) (Fin N) ℤ` (`H.det ≠ 0`, `1 ≤ N`) whose
   entries obey the analytic-radius growth bound `|(H i j : ℝ)| ≤ C₀ * ρ_inv ^ (i.1 + j.1)`
   (`1 ≤ C₀`, `1 ≤ ρ_inv`) and any finite set `S` of primes:
   `∑_{p ∈ S} v_p(|H.det|) log p ≤ N * log(√N * C₀) + (3 / 2) * N * (N - 1) * log ρ_inv`. -/
theorem borelDwork_integral_hankel_productFormula_and_otter_escape :
    (otterShiftedHankel3.det = 1 ∧
      (otterShiftedHankel3 0 0 : ℤ) = (polyaTreeCount 1 : ℤ) ∧
      (otterShiftedHankel3 2 2 : ℤ) = (polyaTreeCount 5 : ℤ)) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ (H : Matrix (Fin N) (Fin N) ℤ), H.det ≠ 0 →
      ∀ {C₀ ρ_inv : ℝ}, 1 ≤ C₀ → 1 ≤ ρ_inv →
      (∀ i j : Fin N, |(H i j : ℝ)| ≤ C₀ * ρ_inv ^ (i.1 + j.1)) →
      ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
        ∑ p ∈ S, (padicValNat p H.det.natAbs : ℝ) * Real.log (p : ℝ) ≤
          (N : ℝ) * Real.log (Real.sqrt (N : ℝ) * C₀) +
            (3 / 2 : ℝ) * ((N : ℝ) * ((N : ℝ) - 1)) * Real.log ρ_inv) := by
  refine ⟨⟨by decide, rfl, rfl⟩, ?_⟩
  · intro N hN H hdet C₀ ρ_inv hC₀ hρ hbound S hprimes
    have hnat_ne : H.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hdet
    -- Factor out prime powers dividing `H.det.natAbs`
    have hdvd_prod : (∏ p ∈ S, p ^ padicValNat p H.det.natAbs) ∣ H.det.natAbs := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert p s hp_not ih =>
          rw [Finset.prod_insert hp_not]
          have hp_pr : Nat.Prime p := hprimes p (Finset.mem_insert_self p s)
          haveI : Fact p.Prime := ⟨hp_pr⟩
          have hdvd_p : p ^ padicValNat p H.det.natAbs ∣ H.det.natAbs :=
            pow_padicValNat_dvd
          have hdvd_s : (∏ q ∈ s, q ^ padicValNat q H.det.natAbs) ∣ H.det.natAbs :=
            ih (fun q hq => hprimes q (Finset.mem_insert_of_mem hq))
          have hcop : Nat.Coprime (p ^ padicValNat p H.det.natAbs)
              (∏ q ∈ s, q ^ padicValNat q H.det.natAbs) := by
            refine Nat.Coprime.prod_right fun q hq => ?_
            have hq_pr : Nat.Prime q := hprimes q (Finset.mem_insert_of_mem hq)
            have hne : p ≠ q := fun heq => hp_not (heq ▸ hq)
            exact ((hp_pr.coprime_iff_not_dvd.mpr fun h =>
              hne (hq_pr.eq_one_or_self_of_dvd p h |>.resolve_left hp_pr.ne_one)).pow_left _).pow_right _
          exact hcop.mul_dvd_of_dvd_of_dvd hdvd_p hdvd_s
    have hprod_le : ((∏ p ∈ S, p ^ padicValNat p H.det.natAbs : ℕ) : ℝ) ≤ (H.det.natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hnat_ne) hdvd_prod
    have hprod_pos : (0 : ℝ) < ((∏ p ∈ S, p ^ padicValNat p H.det.natAbs : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun p hp => Nat.pow_pos (hprimes p hp).pos
    have hval_le_log :
        ∑ p ∈ S, (padicValNat p H.det.natAbs : ℝ) * Real.log (p : ℝ) ≤
          Real.log |(H.det : ℝ)| := by
      have hlog := Real.log_le_log hprod_pos hprod_le
      have hnat_abs : (H.det.natAbs : ℝ) = |(H.det : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [hnat_abs] at hlog
      have hlog_prod :
          Real.log ((∏ p ∈ S, p ^ padicValNat p H.det.natAbs : ℕ) : ℝ) =
            ∑ p ∈ S, (padicValNat p H.det.natAbs : ℝ) * Real.log (p : ℝ) := by
        push_cast
        rw [Real.log_prod fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hprimes p hp).ne_zero)]
        refine Finset.sum_congr rfl fun p _ => Real.log_pow _ _
      rwa [hlog_prod] at hlog
    -- Bound `|(H.det : ℝ)|^2` via `complex_hadamard_det_sq_le_prod_row_l2`
    let H_C : Matrix (Fin N) (Fin N) ℂ := H.map (Int.castRingHom ℂ)
    have hdet_C : H_C.det = ((H.det : ℤ) : ℂ) :=
      (RingHom.map_det (Int.castRingHom ℂ) H).symm
    have hnorm_det : ‖H_C.det‖ = |(H.det : ℝ)| := by
      rw [hdet_C]
      simp
    have hhad := complex_hadamard_det_sq_le_prod_row_l2 H_C
    rw [hnorm_det] at hhad
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    have hρ_pos : 0 < ρ_inv := lt_of_lt_of_le zero_lt_one hρ
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
    have hrow_le : ∀ i : Fin N,
        (∑ j : Fin N, ‖H_C i j‖ ^ 2) ≤
          ((Real.sqrt (N : ℝ) * C₀) * ρ_inv ^ (i.1 + (N - 1))) ^ 2 := by
      intro i
      have hpt : ∀ j : Fin N, ‖H_C i j‖ ^ 2 ≤ (C₀ * ρ_inv ^ (i.1 + (N - 1))) ^ 2 := by
        intro j
        have hnorm_ij : ‖H_C i j‖ = |(H i j : ℝ)| := by
          simp [H_C]
        rw [hnorm_ij]
        have hj_le : i.1 + j.1 ≤ i.1 + (N - 1) := by omega
        have hpow_le : ρ_inv ^ (i.1 + j.1) ≤ ρ_inv ^ (i.1 + (N - 1)) :=
          pow_le_pow_right₀ hρ hj_le
        have hij_le : |(H i j : ℝ)| ≤ C₀ * ρ_inv ^ (i.1 + (N - 1)) :=
          (hbound i j).trans (mul_le_mul_of_nonneg_left hpow_le hC₀_pos.le)
        exact pow_le_pow_left₀ (abs_nonneg _) hij_le 2
      calc (∑ j : Fin N, ‖H_C i j‖ ^ 2)
          ≤ ∑ _j : Fin N, (C₀ * ρ_inv ^ (i.1 + (N - 1))) ^ 2 :=
            Finset.sum_le_sum fun j _ => hpt j
        _ = (N : ℝ) * (C₀ * ρ_inv ^ (i.1 + (N - 1))) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ((Real.sqrt (N : ℝ) * C₀) * ρ_inv ^ (i.1 + (N - 1))) ^ 2 := by
            have hsqN : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
            calc (N : ℝ) * (C₀ * ρ_inv ^ (i.1 + (N - 1))) ^ 2
                = (Real.sqrt (N : ℝ)) ^ 2 * (C₀ * ρ_inv ^ (i.1 + (N - 1))) ^ 2 := by rw [hsqN]
              _ = ((Real.sqrt (N : ℝ) * C₀) * ρ_inv ^ (i.1 + (N - 1))) ^ 2 := by ring
    have hprod_rows :
        (∏ i : Fin N, (∑ j : Fin N, ‖H_C i j‖ ^ 2)) ≤
          (∏ i : Fin N, ((Real.sqrt (N : ℝ) * C₀) * ρ_inv ^ (i.1 + (N - 1)))) ^ 2 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        fun i _ => hrow_le i
    have hdet_abs_pos : 0 < |(H.det : ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr hdet)
    have hprod_rhs_pos :
        0 < ∏ i : Fin N, ((Real.sqrt (N : ℝ) * C₀) * ρ_inv ^ (i.1 + (N - 1))) :=
      Finset.prod_pos fun i _ => mul_pos (mul_pos (Real.sqrt_pos.mpr hN_pos) hC₀_pos)
        (pow_pos hρ_pos _)
    have hdet_le_prod :
        |(H.det : ℝ)| ≤
          ∏ i : Fin N, ((Real.sqrt (N : ℝ) * C₀) * ρ_inv ^ (i.1 + (N - 1))) := by
      have hsq := hhad.trans hprod_rows
      nlinarith
    have hlog_det_le := Real.log_le_log hdet_abs_pos hdet_le_prod
    have hsum_exp_id :
        2 * (∑ i : Fin N, ((i.1 + (N - 1) : ℕ) : ℝ)) =
          3 * ((N : ℝ) * ((N : ℝ) - 1)) := by
      have hfin_eq :
          (∑ i : Fin N, ((i.1 + (N - 1) : ℕ) : ℝ)) =
            ∑ k ∈ Finset.range N, ((k : ℝ) + ((N - 1 : ℕ) : ℝ)) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => ((k : ℝ) + ((N - 1 : ℕ) : ℝ))) N]
        refine Finset.sum_congr rfl fun i _ => by push_cast; ring
      have h2range : 2 * (∑ k ∈ Finset.range N, (k : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) := by
        clear * -
        induction N with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_range_succ, mul_add, ih]
            push_cast
            ring
      have hN1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN, Nat.cast_one]
      rw [hfin_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, hN1_cast]
      linarith
    have hlog_rhs :
        Real.log (∏ i : Fin N, ((Real.sqrt (N : ℝ) * C₀) * ρ_inv ^ (i.1 + (N - 1)))) =
          (N : ℝ) * Real.log (Real.sqrt (N : ℝ) * C₀) +
            (3 / 2 : ℝ) * ((N : ℝ) * ((N : ℝ) - 1)) * Real.log ρ_inv := by
      rw [Real.log_prod fun i _ =>
        (mul_pos (mul_pos (Real.sqrt_pos.mpr hN_pos) hC₀_pos) (pow_pos hρ_pos _)).ne']
      have hterm_eq : ∀ i : Fin N,
          Real.log ((Real.sqrt (N : ℝ) * C₀) * ρ_inv ^ (i.1 + (N - 1))) =
            Real.log (Real.sqrt (N : ℝ) * C₀) +
              ((i.1 + (N - 1) : ℕ) : ℝ) * Real.log ρ_inv := fun i => by
        rw [Real.log_mul (mul_pos (Real.sqrt_pos.mpr hN_pos) hC₀_pos).ne'
          (pow_pos hρ_pos _).ne', Real.log_pow]
      simp_rw [hterm_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
      have hhalf :
          (∑ x : Fin N, ((x.1 + (N - 1) : ℕ) : ℝ)) =
            (3 / 2 : ℝ) * ((N : ℝ) * ((N : ℝ) - 1)) := by linarith [hsum_exp_id]
      rw [hhalf]
    rw [hlog_rhs] at hlog_det_le
    exact hval_le_log.trans hlog_det_le

/-! ## Section 2. Universal Artin–Hasse Tree Cross-Prime Digit-Sum Law & Sharp `p = 2` Counterexample -/

/-- Horner base-`p` weight `∑_{r < L.length} L[r] * p^r` of an Artin–Hasse exponent list `L`. -/
def ahListWeight (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: rest => c + p * ahListWeight p rest

/-- Product `∏_{c ∈ L} c!` of component factorials. -/
def ahListFactProd (L : List ℕ) : ℕ :=
  (L.map Nat.factorial).prod

/-- Sum `∑_{c ∈ L} padicValNat q (c!)` of `q`-adic component factorial valuations. -/
def ahListFactVal (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: rest => padicValNat q c.factorial + ahListFactVal q rest

/-- Weighted `p`-power denominator exponent `∑_{r < L.length} r * L[r]`. -/
def ahPowExp : List ℕ → ℕ
  | [] => 0
  | _ :: rest => rest.sum + ahPowExp rest

/-- Cleared multinomial-falling-factorial integer factor `M! / ∏_{c ∈ L} c!`. -/
def ahClearedCoeff (M : ℕ) (L : List ℕ) : ℕ :=
  M.factorial / ahListFactProd L

private lemma ahListFactProd_pos (L : List ℕ) : 0 < ahListFactProd L := by
  unfold ahListFactProd
  induction L with
  | nil => simp
  | cons c rest ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_pos (Nat.factorial_pos c) ih

private lemma ahListFactProd_dvd_sum_factorial (L : List ℕ) :
    ahListFactProd L ∣ L.sum.factorial := by
  unfold ahListFactProd
  induction L with
  | nil => simp
  | cons c rest ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact dvd_trans (Nat.mul_dvd_mul_left c.factorial ih)
        (Nat.factorial_mul_factorial_dvd_factorial_add c rest.sum)

private lemma ahListSum_le_weight {p : ℕ} (hp : 1 ≤ p) (L : List ℕ) :
    L.sum ≤ ahListWeight p L := by
  induction L with
  | nil => simp [ahListWeight]
  | cons c rest ih =>
      simp only [List.sum_cons, ahListWeight]
      have h1 : rest.sum ≤ 1 * ahListWeight p rest := by simpa using ih
      have h2 : 1 * ahListWeight p rest ≤ p * ahListWeight p rest :=
        Nat.mul_le_mul_right _ hp
      omega

private lemma ahListWeight_sub_sum_ge {p : ℕ} (hp : 1 ≤ p) (L : List ℕ) :
    (p - 1) * L.tail.sum ≤ ahListWeight p L - L.sum := by
  cases L with
  | nil => simp [ahListWeight]
  | cons c rest =>
      simp only [List.tail_cons, ahListWeight, List.sum_cons]
      have hle : rest.sum ≤ ahListWeight p rest := ahListSum_le_weight hp rest
      have hmul : p * rest.sum ≤ p * ahListWeight p rest := Nat.mul_le_mul_left p hle
      have hsub : (p - 1) * rest.sum = p * rest.sum - rest.sum := by
        rw [Nat.sub_mul, one_mul]
      omega

private lemma ahPowExp_le_weight_mul_len {p : ℕ} (hp : 1 ≤ p) (L : List ℕ) :
    ahPowExp L ≤ ahListWeight p L * L.length := by
  induction L with
  | nil => simp [ahPowExp, ahListWeight]
  | cons c rest ih =>
      simp only [ahPowExp, ahListWeight, List.length_cons]
      have hsum : rest.sum ≤ ahListWeight p rest := ahListSum_le_weight hp rest
      have hw : ahListWeight p rest ≤ c + p * ahListWeight p rest := by
        have h1 : 1 * ahListWeight p rest ≤ p * ahListWeight p rest :=
          Nat.mul_le_mul_right _ hp
        omega
      calc rest.sum + ahPowExp rest
          ≤ ahListWeight p rest + ahListWeight p rest * rest.length := Nat.add_le_add hsum ih
        _ = ahListWeight p rest * (rest.length + 1) := by ring
        _ ≤ (c + p * ahListWeight p rest) * (rest.length + 1) :=
            Nat.mul_le_mul_right _ hw

/-- **Artin–Hasse Small-Prime Sieve on Cleared Multinomial Factors (`q < p`)**:
For every `p ≥ 2`, every `M : ℕ`, and every exponent list `L` with `ahListWeight p L = M`:
1. `(ahListFactProd L) * ((M - L.sum).factorial) ∣ M.factorial`, so
   `(M - L.sum).factorial ∣ ahClearedCoeff M L` and `ahClearedCoeff M L * ahListFactProd L = M.factorial`;
2. Whenever `L` has any nonzero higher Artin–Hasse weight (`L.tail.sum ≠ 0`),
   `p - 1 ≤ M - L.sum`, so **every** prime `q < p` divides `ahClearedCoeff M L`! -/
theorem artinHasse_smallPrime_sieve_clearedCoeff {p M : ℕ} (hp : 2 ≤ p)
    (L : List ℕ) (hw : ahListWeight p L = M) :
    (ahClearedCoeff M L * ahListFactProd L = M.factorial ∧
      (M - L.sum).factorial ∣ ahClearedCoeff M L) ∧
    (L.tail.sum ≠ 0 → ∀ {q : ℕ}, Nat.Prime q → q < p → q ∣ ahClearedCoeff M L) := by
  have hp1 : 1 ≤ p := le_trans (by decide : 1 ≤ 2) hp
  have hsum_le : L.sum ≤ M := hw ▸ ahListSum_le_weight hp1 L
  have hdvd_prod_sum : ahListFactProd L * (M - L.sum).factorial ∣ M.factorial := by
    have h1 := Nat.mul_dvd_mul_right (ahListFactProd_dvd_sum_factorial L) (M - L.sum).factorial
    have h2 := Nat.factorial_mul_factorial_dvd_factorial_add L.sum (M - L.sum)
    rw [Nat.add_sub_of_le hsum_le] at h2
    exact dvd_trans h1 h2
  have hdvd_M : ahListFactProd L ∣ M.factorial :=
    dvd_of_mul_right_dvd hdvd_prod_sum
  have hmul_eq : ahClearedCoeff M L * ahListFactProd L = M.factorial :=
    Nat.div_mul_cancel hdvd_M
  have hrem_dvd : (M - L.sum).factorial ∣ ahClearedCoeff M L := by
    have hrew : ahListFactProd L * (M - L.sum).factorial ∣
        ahListFactProd L * ahClearedCoeff M L := by
      rwa [mul_comm (ahListFactProd L) (ahClearedCoeff M L), hmul_eq]
    exact Nat.dvd_of_mul_dvd_mul_left (ahListFactProd_pos L) hrew
  refine ⟨⟨hmul_eq, hrem_dvd⟩, ?_⟩
  intro htail_ne q hq hqp
  have hgap : p - 1 ≤ M - L.sum := by
    have h1 := ahListWeight_sub_sum_ge hp1 L
    rw [hw] at h1
    have hge1 : 1 ≤ L.tail.sum := Nat.pos_of_ne_zero htail_ne
    calc p - 1 = (p - 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (p - 1) * L.tail.sum := Nat.mul_le_mul_left _ hge1
      _ ≤ M - L.sum := h1
  have hq_le : q ≤ M - L.sum := le_trans (by omega : q ≤ p - 1) hgap
  have hq_dvd_fac : q ∣ (M - L.sum).factorial := Nat.dvd_factorial hq.pos hq_le
  exact dvd_trans hq_dvd_fac hrem_dvd

/-- Carry-propagation step folding `b₀ = k₀ / p` into the next base-`p` slot `k₁`. -/
private def ahCarryShift (b : ℕ) : List ℕ → List ℕ
  | [] => if b = 0 then [] else [b]
  | c :: rest => (c + b) :: rest

private lemma ahCarryShift_weight (p b : ℕ) (rest : List ℕ) :
    ahListWeight p (ahCarryShift b rest) = b + ahListWeight p rest := by
  cases rest with
  | nil =>
      dsimp [ahCarryShift]
      split_ifs with hb
      · subst hb; simp [ahListWeight]
      · simp [ahListWeight]
  | cons c tl =>
      simp only [ahCarryShift, ahListWeight]
      omega

private lemma ahCarryShift_sum (b : ℕ) (rest : List ℕ) :
    (ahCarryShift b rest).sum = b + rest.sum := by
  cases rest with
  | nil =>
      dsimp [ahCarryShift]
      split_ifs with hb
      · subst hb; simp
      · simp
  | cons c tl =>
      simp only [ahCarryShift, List.sum_cons]
      omega

private lemma ahCarryShift_factVal_ge (q : ℕ) [Fact q.Prime] (b : ℕ) (rest : List ℕ) :
    ahListFactVal q rest ≤ ahListFactVal q (ahCarryShift b rest) := by
  cases rest with
  | nil => exact Nat.zero_le _
  | cons c tl =>
      simp only [ahCarryShift, ahListFactVal]
      have hdvd : c.factorial ∣ (c + b).factorial :=
        Nat.factorial_dvd_factorial (Nat.le_add_right c b)
      have hle : padicValNat q c.factorial ≤ padicValNat q (c + b).factorial :=
        (padicValNat_dvd_iff_le (Nat.factorial_ne_zero (c + b))).mp
          (dvd_trans (pow_padicValNat_dvd) hdvd)
      omega

private lemma digits_sum_pos_of_pos {q m : ℕ} (hm : 0 < m) :
    1 ≤ (q.digits m).sum := by
  have hof : ∀ L : List ℕ, L.sum = 0 → Nat.ofDigits q L = 0 := by
    intro L hsum
    induction L with
    | nil => rfl
    | cons d tl ih =>
        simp only [List.sum_cons, Nat.add_eq_zero_iff] at hsum
        rw [Nat.ofDigits_cons, hsum.1, ih hsum.2, mul_zero, add_zero]
  by_contra hlt
  have h0 : (q.digits m).sum = 0 := by omega
  have hm0 : m = 0 := by
    rw [← Nat.ofDigits_digits q m]
    exact hof (q.digits m) h0
  exact hm.ne' hm0

private lemma oddPrime_borrow_step_lt {p q d₀ b₀ : ℕ}
    (hp : Nat.Prime p) (hp_ne2 : p ≠ 2) (hq : Nat.Prime q) (hpq : p < q)
    (hd₀ : d₀ < p) (hb₀ : 1 ≤ b₀) :
    padicValNat q (d₀ + p * b₀).factorial < (p - 1) * b₀ := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne2
  have hq_ne2 : q ≠ 2 := by
    have hp2 : 2 ≤ p := hp.two_le
    omega
  have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq_ne2
  have hqp2 : p + 2 ≤ q := by omega
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    omega
  have hm_pos : 0 < d₀ + p * b₀ := by
    have hpb_pos : 0 < p * b₀ := Nat.mul_pos hp.pos (by omega)
    omega
  have hleg := sub_one_mul_padicValNat_factorial (p := q) (d₀ + p * b₀)
  have hdig1 : 1 ≤ (q.digits (d₀ + p * b₀)).sum :=
    digits_sum_pos_of_pos hm_pos
  have hq1_mul_le : (q - 1) * padicValNat q (d₀ + p * b₀).factorial ≤ d₀ + p * b₀ - 1 := by
    omega
  have hrhs_lt : d₀ + p * b₀ - 1 < (q - 1) * ((p - 1) * b₀) := by
    have h1 : d₀ + p * b₀ - 1 ≤ (p - 2) + p * b₀ := by omega
    have h2 : (p + 1) * ((p - 1) * b₀) ≤ (q - 1) * ((p - 1) * b₀) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : (p - 2) + p * b₀ < (p + 1) * ((p - 1) * b₀) := by
      have hp1 : 1 ≤ p := by omega
      have hp2 : 2 ≤ p := by omega
      have hp3Z : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
      have hbZ : (1 : ℤ) ≤ (b₀ : ℤ) := by exact_mod_cast hb₀
      zify [hp1, hp2]
      have hfac1 : (0 : ℤ) ≤ ((p : ℤ) - 3) * ((p : ℤ) + 2) + 5 := by nlinarith
      have hfac2 : (0 : ℤ) ≤ (b₀ : ℤ) - 1 := by linarith
      nlinarith [mul_nonneg hfac1 hfac2]
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h3 h2)
  have hmul_lt : (q - 1) * padicValNat q (d₀ + p * b₀).factorial < (q - 1) * ((p - 1) * b₀) :=
    lt_of_le_of_lt hq1_mul_le hrhs_lt
  exact (Nat.mul_lt_mul_left (by omega : 0 < q - 1)).mp hmul_lt

/-- **Universal Odd-Prime Artin–Hasse Cross-Prime Borrow Inequality**:
For every odd prime `p ≥ 3`, every prime `q > p`, every `M : ℕ`, and every exponent list `L` with
`ahListWeight p L = M`:
1. `(p.digits M).sum ≤ L.sum`;
2. `ahListFactVal q L ≤ L.sum - (p.digits M).sum`;
3. Whenever `L` contains a non-canonical entry `c ≥ p` (`∃ c ∈ L, p ≤ c`), **strict** inequality
   holds: `ahListFactVal q L < L.sum - (p.digits M).sum`. -/
theorem artinHasse_oddPrime_crossPrime_borrow_bound {p q : ℕ}
    (hp : Nat.Prime p) (hp_ne2 : p ≠ 2) (hq : Nat.Prime q) (hpq : p < q) :
    ∀ (M : ℕ) (L : List ℕ), ahListWeight p L = M →
      (p.digits M).sum ≤ L.sum ∧
        ahListFactVal q L ≤ L.sum - (p.digits M).sum ∧
        ((∃ c ∈ L, p ≤ c) → ahListFactVal q L < L.sum - (p.digits M).sum) := by
  haveI : Fact q.Prime := ⟨hq⟩
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
      intro L hw
      by_cases hM0 : M = 0
      · subst hM0
        have hsum0 : L.sum = 0 := by
          have hle := ahListSum_le_weight hp.one_lt.le L
          omega
        have hall0 : ∀ c ∈ L, c = 0 := by
          clear * - hsum0
          induction L with
          | nil => intro _ h; cases h
          | cons a tl ihL =>
              simp only [List.sum_cons, Nat.add_eq_zero_iff] at hsum0
              intro c hc
              rcases List.mem_cons.mp hc with rfl | htl
              · exact hsum0.1
              · exact ihL hsum0.2 c htl
        have hfv0 : ahListFactVal q L = 0 := by
          clear * - hall0
          induction L with
          | nil => rfl
          | cons a tl ihL =>
              have ha0 : a = 0 := hall0 a (by simp)
              simp only [ahListFactVal, ha0, Nat.factorial_zero, padicValNat.one, zero_add]
              exact ihL fun c hc => hall0 c (by simp [hc])
        have hno_ge : ¬(∃ c ∈ L, p ≤ c) := by
          rintro ⟨c, hc, hpc⟩
          have hc0 := hall0 c hc
          have hp2 := hp.two_le
          omega
        simp [hsum0, hfv0, hno_ge]
      · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM0
        cases L with
        | nil =>
            simp [ahListWeight] at hw
            exact absurd hw.symm hM0
        | cons c₀ rest =>
            simp only [ahListWeight] at hw
            let d₀ : ℕ := c₀ % p
            let b₀ : ℕ := c₀ / p
            have hc₀_decomp : c₀ = d₀ + p * b₀ := (Nat.mod_add_div c₀ p).symm
            have hd₀_lt : d₀ < p := Nat.mod_lt c₀ hp.pos
            have hM_mod : M % p = d₀ := by
              have h1 : d₀ + p * (b₀ + ahListWeight p rest) = M := by
                calc d₀ + p * (b₀ + ahListWeight p rest)
                    = (d₀ + p * b₀) + p * ahListWeight p rest := by ring
                  _ = c₀ + p * ahListWeight p rest := by rw [← hc₀_decomp]
                  _ = M := hw
              rw [← h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd₀_lt]
            have hM_div : M / p = b₀ + ahListWeight p rest := by
              have h1 : d₀ + p * (b₀ + ahListWeight p rest) = M := by
                calc d₀ + p * (b₀ + ahListWeight p rest)
                    = (d₀ + p * b₀) + p * ahListWeight p rest := by ring
                  _ = c₀ + p * ahListWeight p rest := by rw [← hc₀_decomp]
                  _ = M := hw
              rw [← h1, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hd₀_lt, zero_add]
            let L' : List ℕ := ahCarryShift b₀ rest
            have hw' : ahListWeight p L' = M / p := by
              dsimp [L']
              rw [ahCarryShift_weight, hM_div]
            have hM'_lt : M / p < M := Nat.div_lt_self hM_pos hp.one_lt
            rcases ih (M / p) hM'_lt L' hw' with ⟨hdig_le', hfv_le', hfv_lt'⟩
            have hdig_M : (p.digits M).sum = d₀ + (p.digits (M / p)).sum := by
              rw [Nat.digits_def' hp.one_lt hM_pos, List.sum_cons, hM_mod]
            have hL'_sum : L'.sum = b₀ + rest.sum := ahCarryShift_sum b₀ rest
            have hL_sum : (c₀ :: rest).sum = d₀ + (p - 1) * b₀ + L'.sum := by
              have hpb : p * b₀ = (p - 1) * b₀ + b₀ := by
                calc p * b₀
                    = (p - 1 + 1) * b₀ := by rw [Nat.sub_add_cancel hp.one_lt.le]
                  _ = (p - 1) * b₀ + b₀ := by ring
              simp only [List.sum_cons]
              rw [hL'_sum, hc₀_decomp, hpb]
              ring
            have hdig_le : (p.digits M).sum ≤ (c₀ :: rest).sum := by
              omega
            have hdiff_eq :
                (c₀ :: rest).sum - (p.digits M).sum =
                  (p - 1) * b₀ + (L'.sum - (p.digits (M / p)).sum) := by
              omega
            have hfv_rest_le : ahListFactVal q rest ≤ ahListFactVal q L' :=
              ahCarryShift_factVal_ge q b₀ rest
            have hfv_cons :
                ahListFactVal q (c₀ :: rest) ≤
                  padicValNat q c₀.factorial + ahListFactVal q L' := by
              simp only [ahListFactVal]
              omega
            by_cases hb0 : b₀ = 0
            · have hc₀_eq : c₀ = d₀ := by rw [hc₀_decomp, hb0, mul_zero, add_zero]
              have hc₀_lt_q : c₀ < q := lt_trans (hc₀_eq ▸ hd₀_lt) hpq
              have hval_c₀ : padicValNat q c₀.factorial = 0 :=
                padicValNat.eq_zero_of_not_dvd (prime_not_dvd_factorial_of_gt hq hc₀_lt_q)
              have hL'_eq_rest : L' = rest := by
                dsimp [L']
                rw [hb0]
                cases rest <;> simp [ahCarryShift]
              refine ⟨hdig_le, ?_, ?_⟩
              · rw [hdiff_eq, hb0, mul_zero, zero_add]
                omega
              · rintro ⟨c, hc_mem, hpc⟩
                rcases List.mem_cons.mp hc_mem with rfl | hmem_rest
                · exfalso
                  have : c < p := hc₀_eq ▸ hd₀_lt
                  omega
                · have hex' : ∃ c ∈ L', p ≤ c := ⟨c, hL'_eq_rest ▸ hmem_rest, hpc⟩
                  have hlt := hfv_lt' hex'
                  rw [hdiff_eq, hb0, mul_zero, zero_add]
                  omega
            · have hb_ge1 : 1 ≤ b₀ := Nat.pos_of_ne_zero hb0
              have hstep_lt : padicValNat q c₀.factorial < (p - 1) * b₀ := by
                rw [hc₀_decomp]
                exact oddPrime_borrow_step_lt hp hp_ne2 hq hpq hd₀_lt hb_ge1
              have hstrict : ahListFactVal q (c₀ :: rest) < (c₀ :: rest).sum - (p.digits M).sum := by
                rw [hdiff_eq]
                omega
              exact ⟨hdig_le, le_of_lt hstrict, fun _ => hstrict⟩

/-- Fixed-length enumeration of all Artin–Hasse exponent lists `L` of length `len` and
Horner base-`p` weight `ahListWeight p L = M`. -/
def ahFixedLenPartitions (p : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | len + 1, M =>
      (List.range (M + 1)).flatMap fun c =>
        if (M - c) % p = 0 then
          (ahFixedLenPartitions p len ((M - c) / p)).map (fun rest => c :: rest)
        else []

/-- Canonical base-`p` digit list of fixed length `len` (padded with trailing zeros). -/
def ahCanonicalFixedDigits (p : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | len + 1, M => (M % p) :: ahCanonicalFixedDigits p len (M / p)

/-- Uniformly `p^((n - 1) * len)`-cleared natural-number Artin–Hasse term for partition `L`. -/
def ahScaledTerm (p n len : ℕ) (L : List ℕ) : ℕ :=
  ahClearedCoeff (n - 1) L * n ^ L.sum * p ^ ((n - 1) * len - ahPowExp L)

/-- Total `p^((n - 1) * len)`-cleared natural-number Artin–Hasse tree count
`p^((n - 1) * len) * τ_p(n)`. -/
def ahScaledTreeSum (p n len : ℕ) : ℕ :=
  ((ahFixedLenPartitions p len (n - 1)).map (ahScaledTerm p n len)).sum

/-- Exact rational Artin–Hasse tree count `τ_p(n) = (n - 1)! [w^(n - 1)] E_p(w)^n` at truncation
length `len` (`n - 1 < p ^ len`). -/
def ahLagrangeTreeRat (p n len : ℕ) : ℚ :=
  (ahScaledTreeSum p n len : ℚ) / ((p : ℚ) ^ ((n - 1) * len))

private lemma mem_ahFixedLenPartitions_iff {p : ℕ} (hp : 0 < p) :
    ∀ (len M : ℕ) (L : List ℕ),
      L ∈ ahFixedLenPartitions p len M ↔ L.length = len ∧ ahListWeight p L = M := by
  intro len
  induction len with
  | zero =>
      intro M L
      cases M with
      | zero =>
          simp only [ahFixedLenPartitions, List.mem_singleton]
          refine ⟨fun h => by subst h; simp [ahListWeight], fun ⟨hlen, _⟩ => ?_⟩
          exact List.eq_nil_of_length_eq_zero hlen
      | succ m =>
          simp only [ahFixedLenPartitions, List.not_mem_nil, false_iff]
          rintro ⟨hlen, hw⟩
          have hnil := List.eq_nil_of_length_eq_zero hlen
          subst hnil
          simp [ahListWeight] at hw
  | succ len ih =>
      intro M L
      simp only [ahFixedLenPartitions, List.mem_flatMap, List.mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨c, hc_lt, hmem⟩
        split_ifs at hmem with hmod
        · rw [List.mem_map] at hmem
          rcases hmem with ⟨rest, hrest_mem, rfl⟩
          rcases (ih ((M - c) / p) rest).mp hrest_mem with ⟨hlen_r, hw_r⟩
          refine ⟨by simp [hlen_r], ?_⟩
          simp only [ahListWeight, hw_r]
          have hc_le : c ≤ M := Nat.le_of_lt_succ hc_lt
          have hdiv_mul : p * ((M - c) / p) = M - c :=
            Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
          omega
        · simp at hmem
      · rintro ⟨hlen, hw⟩
        cases L with
        | nil => simp at hlen
        | cons c rest =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            simp only [ahListWeight] at hw
            have hc_le : c ≤ M := by omega
            have hsub : M - c = p * ahListWeight p rest := by omega
            have hmod : (M - c) % p = 0 := by rw [hsub, Nat.mul_mod_right]
            have hdiv : (M - c) / p = ahListWeight p rest := by
              rw [hsub, Nat.mul_div_right _ hp]
            refine ⟨c, Nat.lt_succ_of_le hc_le, ?_⟩
            rw [if_pos hmod, List.mem_map]
            exact ⟨rest, (ih _ rest).mpr ⟨hlen, hdiv.symm⟩, rfl⟩

private lemma list_nodup_append_disj {α : Type*} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hdisj : ∀ x ∈ l₁, x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a tl ih =>
      rw [List.nodup_cons] at h₁
      simp only [List.cons_append, List.nodup_cons, List.mem_append]
      refine ⟨fun h => ?_, ih h₁.2 fun x hx => hdisj x (by simp [hx])⟩
      rcases h with htl | hl₂
      · exact h₁.1 htl
      · exact hdisj a (by simp) hl₂

private lemma list_nodup_flatMap_disj {α β : Type*} {xs : List α} (f : α → List β)
    (hxs : xs.Nodup)
    (hf : ∀ x ∈ xs, (f x).Nodup)
    (hdisj : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, x₁ ≠ x₂ → ∀ y, y ∈ f x₁ → y ∈ f x₂ → False) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      rw [List.nodup_cons] at hxs
      rw [List.flatMap_cons]
      refine list_nodup_append_disj (hf a (by simp))
        (ih hxs.2 (fun x hx => hf x (by simp [hx]))
          (fun x₁ hx₁ x₂ hx₂ => hdisj x₁ (by simp [hx₁]) x₂ (by simp [hx₂]))) ?_
      intro y hya hytl
      rw [List.mem_flatMap] at hytl
      rcases hytl with ⟨b, hbtl, hyb⟩
      have hab : a ≠ b := fun h => hxs.1 (h ▸ hbtl)
      exact hdisj a (by simp) b (by simp [hbtl]) hab y hya hyb

private lemma nodup_ahFixedLenPartitions (p : ℕ) :
    ∀ (len M : ℕ), (ahFixedLenPartitions p len M).Nodup := by
  intro len
  induction len with
  | zero =>
      intro M
      cases M <;> simp [ahFixedLenPartitions]
  | succ len ih =>
      intro M
      simp only [ahFixedLenPartitions]
      refine list_nodup_flatMap_disj _ List.nodup_range ?_ ?_
      · intro c _
        split_ifs
        · exact (ih ((M - c) / p)).map fun _ _ h => (List.cons.inj h).2
        · exact List.nodup_nil
      · intro c₁ _ c₂ _ hne L h₁ h₂
        split_ifs at h₁ with hm₁ <;> [skip; simp at h₁]
        split_ifs at h₂ with hm₂ <;> [skip; simp at h₂]
        rw [List.mem_map] at h₁ h₂
        rcases h₁ with ⟨r₁, _, rfl⟩
        rcases h₂ with ⟨r₂, _, heq⟩
        exact hne (List.cons.inj heq).1.symm

private lemma ahCanonicalFixedDigits_props {p : ℕ} (hp : 1 < p) :
    ∀ (len M : ℕ), M < p ^ len →
      (ahCanonicalFixedDigits p len M).length = len ∧
        ahListWeight p (ahCanonicalFixedDigits p len M) = M ∧
        (ahCanonicalFixedDigits p len M).sum = (p.digits M).sum ∧
        (∀ c ∈ ahCanonicalFixedDigits p len M, c < p) ∧
        (∀ L : List ℕ, L.length = len → ahListWeight p L = M →
          (∀ c ∈ L, c < p) → L = ahCanonicalFixedDigits p len M) := by
  intro len
  induction len with
  | zero =>
      intro M hM
      rw [pow_zero] at hM
      have hM0 : M = 0 := by omega
      subst hM0
      refine ⟨rfl, rfl, by simp [ahCanonicalFixedDigits], by simp [ahCanonicalFixedDigits], ?_⟩
      intro L hlen _ _
      exact List.eq_nil_of_length_eq_zero hlen
  | succ len ih =>
      intro M hM
      have hdiv_lt : M / p < p ^ len := by
        rw [Nat.div_lt_iff_lt_mul hp.pos]
        simpa [pow_succ, mul_comm] using hM
      rcases ih (M / p) hdiv_lt with ⟨hlen', hw', hsum', hlt', huniq'⟩
      refine ⟨by simp [ahCanonicalFixedDigits, hlen'], ?_, ?_, ?_, ?_⟩
      · simp only [ahCanonicalFixedDigits, ahListWeight, hw']
        exact Nat.mod_add_div M p
      · simp only [ahCanonicalFixedDigits, List.sum_cons, hsum']
        by_cases hM0 : M = 0
        · subst hM0; simp
        · rw [Nat.digits_def' hp (Nat.pos_of_ne_zero hM0), List.sum_cons]
      · intro c hc
        simp only [ahCanonicalFixedDigits, List.mem_cons] at hc
        rcases hc with rfl | hrest
        · exact Nat.mod_lt M hp.pos
        · exact hlt' c hrest
      · intro L hlenL hwL hltL
        cases L with
        | nil => simp at hlenL
        | cons c rest =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlenL
            simp only [ahListWeight] at hwL
            have hc_lt : c < p := hltL c (by simp)
            have hc_eq : c = M % p := by
              rw [← hwL, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc_lt]
            have hw_rest : ahListWeight p rest = M / p := by
              rw [← hwL, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hc_lt, zero_add]
            rw [ahCanonicalFixedDigits, hc_eq,
              huniq' rest hlenL hw_rest (fun x hx => hltL x (by simp [hx]))]

private def listEraseFirst {α : Type*} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | a :: tl => if a = x then tl else a :: listEraseFirst x tl

private lemma list_sum_extract_first {α : Type*} [DecidableEq α]
    {L : List α} {x : α} (hx : x ∈ L) (f : α → ℕ) :
    (L.map f).sum = f x + ((listEraseFirst x L).map f).sum := by
  induction L with
  | nil => cases hx
  | cons a tl ih =>
      simp only [listEraseFirst]
      by_cases hax : a = x
      · subst hax
        simp
      · have hx_tl : x ∈ tl := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
        rw [if_neg hax]
        simp only [List.map_cons, List.sum_cons, ih hx_tl]
        omega

private lemma mem_listEraseFirst_of_nodup {α : Type*} [DecidableEq α]
    {L : List α} (hnodup : L.Nodup) {x y : α} (hy : y ∈ listEraseFirst x L) :
    y ≠ x ∧ y ∈ L := by
  induction L with
  | nil => simp [listEraseFirst] at hy
  | cons a tl ih =>
      rw [List.nodup_cons] at hnodup
      simp only [listEraseFirst] at hy
      by_cases hax : a = x
      · subst hax
        simp only [↓reduceIte] at hy
        refine ⟨fun hyx => hnodup.1 (hyx ▸ hy), List.mem_cons_of_mem a hy⟩
      · rw [if_neg hax, List.mem_cons] at hy
        rcases hy with rfl | hytl
        · exact ⟨hax, by simp⟩
        · rcases ih hnodup.2 hytl with ⟨hne, hmem⟩
          exact ⟨hne, List.mem_cons_of_mem a hmem⟩

private lemma nodup_listEraseFirst {α : Type*} [DecidableEq α]
    {L : List α} (hnodup : L.Nodup) (x : α) : (listEraseFirst x L).Nodup := by
  induction L with
  | nil => simp [listEraseFirst]
  | cons a tl ih =>
      rw [List.nodup_cons] at hnodup
      simp only [listEraseFirst]
      split_ifs with hax
      · exact hnodup.2
      · rw [List.nodup_cons]
        refine ⟨fun hmem => hnodup.1 (mem_listEraseFirst_of_nodup hnodup.2 hmem).2, ih hnodup.2⟩

/-- **Universal Odd-Prime Artin–Hasse Cross-Prime Digit-Sum Valuation Law**:
For every odd prime `p ≥ 3` (`p ≠ 2`), every prime `q > p`, every `n ≥ 1` divisible by `q`
(`q ∣ n`), and every truncation length `len` with `n - 1 < p ^ len`:
1. `ahScaledTreeSum p n len ≠ 0`;
2. `padicValNat q (ahScaledTreeSum p n len) =
      padicValNat q (n - 1).factorial + (p.digits (n - 1)).sum * padicValNat q n`;
3. For the reduced rational Artin–Hasse tree count `τ_p(n) = ahLagrangeTreeRat p n len`,
   `¬(q ∣ (ahLagrangeTreeRat p n len).den)` and
   `padicValNat q (ahLagrangeTreeRat p n len).num.natAbs =
      padicValNat q (n - 1).factorial + (p.digits (n - 1)).sum * padicValNat q n`. -/
theorem artinHasse_crossPrime_digitSum_valuation_law {p q n len : ℕ}
    (hp : Nat.Prime p) (hp_ne2 : p ≠ 2) (hq : Nat.Prime q) (hpq : p < q)
    (hn : 1 ≤ n) (hq_dvd_n : q ∣ n) (hlen : n - 1 < p ^ len) :
    let V_target : ℕ :=
      padicValNat q (n - 1).factorial + (p.digits (n - 1)).sum * padicValNat q n
    ahScaledTreeSum p n len ≠ 0 ∧
      padicValNat q (ahScaledTreeSum p n len) = V_target ∧
      ¬(q ∣ (ahLagrangeTreeRat p n len).den) ∧
      padicValNat q (ahLagrangeTreeRat p n len).num.natAbs = V_target := by
  haveI : Fact q.Prime := ⟨hq⟩
  intro V_target
  let M : ℕ := n - 1
  have hn_ne0 : n ≠ 0 := by omega
  have hvq_n_ge1 : 1 ≤ padicValNat q n :=
    one_le_padicValNat_of_dvd hn_ne0 hq_dvd_n
  have hcop_qp : Nat.Coprime q p :=
    hq.coprime_iff_not_dvd.mpr fun hdvd =>
      (hpq.ne' (hp.eq_one_or_self_of_dvd q hdvd |>.resolve_left hq.ne_one))
  -- Helper: exact `q`-adic valuation of any partition term `ahScaledTerm p n len L`
  have hterm_pos_and_val : ∀ L : List ℕ, ahListWeight p L = M →
      0 < ahScaledTerm p n len L ∧
        padicValNat q (ahScaledTerm p n len L) + ahListFactVal q L =
          padicValNat q M.factorial + L.sum * padicValNat q n := by
    intro L hwL
    rcases (artinHasse_smallPrime_sieve_clearedCoeff hp.two_le L hwL).1 with ⟨hmul_fac, _⟩
    have hcl_pos : 0 < ahClearedCoeff M L := by
      by_contra h0
      have hcl0 : ahClearedCoeff M L = 0 := by omega
      rw [hcl0, zero_mul] at hmul_fac
      exact Nat.factorial_ne_zero M hmul_fac.symm
    have hnpow_pos : 0 < n ^ L.sum := Nat.pow_pos (by omega)
    have hppow_pos : 0 < p ^ (M * len - ahPowExp L) := Nat.pow_pos hp.pos
    have hpos : 0 < ahScaledTerm p n len L := by
      unfold ahScaledTerm
      exact Nat.mul_pos (Nat.mul_pos hcl_pos hnpow_pos) hppow_pos
    have hfp_val : padicValNat q (ahListFactProd L) = ahListFactVal q L := by
      clear * -
      induction L with
      | nil => simp [ahListFactProd, ahListFactVal]
      | cons c rest ih =>
          rw [ahListFactProd, List.map_cons, List.prod_cons, ahListFactVal]
          change padicValNat q (c.factorial * ahListFactProd rest) = _
          rw [padicValNat.mul (Nat.factorial_ne_zero c) (ahListFactProd_pos rest).ne', ih]
    have hcl_val : padicValNat q (ahClearedCoeff M L) + ahListFactVal q L =
        padicValNat q M.factorial := by
      have h1 := congrArg (padicValNat q) hmul_fac
      rw [padicValNat.mul hcl_pos.ne' (ahListFactProd_pos L).ne', hfp_val] at h1
      exact h1
    have hppow_val : padicValNat q (p ^ (M * len - ahPowExp L)) = 0 := by
      refine padicValNat.eq_zero_of_not_dvd fun hdvd => ?_
      exact not_lt_of_ge (Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow hdvd)) hpq
    have hterm_val :
        padicValNat q (ahScaledTerm p n len L) =
          padicValNat q (ahClearedCoeff M L) + L.sum * padicValNat q n := by
      unfold ahScaledTerm
      change padicValNat q (ahClearedCoeff M L * n ^ L.sum * p ^ (M * len - ahPowExp L)) = _
      rw [padicValNat.mul (Nat.mul_pos hcl_pos hnpow_pos).ne' hppow_pos.ne',
        hppow_val, add_zero, padicValNat.mul hcl_pos.ne' hnpow_pos.ne',
        padicValNat.pow L.sum hn_ne0]
    exact ⟨hpos, by omega⟩
  -- Canonical partition `L_can`
  let L_can : List ℕ := ahCanonicalFixedDigits p len M
  rcases ahCanonicalFixedDigits_props hp.one_lt len M hlen with
    ⟨hcan_len, hcan_w, hcan_sum, hcan_lt, hcan_uniq⟩
  have hcan_mem : L_can ∈ ahFixedLenPartitions p len M :=
    (mem_ahFixedLenPartitions_iff hp.pos len M L_can).mpr ⟨hcan_len, hcan_w⟩
  have hcan_fv0 : ahListFactVal q L_can = 0 := by
    have hall_lt_q : ∀ c ∈ L_can, c < q := fun c hc => lt_trans (hcan_lt c hc) hpq
    have hfv_zero_of_lt : ∀ L : List ℕ, (∀ c ∈ L, c < q) → ahListFactVal q L = 0 := by
      intro L hL
      induction L with
      | nil => rfl
      | cons c rest ih =>
          simp only [ahListFactVal]
          have hc0 : padicValNat q c.factorial = 0 :=
            padicValNat.eq_zero_of_not_dvd
              (prime_not_dvd_factorial_of_gt hq (hL c (by simp)))
          rw [hc0, zero_add, ih (fun x hx => hL x (by simp [hx]))]
    exact hfv_zero_of_lt L_can hall_lt_q
  rcases hterm_pos_and_val L_can hcan_w with ⟨hcan_pos, hcan_val_eq⟩
  rw [hcan_fv0, add_zero, hcan_sum] at hcan_val_eq
  -- Every other partition `L ≠ L_can` has valuation `≥ V_target + 1`
  have hother_dvd : ∀ L ∈ listEraseFirst L_can (ahFixedLenPartitions p len M),
      q ^ (V_target + 1) ∣ ahScaledTerm p n len L := by
    intro L hL_er
    rcases mem_listEraseFirst_of_nodup (nodup_ahFixedLenPartitions p len M) hL_er with
      ⟨hL_ne, hL_mem⟩
    rcases (mem_ahFixedLenPartitions_iff hp.pos len M L).mp hL_mem with ⟨hL_len, hL_w⟩
    have hex_ge : ∃ c ∈ L, p ≤ c := by
      by_contra hno
      push_neg at hno
      exact hL_ne (hcan_uniq L hL_len hL_w hno)
    rcases artinHasse_oddPrime_crossPrime_borrow_bound hp hp_ne2 hq hpq M L hL_w with
      ⟨hdig_le, _, hstrict_fn⟩
    have hfv_lt : ahListFactVal q L < L.sum - (p.digits M).sum := hstrict_fn hex_ge
    rcases hterm_pos_and_val L hL_w with ⟨hL_pos, hL_val_eq⟩
    have hgain : (L.sum - (p.digits M).sum) ≤ (L.sum - (p.digits M).sum) * padicValNat q n :=
      Nat.le_mul_of_pos_right _ hvq_n_ge1
    have hmul_sub :
        (L.sum - (p.digits M).sum) * padicValNat q n =
          L.sum * padicValNat q n - (p.digits M).sum * padicValNat q n :=
      Nat.sub_mul L.sum (p.digits M).sum (padicValNat q n)
    have hval_ge : V_target + 1 ≤ padicValNat q (ahScaledTerm p n len L) := by
      dsimp [V_target, M] at *
      omega
    exact dvd_trans (Nat.pow_dvd_pow q hval_ge) pow_padicValNat_dvd
  -- Combine `L_can` with `listEraseFirst L_can`
  have hsplit_sum :
      ahScaledTreeSum p n len =
        ahScaledTerm p n len L_can +
          ((listEraseFirst L_can (ahFixedLenPartitions p len M)).map
            (ahScaledTerm p n len)).sum := by
    unfold ahScaledTreeSum
    exact list_sum_extract_first hcan_mem (ahScaledTerm p n len)
  have htot_pos : 0 < ahScaledTreeSum p n len := by
    rw [hsplit_sum]; omega
  have hrest_dvd :
      q ^ (V_target + 1) ∣
        ((listEraseFirst L_can (ahFixedLenPartitions p len M)).map
          (ahScaledTerm p n len)).sum := by
    refine List.dvd_sum fun x hx => ?_
    rw [List.mem_map] at hx
    rcases hx with ⟨L, hL, rfl⟩
    exact hother_dvd L hL
  have hcan_dvd : q ^ V_target ∣ ahScaledTerm p n len L_can := by
    have h1 : V_target = padicValNat q (ahScaledTerm p n len L_can) := hcan_val_eq.symm
    rw [h1]
    exact pow_padicValNat_dvd
  have hcan_not_dvd : ¬(q ^ (V_target + 1) ∣ ahScaledTerm p n len L_can) := by
    intro hdvd
    have hle := (padicValNat_dvd_iff_le hcan_pos.ne').mp hdvd
    dsimp [V_target, M] at *
    omega
  have htot_dvd : q ^ V_target ∣ ahScaledTreeSum p n len := by
    rw [hsplit_sum]
    exact dvd_add hcan_dvd (dvd_trans (Nat.pow_dvd_pow q (Nat.le_succ V_target)) hrest_dvd)
  have htot_not_dvd : ¬(q ^ (V_target + 1) ∣ ahScaledTreeSum p n len) := by
    rw [hsplit_sum]
    intro hdvd
    exact hcan_not_dvd ((Nat.dvd_add_iff_left hrest_dvd).mpr hdvd)
  have htot_val : padicValNat q (ahScaledTreeSum p n len) = V_target := by
    have hge : V_target ≤ padicValNat q (ahScaledTreeSum p n len) :=
      (padicValNat_dvd_iff_le htot_pos.ne').mp htot_dvd
    have hnot_ge : ¬(V_target + 1 ≤ padicValNat q (ahScaledTreeSum p n len)) := fun h =>
      htot_not_dvd ((padicValNat_dvd_iff_le htot_pos.ne').mpr h)
    omega
  -- Deduce reduced-rational numerator & denominator properties
  let R_rat : ℚ := ahLagrangeTreeRat p n len
  have hrat_eq :
      (R_rat.num.natAbs : ℕ) * p ^ (M * len) = ahScaledTreeSum p n len * R_rat.den := by
    have hcast : (R_rat : ℚ) = (ahScaledTreeSum p n len : ℚ) / ((p : ℚ) ^ (M * len)) := rfl
    have hnum_den : (R_rat.num : ℚ) / (R_rat.den : ℚ) =
        (ahScaledTreeSum p n len : ℚ) / ((p : ℚ) ^ (M * len)) := by
      rw [Rat.num_div_den]
      exact hcast
    have hden_ne : (R_rat.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr R_rat.den_nz
    have hp_ne : ((p : ℚ) ^ (M * len)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hcross : (R_rat.num : ℚ) * ((p : ℚ) ^ (M * len)) =
        (ahScaledTreeSum p n len : ℚ) * (R_rat.den : ℚ) := by
      exact (div_eq_div_iff hden_ne hp_ne).mp hnum_den
    have hR_pos : 0 < R_rat :=
      div_pos (Nat.cast_pos.mpr htot_pos) (pow_pos (Nat.cast_pos.mpr hp.pos) _)
    have hnum_nn : 0 ≤ R_rat.num := Rat.num_nonneg.mpr hR_pos.le
    have hnum_cast : (R_rat.num.natAbs : ℚ) = (R_rat.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_nn]
    rw [← hnum_cast] at hcross
    exact_mod_cast hcross
  have hden_dvd_ppow : R_rat.den ∣ p ^ (M * len) := by
    have hdvd : R_rat.den ∣ R_rat.num.natAbs * p ^ (M * len) :=
      ⟨ahScaledTreeSum p n len, by rw [hrat_eq, mul_comm]⟩
    have hcop_num : Nat.Coprime R_rat.den R_rat.num.natAbs := R_rat.reduced.symm
    exact hcop_num.dvd_of_dvd_mul_left hdvd
  have hq_not_dvd_den : ¬(q ∣ R_rat.den) := fun hqd =>
    not_lt_of_ge (Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow (dvd_trans hqd hden_dvd_ppow))) hpq
  have hnum_ne0 : R_rat.num.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hrat_eq
    exact (Nat.mul_ne_zero htot_pos.ne' R_rat.den_nz) hrat_eq.symm
  have hppow_val0 : padicValNat q (p ^ (M * len)) = 0 :=
    padicValNat.eq_zero_of_not_dvd fun hd =>
      not_lt_of_ge (Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow hd)) hpq
  have hden_val0 : padicValNat q R_rat.den = 0 :=
    padicValNat.eq_zero_of_not_dvd hq_not_dvd_den
  have hval_cross := congrArg (padicValNat q) hrat_eq
  rw [padicValNat.mul hnum_ne0 (pow_ne_zero _ hp.ne_zero),
    padicValNat.mul htot_pos.ne' R_rat.den_nz,
    hppow_val0, hden_val0, add_zero, add_zero, htot_val] at hval_cross
  exact ⟨htot_pos.ne', htot_val, hq_not_dvd_den, hval_cross⟩

private def factVal3Bounded (c : ℕ) : ℕ :=
  c / 3 + c / 9 + c / 27

private def singleVal3Bounded (k : ℕ) : ℕ :=
  (if k % 3 = 0 then 1 else 0) + (if k % 9 = 0 then 1 else 0) + (if k % 27 = 0 then 1 else 0)

private lemma singleVal3Bounded_eq_padicValNat {k : ℕ} (hk1 : 1 ≤ k) (hk38 : k ≤ 38) :
    singleVal3Bounded k = padicValNat 3 k := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  by_cases h3 : k % 3 = 0
  · by_cases h9 : k % 9 = 0
    · by_cases h27 : k % 27 = 0
      · have hk27 : k = 27 := by omega
        subst hk27
        have h27_eq : (27 : ℕ) = 3 ^ 3 := rfl
        rw [h27_eq, padicValNat.prime_pow]
        rfl
      · have hq_eq : k = 3 ^ 2 * (k / 9) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h9)).symm
        have hq_ne : k / 9 ≠ 0 := by omega
        have hnot3 : ¬(3 ∣ k / 9) := by omega
        have hv : padicValNat 3 k = 2 := by
          nth_rw 1 [hq_eq]
          rw [padicValNat.mul (by decide) hq_ne, padicValNat.prime_pow,
            padicValNat.eq_zero_of_not_dvd hnot3, add_zero]
        have hs : singleVal3Bounded k = 2 := by simp [singleVal3Bounded, h3, h9, h27]
        omega
    · have hq_eq : k = 3 * (k / 3) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3)).symm
      have hq_ne : k / 3 ≠ 0 := by omega
      have hnot3 : ¬(3 ∣ k / 3) := by omega
      have hv : padicValNat 3 k = 1 := by
        nth_rw 1 [hq_eq]
        rw [padicValNat.mul (by decide) hq_ne, padicValNat.self (by decide),
          padicValNat.eq_zero_of_not_dvd hnot3, add_zero]
      have hs : singleVal3Bounded k = 1 := by simp [singleVal3Bounded, h3, h9, show k % 27 ≠ 0 by omega]
      omega
  · have hnot3 : ¬(3 ∣ k) := fun hd => h3 (Nat.mod_eq_zero_of_dvd hd)
    have hv : padicValNat 3 k = 0 := padicValNat.eq_zero_of_not_dvd hnot3
    have hs : singleVal3Bounded k = 0 := by
      simp [singleVal3Bounded, h3, show k % 9 ≠ 0 by omega, show k % 27 ≠ 0 by omega]
    omega

private lemma factVal3Bounded_eq_padicValNat {c : ℕ} (hc : c ≤ 38) :
    factVal3Bounded c = padicValNat 3 c.factorial := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  induction c with
  | zero => simp [factVal3Bounded]
  | succ m ih =>
      have hm : m ≤ 38 := by omega
      rw [Nat.factorial_succ,
        padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), ← ih hm,
        ← singleVal3Bounded_eq_padicValNat (Nat.succ_pos m) hc]
      have hstep : ∀ x : Fin 38,
          factVal3Bounded (x.1 + 1) = singleVal3Bounded (x.1 + 1) + factVal3Bounded x.1 := by
        decide
      exact hstep ⟨m, by omega⟩

/-- **Sharp `p = 2` Parity Failure of the Cross-Prime Digit-Sum Law (`p = 2, q = 3, n = 39`)**:
At `p = 2, q = 3, n = 39` (`M = 38 < 2^6`, `(2.digits 38).sum = 3`), the odd-prime formula
predicts `padicValNat 3 (Nat.factorial 38) + (2.digits 38).sum * padicValNat 3 39 = 17 + 3 * 1 = 20`,
whereas the canonical binary partition `[0, 1, 1, 0, 0, 1]` and single-borrow partition
`[0, 3, 0, 0, 0, 1]` tie at `v_3 = 20` and cancel (`2 + 13 = 15`), forcing
`3^21 ∣ ahScaledTreeSum 2 39 6`, `21 ≤ padicValNat 3 (ahScaledTreeSum 2 39 6)`, and
`padicValNat 3 (ahScaledTreeSum 2 39 6) ≠ 20`. -/
theorem artinHasse_evenPrime_two_three_thirtyNine_counterexample :
    38 < 2 ^ 6 ∧
      padicValNat 3 (Nat.factorial 38) + (Nat.digits 2 38).sum * padicValNat 3 39 = 20 ∧
      3 ^ 21 ∣ ahScaledTreeSum 2 39 6 ∧
      21 ≤ padicValNat 3 (ahScaledTreeSum 2 39 6) ∧
      padicValNat 3 (ahScaledTreeSum 2 39 6) ≠
        padicValNat 3 (Nat.factorial 38) + (Nat.digits 2 38).sum * padicValNat 3 39 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hv38 : padicValNat 3 (Nat.factorial 38) = 17 := by
    rw [← factVal3Bounded_eq_padicValNat le_rfl]
    rfl
  have hv39 : padicValNat 3 39 = 1 := by
    have h39 : (39 : ℕ) = 3 * 13 := rfl
    have hnot13 : ¬(3 ∣ 13) := by decide
    rw [h39, padicValNat.mul (by decide) (by decide), padicValNat.self (by decide),
      padicValNat.eq_zero_of_not_dvd hnot13, add_zero]
  have hdig38 : (Nat.digits 2 38).sum = 3 := by
    iterate 6 rw [Nat.digits_def' (by decide) (by decide)]
    change ([0, 1, 1, 0, 0, 1] ++ Nat.digits 2 0).sum = 3
    rw [Nat.digits_zero]
    rfl
  have hpred :
      padicValNat 3 (Nat.factorial 38) + (Nat.digits 2 38).sum * padicValNat 3 39 = 20 := by
    rw [hv38, hdig38, hv39]
  let L₁ : List ℕ := [0, 1, 1, 0, 0, 1]
  let L₂ : List ℕ := [0, 3, 0, 0, 0, 1]
  have hmem₁ : L₁ ∈ ahFixedLenPartitions 2 6 38 := by decide
  have hnodup : (ahFixedLenPartitions 2 6 38).Nodup := nodup_ahFixedLenPartitions 2 6 38
  have hmem₂ : L₂ ∈ listEraseFirst L₁ (ahFixedLenPartitions 2 6 38) := by decide
  let restList : List (List ℕ) :=
    listEraseFirst L₂ (listEraseFirst L₁ (ahFixedLenPartitions 2 6 38))
  have hsplit :
      ahScaledTreeSum 2 39 6 =
        (ahScaledTerm 2 39 6 L₁ + ahScaledTerm 2 39 6 L₂) +
          (restList.map (ahScaledTerm 2 39 6)).sum := by
    unfold ahScaledTreeSum
    have hs1 := list_sum_extract_first hmem₁ (ahScaledTerm 2 39 6)
    have hs2 := list_sum_extract_first hmem₂ (ahScaledTerm 2 39 6)
    change ((ahFixedLenPartitions 2 6 38).map (ahScaledTerm 2 39 6)).sum = _
    dsimp [restList]
    omega
  -- 1. Check the cancelled pair `L₁` and `L₂` explicitly:
  have hpair_pos_and_dvd :
      0 < ahScaledTerm 2 39 6 L₁ + ahScaledTerm 2 39 6 L₂ ∧
        3 ^ 21 ∣ ahScaledTerm 2 39 6 L₁ + ahScaledTerm 2 39 6 L₂ := by
    have hfac1 : ahListFactProd L₁ = 1 := by decide
    have hfac2 : ahListFactProd L₂ = 6 := by decide
    have hpow1 : ahPowExp L₁ = 8 := by decide
    have hpow2 : ahPowExp L₂ = 8 := by decide
    have hsum1 : L₁.sum = 3 := by decide
    have hsum2 : L₂.sum = 4 := by decide
    have h6_dvd_38 : 6 ∣ Nat.factorial 38 := by
      have h3 : (6 : ℕ) = Nat.factorial 3 := rfl
      rw [h3]
      exact Nat.factorial_dvd_factorial (by decide : 3 ≤ 38)
    let Q38 : ℕ := Nat.factorial 38 / 6
    have h38_eq : Nat.factorial 38 = Q38 * 6 := (Nat.div_mul_cancel h6_dvd_38).symm
    have hQ38_pos : 0 < Q38 := by
      have hpos := Nat.factorial_pos 38
      omega
    have ht1 : ahScaledTerm 2 39 6 L₁ = Q38 * 6 * 39 ^ 3 * 2 ^ 220 := by
      unfold ahScaledTerm ahClearedCoeff
      rw [show 39 - 1 = 38 from rfl, hfac1, Nat.div_one, hsum1, hpow1, h38_eq]
    have ht2 : ahScaledTerm 2 39 6 L₂ = Q38 * 39 ^ 4 * 2 ^ 220 := by
      unfold ahScaledTerm ahClearedCoeff
      rw [show 39 - 1 = 38 from rfl, hfac2, hsum2, hpow2]
    have hpair_eq :
        ahScaledTerm 2 39 6 L₁ + ahScaledTerm 2 39 6 L₂ =
          Q38 * 39 ^ 3 * 2 ^ 220 * 45 := by
      rw [ht1, ht2]
      ring
    have hvQ38 : padicValNat 3 Q38 = 16 := by
      have h1 := congrArg (padicValNat 3) h38_eq
      have hv6 : padicValNat 3 6 = 1 := by
        have h6 : (6 : ℕ) = 3 * 2 := rfl
        rw [h6, padicValNat.mul (by decide) (by decide), padicValNat.self (by decide),
          padicValNat.eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), add_zero]
      rw [hv38, padicValNat.mul hQ38_pos.ne' (by decide), hv6] at h1
      omega
    have hdvdQ : 3 ^ 16 ∣ Q38 := hvQ38 ▸ pow_padicValNat_dvd
    have hdvd39 : 3 ^ 3 ∣ 39 ^ 3 := by decide
    have hdvd45 : 3 ^ 2 ∣ 45 := by decide
    have hdvd21 : 3 ^ 21 ∣ Q38 * 39 ^ 3 * 2 ^ 220 * 45 := by
      have h19 : 3 ^ 19 ∣ Q38 * 39 ^ 3 := by
        simpa using Nat.mul_dvd_mul hdvdQ hdvd39
      have h19' : 3 ^ 19 ∣ Q38 * 39 ^ 3 * 2 ^ 220 := dvd_mul_of_dvd_left h19 _
      simpa using Nat.mul_dvd_mul h19' hdvd45
    rw [hpair_eq]
    exact ⟨by positivity, hdvd21⟩
  -- 2. Algebraic Legendre + Diophantine verification across all remaining binary partitions of 38:
  have hleg3 : ∀ c : ℕ,
      2 * padicValNat 3 c.factorial ≤ c ∧
        (1 ≤ c → 2 * padicValNat 3 c.factorial ≤ c - 1) := by
    intro c
    have hl := sub_one_mul_padicValNat_factorial (p := 3) c
    refine ⟨by omega, fun hc => ?_⟩
    have hd : 1 ≤ (Nat.digits 3 c).sum := digits_sum_pos_of_pos hc
    omega
  have hv_le5 : ∀ c : ℕ, c ≤ 5 →
      padicValNat 3 c.factorial = if 3 ≤ c then 1 else 0 := by
    intro c hc
    rw [← factVal3Bounded_eq_padicValNat (by omega : c ≤ 38)]
    revert hc
    rcases c with _ | _ | _ | _ | _ | _ | c
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro hc; omega
  have hrest_dvd : 3 ^ 21 ∣ (restList.map (ahScaledTerm 2 39 6)).sum := by
    refine List.dvd_sum fun x hx => ?_
    rw [List.mem_map] at hx
    rcases hx with ⟨L, hL_rest, rfl⟩
    rcases mem_listEraseFirst_of_nodup (nodup_listEraseFirst hnodup L₁) hL_rest with
      ⟨hL_ne₂, hL_er1⟩
    rcases mem_listEraseFirst_of_nodup hnodup hL_er1 with ⟨hL_ne₁, hL_mem⟩
    rcases (mem_ahFixedLenPartitions_iff (by decide) 6 38 L).mp hL_mem with ⟨hL_len, hL_w⟩
    have hfast_L : 21 + ahListFactVal 3 L ≤ 17 + L.sum := by
      rcases L with _ | ⟨c₀, _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, _ | ⟨c₄, _ | ⟨c₅, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
      · simp at hL_len
      · simp at hL_len
      · simp at hL_len
      · simp at hL_len
      · simp at hL_len
      · simp at hL_len
      · have hw_lin : c₀ + 2 * c₁ + 4 * c₂ + 8 * c₃ + 16 * c₄ + 32 * c₅ = 38 := by
          simp only [ahListWeight] at hL_w
          omega
        by_cases hsum6 : 6 ≤ c₀ + c₁ + c₂ + c₃ + c₄ + c₅
        · have hb0 := (hleg3 c₀).1
          have hb1 := (hleg3 c₁).1
          have hb2 := (hleg3 c₂).1
          have hb3 := (hleg3 c₃).1
          have hb4 := (hleg3 c₄).1
          have hb5 := (hleg3 c₅).1
          have hpos_one :
              1 ≤ c₀ ∨ 1 ≤ c₁ ∨ 1 ≤ c₂ ∨ 1 ≤ c₃ ∨ 1 ≤ c₄ ∨ 1 ≤ c₅ := by omega
          simp only [ahListFactVal, List.sum_cons, List.sum_nil]
          rcases hpos_one with h | h | h | h | h | h
          · have hs := (hleg3 c₀).2 h; omega
          · have hs := (hleg3 c₁).2 h; omega
          · have hs := (hleg3 c₂).2 h; omega
          · have hs := (hleg3 c₃).2 h; omega
          · have hs := (hleg3 c₄).2 h; omega
          · have hs := (hleg3 c₅).2 h; omega
        · have hne1 : ¬(c₀ = 0 ∧ c₁ = 1 ∧ c₂ = 1 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 1) := by
            rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            exact hL_ne₁ rfl
          have hne2 : ¬(c₀ = 0 ∧ c₁ = 3 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 1) := by
            rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            exact hL_ne₂ rfl
          simp only [ahListFactVal, List.sum_cons, List.sum_nil]
          rw [hv_le5 c₀ (by omega), hv_le5 c₁ (by omega), hv_le5 c₂ (by omega),
            hv_le5 c₃ (by omega), hv_le5 c₄ (by omega), hv_le5 c₅ (by omega)]
          by_cases hall_lt3 :
              c₀ < 3 ∧ c₁ < 3 ∧ c₂ < 3 ∧ c₃ < 3 ∧ c₄ < 3 ∧ c₅ < 3
          · rcases hall_lt3 with ⟨h0, h1, h2, h3, h4, h5⟩
            rw [if_neg (by omega : ¬(3 ≤ c₀)), if_neg (by omega : ¬(3 ≤ c₁)),
              if_neg (by omega : ¬(3 ≤ c₂)), if_neg (by omega : ¬(3 ≤ c₃)),
              if_neg (by omega : ¬(3 ≤ c₄)), if_neg (by omega : ¬(3 ≤ c₅))]
            omega
          · have hex_ge3 :
                3 ≤ c₀ ∨ 3 ≤ c₁ ∨ 3 ≤ c₂ ∨ 3 ≤ c₃ ∨ 3 ≤ c₄ ∨ 3 ≤ c₅ := by omega
            rcases hex_ge3 with h | h | h | h | h | h
            · rw [if_pos h, if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
            · rw [if_neg (by omega), if_pos h, if_neg (by omega),
                if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
            · rw [if_neg (by omega), if_neg (by omega), if_pos h,
                if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
            · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_pos h, if_neg (by omega), if_neg (by omega)]; omega
            · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_pos h, if_neg (by omega)]; omega
            · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_neg (by omega), if_pos h]; omega
      · simp at hL_len
    rcases (artinHasse_smallPrime_sieve_clearedCoeff (by decide : 2 ≤ 2) L hL_w).1 with
      ⟨hmul_fac, _⟩
    have hcl_pos : 0 < ahClearedCoeff 38 L := by
      by_contra h0
      have hcl0 : ahClearedCoeff 38 L = 0 := by omega
      rw [hcl0, zero_mul] at hmul_fac
      exact Nat.factorial_ne_zero 38 hmul_fac.symm
    have hfp_val : padicValNat 3 (ahListFactProd L) = ahListFactVal 3 L := by
      clear * -
      induction L with
      | nil => simp [ahListFactProd, ahListFactVal]
      | cons c rest ih =>
          change padicValNat 3 (c.factorial * ahListFactProd rest) =
            padicValNat 3 c.factorial + ahListFactVal 3 rest
          rw [padicValNat.mul (Nat.factorial_ne_zero c) (ahListFactProd_pos rest).ne', ih]
    have hcl_val : padicValNat 3 (ahClearedCoeff 38 L) + ahListFactVal 3 L = 17 := by
      have h1 := congrArg (padicValNat 3) hmul_fac
      rw [hv38, padicValNat.mul hcl_pos.ne' (ahListFactProd_pos L).ne', hfp_val] at h1
      exact h1
    have hp2_val0 : padicValNat 3 (2 ^ (38 * 6 - ahPowExp L)) = 0 := by
      refine padicValNat.eq_zero_of_not_dvd fun hd => ?_
      have h32 : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow hd
      omega
    have hterm_pos : 0 < ahScaledTerm 2 39 6 L := by
      unfold ahScaledTerm
      exact Nat.mul_pos (Nat.mul_pos hcl_pos (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
    have hterm_val : padicValNat 3 (ahScaledTerm 2 39 6 L) =
        padicValNat 3 (ahClearedCoeff 38 L) + L.sum := by
      unfold ahScaledTerm
      change padicValNat 3 (ahClearedCoeff 38 L * 39 ^ L.sum * 2 ^ (38 * 6 - ahPowExp L)) = _
      rw [padicValNat.mul (Nat.mul_pos hcl_pos (Nat.pow_pos (by decide))).ne'
        (Nat.pow_pos (by decide)).ne', hp2_val0, add_zero,
        padicValNat.mul hcl_pos.ne' (Nat.pow_pos (by decide)).ne',
        padicValNat.pow L.sum (by decide), hv39, mul_one]
    have hge21 : 21 ≤ padicValNat 3 (ahScaledTerm 2 39 6 L) := by omega
    exact dvd_trans (Nat.pow_dvd_pow 3 hge21) pow_padicValNat_dvd
  have htot_pos : 0 < ahScaledTreeSum 2 39 6 := by
    rw [hsplit]
    exact Nat.add_pos_left hpair_pos_and_dvd.1 _
  have htot_dvd : 3 ^ 21 ∣ ahScaledTreeSum 2 39 6 := by
    rw [hsplit]; exact dvd_add hpair_pos_and_dvd.2 hrest_dvd
  have htot_ge21 : 21 ≤ padicValNat 3 (ahScaledTreeSum 2 39 6) :=
    (padicValNat_dvd_iff_le htot_pos.ne').mp htot_dvd
  exact ⟨by decide, hpred, htot_dvd, htot_ge21, by omega⟩

/-! ## Section 3. Schur-Complement Gram Monotonicity, Cut Submodularity, & Schur SOS Operator Bound -/

private def hcatCols {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℂ) (B : Matrix (Fin m) (Fin n₂) ℂ) :
    Matrix (Fin m) (Fin (n₁ + n₂)) ℂ :=
  (Matrix.of fun i (s : Fin n₁ ⊕ Fin n₂) => Sum.casesOn s (A i) (B i)).submatrix
    id finSumFinEquiv.symm

private lemma hcatCols_gram {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℂ) (B : Matrix (Fin m) (Fin n₂) ℂ) :
    (hcatCols A B) * (hcatCols A B).conjTranspose =
      A * A.conjTranspose + B * B.conjTranspose := by
  ext i j
  simp only [hcatCols, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, id_eq, Matrix.add_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp

private lemma conjTranspose_fromBlocks_eq {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₁) (Fin n₂) ℂ)
    (C : Matrix (Fin m₂) (Fin n₁) ℂ) (D : Matrix (Fin m₂) (Fin n₂) ℂ) :
    (Matrix.fromBlocks A B C D).conjTranspose =
      Matrix.fromBlocks A.conjTranspose C.conjTranspose B.conjTranspose D.conjTranspose := by
  ext (i | i) (j | j) <;> rfl

private lemma complex_gram_add_oneCol_det_ge {r L : ℕ}
    (A : Matrix (Fin r) (Fin L) ℂ) (b : Matrix (Fin r) (Fin 1) ℂ) :
    ((A * A.conjTranspose).det).re ≤
      ((A * A.conjTranspose + b * b.conjTranspose).det).re := by
  let G : Matrix (Fin r) (Fin r) ℂ := A * A.conjTranspose
  let AB_fin : Matrix (Fin r) (Fin (L + 1)) ℂ := hcatCols A b
  have hAB_gram : AB_fin * AB_fin.conjTranspose = G + b * b.conjTranspose :=
    hcatCols_gram A b
  rcases complex_rectangular_gram_hadamard_bound AB_fin with ⟨_, hAB_nn, _⟩
  rw [hAB_gram] at hAB_nn
  rcases complex_rectangular_gram_hadamard_bound A with ⟨hG_real, hG_nn, _⟩
  by_cases hG_zero : G.det = 0
  · have hre0 : (G.det).re = 0 := by rw [hG_zero]; simp
    rw [hre0]
    exact hAB_nn
  · have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG_zero
    cases hunit.nonempty_invertible
    letI : Invertible G := Matrix.invertibleOfDetInvertible G
    let K : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℂ :=
      Matrix.fromBlocks G b (-b.conjTranspose) 1
    have hdet₂₂ : K.det = (G + b * b.conjTranspose).det := by
      dsimp [K]
      rw [Matrix.det_fromBlocks_one₂₂, Matrix.mul_neg, sub_neg_eq_add]
    have hdet₁₁ : K.det = G.det * (1 + b.conjTranspose * ⅟G * b).det := by
      dsimp [K]
      rw [Matrix.det_fromBlocks₁₁, Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add]
    let w : Matrix (Fin r) (Fin 1) ℂ := ⅟G * b
    have hbw : b = G * w := by
      dsimp [w]
      rw [← Matrix.mul_assoc, mul_invOf_self, Matrix.one_mul]
    have hG_herm : G.conjTranspose = G := by
      dsimp [G]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hquad_eq :
        (b.conjTranspose * ⅟G * b) 0 0 =
          ((∑ l : Fin L, ‖(A.conjTranspose * w) l 0‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : b.conjTranspose * ⅟G * b =
          (A.conjTranspose * w).conjTranspose * (A.conjTranspose * w) := by
        calc b.conjTranspose * ⅟G * b
            = b.conjTranspose * (⅟G * b) := Matrix.mul_assoc _ _ _
          _ = (G * w).conjTranspose * w := by nth_rw 1 [hbw]
          _ = w.conjTranspose * G * w := by
              rw [Matrix.conjTranspose_mul, hG_herm, Matrix.mul_assoc]
          _ = (A.conjTranspose * w).conjTranspose * (A.conjTranspose * w) := by
              change w.conjTranspose * (A * A.conjTranspose) * w = _
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                Matrix.mul_assoc]
      rw [h1, Matrix.mul_apply]
      push_cast
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have h1x1 : (1 + b.conjTranspose * ⅟G * b).det =
        ((1 + ∑ l : Fin L, ‖(A.conjTranspose * w) l 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq, hquad_eq]
      push_cast
      ring
    have hdet_eq :
        (G + b * b.conjTranspose).det =
          ((((G.det).re * (1 + ∑ l : Fin L, ‖(A.conjTranspose * w) l 0‖ ^ 2) : ℝ)) : ℂ) := by
      rw [← hdet₂₂, hdet₁₁, h1x1, hG_real, ← Complex.ofReal_mul]
      simp
    have hre_eq :
        ((G + b * b.conjTranspose).det).re =
          (G.det).re * (1 + ∑ l : Fin L, ‖(A.conjTranspose * w) l 0‖ ^ 2) := by
      rw [hdet_eq, Complex.ofReal_re]
    rw [hre_eq]
    have hsq_nn : 0 ≤ ∑ l : Fin L, ‖(A.conjTranspose * w) l 0‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith

/-- **Hermitian Positive-Semidefinite Gram Determinant Monotonicity**:
For any `A : Matrix (Fin r) (Fin L₁) ℂ` and `B : Matrix (Fin r) (Fin L₂) ℂ`,
`0 ≤ ((A * Aᴴ).det).re ≤ ((A * Aᴴ + B * Bᴴ).det).re`. -/
theorem complex_gram_add_psd_det_ge {r L₁ L₂ : ℕ}
    (A : Matrix (Fin r) (Fin L₁) ℂ) (B : Matrix (Fin r) (Fin L₂) ℂ) :
    0 ≤ ((A * A.conjTranspose).det).re ∧
      ((A * A.conjTranspose).det).re ≤
        ((A * A.conjTranspose + B * B.conjTranspose).det).re := by
  refine ⟨(complex_rectangular_gram_hadamard_bound A).2.1, ?_⟩
  induction L₂ generalizing L₁ A with
  | zero =>
      have hB0 : B * B.conjTranspose = 0 := by
        ext i j
        simp [Matrix.mul_apply]
      rw [hB0, add_zero]
  | succ L₂ ih =>
      let b₀ : Matrix (Fin r) (Fin 1) ℂ := Matrix.of fun i _ => B i 0
      let B_tail : Matrix (Fin r) (Fin L₂) ℂ := Matrix.of fun i k => B i k.succ
      let A_ext : Matrix (Fin r) (Fin (L₁ + 1)) ℂ := hcatCols A b₀
      have hA_ext_gram : A_ext * A_ext.conjTranspose = A * A.conjTranspose + b₀ * b₀.conjTranspose :=
        hcatCols_gram A b₀
      have hB_split : B * B.conjTranspose = b₀ * b₀.conjTranspose + B_tail * B_tail.conjTranspose := by
        ext i j
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
          Fin.sum_univ_succ, b₀, B_tail]
      have hstep1 := complex_gram_add_oneCol_det_ge A b₀
      have hstep2 := ih A_ext B_tail
      rw [hA_ext_gram] at hstep2
      rw [hB_split, ← add_assoc]
      exact hstep1.trans hstep2

/-- **Coordinate-Cut Upper-Block Gram Determinant Inequality (Zero `log 2` Loss)**:
For any upper-block-adapted complex matrix `M = Matrix.fromBlocks A₁ B₁ 0 B₂`
(`A₁ : Matrix (Fin r₁) (Fin L₁) ℂ`, `B₁ : Matrix (Fin r₁) (Fin L₂) ℂ`,
`B₂ : Matrix (Fin r₂) (Fin L₂) ℂ`),
`((A₁ * A₁ᴴ).det).re * ((B₂ * B₂ᴴ).det).re ≤ ((M * Mᴴ).det).re`. -/
theorem complex_upperBlock_gram_cut_det_ge {r₁ r₂ L₁ L₂ : ℕ}
    (A₁ : Matrix (Fin r₁) (Fin L₁) ℂ)
    (B₁ : Matrix (Fin r₁) (Fin L₂) ℂ)
    (B₂ : Matrix (Fin r₂) (Fin L₂) ℂ) :
    let M : Matrix (Fin r₁ ⊕ Fin r₂) (Fin L₁ ⊕ Fin L₂) ℂ := Matrix.fromBlocks A₁ B₁ 0 B₂
    ((A₁ * A₁.conjTranspose).det).re * ((B₂ * B₂.conjTranspose).det).re ≤
      ((M * M.conjTranspose).det).re := by
  intro M
  let E₂ := EuclideanSpace ℂ (Fin L₂)
  let toE₂ : (Fin L₂ → ℂ) → E₂ := (WithLp.equiv 2 (Fin L₂ → ℂ)).symm
  let W₂ : Submodule ℂ E₂ := Submodule.span ℂ (Set.range fun k : Fin r₂ => toE₂ (B₂ k))
  let w_proj : Fin r₁ → E₂ := fun i => W₂.starProjection (toE₂ (B₁ i))
  let u_orth : Fin r₁ → E₂ := fun i => toE₂ (B₁ i) - w_proj i
  have hw_mem : ∀ i : Fin r₁, w_proj i ∈ W₂ := fun i =>
    Submodule.starProjection_apply_mem W₂ (toE₂ (B₁ i))
  have hu_orth : ∀ (i : Fin r₁) (k : Fin r₂), inner ℂ (u_orth i) (toE₂ (B₂ k)) = 0 := fun i k =>
    Submodule.starProjection_inner_eq_zero (toE₂ (B₁ i)) (toE₂ (B₂ k))
      (Submodule.subset_span ⟨k, rfl⟩)
  choose c_fun hc_eq using fun i : Fin r₁ =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hw_mem i)
  let C₁₂ : Matrix (Fin r₁) (Fin r₂) ℂ := Matrix.of fun i k => c_fun i k
  let B₁_perp : Matrix (Fin r₁) (Fin L₂) ℂ :=
    Matrix.of fun i l => (WithLp.equiv 2 (Fin L₂ → ℂ) (u_orth i)) l
  have hB₁_decomp : B₁ = B₁_perp + C₁₂ * B₂ := by
    ext i l
    have hcw : (WithLp.equiv 2 (Fin L₂ → ℂ) (w_proj i)) l = (C₁₂ * B₂) i l := by
      rw [← hc_eq i, Matrix.mul_apply]
      have hlp : ∀ S : Finset (Fin r₂),
          (WithLp.equiv 2 (Fin L₂ → ℂ) (∑ k ∈ S, c_fun i k • toE₂ (B₂ k))) l =
            ∑ k ∈ S, c_fun i k * B₂ k l := by
        intro S
        induction S using Finset.cons_induction with
        | empty => rfl
        | cons k S _ ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
      exact hlp Finset.univ
    simp only [Matrix.add_apply, B₁_perp, Matrix.of_apply, ← hcw]
    change B₁ i l = (B₁ i l - (WithLp.equiv 2 (Fin L₂ → ℂ) (w_proj i)) l) +
      (WithLp.equiv 2 (Fin L₂ → ℂ) (w_proj i)) l
    ring
  have horth_mat : B₁_perp * B₂.conjTranspose = 0 := by
    ext i k
    have h_in0 : inner ℂ (toE₂ (B₂ k)) (u_orth i) = 0 :=
      inner_eq_zero_symm.mp (hu_orth i k)
    rw [PiLp.inner_apply] at h_in0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B₁_perp, Matrix.of_apply,
      Matrix.zero_apply]
    simpa [toE₂] using h_in0
  let U_elim : Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) ℂ :=
    Matrix.fromBlocks 1 C₁₂ 0 1
  let M_perp : Matrix (Fin r₁ ⊕ Fin r₂) (Fin L₁ ⊕ Fin L₂) ℂ :=
    Matrix.fromBlocks A₁ B₁_perp 0 B₂
  have hM_fac : M = U_elim * M_perp := by
    dsimp [M, U_elim, M_perp]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [← hB₁_decomp]
  have hU_det : U_elim.det = 1 := by
    dsimp [U_elim]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hM_gram_det :
      (M * M.conjTranspose).det = (M_perp * M_perp.conjTranspose).det := by
    rw [hM_fac, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U_elim,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hU_det, star_one,
      one_mul, mul_one]
  have hM_perp_gram :
      M_perp * M_perp.conjTranspose =
        Matrix.fromBlocks (A₁ * A₁.conjTranspose + B₁_perp * B₁_perp.conjTranspose) 0
          0 (B₂ * B₂.conjTranspose) := by
    dsimp [M_perp]
    rw [conjTranspose_fromBlocks_eq, Matrix.fromBlocks_multiply]
    have horth_adj : B₂ * B₁_perp.conjTranspose = 0 := by
      have h1 := congrArg Matrix.conjTranspose horth_mat
      simpa [Matrix.conjTranspose_mul] using h1
    simp [horth_mat, horth_adj]
  rw [hM_gram_det, hM_perp_gram, Matrix.det_fromBlocks_zero₂₁]
  -- Extract real nonnegative determinants
  let AB₁_fin : Matrix (Fin r₁) (Fin (L₁ + L₂)) ℂ := hcatCols A₁ B₁_perp
  have hAB₁_gram :
      AB₁_fin * AB₁_fin.conjTranspose =
        A₁ * A₁.conjTranspose + B₁_perp * B₁_perp.conjTranspose :=
    hcatCols_gram A₁ B₁_perp
  rcases complex_rectangular_gram_hadamard_bound AB₁_fin with ⟨hAB₁_real, _, _⟩
  rw [hAB₁_gram] at hAB₁_real
  rcases complex_rectangular_gram_hadamard_bound B₂ with ⟨hB₂_real, hB₂_nn, _⟩
  have hprod_re :
      (((A₁ * A₁.conjTranspose + B₁_perp * B₁_perp.conjTranspose).det *
          (B₂ * B₂.conjTranspose).det)).re =
        ((A₁ * A₁.conjTranspose + B₁_perp * B₁_perp.conjTranspose).det).re *
          ((B₂ * B₂.conjTranspose).det).re := by
    rw [hAB₁_real, hB₂_real, ← Complex.ofReal_mul]
    simp
  rw [hprod_re]
  have hmono := (complex_gram_add_psd_det_ge A₁ B₁_perp).2
  exact mul_le_mul_of_nonneg_right hmono hB₂_nn

/-- **Explicit Schur `ℓ¹-ℓ^∞` Sum-of-Squares Defect Factorization & Dimension-Independent Gram Bound**:
Let `g : Matrix (Fin L') (Fin L) ℂ` satisfy the column `ℓ¹` bound
`∀ i : Fin L, ∑ k : Fin L', ‖g k i‖ ≤ R_max` and row `ℓ¹` bound
`∀ k : Fin L', ∑ i : Fin L, ‖g k i‖ ≤ C_max` (`0 ≤ R_max`, `0 ≤ C_max`). Then:
1. There exists an explicit finite matrix `D : Matrix (Fin L) (Fin (L * L * L' + L)) ℂ` such that
   `((R_max * C_max : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) =
     gᵀ * (gᵀ)ᴴ + D * Dᴴ`;
2. For every `M : Matrix (Fin r) (Fin L) ℂ`,
   `(((M * gᵀ) * (M * gᵀ)ᴴ).det).re ≤ (R_max * C_max) ^ r * ((M * Mᴴ).det).re`. -/
theorem complex_gram_schur_operator_det_le {L L' : ℕ}
    (g : Matrix (Fin L') (Fin L) ℂ) {R_max C_max : ℝ}
    (_hR_nn : 0 ≤ R_max) (hC_nn : 0 ≤ C_max)
    (hcol_l1 : ∀ i : Fin L, (∑ k : Fin L', ‖g k i‖) ≤ R_max)
    (hrow_l1 : ∀ k : Fin L', (∑ i : Fin L, ‖g k i‖) ≤ C_max) :
    (∃ (N_D : ℕ) (D : Matrix (Fin L) (Fin N_D) ℂ),
      ((R_max * C_max : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) =
        g.transpose * g.transpose.conjTranspose + D * D.conjTranspose) ∧
    (∀ {r : ℕ} (M : Matrix (Fin r) (Fin L) ℂ),
      (((M * g.transpose) * (M * g.transpose).conjTranspose).det).re ≤
        (R_max * C_max) ^ r * ((M * M.conjTranspose).det).re) := by
  let B : Matrix (Fin L) (Fin L') ℂ := g.transpose
  let α_m : Fin L → Fin L' → ℝ := fun i k => Real.sqrt ‖B i k‖
  let θ_m : Fin L → Fin L' → ℂ := fun i k =>
    if B i k = 0 then 0 else B i k / (α_m i k : ℂ)
  have hαθ : ∀ (i : Fin L) (k : Fin L'), (α_m i k : ℂ) * θ_m i k = B i k := by
    intro i k
    dsimp [θ_m]
    split_ifs with h0
    · rw [mul_zero, h0]
    · have hpos : 0 < ‖B i k‖ := norm_pos_iff.mpr h0
      have hα_ne : (α_m i k : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
      exact mul_div_cancel₀ (B i k) hα_ne
  have hθ_norm : ∀ (i : Fin L) (k : Fin L'),
      θ_m i k * star (θ_m i k) = (‖B i k‖ : ℂ) := by
    intro i k
    dsimp [θ_m]
    split_ifs with h0
    · simp [h0]
    · have hpos : 0 < ‖B i k‖ := norm_pos_iff.mpr h0
      have hα_ne : (α_m i k : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
      have hstar_α : star (α_m i k : ℂ) = (α_m i k : ℂ) := Complex.conj_ofReal _
      have hα_sq : (α_m i k : ℂ) * (α_m i k : ℂ) = (‖B i k‖ : ℂ) := by
        rw [← Complex.ofReal_mul]
        dsimp [α_m]
        rw [Real.mul_self_sqrt (norm_nonneg _)]
      calc (B i k / (α_m i k : ℂ)) * star (B i k / (α_m i k : ℂ))
          = (B i k * star (B i k)) / ((α_m i k : ℂ) * (α_m i k : ℂ)) := by
              rw [star_div₀, hstar_α, div_mul_div_comm]
        _ = ((‖B i k‖ ^ 2 : ℝ) : ℂ) / (‖B i k‖ : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                Complex.ofReal_pow, hα_sq]
        _ = (‖B i k‖ : ℂ) := by
              have hnorm_ne : (‖B i k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
              push_cast
              rw [sq, mul_div_cancel_right₀ _ hnorm_ne]
  have hα_sq_real : ∀ (i : Fin L) (k : Fin L'),
      (α_m i k : ℂ) * (α_m i k : ℂ) = (‖B i k‖ : ℂ) := fun i k => by
    rw [← Complex.ofReal_mul]
    dsimp [α_m]
    rw [Real.mul_self_sqrt (norm_nonneg _)]
  let invSqrt2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hinvSqrt2_sq : invSqrt2 * star invSqrt2 = (1 / 2 : ℂ) := by
    dsimp [invSqrt2]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    have h1 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / ((Real.sqrt 2) ^ 2) := by ring
    rw [h1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring
  let Idx := (Fin L × Fin L × Fin L') ⊕ Fin L
  let slack : Fin L → ℝ := fun p =>
    R_max * C_max - ∑ k : Fin L', (∑ m : Fin L, ‖B m k‖) * ‖B p k‖
  have hslack_nn : ∀ p : Fin L, 0 ≤ slack p := by
    intro p
    dsimp [slack]
    have hsum_le :
        (∑ k : Fin L', (∑ m : Fin L, ‖B m k‖) * ‖B p k‖) ≤ R_max * C_max := by
      calc (∑ k : Fin L', (∑ m : Fin L, ‖B m k‖) * ‖B p k‖)
          ≤ ∑ k : Fin L', C_max * ‖B p k‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact mul_le_mul_of_nonneg_right (by simpa [B] using hrow_l1 k) (norm_nonneg _)
        _ = C_max * (∑ k : Fin L', ‖B p k‖) := (Finset.mul_sum _ _ _).symm
        _ ≤ C_max * R_max := mul_le_mul_of_nonneg_left (by simpa [B] using hcol_l1 p) hC_nn
        _ = R_max * C_max := mul_comm _ _
    linarith
  let D_raw : Matrix (Fin L) Idx ℂ :=
    Matrix.of fun i idx =>
      match idx with
      | Sum.inl (p, m, k) =>
          invSqrt2 *
            ((if i = p then (α_m m k : ℂ) * θ_m p k else 0) -
              (if i = m then (α_m p k : ℂ) * θ_m m k else 0))
      | Sum.inr p =>
          if i = p then (Real.sqrt (slack p) : ℂ) else 0
  have hD_raw_eq :
      ((R_max * C_max : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) =
        B * B.conjTranspose + D_raw * D_raw.conjTranspose := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Fintype.sum_sum_type]
    -- Part 2 (`Sum.inr`): diagonal slack
    have hinr :
        (∑ p : Fin L, D_raw i (Sum.inr p) * star (D_raw j (Sum.inr p))) =
          if i = j then (slack i : ℂ) else 0 := by
      have hterm : ∀ p : Fin L,
          D_raw i (Sum.inr p) * star (D_raw j (Sum.inr p)) =
            if p = i then (if i = j then (slack i : ℂ) else 0) else 0 := by
        intro p
        dsimp [D_raw]
        by_cases hip : i = p
        · subst hip
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (hslack_nn i)]
          · have hji : ¬(j = i) := fun h => hij h.symm
            simp [hij, hji]
        · have hpi : ¬(p = i) := fun h => hip h.symm
          simp [hip, hpi]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    -- Part 1 (`Sum.inl`): pairwise difference squares
    have hinl :
        (∑ x : Fin L × Fin L × Fin L', D_raw i (Sum.inl x) * star (D_raw j (Sum.inl x))) =
          (if i = j then
            ((∑ k : Fin L', (∑ m : Fin L, ‖B m k‖) * ‖B i k‖ : ℝ) : ℂ) else 0) -
          ∑ k : Fin L', B i k * star (B j k) := by
      simp_rw [Fintype.sum_prod_type]
      -- Swap `k` to outermost sum
      have hswap :
          (∑ p : Fin L, ∑ m : Fin L, ∑ k : Fin L',
            D_raw i (Sum.inl (p, m, k)) * star (D_raw j (Sum.inl (p, m, k)))) =
          ∑ k : Fin L', ∑ p : Fin L, ∑ m : Fin L,
            D_raw i (Sum.inl (p, m, k)) * star (D_raw j (Sum.inl (p, m, k))) := by
        calc (∑ p : Fin L, ∑ m : Fin L, ∑ k : Fin L',
                D_raw i (Sum.inl (p, m, k)) * star (D_raw j (Sum.inl (p, m, k))))
            = ∑ p : Fin L, ∑ k : Fin L', ∑ m : Fin L,
                D_raw i (Sum.inl (p, m, k)) * star (D_raw j (Sum.inl (p, m, k))) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ k : Fin L', ∑ p : Fin L, ∑ m : Fin L,
                D_raw i (Sum.inl (p, m, k)) * star (D_raw j (Sum.inl (p, m, k))) :=
              Finset.sum_comm
      rw [hswap]
      have hper_k : ∀ k : Fin L',
          (∑ p : Fin L, ∑ m : Fin L,
            D_raw i (Sum.inl (p, m, k)) * star (D_raw j (Sum.inl (p, m, k)))) =
          (if i = j then (((∑ m : Fin L, ‖B m k‖) * ‖B i k‖ : ℝ) : ℂ) else 0) -
            B i k * star (B j k) := by
        intro k
        have hexp : ∀ (p m : Fin L),
            D_raw i (Sum.inl (p, m, k)) * star (D_raw j (Sum.inl (p, m, k))) =
              (1 / 2 : ℂ) *
                ((if p = i ∧ p = j then (‖B m k‖ : ℂ) * (‖B i k‖ : ℂ) else 0) +
                 (if m = i ∧ m = j then (‖B p k‖ : ℂ) * (‖B i k‖ : ℂ) else 0) -
                 (if p = i ∧ m = j then B i k * star (B j k) else 0) -
                 (if m = i ∧ p = j then B i k * star (B j k) else 0)) := by
          intro p m
          change (invSqrt2 * ((if i = p then (α_m m k : ℂ) * θ_m p k else 0) -
              if i = m then (α_m p k : ℂ) * θ_m m k else 0)) *
            star (invSqrt2 * ((if j = p then (α_m m k : ℂ) * θ_m p k else 0) -
              if j = m then (α_m p k : ℂ) * θ_m m k else 0)) = _
          rw [star_mul', mul_mul_mul_comm, hinvSqrt2_sq]
          congr 1
          rw [star_sub, sub_mul, mul_sub, mul_sub]
          have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun _ => by simp
          have ht1 :
              (if i = p then (α_m m k : ℂ) * θ_m p k else 0) *
                star (if j = p then (α_m m k : ℂ) * θ_m p k else 0) =
              if p = i ∧ p = j then (‖B m k‖ : ℂ) * (‖B i k‖ : ℂ) else 0 := by
            by_cases hip : i = p <;> by_cases hjp : j = p
            · have hji : j = i := hjp.trans hip.symm
              rw [← hip, hji]
              simp only [↓reduceIte, and_self, star_mul', hstar_real]
              calc ((α_m m k : ℂ) * θ_m i k) * ((α_m m k : ℂ) * star (θ_m i k))
                  = ((α_m m k : ℂ) * (α_m m k : ℂ)) * (θ_m i k * star (θ_m i k)) := by ring
                _ = (‖B m k‖ : ℂ) * (‖B i k‖ : ℂ) := by rw [hα_sq_real, hθ_norm]
            · have hpj : ¬(p = j) := fun h => hjp h.symm
              simp [hip, hjp, hpj]
            · have hpi : ¬(p = i) := fun h => hip h.symm
              simp [hip, hjp, hpi]
            · have hpi : ¬(p = i) := fun h => hip h.symm
              simp [hip, hjp, hpi]
          have ht2 :
              (if i = m then (α_m p k : ℂ) * θ_m m k else 0) *
                star (if j = m then (α_m p k : ℂ) * θ_m m k else 0) =
              if m = i ∧ m = j then (‖B p k‖ : ℂ) * (‖B i k‖ : ℂ) else 0 := by
            by_cases him : i = m <;> by_cases hjm : j = m
            · have hji : j = i := hjm.trans him.symm
              rw [← him, hji]
              simp only [↓reduceIte, and_self, star_mul', hstar_real]
              calc ((α_m p k : ℂ) * θ_m i k) * ((α_m p k : ℂ) * star (θ_m i k))
                  = ((α_m p k : ℂ) * (α_m p k : ℂ)) * (θ_m i k * star (θ_m i k)) := by ring
                _ = (‖B p k‖ : ℂ) * (‖B i k‖ : ℂ) := by rw [hα_sq_real, hθ_norm]
            · have hmj : ¬(m = j) := fun h => hjm h.symm
              simp [him, hjm, hmj]
            · have hmi : ¬(m = i) := fun h => him h.symm
              simp [him, hjm, hmi]
            · have hmi : ¬(m = i) := fun h => him h.symm
              simp [him, hjm, hmi]
          have ht3 :
              (if i = p then (α_m m k : ℂ) * θ_m p k else 0) *
                star (if j = m then (α_m p k : ℂ) * θ_m m k else 0) =
              if p = i ∧ m = j then B i k * star (B j k) else 0 := by
            by_cases hip : i = p <;> by_cases hjm : j = m
            · rw [← hip, ← hjm]
              simp only [↓reduceIte, and_self, star_mul', hstar_real]
              calc ((α_m j k : ℂ) * θ_m i k) * ((α_m i k : ℂ) * star (θ_m j k))
                  = ((α_m i k : ℂ) * θ_m i k) * ((α_m j k : ℂ) * star (θ_m j k)) := by ring
                _ = B i k * star ((α_m j k : ℂ) * θ_m j k) := by
                      rw [hαθ i k, star_mul', hstar_real]
                _ = B i k * star (B j k) := by rw [hαθ j k]
            · have hmj : ¬(m = j) := fun h => hjm h.symm
              simp [hip, hjm, hmj]
            · have hpi : ¬(p = i) := fun h => hip h.symm
              simp [hip, hjm, hpi]
            · have hpi : ¬(p = i) := fun h => hip h.symm
              simp [hip, hjm, hpi]
          have ht4 :
              (if i = m then (α_m p k : ℂ) * θ_m m k else 0) *
                star (if j = p then (α_m m k : ℂ) * θ_m p k else 0) =
              if m = i ∧ p = j then B i k * star (B j k) else 0 := by
            by_cases him : i = m <;> by_cases hjp : j = p
            · rw [← him, ← hjp]
              simp only [↓reduceIte, and_self, star_mul', hstar_real]
              calc ((α_m j k : ℂ) * θ_m i k) * ((α_m i k : ℂ) * star (θ_m j k))
                  = ((α_m i k : ℂ) * θ_m i k) * ((α_m j k : ℂ) * star (θ_m j k)) := by ring
                _ = B i k * star ((α_m j k : ℂ) * θ_m j k) := by
                      rw [hαθ i k, star_mul', hstar_real]
                _ = B i k * star (B j k) := by rw [hαθ j k]
            · have hpj : ¬(p = j) := fun h => hjp h.symm
              simp [him, hjp, hpj]
            · have hmi : ¬(m = i) := fun h => him h.symm
              simp [him, hjp, hmi]
            · have hmi : ¬(m = i) := fun h => him h.symm
              simp [him, hjp, hmi]
          rw [ht1, ht2, ht3, ht4]
          ring
        simp_rw [hexp, ← Finset.mul_sum]
        have hs_all :
            (∑ p : Fin L, ∑ m : Fin L,
              ((if p = i ∧ p = j then (‖B m k‖ : ℂ) * (‖B i k‖ : ℂ) else 0) +
               (if m = i ∧ m = j then (‖B p k‖ : ℂ) * (‖B i k‖ : ℂ) else 0) -
               (if p = i ∧ m = j then B i k * star (B j k) else 0) -
               (if m = i ∧ p = j then B i k * star (B j k) else 0))) =
            2 * (if i = j then (((∑ m : Fin L, ‖B m k‖) * ‖B i k‖ : ℝ) : ℂ) else 0) -
              2 * (B i k * star (B j k)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have hA :
              (∑ p : Fin L, ∑ m : Fin L,
                if p = i ∧ p = j then (‖B m k‖ : ℂ) * (‖B i k‖ : ℂ) else 0) =
              if i = j then (((∑ m : Fin L, ‖B m k‖) * ‖B i k‖ : ℝ) : ℂ) else 0 := by
            by_cases hij : i = j
            · subst hij
              simp only [and_self, ↓reduceIte]
              have h1 : ∀ p : Fin L,
                  (∑ m : Fin L, if p = i then (‖B m k‖ : ℂ) * (‖B i k‖ : ℂ) else 0) =
                    if p = i then ∑ m : Fin L, (‖B m k‖ : ℂ) * (‖B i k‖ : ℂ) else 0 := by
                intro p; split_ifs <;> simp
              simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
              push_cast; rfl
            · have h0 : ∀ p : Fin L, ¬(p = i ∧ p = j) := fun p ⟨h1, h2⟩ =>
                hij (h1.symm.trans h2)
              simp [hij, h0]
          have hB :
              (∑ p : Fin L, ∑ m : Fin L,
                if m = i ∧ m = j then (‖B p k‖ : ℂ) * (‖B i k‖ : ℂ) else 0) =
              if i = j then (((∑ m : Fin L, ‖B m k‖) * ‖B i k‖ : ℝ) : ℂ) else 0 := by
            rw [Finset.sum_comm]
            exact hA
          have hC :
              (∑ p : Fin L, ∑ m : Fin L,
                if p = i ∧ m = j then B i k * star (B j k) else 0) =
              B i k * star (B j k) := by
            have h1 : ∀ p : Fin L,
                (∑ m : Fin L, if p = i ∧ m = j then B i k * star (B j k) else 0) =
                  if p = i then B i k * star (B j k) else 0 := by
              intro p
              by_cases hp : p = i <;> simp [hp]
            simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hD :
              (∑ p : Fin L, ∑ m : Fin L,
                if m = i ∧ p = j then B i k * star (B j k) else 0) =
              B i k * star (B j k) := by
            rw [Finset.sum_comm]
            exact hC
          rw [hA, hB, hC, hD]
          ring
        rw [hs_all]
        ring
      simp_rw [hper_k, Finset.sum_sub_distrib]
      congr 1
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        push_cast
        rfl
      · simp [hij]
    rw [hinl, hinr]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      dsimp [slack]
      push_cast
      ring
    · simp only [hij, ↓reduceIte, mul_zero]
      ring
  -- Reindex `Idx` to `Fin (Fintype.card Idx)`
  let N_D : ℕ := Fintype.card Idx
  let e_idx : Idx ≃ Fin N_D := Fintype.equivFin Idx
  let D_fin : Matrix (Fin L) (Fin N_D) ℂ := D_raw.submatrix id e_idx.symm
  have hD_fin_gram : D_fin * D_fin.conjTranspose = D_raw * D_raw.conjTranspose := by
    ext i j
    simp only [D_fin, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq]
    exact e_idx.symm.sum_comp (fun idx => D_raw i idx * star (D_raw j idx))
  have hSOS :
      ((R_max * C_max : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) =
        B * B.conjTranspose + D_fin * D_fin.conjTranspose := by
    rw [hD_fin_gram]
    exact hD_raw_eq
  refine ⟨⟨N_D, D_fin, hSOS⟩, ?_⟩
  intro r M
  have hM_scale :
      ((R_max * C_max : ℝ) : ℂ) • (M * M.conjTranspose) =
        (M * B) * (M * B).conjTranspose + (M * D_fin) * (M * D_fin).conjTranspose := by
    calc ((R_max * C_max : ℝ) : ℂ) • (M * M.conjTranspose)
        = M * (((R_max * C_max : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) *
            M.conjTranspose := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = M * (B * B.conjTranspose + D_fin * D_fin.conjTranspose) * M.conjTranspose := by
            rw [hSOS]
      _ = (M * B) * (M * B).conjTranspose + (M * D_fin) * (M * D_fin).conjTranspose := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul,
              Matrix.mul_assoc]
  have hdet_scale :
      ((((R_max * C_max : ℝ) : ℂ) • (M * M.conjTranspose)).det).re =
        (R_max * C_max) ^ r * ((M * M.conjTranspose).det).re := by
    rcases complex_rectangular_gram_hadamard_bound M with ⟨hM_real, _, _⟩
    have h1 :
        (((R_max * C_max : ℝ) : ℂ) • (M * M.conjTranspose)).det =
          (((R_max * C_max) ^ r * ((M * M.conjTranspose).det).re : ℝ) : ℂ) := by
      calc (((R_max * C_max : ℝ) : ℂ) • (M * M.conjTranspose)).det
          = ((R_max * C_max : ℝ) : ℂ) ^ r * (M * M.conjTranspose).det := by
              rw [Matrix.det_smul, Fintype.card_fin]
        _ = ((R_max * C_max : ℝ) : ℂ) ^ r * (((M * M.conjTranspose).det).re : ℂ) :=
              congrArg (((R_max * C_max : ℝ) : ℂ) ^ r * ·) hM_real
        _ = (((R_max * C_max) ^ r * ((M * M.conjTranspose).det).re : ℝ) : ℂ) := by
              rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [h1, Complex.ofReal_re]
  have hge := (complex_gram_add_psd_det_ge (M * B) (M * D_fin)).2
  rw [← hM_scale, hdet_scale] at hge
  exact hge

/-! ## Section 4. Concrete Characteristic-`0` Euclidean Arakelov Lattice Degree & Four-Law Realization -/

/-- Characteristic-`0` Euclidean Arakelov degree functional on Gaussian-integer row lattices
`M : Matrix (Fin r) (Fin L) GaussianInt`:
`euclideanArakelovDegree M = -(1 / 2) * Real.log (((M_ℂ * M_ℂᴴ).det).re)`. -/
def euclideanArakelovDegree {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt) : ℝ :=
  -(1 / 2 : ℝ) *
    Real.log
      ((((M.map GaussianInt.toComplex) * (M.map GaussianInt.toComplex).conjTranspose).det).re)

/-- **Gaussian-Integer Gram Determinant Integrality (`≥ 1` When Positive)**:
For every `M : Matrix (Fin r) (Fin L) GaussianInt`, `((M_ℂ * M_ℂᴴ).det).re` is a nonnegative
integer; in particular, whenever `0 < ((M_ℂ * M_ℂᴴ).det).re`, `1 ≤ ((M_ℂ * M_ℂᴴ).det).re` and
`euclideanArakelovDegree M ≤ 0`. -/
theorem gaussianInt_gram_det_re_ge_one_of_pos {r L : ℕ}
    (M : Matrix (Fin r) (Fin L) GaussianInt)
    (hpos : 0 < ((((M.map GaussianInt.toComplex) *
      (M.map GaussianInt.toComplex).conjTranspose).det).re)) :
    1 ≤ ((((M.map GaussianInt.toComplex) *
          (M.map GaussianInt.toComplex).conjTranspose).det).re) ∧
      euclideanArakelovDegree M ≤ 0 := by
  let M_C : Matrix (Fin r) (Fin L) ℂ := M.map GaussianInt.toComplex
  let G_Z : Matrix (Fin r) (Fin r) GaussianInt := M * M.conjTranspose
  have hconj_map : ∀ z : GaussianInt,
      GaussianInt.toComplex (star z) = star (GaussianInt.toComplex z) := fun z => by
    simpa only [Complex.star_def] using GaussianInt.toComplex_star z
  have hG_map : M_C * M_C.conjTranspose = G_Z.map GaussianInt.toComplex := by
    ext i j
    simp only [M_C, G_Z, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      map_sum, map_mul, hconj_map]
  have hdet_map : (M_C * M_C.conjTranspose).det = GaussianInt.toComplex G_Z.det := by
    rw [hG_map]
    exact (RingHom.map_det GaussianInt.toComplex G_Z).symm
  have hre_int : ((M_C * M_C.conjTranspose).det).re = (G_Z.det.re : ℝ) := by
    rw [hdet_map]
    exact (GaussianInt.intCast_re G_Z.det).symm
  have hint_pos : (0 : ℤ) < G_Z.det.re := by
    have h1 : (0 : ℝ) < (G_Z.det.re : ℝ) := hre_int ▸ hpos
    exact_mod_cast h1
  have hint_ge1 : (1 : ℤ) ≤ G_Z.det.re := by omega
  have hre_ge1 : (1 : ℝ) ≤ ((M_C * M_C.conjTranspose).det).re := by
    rw [hre_int]
    exact_mod_cast hint_ge1
  refine ⟨hre_ge1, ?_⟩
  unfold euclideanArakelovDegree
  have hlog_nn : 0 ≤ Real.log (((M_C * M_C.conjTranspose).det).re) := Real.log_nonneg hre_ge1
  linarith

/-- **The Four Unconditional Filtered Arakelov Degree Laws of `euclideanArakelovDegree`**:
On nonsingular Gaussian-integer row lattices (`0 < ((M_ℂ * M_ℂᴴ).det).re`),
`euclideanArakelovDegree` satisfies simultaneously:
1. *Nonpositivity & Unit Normalization*: `euclideanArakelovDegree M ≤ 0` and
   `euclideanArakelovDegree (1 : Matrix (Fin r) (Fin r) GaussianInt) = 0`;
2. *Direct-Sum Additivity*: on `M₁₂ = (fromBlocks M₁ 0 0 M₂)` reindexed to `Fin (r₁ + r₂) × Fin (L₁ + L₂)`,
   `euclideanArakelovDegree M₁₂ = euclideanArakelovDegree M₁ + euclideanArakelovDegree M₂`;
3. *Exact Coordinate-Cut Submodularity (Zero `log 2` Loss)*: on `M_cut = (fromBlocks A₁ B₁ 0 B₂)`
   reindexed to `Fin (r₁ + r₂) × Fin (L₁ + L₂)`,
   `euclideanArakelovDegree M_cut ≤ euclideanArakelovDegree A₁ + euclideanArakelovDegree B₂`;
4. *Multi-Prime Saturated Image Law (Dimension-Independent Schur Charge)*: whenever
   `M * gᵀ = C * M_sat` (`C ∈ M_r(ℤ[i])`, `C.det ≠ 0`) with `(∏_{p ∈ S} p^(e p)) ∣ |N(C.det)|`
   and Schur row/column `ℓ¹` bounds `R_max, C_max > 0`,
   `euclideanArakelovDegree M + (1 / 2) * ∑_{p ∈ S} (e p) * log p - (r / 2) * log (R_max * C_max) ≤
     euclideanArakelovDegree M_sat ≤ 0`. -/
theorem euclideanArakelovDegree_four_laws :
    (∀ {r L : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt),
      0 < ((((M.map GaussianInt.toComplex) *
        (M.map GaussianInt.toComplex).conjTranspose).det).re) →
      euclideanArakelovDegree M ≤ 0 ∧
        euclideanArakelovDegree (1 : Matrix (Fin r) (Fin r) GaussianInt) = 0) ∧
    (∀ {r₁ r₂ L₁ L₂ : ℕ}
      (M₁ : Matrix (Fin r₁) (Fin L₁) GaussianInt)
      (M₂ : Matrix (Fin r₂) (Fin L₂) GaussianInt),
      0 < ((((M₁.map GaussianInt.toComplex) *
        (M₁.map GaussianInt.toComplex).conjTranspose).det).re) →
      0 < ((((M₂.map GaussianInt.toComplex) *
        (M₂.map GaussianInt.toComplex).conjTranspose).det).re) →
      let M₁₂ : Matrix (Fin (r₁ + r₂)) (Fin (L₁ + L₂)) GaussianInt :=
        (Matrix.fromBlocks M₁ 0 0 M₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
      euclideanArakelovDegree M₁₂ =
        euclideanArakelovDegree M₁ + euclideanArakelovDegree M₂) ∧
    (∀ {r₁ r₂ L₁ L₂ : ℕ}
      (A₁ : Matrix (Fin r₁) (Fin L₁) GaussianInt)
      (B₁ : Matrix (Fin r₁) (Fin L₂) GaussianInt)
      (B₂ : Matrix (Fin r₂) (Fin L₂) GaussianInt),
      0 < ((((A₁.map GaussianInt.toComplex) *
        (A₁.map GaussianInt.toComplex).conjTranspose).det).re) →
      0 < ((((B₂.map GaussianInt.toComplex) *
        (B₂.map GaussianInt.toComplex).conjTranspose).det).re) →
      let M_cut : Matrix (Fin (r₁ + r₂)) (Fin (L₁ + L₂)) GaussianInt :=
        (Matrix.fromBlocks A₁ B₁ 0 B₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
      euclideanArakelovDegree M_cut ≤
        euclideanArakelovDegree A₁ + euclideanArakelovDegree B₂) ∧
    (∀ {r L L' : ℕ}
      (M : Matrix (Fin r) (Fin L) GaussianInt)
      (g : Matrix (Fin L') (Fin L) GaussianInt)
      (C : Matrix (Fin r) (Fin r) GaussianInt)
      (M_sat : Matrix (Fin r) (Fin L') GaussianInt)
      {R_max C_max : ℝ},
      0 < ((((M.map GaussianInt.toComplex) *
        (M.map GaussianInt.toComplex).conjTranspose).det).re) →
      0 < ((((M_sat.map GaussianInt.toComplex) *
        (M_sat.map GaussianInt.toComplex).conjTranspose).det).re) →
      M * g.transpose = C * M_sat →
      C.det ≠ 0 →
      0 < R_max → 0 < C_max →
      (∀ i : Fin L, (∑ k : Fin L', ‖GaussianInt.toComplex (g k i)‖) ≤ R_max) →
      (∀ k : Fin L', (∑ i : Fin L, ‖GaussianInt.toComplex (g k i)‖) ≤ C_max) →
      ∀ (S : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ S, Nat.Prime p) →
        (∏ p ∈ S, p ^ (e p)) ∣ (Zsqrtd.norm C.det).natAbs →
        euclideanArakelovDegree M +
          (1 / 2 : ℝ) * (∑ p ∈ S, (e p : ℝ) * Real.log (p : ℝ)) -
          ((r : ℝ) / 2) * Real.log (R_max * C_max) ≤
            euclideanArakelovDegree M_sat ∧
          euclideanArakelovDegree M_sat ≤ 0) := by
  have hsub_gram_det : ∀ {r₁ r₂ L₁ L₂ : ℕ}
      (X : Matrix (Fin r₁ ⊕ Fin r₂) (Fin L₁ ⊕ Fin L₂) ℂ),
      (((X.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) *
        (X.submatrix finSumFinEquiv.symm finSumFinEquiv.symm).conjTranspose).det) =
        (X * X.conjTranspose).det := by
    intro r₁ r₂ L₁ L₂ X
    have h1 :
        (X.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) *
          (X.submatrix finSumFinEquiv.symm finSumFinEquiv.symm).conjTranspose =
        (X * X.conjTranspose).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      exact finSumFinEquiv.symm.sum_comp (fun l => X _ l * star (X _ l))
    rw [h1, Matrix.det_submatrix_equiv_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r L M hpos
    refine ⟨(gaussianInt_gram_det_re_ge_one_of_pos M hpos).2, ?_⟩
    unfold euclideanArakelovDegree
    have hmap1 : (1 : Matrix (Fin r) (Fin r) GaussianInt).map GaussianInt.toComplex =
        (1 : Matrix (Fin r) (Fin r) ℂ) := by
      ext i j
      by_cases h : i = j <;> simp [h, Matrix.one_apply]
    rw [hmap1, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.det_one,
      Complex.one_re, Real.log_one, mul_zero]
  · intro r₁ r₂ L₁ L₂ M₁ M₂ hpos₁ hpos₂ M₁₂
    let M₁_C := M₁.map GaussianInt.toComplex
    let M₂_C := M₂.map GaussianInt.toComplex
    have hmap_blocks :
        M₁₂.map GaussianInt.toComplex =
          (Matrix.fromBlocks M₁_C 0 0 M₂_C).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext i j
      dsimp [M₁₂, M₁_C, M₂_C]
      rcases finSumFinEquiv.symm i with i₁ | i₂ <;>
        rcases finSumFinEquiv.symm j with j₁ | j₂ <;> simp
    have hdet_prod :
        (((M₁₂.map GaussianInt.toComplex) *
          (M₁₂.map GaussianInt.toComplex).conjTranspose).det).re =
        ((M₁_C * M₁_C.conjTranspose).det).re *
          ((M₂_C * M₂_C.conjTranspose).det).re := by
      rw [hmap_blocks, hsub_gram_det, conjTranspose_fromBlocks_eq,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, Matrix.det_fromBlocks_zero₂₁]
      rcases complex_rectangular_gram_hadamard_bound M₁_C with ⟨hr₁, _, _⟩
      rcases complex_rectangular_gram_hadamard_bound M₂_C with ⟨hr₂, _, _⟩
      rw [hr₁, hr₂, ← Complex.ofReal_mul]
      simp
    unfold euclideanArakelovDegree
    rw [hdet_prod, Real.log_mul hpos₁.ne' hpos₂.ne']
    ring
  · intro r₁ r₂ L₁ L₂ A₁ B₁ B₂ hposA₁ hposB₂ M_cut
    let A₁_C := A₁.map GaussianInt.toComplex
    let B₁_C := B₁.map GaussianInt.toComplex
    let B₂_C := B₂.map GaussianInt.toComplex
    have hmap_cut :
        M_cut.map GaussianInt.toComplex =
          (Matrix.fromBlocks A₁_C B₁_C 0 B₂_C).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext i j
      dsimp [M_cut, A₁_C, B₁_C, B₂_C]
      rcases finSumFinEquiv.symm i with i₁ | i₂ <;>
        rcases finSumFinEquiv.symm j with j₁ | j₂ <;> simp
    have hge := complex_upperBlock_gram_cut_det_ge A₁_C B₁_C B₂_C
    dsimp only at hge
    have hdet_cut :
        (((M_cut.map GaussianInt.toComplex) *
          (M_cut.map GaussianInt.toComplex).conjTranspose).det).re =
        (((Matrix.fromBlocks A₁_C B₁_C 0 B₂_C) *
          (Matrix.fromBlocks A₁_C B₁_C 0 B₂_C).conjTranspose).det).re := by
      rw [hmap_cut, hsub_gram_det]
    rw [← hdet_cut] at hge
    have hprod_pos :
        0 < ((A₁_C * A₁_C.conjTranspose).det).re *
          ((B₂_C * B₂_C.conjTranspose).det).re :=
      mul_pos hposA₁ hposB₂
    have hlog := Real.log_le_log hprod_pos hge
    rw [Real.log_mul hposA₁.ne' hposB₂.ne'] at hlog
    unfold euclideanArakelovDegree
    linarith
  · intro r L L' M g C M_sat R_max C_max hposM hposSat hfac hC_ne hR_pos hC_pos
      hcol hrow S e hprimes hdvd_norm
    have hsat_np := (gaussianInt_gram_det_re_ge_one_of_pos M_sat hposSat).2
    refine ⟨?_, hsat_np⟩
    let M_C := M.map GaussianInt.toComplex
    let g_C := g.map GaussianInt.toComplex
    let C_C := C.map GaussianInt.toComplex
    let Msat_C := M_sat.map GaussianInt.toComplex
    have hfac_C : M_C * g_C.transpose = C_C * Msat_C := by
      have h1 := congrArg (fun X => X.map GaussianInt.toComplex) hfac
      ext i k
      have h2 := congrFun (congrFun h1 i) k
      simpa only [M_C, g_C, C_C, Msat_C, Matrix.map_apply, Matrix.mul_apply,
        Matrix.transpose_apply, map_sum, map_mul] using h2
    -- Upper bound via `complex_gram_schur_operator_det_le`
    have hschur_le :
        (((M_C * g_C.transpose) * (M_C * g_C.transpose).conjTranspose).det).re ≤
          (R_max * C_max) ^ r * ((M_C * M_C.conjTranspose).det).re :=
      (complex_gram_schur_operator_det_le g_C hR_pos.le hC_pos.le
        (fun i => by simpa [g_C] using hcol i)
        (fun k => by simpa [g_C] using hrow k)).2 M_C
    -- Lower bound via `M_C * g_Cᵀ = C_C * Msat_C` and `|det C_C|^2 = |N(C.det)|`
    have hC_det_map : C_C.det = GaussianInt.toComplex C.det :=
      (RingHom.map_det GaussianInt.toComplex C).symm
    have hnorm_C_eq :
        ((Zsqrtd.norm C.det).natAbs : ℝ) = ‖C_C.det‖ ^ 2 := by
      have h1 : ((Zsqrtd.norm C.det).natAbs : ℝ) = (Zsqrtd.norm C.det : ℝ) :=
        GaussianInt.natCast_natAbs_norm C.det
      have h2 : (Zsqrtd.norm C.det : ℝ) = Complex.normSq (GaussianInt.toComplex C.det) :=
        GaussianInt.intCast_real_norm C.det
      rw [h1, h2, ← hC_det_map, Complex.normSq_eq_norm_sq]
    rcases complex_rectangular_gram_hadamard_bound Msat_C with ⟨hSat_real, _, _⟩
    have hCM_gram_det :
        (((C_C * Msat_C) * (C_C * Msat_C).conjTranspose).det).re =
          ((Zsqrtd.norm C.det).natAbs : ℝ) * ((Msat_C * Msat_C.conjTranspose).det).re := by
      have h1 :
          ((C_C * Msat_C) * (C_C * Msat_C).conjTranspose).det =
            (C_C.det * star C_C.det) * (Msat_C * Msat_C.conjTranspose).det := by
        rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc C_C,
          Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
        ring
      have h2 : C_C.det * star C_C.det = ((‖C_C.det‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc (((C_C * Msat_C) * (C_C * Msat_C).conjTranspose).det).re
          = ((((Zsqrtd.norm C.det).natAbs : ℝ) : ℂ) *
              (((Msat_C * Msat_C.conjTranspose).det).re : ℂ)).re := by
            rw [h1, h2, ← hnorm_C_eq, hSat_real]
            simp
        _ = ((Zsqrtd.norm C.det).natAbs : ℝ) * ((Msat_C * Msat_C.conjTranspose).det).re := by
            rw [← Complex.ofReal_mul, Complex.ofReal_re]
    have hnorm_nat_pos : 0 < (Zsqrtd.norm C.det).natAbs := by
      have hsq_pos : 0 < ((Zsqrtd.norm C.det).natAbs : ℝ) := by
        rw [hnorm_C_eq]
        have hdet_ne : C_C.det ≠ 0 := by
          rw [hC_det_map]
          intro h0
          apply hC_ne
          apply GaussianInt.toComplex_injective
          simpa using h0
        exact sq_pos_of_pos (norm_pos_iff.mpr hdet_ne)
      exact_mod_cast hsq_pos
    have hprod_le_norm :
        ((∏ p ∈ S, p ^ (e p) : ℕ) : ℝ) ≤ ((Zsqrtd.norm C.det).natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hnorm_nat_pos hdvd_norm
    have hprod_pos : (0 : ℝ) < ((∏ p ∈ S, p ^ (e p) : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun p hp => Nat.pow_pos (hprimes p hp).pos
    have hchain_le :
        ((∏ p ∈ S, p ^ (e p) : ℕ) : ℝ) * ((Msat_C * Msat_C.conjTranspose).det).re ≤
          (R_max * C_max) ^ r * ((M_C * M_C.conjTranspose).det).re := by
      calc ((∏ p ∈ S, p ^ (e p) : ℕ) : ℝ) * ((Msat_C * Msat_C.conjTranspose).det).re
          ≤ ((Zsqrtd.norm C.det).natAbs : ℝ) * ((Msat_C * Msat_C.conjTranspose).det).re :=
            mul_le_mul_of_nonneg_right hprod_le_norm hposSat.le
        _ = (((M_C * g_C.transpose) * (M_C * g_C.transpose).conjTranspose).det).re := by
            rw [hfac_C, hCM_gram_det]
        _ ≤ (R_max * C_max) ^ r * ((M_C * M_C.conjTranspose).det).re := hschur_le
    have hlog_chain :=
      Real.log_le_log (mul_pos hprod_pos hposSat) hchain_le
    have hRC_pos : 0 < R_max * C_max := mul_pos hR_pos hC_pos
    rw [Real.log_mul hprod_pos.ne' hposSat.ne',
      Real.log_mul (pow_pos hRC_pos r).ne' hposM.ne', Real.log_pow] at hlog_chain
    have hlog_prod :
        Real.log ((∏ p ∈ S, p ^ (e p) : ℕ) : ℝ) =
          ∑ p ∈ S, (e p : ℝ) * Real.log (p : ℝ) := by
      push_cast
      rw [Real.log_prod fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hprimes p hp).ne_zero)]
      refine Finset.sum_congr rfl fun p _ => Real.log_pow _ _
    rw [hlog_prod] at hlog_chain
    unfold euclideanArakelovDegree
    linarith

/-- **Paired Characteristic-`0` / Characteristic-`q` Four-Law Degree Compatibility &
Cross-Prime Artin–Hasse Shtuka Shell Bridge**:
On every calibrated split-CM Frobenius shell `(W, u)` (`1 ≤ u`, `W.q = N(α)` odd prime `≥ 5`,
`W.q ^ u < ℓ` for every `ℓ ∈ W.primes`):
1. The characteristic-`0` `euclideanArakelovDegree` (`H`-side) and characteristic-`q`
   `codimFilteredDegree (Real.log (W.q : ℝ))` (`J`-side over any field `𝔽`, e.g. `ZMod W.q`)
   both obey nonpositivity and **zero-`log 2`-loss** coordinate-cut submodularity (`≤` on `H`,
   exact Grassmann equality `=` on `J`);
2. Because `W.q` is an odd prime (`W.q ≠ 2`) and every shell prime `ℓ ∈ W.primes` satisfies
   `W.q < ℓ`, the exact Artin–Hasse Cross-Prime Digit-Sum Valuation Law applies simultaneously
   at **every** `(W.q, ℓ)` pair (`ℓ ∈ W.primes`, `ℓ ∣ n`, `n - 1 < W.q ^ len`), giving
   `padicValNat ℓ (ahScaledTreeSum W.q n len) =
      padicValNat ℓ (n - 1).factorial + (W.q.digits (n - 1)).sum * padicValNat ℓ n`. -/
theorem paired_charZero_charQ_fourLaw_and_crossPrime_shtuka_bridge
    (W : ScaleCalibratedCMShtukaWindow) :
    (∀ {r₁ r₂ L₁ L₂ : ℕ}
      (A₁ : Matrix (Fin r₁) (Fin L₁) GaussianInt)
      (B₁ : Matrix (Fin r₁) (Fin L₂) GaussianInt)
      (B₂ : Matrix (Fin r₂) (Fin L₂) GaussianInt),
      0 < ((((A₁.map GaussianInt.toComplex) *
        (A₁.map GaussianInt.toComplex).conjTranspose).det).re) →
      0 < ((((B₂.map GaussianInt.toComplex) *
        (B₂.map GaussianInt.toComplex).conjTranspose).det).re) →
      let M_cut : Matrix (Fin (r₁ + r₂)) (Fin (L₁ + L₂)) GaussianInt :=
        (Matrix.fromBlocks A₁ B₁ 0 B₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
      euclideanArakelovDegree M_cut ≤ 0 ∧
        euclideanArakelovDegree M_cut ≤
          euclideanArakelovDegree A₁ + euclideanArakelovDegree B₂) ∧
    (∀ (𝔽 : Type) [Field 𝔽] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (S : Submodule 𝔽 ((ι ⊕ κ) → 𝔽)),
      let π₁ : ((ι ⊕ κ) → 𝔽) →ₗ[𝔽] (ι → 𝔽) :=
        { toFun := fun f i => f (Sum.inl i)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let inrExt : (κ → 𝔽) →ₗ[𝔽] ((ι ⊕ κ) → 𝔽) :=
        { toFun := fun g s => Sum.casesOn s (fun _ => 0) g
          map_add' := fun _ _ => by ext s; cases s <;> simp
          map_smul' := fun _ _ => by ext s; cases s <;> simp }
      codimFilteredDegree (Real.log (W.q : ℝ)) S ≤ 0 ∧
        codimFilteredDegree (Real.log (W.q : ℝ)) (S.comap inrExt) +
          codimFilteredDegree (Real.log (W.q : ℝ)) (S.map π₁) =
          codimFilteredDegree (Real.log (W.q : ℝ)) S) ∧
    (∀ ℓ ∈ W.primes, ∀ {n len : ℕ}, 1 ≤ n → ℓ ∣ n → n - 1 < W.q ^ len →
      W.q < ℓ ∧
        padicValNat ℓ (ahScaledTreeSum W.q n len) =
          padicValNat ℓ (n - 1).factorial +
            (W.q.digits (n - 1)).sum * padicValNat ℓ n) := by
  have hlogq_nn : 0 ≤ Real.log (W.q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast W.q_prime.pos)
  refine ⟨?_, ?_, ?_⟩
  · intro r₁ r₂ L₁ L₂ A₁ B₁ B₂ hA₁ hB₂ M_cut
    have hcut_le := euclideanArakelovDegree_four_laws.2.2.1 A₁ B₁ B₂ hA₁ hB₂
    -- Also show `0 < ((M_cut_C * M_cut_Cᴴ).det).re` so `euclideanArakelovDegree M_cut ≤ 0`
    let A₁_C := A₁.map GaussianInt.toComplex
    let B₁_C := B₁.map GaussianInt.toComplex
    let B₂_C := B₂.map GaussianInt.toComplex
    have hge := complex_upperBlock_gram_cut_det_ge A₁_C B₁_C B₂_C
    have hsub :
        (((M_cut.map GaussianInt.toComplex) *
          (M_cut.map GaussianInt.toComplex).conjTranspose).det).re =
        (((Matrix.fromBlocks A₁_C B₁_C 0 B₂_C) *
          (Matrix.fromBlocks A₁_C B₁_C 0 B₂_C).conjTranspose).det).re := by
      have hmap :
          M_cut.map GaussianInt.toComplex =
            (Matrix.fromBlocks A₁_C B₁_C 0 B₂_C).submatrix
              finSumFinEquiv.symm finSumFinEquiv.symm := by
        ext i j
        dsimp [M_cut, A₁_C, B₁_C, B₂_C]
        rcases finSumFinEquiv.symm i with i₁ | i₂ <;>
          rcases finSumFinEquiv.symm j with j₁ | j₂ <;> simp
      have h1 :
          (M_cut.map GaussianInt.toComplex) *
            (M_cut.map GaussianInt.toComplex).conjTranspose =
          ((Matrix.fromBlocks A₁_C B₁_C 0 B₂_C) *
            (Matrix.fromBlocks A₁_C B₁_C 0 B₂_C).conjTranspose).submatrix
            finSumFinEquiv.symm finSumFinEquiv.symm := by
        rw [hmap]
        ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
        exact finSumFinEquiv.symm.sum_comp (fun l => _ * star _)
      rw [h1, Matrix.det_submatrix_equiv_self]
    have hpos_cut :
        0 < (((M_cut.map GaussianInt.toComplex) *
          (M_cut.map GaussianInt.toComplex).conjTranspose).det).re :=
      lt_of_lt_of_le (mul_pos hA₁ hB₂) (hsub ▸ hge)
    exact ⟨(gaussianInt_gram_det_re_ge_one_of_pos M_cut hpos_cut).2, hcut_le⟩
  · intro 𝔽 _ ι κ _ _ _ _ S π₁ inrExt
    rcases fqSubspace_codimension_filteredDegree_model.{0, 0, 0, 0, 0, 0} 𝔽 hlogq_nn with
      ⟨hnp, _, hcut⟩
    exact ⟨(hnp S).1, hcut S⟩
  · intro ℓ hℓ_mem n len hn hℓ_dvd hlen
    rcases W.primes_split_gt ℓ hℓ_mem with ⟨hℓ_pr, _, hq_lt_ℓ⟩
    have hq_ne2 : W.q ≠ 2 := by
      have hmod := W.q_mod_four
      omega
    have hval :=
      (artinHasse_crossPrime_digitSum_valuation_law W.q_prime hq_ne2 hℓ_pr hq_lt_ℓ
        hn hℓ_dvd hlen).2.1
    exact ⟨hq_lt_ℓ, hval⟩

end
end F1.ThetaLinkModel
