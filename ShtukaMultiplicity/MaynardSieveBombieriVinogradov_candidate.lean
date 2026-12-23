import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.Complex
import ShtukaMultiplicity.MaynardSimplexSieveDiagonalization_candidate

/-!
# Maynard–Tao Multidimensional Sieve Transfer from Bombieri–Vinogradov (`θ = 1 / 2`) & Positive Distribution Level (`θ > 0`)

> **STATUS: ACTIVE FRONTIER (End-to-End Sieve Transfer for `BoundedPrimeGaps` & `BoundedPrimeClusters` — Zero Tensor Vocabulary)**

Building directly on `MaynardSimplexSieveDiagonalization_candidate.lean` (Sections 1 & 2: PNT-free
`W`-coprime squarefree reciprocal-totient asymptotics, multidimensional Maynard–Tao Selberg weights,
`≤ 2 / √w` sieve-tail bounds, and exact `S₁` bilinear diagonalization), this module completes the
remaining analytic sieve transfer:

1. **Multidimensional `S₁` Simplex Box Asymptotic Bounds & Positivity**:
   - Proves the reusable pairwise-coprimality drop bound `piFinset_nonCoprime_drop_le` and proves
     two-sided asymptotic enclosure of `maynardS1QuadraticForm k R W (maynardSimplexLambda k L R W x g)`
     around `(((φ(W) / W) * ln R)^k) * maynardBoxIntegralI k L x g`.
2. **Bombieri–Vinogradov (`θ = 1 / 2`), Unconditional Character Variance, Cauchy–Schwarz Divisor Elimination, & `S₂` `totientMinusTwo` Diagonalization**:
   - Formalizes `chebyshevThetaAP`, `PrimeThetaDistributionLevel θ`, and
     `BombieriVinogradovTheorem := PrimeThetaDistributionLevel (1 / 2)`, proves unconditional
     Dirichlet character orthogonality variance, proves Cauchy–Schwarz squarefree divisor
     elimination, and diagonalizes `maynardS2CoordQuadraticForm` via `totientMinusTwo`
     (`weightMinusTwo` bridge) against `(((φ(W) / W) * ln R)^(k + 1)) * maynardBoxIntegralJCoord`.
3. **Companion Endpoint Module (`BoundedPrimeClustersBombieriVinogradov_candidate.lean`)**:
   - Completes the `S₂` simplex box lower bound, clears all auxiliary sieve hypotheses on
     `BoundedPrimeGaps Δ` (`k = 1400`, from textbook `BombieriVinogradovTheorem` alone) and
     `BoundedPrimeClusters r Δ` (`∀ r ≥ 2`, from any `PrimeThetaDistributionLevel θ`, `0 < θ`),
     and proves the unconditional sub-`√N` composite leakage of `shtukaReciprocalResolvent`.
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators Classical
open F1.ExponentialCoverFlow

/-!
## 1. Reusable Pairwise-Coprimality Drop Bound & Two-Sided `S₁` Simplex Box Asymptotics
-/

/-- Lower Bernoulli inequality `1 - N * t ≤ (1 - t)^N` whenever `0 ≤ t ≤ 1`. -/
lemma one_sub_mul_le_one_sub_pow (N : ℕ) {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - (N : ℝ) * t ≤ (1 - t) ^ N := by
  induction N with
  | zero =>
    simp
  | succ m ih =>
    push_cast
    rw [pow_succ']
    have h1mt : 0 ≤ 1 - t := by linarith
    have hmul : (1 - t) * (1 - (m : ℝ) * t) ≤ (1 - t) * (1 - t) ^ m :=
      mul_le_mul_of_nonneg_left ih h1mt
    have hexp : (1 - t) * (1 - (m : ℝ) * t) = 1 - ((m : ℝ) + 1) * t + (m : ℝ) * t ^ 2 := by
      ring
    have hnn : 0 ≤ (m : ℝ) * t ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg t)
    linarith

/-- Minimum subinterval width `min_{j : Fin L} simplexBinWidth x j > 0` (`1 ≤ L`). -/
def simplexMinBinWidth {L : ℕ} (hL : 1 ≤ L) (x : Fin (L + 1) → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (simplexBinWidth x)

lemma simplexMinBinWidth_bounds {L : ℕ} {T : ℝ} {x : Fin (L + 1) → ℝ}
    (hL : 1 ≤ L) (hx : IsSimplexPartition L T x) :
    0 < simplexMinBinWidth hL x ∧
    ∀ j : Fin L, simplexMinBinWidth hL x ≤ simplexBinWidth x j ∧ simplexBinWidth x j ≤ 1 := by
  have hpos : 0 < simplexMinBinWidth hL x := by
    unfold simplexMinBinWidth
    rw [Finset.lt_inf'_iff]
    intro j _
    exact simplexBinWidth_pos hx j
  refine ⟨hpos, fun j => ⟨Finset.inf'_le (simplexBinWidth x) (Finset.mem_univ j), ?_⟩⟩
  rcases simplexPartition_bounds hx j with ⟨hcs_nn, _, hs_leT⟩
  unfold simplexBinWidth
  linarith [hx.2.1]

/-- Relative `(1 ± δ)` enclosure of every log-bin reciprocal-totient sum once
`2 * totientAsymptoticConst W ≤ δ * ((φ(W)/W) * ln R) * simplexMinBinWidth hL x`. -/
lemma sqfree_coprime_bin_rel_bounds {L R W : ℕ} {T δ : ℝ} {x : Fin (L + 1) → ℝ}
    (hW : 1 ≤ W) (hR : 1 ≤ R) (hL : 1 ≤ L) (hx : IsSimplexPartition L T x)
    (hδ_ge :
      2 * totientAsymptoticConst W ≤
        δ * (((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) * simplexMinBinWidth hL x)
    (j : Fin L) :
    let M_log := ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ)
    (1 - δ) * (M_log * simplexBinWidth x j) ≤
      (∑ u ∈ simplexLogBinFinset R W x j, (1 / (Nat.totient u : ℝ))) ∧
    (∑ u ∈ simplexLogBinFinset R W x j, (1 / (Nat.totient u : ℝ))) ≤
      (1 + δ) * (M_log * simplexBinWidth x j) := by
  let M_log := ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ)
  have habs := abs_le.mp (sqfree_coprime_bin_inv_totient_approx hW hR hx j)
  have hM_nn : 0 ≤ M_log :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_nonneg (by exact_mod_cast hR))
  have hδ_nn : 0 ≤ δ := by
    by_contra hlt
    push_neg at hlt
    have hC_pos := totientAsymptoticConst_pos hW
    have hw_pos := (simplexMinBinWidth_bounds hL hx).1
    have hprod_le0 : δ * M_log * simplexMinBinWidth hL x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hlt) hM_nn)
        (le_of_lt hw_pos)
    linarith
  have hw_ge := ((simplexMinBinWidth_bounds hL hx).2 j).1
  have herr_le : 2 * totientAsymptoticConst W ≤ δ * (M_log * simplexBinWidth x j) :=
    calc 2 * totientAsymptoticConst W
        ≤ δ * M_log * simplexMinBinWidth hL x := hδ_ge
      _ ≤ δ * M_log * simplexBinWidth x j :=
          mul_le_mul_of_nonneg_left hw_ge (mul_nonneg hδ_nn hM_nn)
      _ = δ * (M_log * simplexBinWidth x j) := by ring
  have hmain_eq :
      ((Nat.totient W : ℝ) / (W : ℝ)) * simplexBinWidth x j * Real.log (R : ℝ) =
        M_log * simplexBinWidth x j := by
    dsimp [M_log]; ring
  rw [hmain_eq] at habs
  exact ⟨by linarith [habs.1, herr_le], by linarith [habs.2, herr_le]⟩

/-- 1D divisor-factor extraction on any subset `B ⊆ sqfreeCoprimeFinset R W`:
for any nonnegative submultiplicative weight `ω : ℕ → ℝ` and any `g ∈ sqfreeCoprimeFinset R W`,
`∑_{u ∈ B, g ∣ u} ω u ≤ ω g * ∑_{e ∈ sqfreeCoprimeFinset R W} ω e`. -/
lemma sum_filter_dvd_sqfreeCoprimeFinset_le {R W : ℕ} {B : Finset ℕ}
    (hB : B ⊆ sqfreeCoprimeFinset R W) {ω : ℕ → ℝ}
    (hω_nn : ∀ u ∈ sqfreeCoprimeFinset R W, 0 ≤ ω u)
    (hω_mul : ∀ g ∈ sqfreeCoprimeFinset R W, ∀ e ∈ sqfreeCoprimeFinset R W,
      Nat.Coprime g e → ω (g * e) ≤ ω g * ω e)
    {g : ℕ} (hg : g ∈ sqfreeCoprimeFinset R W) :
    (∑ u ∈ B.filter (fun u => g ∣ u), ω u) ≤
      ω g * (∑ e ∈ sqfreeCoprimeFinset R W, ω e) := by
  have hg_pos : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
  let B_dvd := B.filter (fun u => g ∣ u)
  let φ_q : ℕ → ℕ := fun u => u / g
  have hmaps : ∀ u ∈ B_dvd, φ_q u ∈ sqfreeCoprimeFinset R W := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huB, hgu⟩
    have huS := hB huB
    rcases Finset.mem_filter.mp huS with ⟨hu_icc, hsf_u, hcp_u⟩
    rcases Finset.mem_Icc.mp hu_icc with ⟨hu1, huR⟩
    unfold sqfreeCoprimeFinset
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hu1 hgu) hg_pos, le_trans (Nat.div_le_self u g) huR⟩,
       hsf_u.squarefree_of_dvd (Nat.div_dvd_of_dvd hgu),
       hcp_u.coprime_dvd_left (Nat.div_dvd_of_dvd hgu)⟩
  have hpt : ∀ u ∈ B_dvd, ω u ≤ ω g * ω (φ_q u) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huB, hgu⟩
    have huS := hB huB
    have hsf_u : Squarefree u := (Finset.mem_filter.mp huS).2.1
    have hmul : g * φ_q u = u := Nat.mul_div_cancel' hgu
    have hcop : Nat.Coprime g (φ_q u) :=
      (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsf_u)).1
    conv_lhs => rw [← hmul]
    exact hω_mul g hg (φ_q u) (hmaps u hu) hcop
  have hinj : ∀ u₁ ∈ B_dvd, ∀ u₂ ∈ B_dvd, φ_q u₁ = φ_q u₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ hq
    have hd1 := (Finset.mem_filter.mp hu₁).2
    have hd2 := (Finset.mem_filter.mp hu₂).2
    dsimp [φ_q] at hq
    rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hq]
  calc (∑ u ∈ B_dvd, ω u)
      ≤ ∑ u ∈ B_dvd, (ω g * ω (φ_q u)) := Finset.sum_le_sum hpt
    _ = ω g * (∑ u ∈ B_dvd, ω (φ_q u)) := (Finset.mul_sum _ _ _).symm
    _ ≤ ω g * (∑ e ∈ sqfreeCoprimeFinset R W, ω e) := by
        refine mul_le_mul_of_nonneg_left ?_ (hω_nn g hg)
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_le_sum fun e he => ?_
        have hcongr :
            (∑ u ∈ B_dvd.filter (fun u => φ_q u = e), ω (φ_q u)) =
              ((B_dvd.filter (fun u => φ_q u = e)).card : ℝ) * ω e := by
          have h1 : ∀ u ∈ B_dvd.filter (fun u => φ_q u = e), ω (φ_q u) = ω e :=
            fun u hu => congrArg ω (Finset.mem_filter.mp hu).2
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        rw [hcongr]
        have hle1 : (B_dvd.filter (fun u => φ_q u = e)).card ≤ 1 :=
          Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ =>
            hinj u₁ (Finset.mem_filter.mp hu₁).1 u₂ (Finset.mem_filter.mp hu₂).1
              ((Finset.mem_filter.mp hu₁).2.trans (Finset.mem_filter.mp hu₂).2.symm)
        calc ((B_dvd.filter (fun u => φ_q u = e)).card : ℝ) * ω e
            ≤ 1 * ω e := mul_le_mul_of_nonneg_right (by exact_mod_cast hle1) (hω_nn e he)
          _ = ω e := one_mul _

/-- **Universal Multidimensional Non-Coprime Drop Bound (`≤ |ι|^2 · (2 / √w)`)**:
For any finite index type `ι`, subsets `B : ι → Finset ℕ` of `sqfreeCoprimeFinset R W` (`w ≥ 7`,
`W = ∏_{p ≤ w} p`), and nonnegative submultiplicative coordinate weights `ω : ι → ℕ → ℝ` bounded
by `ω i g ≤ g / φ(g)^2`, the total mass of non-pairwise-coprime tuples in `Fintype.piFinset B` is
at most `(|ι|^2 * (2 / √w)) * ∏_{i : ι} (∑_{e ∈ sqfreeCoprimeFinset R W} ω i e)`. -/
theorem piFinset_nonCoprime_drop_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w R W : ℕ} (hw : 7 ≤ w)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p)
    (B : ι → Finset ℕ)
    (hB : ∀ i : ι, B i ⊆ sqfreeCoprimeFinset R W)
    (S_sub : Finset (ι → ℕ))
    (hsub : ∀ u ∈ S_sub,
      u ∈ Fintype.piFinset B ∧ ¬ ∀ i j : ι, i ≠ j → Nat.Coprime (u i) (u j))
    (ω : ι → ℕ → ℝ)
    (hω_nn : ∀ (i : ι), ∀ u ∈ sqfreeCoprimeFinset R W, 0 ≤ ω i u)
    (hω_top : ∀ (i : ι), ∀ g ∈ sqfreeCoprimeFinset R W,
      ω i g ≤ (g : ℝ) / (Nat.totient g : ℝ) ^ 2)
    (hω_mul : ∀ (i : ι),
      ∀ g ∈ sqfreeCoprimeFinset R W,
      ∀ e ∈ sqfreeCoprimeFinset R W,
      Nat.Coprime g e → ω i (g * e) ≤ ω i g * ω i e) :
    (∑ u ∈ S_sub, ∏ i : ι, ω i (u i)) ≤
    ((Fintype.card ι : ℝ) ^ 2 * (2 / Real.sqrt (w : ℝ))) *
      (∏ i : ι, (∑ e ∈ sqfreeCoprimeFinset R W, ω i e)) := by
  let S_W := sqfreeCoprimeFinset R W
  let S_tail := (Finset.Icc 2 R).filter (fun s => Squarefree s ∧ Nat.Coprime s W)
  let P_neq := (Finset.univ : Finset (ι × ι)).filter (fun p => p.1 ≠ p.2)
  have htail_sub : S_tail ⊆ S_W := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hg_icc, hcond⟩
    rcases Finset.mem_Icc.mp hg_icc with ⟨hg2, hgR⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hgR⟩, hcond⟩
  -- Every `u ∈ S_sub` witnesses at least one `(p, g) ∈ P_neq × S_tail`
  have hcover : ∀ u ∈ S_sub,
      (∏ i : ι, ω i (u i)) ≤
      ∑ p ∈ P_neq, ∑ g ∈ S_tail,
        if g ∣ u p.1 ∧ g ∣ u p.2 then ∏ i : ι, ω i (u i) else 0 := by
    intro u hu_sub
    rcases hsub u hu_sub with ⟨hu, hnot⟩
    have hprod_nn : 0 ≤ ∏ i : ι, ω i (u i) :=
      Finset.prod_nonneg fun i _ => hω_nn i (u i) (hB i (Fintype.mem_piFinset.mp hu i))
    push_neg at hnot
    obtain ⟨i₀, j₀, hij₀, hnc⟩ := hnot
    let g₀ := Nat.gcd (u i₀) (u j₀)
    have hui₀ : u i₀ ∈ S_W := hB i₀ (Fintype.mem_piFinset.mp hu i₀)
    rcases Finset.mem_filter.mp hui₀ with ⟨hu_icc, hsf_u, hcp_u⟩
    rcases Finset.mem_Icc.mp hu_icc with ⟨hu1, huR⟩
    have hg₀_pos : 1 ≤ g₀ := Nat.gcd_pos_of_pos_left _ hu1
    have hg₀_ne1 : g₀ ≠ 1 := fun h1 => hnc (Nat.coprime_iff_gcd_eq_one.mpr h1)
    have hg₀_mem : g₀ ∈ S_tail :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega,
          le_trans (Nat.le_of_dvd hu1 (Nat.gcd_dvd_left _ _)) huR⟩,
         hsf_u.squarefree_of_dvd (Nat.gcd_dvd_left _ _),
         hcp_u.coprime_dvd_left (Nat.gcd_dvd_left _ _)⟩
    have hp₀_mem : (i₀, j₀) ∈ P_neq :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij₀⟩
    have hsingle :
        ∏ i : ι, ω i (u i) ≤
          ∑ g ∈ S_tail, if g ∣ u i₀ ∧ g ∣ u j₀ then ∏ i : ι, ω i (u i) else 0 := by
      calc (∏ i : ι, ω i (u i))
          = (if g₀ ∣ u i₀ ∧ g₀ ∣ u j₀ then ∏ i : ι, ω i (u i) else 0) := by
              rw [if_pos ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩]
        _ ≤ ∑ g ∈ S_tail, if g ∣ u i₀ ∧ g ∣ u j₀ then ∏ i : ι, ω i (u i) else 0 :=
              Finset.single_le_sum
                (f := fun g => if g ∣ u i₀ ∧ g ∣ u j₀ then ∏ i : ι, ω i (u i) else 0)
                (fun _ _ => by dsimp only; split_ifs; exact hprod_nn; exact le_rfl) hg₀_mem
    exact le_trans hsingle
      (Finset.single_le_sum
        (f := fun p : ι × ι =>
          ∑ g ∈ S_tail, if g ∣ u p.1 ∧ g ∣ u p.2 then ∏ i : ι, ω i (u i) else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact hprod_nn; exact le_rfl)
        hp₀_mem)
  -- Bound fixed `(p, g) ∈ P_neq × S_tail` sum by `(g^2 / φ(g)^4) * ∏_i ∑_{e ∈ S_W} ω i e`
  have hpair_g : ∀ p ∈ P_neq, ∀ g ∈ S_tail,
      (∑ u ∈ Fintype.piFinset B, if g ∣ u p.1 ∧ g ∣ u p.2 then ∏ i : ι, ω i (u i) else 0) ≤
        ((g : ℝ) ^ 2 / (Nat.totient g : ℝ) ^ 4) * (∏ i : ι, (∑ e ∈ S_W, ω i e)) := by
    intro p hp g hg
    have hij : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hgW : g ∈ S_W := htail_sub hg
    let B' : ι → Finset ℕ := fun i =>
      if i = p.1 ∨ i = p.2 then (B i).filter (fun u => g ∣ u) else B i
    have hset :
        (Fintype.piFinset B).filter (fun u => g ∣ u p.1 ∧ g ∣ u p.2) = Fintype.piFinset B' := by
      ext u
      simp only [B', Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨huB, hd1, hd2⟩ i
        by_cases hi : i = p.1 ∨ i = p.2
        · rw [if_pos hi]
          refine Finset.mem_filter.mpr ⟨huB i, ?_⟩
          rcases hi with rfl | rfl
          · exact hd1
          · exact hd2
        · rw [if_neg hi]
          exact huB i
      · intro huB'
        refine ⟨fun i => ?_, ?_, ?_⟩
        · have h := huB' i
          by_cases hi : i = p.1 ∨ i = p.2
          · rw [if_pos hi] at h
            exact (Finset.mem_filter.mp h).1
          · rw [if_neg hi] at h
            exact h
        · have h1 := huB' p.1
          rw [if_pos (Or.inl rfl)] at h1
          exact (Finset.mem_filter.mp h1).2
        · have h2 := huB' p.2
          rw [if_pos (Or.inr rfl)] at h2
          exact (Finset.mem_filter.mp h2).2
    rw [← Finset.sum_filter, hset]
    have hpi :
        (∑ u ∈ Fintype.piFinset B', ∏ i : ι, ω i (u i)) =
          ∏ i : ι, (∑ u ∈ B' i, ω i u) :=
      (Finset.prod_univ_sum B' ω).symm
    rw [hpi]
    have hp2_mem : p.2 ∈ (Finset.univ : Finset ι).erase p.1 :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ p.2⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ u ∈ B' i, ω i u) (Finset.mem_univ p.1),
      ← Finset.mul_prod_erase (Finset.univ.erase p.1) (fun i => ∑ u ∈ B' i, ω i u) hp2_mem,
      ← Finset.mul_prod_erase Finset.univ (fun i => ∑ e ∈ S_W, ω i e) (Finset.mem_univ p.1),
      ← Finset.mul_prod_erase (Finset.univ.erase p.1) (fun i => ∑ e ∈ S_W, ω i e) hp2_mem]
    have hS_nn : ∀ i : ι, 0 ≤ ∑ e ∈ S_W, ω i e :=
      fun i => Finset.sum_nonneg fun e he => hω_nn i e he
    have h1_le :
        (∑ u ∈ B' p.1, ω p.1 u) ≤
          ((g : ℝ) / (Nat.totient g : ℝ) ^ 2) * (∑ e ∈ S_W, ω p.1 e) := by
      dsimp [B']
      rw [if_pos (Or.inl rfl)]
      exact le_trans
        (sum_filter_dvd_sqfreeCoprimeFinset_le (hB p.1) (hω_nn p.1) (hω_mul p.1) hgW)
        (mul_le_mul_of_nonneg_right (hω_top p.1 g hgW) (hS_nn p.1))
    have h2_le :
        (∑ u ∈ B' p.2, ω p.2 u) ≤
          ((g : ℝ) / (Nat.totient g : ℝ) ^ 2) * (∑ e ∈ S_W, ω p.2 e) := by
      dsimp [B']
      rw [if_pos (Or.inr rfl)]
      exact le_trans
        (sum_filter_dvd_sqfreeCoprimeFinset_le (hB p.2) (hω_nn p.2) (hω_mul p.2) hgW)
        (mul_le_mul_of_nonneg_right (hω_top p.2 g hgW) (hS_nn p.2))
    have hrest_le :
        (∏ i ∈ (Finset.univ.erase p.1).erase p.2, (∑ u ∈ B' i, ω i u)) ≤
          ∏ i ∈ (Finset.univ.erase p.1).erase p.2, (∑ e ∈ S_W, ω i e) := by
      refine Finset.prod_le_prod
        (fun i _ => Finset.sum_nonneg fun u hu => ?_)
        (fun i hi => ?_)
      · dsimp [B'] at hu
        split_ifs at hu
        · exact hω_nn i u (hB i (Finset.mem_filter.mp hu).1)
        · exact hω_nn i u (hB i hu)
      · have hne2 : i ≠ p.2 := (Finset.mem_erase.mp hi).1
        have hne1 : i ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        dsimp [B']
        rw [if_neg (fun h => h.elim hne1 hne2)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (hB i) (fun e he _ => hω_nn i e he)
    have hB'2_nn : 0 ≤ ∑ u ∈ B' p.2, ω p.2 u := by
      dsimp [B']
      rw [if_pos (Or.inr rfl)]
      exact Finset.sum_nonneg fun u hu => hω_nn p.2 u (hB p.2 (Finset.mem_filter.mp hu).1)
    have hrest_nn : 0 ≤ ∏ i ∈ (Finset.univ.erase p.1).erase p.2, (∑ u ∈ B' i, ω i u) := by
      refine Finset.prod_nonneg fun i hi => ?_
      have hne2 : i ≠ p.2 := (Finset.mem_erase.mp hi).1
      have hne1 : i ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      dsimp [B']
      rw [if_neg (fun h => h.elim hne1 hne2)]
      exact Finset.sum_nonneg fun u hu => hω_nn i u (hB i hu)
    have h2_rest :
        (∑ u ∈ B' p.2, ω p.2 u) *
          (∏ i ∈ (Finset.univ.erase p.1).erase p.2, (∑ u ∈ B' i, ω i u)) ≤
        (((g : ℝ) / (Nat.totient g : ℝ) ^ 2) * (∑ e ∈ S_W, ω p.2 e)) *
          (∏ i ∈ (Finset.univ.erase p.1).erase p.2, (∑ e ∈ S_W, ω i e)) :=
      mul_le_mul h2_le hrest_le hrest_nn
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (hS_nn p.2))
    calc (∑ u ∈ B' p.1, ω p.1 u) *
            ((∑ u ∈ B' p.2, ω p.2 u) *
              (∏ i ∈ (Finset.univ.erase p.1).erase p.2, (∑ u ∈ B' i, ω i u)))
        ≤ (((g : ℝ) / (Nat.totient g : ℝ) ^ 2) * (∑ e ∈ S_W, ω p.1 e)) *
            ((((g : ℝ) / (Nat.totient g : ℝ) ^ 2) * (∑ e ∈ S_W, ω p.2 e)) *
              (∏ i ∈ (Finset.univ.erase p.1).erase p.2, (∑ e ∈ S_W, ω i e))) :=
          mul_le_mul h1_le h2_rest (mul_nonneg hB'2_nn hrest_nn)
            (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (hS_nn p.1))
      _ = ((g : ℝ) ^ 2 / (Nat.totient g : ℝ) ^ 4) *
            ((∑ e ∈ S_W, ω p.1 e) *
              ((∑ e ∈ S_W, ω p.2 e) *
                (∏ i ∈ (Finset.univ.erase p.1).erase p.2, (∑ e ∈ S_W, ω i e)))) := by
          ring
  -- Assemble the outer sum over `u`, swap with `p ∈ P_neq` and `g ∈ S_tail`, and apply `sum_sqfree_coprime_sieve_tail_le`
  have hsub_pi : S_sub ⊆ Fintype.piFinset B := fun u hu => (hsub u hu).1
  have hP_card : (P_neq.card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
    have h1 : P_neq.card ≤ (Finset.univ : Finset (ι × ι)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_univ, Fintype.card_prod] at h1
    have h2 : (P_neq.card : ℝ) ≤ ((Fintype.card ι * Fintype.card ι : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    linarith [show (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) ^ 2 by ring]
  have htail_le : (∑ g ∈ S_tail, ((g : ℝ) ^ 2 / (Nat.totient g : ℝ) ^ 4)) ≤
      2 / Real.sqrt (w : ℝ) := by
    dsimp only [S_tail]
    rw [hW_eq]
    exact (sum_sqfree_coprime_sieve_tail_le (R := R) hw).2
  have hprod_S_nn : 0 ≤ ∏ i : ι, (∑ e ∈ S_W, ω i e) :=
    Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun e he => hω_nn i e he
  calc (∑ u ∈ S_sub, ∏ i : ι, ω i (u i))
      ≤ ∑ u ∈ S_sub, ∑ p ∈ P_neq, ∑ g ∈ S_tail,
          (if g ∣ u p.1 ∧ g ∣ u p.2 then ∏ i : ι, ω i (u i) else 0) :=
        Finset.sum_le_sum hcover
    _ ≤ ∑ u ∈ Fintype.piFinset B, ∑ p ∈ P_neq, ∑ g ∈ S_tail,
          (if g ∣ u p.1 ∧ g ∣ u p.2 then ∏ i : ι, ω i (u i) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_pi fun u hu _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs
            · exact Finset.prod_nonneg fun i _ => hω_nn i (u i) (hB i (Fintype.mem_piFinset.mp hu i))
            · exact le_rfl
    _ = ∑ p ∈ P_neq, ∑ g ∈ S_tail, ∑ u ∈ Fintype.piFinset B,
          (if g ∣ u p.1 ∧ g ∣ u p.2 then ∏ i : ι, ω i (u i) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ ≤ ∑ p ∈ P_neq, ∑ g ∈ S_tail,
          (((g : ℝ) ^ 2 / (Nat.totient g : ℝ) ^ 4) * (∏ i : ι, (∑ e ∈ S_W, ω i e))) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun g hg => hpair_g p hp g hg
    _ = (P_neq.card : ℝ) *
          (∑ g ∈ S_tail, ((g : ℝ) ^ 2 / (Nat.totient g : ℝ) ^ 4)) *
          (∏ i : ι, (∑ e ∈ S_W, ω i e)) := by
        simp_rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
        try ring
    _ ≤ ((Fintype.card ι : ℝ) ^ 2 * (2 / Real.sqrt (w : ℝ))) *
          (∏ i : ι, (∑ e ∈ S_W, ω i e)) := by
        refine mul_le_mul_of_nonneg_right ?_ hprod_S_nn
        exact mul_le_mul hP_card htail_le
          (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 4))
          (sq_nonneg _)

/-- **Two-Sided Multidimensional `S₁` Simplex Box Asymptotic Bounds**:
For `1 ≤ k`, `1 ≤ L`, `1 ≤ R`, `w ≥ 7` with `16 * k^4 ≤ w` (so `2 * (k : ℝ)^2 / √w ≤ 1 / 2`),
`IsSimplexPartition L T x`, `∀ j, 0 ≤ g j`, and relative bin tolerance `0 < δ` (`k * δ ≤ 1 / 2`)
satisfying `2 * totientAsymptoticConst W ≤ δ * M_log * simplexMinBinWidth hL x` (where
`W = ∏_{p ≤ w} p` and `M_log = (φ(W) / W) * ln R`), let `G = ∑_{j : Fin L} g j` and
`S_tot = sqfreeCoprimeTotientSum W (R : ℝ)`. Then:
1. **Upper bound**:
   `maynardS1QuadraticForm k R W (maynardSimplexLambda k L R W x g) ≤ (1 + 2 * k * δ) * M_log^k * maynardBoxIntegralI k L x g + (4 * k^2 / √w) * G^(2 * k) * S_tot^k`;
2. **Lower bound**:
   `(1 - k * δ) * M_log^k * maynardBoxIntegralI k L x g - (6 * k^2 / √w) * G^(2 * k) * S_tot^k ≤ maynardS1QuadraticForm k R W (maynardSimplexLambda k L R W x g)`. -/
theorem maynardS1QuadraticForm_simplex_bounds {k L R w : ℕ} {T δ : ℝ}
    {x : Fin (L + 1) → ℝ} {g : Fin L → ℝ}
    (hk : 1 ≤ k) (hL : 1 ≤ L) (hR : 1 ≤ R) (hw : 7 ≤ w)
    (hkw : 2 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ) ≤ 1 / 2)
    (hx : IsSimplexPartition L T x) (hg_nn : ∀ j : Fin L, 0 ≤ g j)
    (hδ_pos : 0 < δ) (hkδ : (k : ℝ) * δ ≤ 1 / 2)
    (hδ_bin :
      2 * totientAsymptoticConst (∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p) ≤
        δ * (((Nat.totient (∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p) : ℝ) /
          ((∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p : ℕ) : ℝ)) * Real.log (R : ℝ)) *
          simplexMinBinWidth hL x) :
    let W := ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p
    let M_log := ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ)
    let G := ∑ j : Fin L, g j
    let S_tot := sqfreeCoprimeTotientSum W (R : ℝ)
    let Q₁ := maynardS1QuadraticForm k R W (maynardSimplexLambda k L R W x g)
    Q₁ ≤ (1 + 2 * (k : ℝ) * δ) * M_log ^ k * maynardBoxIntegralI k L x g +
      (4 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ k ∧
    (1 - (k : ℝ) * δ) * M_log ^ k * maynardBoxIntegralI k L x g -
      (6 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ k ≤ Q₁ := by
  let W := ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p
  have hW : 1 ≤ W :=
    Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  let M_log := ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ)
  let G := ∑ j : Fin L, g j
  let S_W := sqfreeCoprimeFinset R W
  let S_tot := sqfreeCoprimeTotientSum W (R : ℝ)
  have hSW_sum : (∑ u ∈ S_W, (1 / (Nat.totient u : ℝ))) = S_tot :=
    sum_sqfreeCoprimeFinset_eq_totientSum R W
  have hM_nn : 0 ≤ M_log :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_nonneg (by exact_mod_cast hR))
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun j _ => hg_nn j
  have hStot_nn : 0 ≤ S_tot := by
    rw [← hSW_sum]
    exact Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)
  -- Split `maynardS1QuadraticForm_diagonalization` into `Diag` (`∀ p, c.2 p = 1`) and `OffDiag`
  let F_s1 : (Fin k → ℕ) × (Fin k × Fin k → ℕ) → ℝ := fun c =>
    (∏ p : Fin k × Fin k,
      (((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2)) *
    (maynardDiscreteSimplexY k L R W x g (s1LeftTuple c) *
      maynardDiscreteSimplexY k L R W x g (s1RightTuple c) /
      (∏ i : Fin k, (Nat.totient (c.1 i) : ℝ)))
  let C_diag := (s1ConfigSet k R W).filter (fun c => ∀ p : Fin k × Fin k, c.2 p = 1)
  let C_off := (s1ConfigSet k R W).filter (fun c => ¬ ∀ p : Fin k × Fin k, c.2 p = 1)
  have hQ₁_split :
      maynardS1QuadraticForm k R W (maynardSimplexLambda k L R W x g) =
        (∑ c ∈ C_diag, F_s1 c) + (∑ c ∈ C_off, F_s1 c) := by
    rw [maynardS1QuadraticForm_diagonalization]
    exact (Finset.sum_filter_add_sum_filter_not (s1ConfigSet k R W)
      (fun c => ∀ p : Fin k × Fin k, c.2 p = 1) F_s1).symm
  -- Step 1: Bound `|∑_{c ∈ C_off} F_s1 c| ≤ (4 * k^2 / √w) * G^(2 * k) * S_tot^k`
  have hoff_abs_le :
      |∑ c ∈ C_off, F_s1 c| ≤
        (4 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ k := by
    have hpt_off : ∀ c ∈ C_off,
        |F_s1 c| ≤
          G ^ (2 * k) *
            ((∏ i : Fin k, (1 / (Nat.totient (c.1 i) : ℝ))) *
              (∏ p : Fin k × Fin k, (1 / (Nat.totient (c.2 p) : ℝ) ^ 2))) := by
      intro c hc
      dsimp [F_s1]
      rw [abs_mul, abs_div, Finset.abs_prod]
      have hy1 := maynardDiscreteSimplexY_properties (W := W) hR hx hg_nn (s1LeftTuple c)
      have hy2 := maynardDiscreteSimplexY_properties (W := W) hR hx hg_nn (s1RightTuple c)
      have hy_prod_le :
          |maynardDiscreteSimplexY k L R W x g (s1LeftTuple c) *
              maynardDiscreteSimplexY k L R W x g (s1RightTuple c)| ≤
            G ^ (2 * k) := by
        rw [abs_of_nonneg (mul_nonneg hy1.1 hy2.1), two_mul, pow_add]
        exact mul_le_mul hy1.2.1 hy2.2.1 hy2.1 (pow_nonneg hG_nn k)
      have hmu_le :
          (∏ p : Fin k × Fin k,
            |(((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2)|) ≤
          ∏ p : Fin k × Fin k, (1 / (Nat.totient (c.2 p) : ℝ) ^ 2) := by
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => ?_
        rw [abs_div, abs_of_nonneg (sq_nonneg (Nat.totient (c.2 p) : ℝ))]
        have hm : |((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := c.2 p)
        exact div_le_div_of_nonneg_right hm (sq_nonneg _)
      have hden_pos : 0 ≤ ∏ i : Fin k, (Nat.totient (c.1 i) : ℝ) :=
        Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
      rw [abs_of_nonneg hden_pos]
      have hinv_u :
          1 / (∏ i : Fin k, (Nat.totient (c.1 i) : ℝ)) =
            ∏ i : Fin k, (1 / (Nat.totient (c.1 i) : ℝ)) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one]
      have hdiv_le :
          |maynardDiscreteSimplexY k L R W x g (s1LeftTuple c) *
              maynardDiscreteSimplexY k L R W x g (s1RightTuple c)| /
            (∏ i : Fin k, (Nat.totient (c.1 i) : ℝ)) ≤
          G ^ (2 * k) * (∏ i : Fin k, (1 / (Nat.totient (c.1 i) : ℝ))) := by
        rw [← hinv_u, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_right hy_prod_le (one_div_nonneg.mpr hden_pos)
      calc (∏ p : Fin k × Fin k,
              |(((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2)|) *
            (|maynardDiscreteSimplexY k L R W x g (s1LeftTuple c) *
                maynardDiscreteSimplexY k L R W x g (s1RightTuple c)| /
              (∏ i : Fin k, (Nat.totient (c.1 i) : ℝ)))
          ≤ (∏ p : Fin k × Fin k, (1 / (Nat.totient (c.2 p) : ℝ) ^ 2)) *
              (G ^ (2 * k) * (∏ i : Fin k, (1 / (Nat.totient (c.1 i) : ℝ)))) :=
            mul_le_mul hmu_le hdiv_le
              (div_nonneg (abs_nonneg _) hden_pos)
              (Finset.prod_nonneg fun _ _ => one_div_nonneg.mpr (sq_nonneg _))
        _ = _ := by ring
    -- Sum `(∏ 1/φ(u_i)) * (∏ 1/φ(s_p)^2)` over `(s1AmbientSet k R W).filter (¬ ∀ p, c.2 p = 1)`
    let Amb_off := (s1AmbientSet k R W).filter (fun c => ¬ ∀ p : Fin k × Fin k, c.2 p = 1)
    have hsub_amb : C_off ⊆ Amb_off := fun c hc =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1,
        (Finset.mem_filter.mp hc).2⟩
    let S_box := Fintype.piFinset (fun p : Fin k × Fin k =>
      if p.1 = p.2 then ({1} : Finset ℕ) else S_W)
    have hs1_mem : (fun _ : Fin k × Fin k => (1 : ℕ)) ∈ S_box := by
      refine Fintype.mem_piFinset.mpr fun p => ?_
      by_cases hp : p.1 = p.2
      · rw [if_pos hp]; exact Finset.mem_singleton_self 1
      · rw [if_neg hp]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one, Nat.coprime_one_left W⟩
    have hs_tail_sum :
        (∑ s ∈ S_box.erase (fun _ => 1),
          (∏ p : Fin k × Fin k, (1 / (Nat.totient (s p) : ℝ) ^ 2))) ≤
        4 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ) := by
      have herase :
          (∑ s ∈ S_box.erase (fun _ => 1),
            (∏ p : Fin k × Fin k, (1 / (Nat.totient (s p) : ℝ) ^ 2))) =
          (∑ s ∈ S_box, (∏ p : Fin k × Fin k, (1 / (Nat.totient (s p) : ℝ) ^ 2))) - 1 := by
        have hadd := Finset.add_sum_erase S_box
          (fun s => ∏ p : Fin k × Fin k, (1 / (Nat.totient (s p) : ℝ) ^ 2)) hs1_mem
        have h1_val : (∏ _p : Fin k × Fin k, (1 / (Nat.totient 1 : ℝ) ^ 2)) = 1 := by simp
        linarith
      rw [herase]
      have hpi_s :
          (∑ s ∈ S_box, (∏ p : Fin k × Fin k, (1 / (Nat.totient (s p) : ℝ) ^ 2))) =
            ∏ p : Fin k × Fin k,
              (∑ u ∈ (if p.1 = p.2 then ({1} : Finset ℕ) else S_W),
                (1 / (Nat.totient u : ℝ) ^ 2)) :=
        (Finset.prod_univ_sum
          (fun p : Fin k × Fin k => if p.1 = p.2 then ({1} : Finset ℕ) else S_W)
          (fun (_ : Fin k × Fin k) (u : ℕ) => (1 / (Nat.totient u : ℝ) ^ 2))).symm
      rw [hpi_s]
      -- Bound each factor by `1 + 2 / √w`
      have hSW_sq :
          (∑ u ∈ S_W, (1 / (Nat.totient u : ℝ) ^ 2)) ≤ 1 + 2 / Real.sqrt (w : ℝ) := by
        have h1_in : (1 : ℕ) ∈ S_W :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one, Nat.coprime_one_left W⟩
        rw [← Finset.add_sum_erase S_W _ h1_in]
        have her_eq :
            S_W.erase 1 = (Finset.Icc 2 R).filter (fun s => Squarefree s ∧ Nat.Coprime s W) := by
          ext u
          simp only [S_W, sqfreeCoprimeFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨hne1, ⟨hu1, huR⟩, hcond⟩
            exact ⟨⟨by omega, huR⟩, hcond⟩
          · rintro ⟨⟨hu2, huR⟩, hcond⟩
            exact ⟨by omega, ⟨by omega, huR⟩, hcond⟩
        rw [her_eq]
        have ht := sum_sqfree_coprime_sieve_tail_le (R := R) hw
        have h1v : (1 : ℝ) / (Nat.totient 1 : ℝ) ^ 2 = 1 := by simp
        linarith [ht.1, ht.2]
      have hprod_le_pow :
          (∏ p : Fin k × Fin k,
            (∑ u ∈ (if p.1 = p.2 then ({1} : Finset ℕ) else S_W),
              (1 / (Nat.totient u : ℝ) ^ 2))) ≤
          (1 + 2 / Real.sqrt (w : ℝ)) ^ (k * k) := by
        calc (∏ p : Fin k × Fin k,
                (∑ u ∈ (if p.1 = p.2 then ({1} : Finset ℕ) else S_W),
                  (1 / (Nat.totient u : ℝ) ^ 2)))
            ≤ ∏ _p : Fin k × Fin k, (1 + 2 / Real.sqrt (w : ℝ)) := by
              refine Finset.prod_le_prod
                (fun _ _ => Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (sq_nonneg _))
                fun p _ => ?_
              by_cases hp : p.1 = p.2
              · rw [if_pos hp, Finset.sum_singleton]
                have hnn : (0 : ℝ) ≤ 2 / Real.sqrt (w : ℝ) := by positivity
                simp only [Nat.totient_one, Nat.cast_one, one_pow, div_one]
                linarith
              · rw [if_neg hp]
                exact hSW_sq
          _ = (1 + 2 / Real.sqrt (w : ℝ)) ^ (k * k) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have hbern := one_add_pow_sub_one_le_two_mul (k * k)
        (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt (w : ℝ))
        (by
          push_cast
          linarith [show ((k : ℝ) * (k : ℝ)) * (2 / Real.sqrt (w : ℝ)) =
            2 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ) by ring])
      push_cast at hbern
      linarith [hprod_le_pow, hbern,
        show 2 * ((k : ℝ) * (k : ℝ)) * (2 / Real.sqrt (w : ℝ)) =
          4 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ) by ring]
    have hamb_eq :
        Amb_off = Fintype.piFinset (fun _ : Fin k => S_W) ×ˢ (S_box.erase (fun _ => 1)) := by
      ext c
      simp only [Amb_off, s1AmbientSet, S_box, Finset.mem_filter, Finset.mem_product,
        Finset.mem_erase]
      constructor
      · rintro ⟨⟨hu, hs⟩, hnot⟩
        exact ⟨hu, ⟨fun heq => hnot (fun p => congrFun heq p), hs⟩⟩
      · rintro ⟨hu, ⟨hne, hs⟩⟩
        exact ⟨⟨hu, hs⟩, fun hall => hne (funext hall)⟩
    have hamb_sum :
        (∑ c ∈ Amb_off,
          ((∏ i : Fin k, (1 / (Nat.totient (c.1 i) : ℝ))) *
            (∏ p : Fin k × Fin k, (1 / (Nat.totient (c.2 p) : ℝ) ^ 2)))) ≤
        (4 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) * S_tot ^ k := by
      rw [hamb_eq, Finset.sum_product]
      dsimp only
      rw [← Finset.sum_mul_sum]
      have hu_sum :
          (∑ u ∈ Fintype.piFinset (fun _ : Fin k => S_W),
            (∏ i : Fin k, (1 / (Nat.totient (u i) : ℝ)))) = S_tot ^ k := by
        rw [(Finset.prod_univ_sum (fun _ : Fin k => S_W)
            (fun (_ : Fin k) (u : ℕ) => (1 / (Nat.totient u : ℝ)))).symm,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, hSW_sum]
      rw [hu_sum, mul_comm (S_tot ^ k)]
      exact mul_le_mul_of_nonneg_right hs_tail_sum (pow_nonneg hStot_nn k)
    calc |∑ c ∈ C_off, F_s1 c|
        ≤ ∑ c ∈ C_off, |F_s1 c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ C_off,
            (G ^ (2 * k) *
              ((∏ i : Fin k, (1 / (Nat.totient (c.1 i) : ℝ))) *
                (∏ p : Fin k × Fin k, (1 / (Nat.totient (c.2 p) : ℝ) ^ 2)))) :=
          Finset.sum_le_sum hpt_off
      _ ≤ ∑ c ∈ Amb_off,
            (G ^ (2 * k) *
              ((∏ i : Fin k, (1 / (Nat.totient (c.1 i) : ℝ))) *
                (∏ p : Fin k × Fin k, (1 / (Nat.totient (c.2 p) : ℝ) ^ 2)))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_amb fun _ _ _ =>
            mul_nonneg (pow_nonneg hG_nn _)
              (mul_nonneg
                (Finset.prod_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
                (Finset.prod_nonneg fun _ _ => one_div_nonneg.mpr (sq_nonneg _)))
      _ = G ^ (2 * k) *
            (∑ c ∈ Amb_off,
              ((∏ i : Fin k, (1 / (Nat.totient (c.1 i) : ℝ))) *
                (∏ p : Fin k × Fin k, (1 / (Nat.totient (c.2 p) : ℝ) ^ 2)))) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ G ^ (2 * k) * ((4 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) * S_tot ^ k) :=
          mul_le_mul_of_nonneg_left hamb_sum (pow_nonneg hG_nn _)
      _ = (4 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ k := by ring
  -- Step 2: Identify `∑_{c ∈ C_diag} F_s1 c` with the pairwise-coprime `u`-sum
  let U_cop := (Fintype.piFinset (fun _ : Fin k => S_W)).filter
    (fun u => ∀ i j : Fin k, i ≠ j → Nat.Coprime (u i) (u j))
  have hdiag_eq :
      (∑ c ∈ C_diag, F_s1 c) =
        ∑ u ∈ U_cop,
          (maynardDiscreteSimplexY k L R W x g u) ^ 2 /
            (∏ i : Fin k, (Nat.totient (u i) : ℝ)) := by
    symm
    refine Finset.sum_bij (fun u _ => (u, fun _ => 1)) ?_ ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_pi, hpair_u⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hpair_u, ?_, ?_⟩, fun _ => rfl⟩
      · refine Finset.mem_product.mpr ⟨hu_pi, Fintype.mem_piFinset.mpr fun p => ?_⟩
        by_cases hp : p.1 = p.2
        · rw [if_pos hp]; exact Finset.mem_singleton_self 1
        · rw [if_neg hp]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one, Nat.coprime_one_left W⟩
      · exact fun _ _ => Nat.coprime_one_right _
      · exact fun _ _ _ => Nat.coprime_one_left _
    · intro u₁ _ u₂ _ h
      exact (Prod.mk.inj h).1
    · intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hc_cfg, hs1⟩
      rcases Finset.mem_filter.mp hc_cfg with ⟨hc_amb, hpair_u, _, _⟩
      exact ⟨c.1, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hc_amb).1, hpair_u⟩,
        Prod.ext rfl (funext fun p => (hs1 p).symm)⟩
    · intro u _
      dsimp [F_s1]
      have hL1 : s1LeftTuple (u, fun _ : Fin k × Fin k => 1) = u := by
        funext i; simp [s1LeftTuple]
      have hR1 : s1RightTuple (u, fun _ : Fin k × Fin k => 1) = u := by
        funext j; simp [s1RightTuple]
      rw [hL1, hR1]
      simp [sq]
  -- Unconstrained product-box sum over active simplex cells `a : Fin k → Fin L`
  let Box_main : ℝ :=
    ∑ a : Fin k → Fin L,
      if (∑ i : Fin k, x (a i).succ) ≤ 1 then
        ∏ i : Fin k, ((g (a i)) ^ 2 * (∑ u ∈ simplexLogBinFinset R W x (a i), (1 / (Nat.totient u : ℝ))))
      else 0
  have hbin_sub_SW : ∀ j : Fin L, simplexLogBinFinset R W x j ⊆ S_W := by
    intro j u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_icc, hcp, hbin⟩
    exact Finset.mem_filter.mpr ⟨hu_icc, hbin.1, hcp⟩
  have hbin_iff : ∀ (j : Fin L) (u : ℕ), u ∈ S_W →
      (inSimplexLogBin R x j u ↔ u ∈ simplexLogBinFinset R W x j) := by
    intro j u hu
    simp only [simplexLogBinFinset, Finset.mem_filter]
    exact ⟨fun hb => ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.2, hb⟩,
      fun h => h.2.2⟩
  -- Compare `∑_{u ∈ U_cop} y_u^2 / ∏ φ(u_i)` with `Box_main`:
  -- (a) `∑_{u ∈ U_cop} y_u^2 / ∏ φ(u_i) ≤ Box_main`
  -- (b) `Box_main - ∑_{u ∈ U_cop} y_u^2 / ∏ φ(u_i) ≤ (2 * k^2 / √w) * G^(2 * k) * S_tot^k`
  have hU_vs_Box :
      (∑ u ∈ U_cop,
        (maynardDiscreteSimplexY k L R W x g u) ^ 2 / (∏ i : Fin k, (Nat.totient (u i) : ℝ))) ≤
        Box_main ∧
      Box_main -
        (∑ u ∈ U_cop,
          (maynardDiscreteSimplexY k L R W x g u) ^ 2 / (∏ i : Fin k, (Nat.totient (u i) : ℝ))) ≤
        (2 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ k := by
    -- Rewrite `Box_main` as a sum over `u ∈ Fintype.piFinset (fun _ : Fin k => S_W)`
    let cellWeight : (Fin k → ℕ) → ℝ := fun u =>
      ∑ a : Fin k → Fin L,
        if (∑ i : Fin k, x (a i).succ) ≤ 1 ∧ (∀ i : Fin k, inSimplexLogBin R x (a i) (u i)) then
          (∏ i : Fin k, (g (a i)) ^ 2) / (∏ i : Fin k, (Nat.totient (u i) : ℝ))
        else 0
    have hBox_as_u :
        Box_main = ∑ u ∈ Fintype.piFinset (fun _ : Fin k => S_W), cellWeight u := by
      dsimp [Box_main, cellWeight]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hc : (∑ i : Fin k, x (a i).succ) ≤ 1
      · rw [if_pos hc]
        have hrew : ∀ u ∈ Fintype.piFinset (fun _ : Fin k => S_W),
            (if (∑ i : Fin k, x (a i).succ) ≤ 1 ∧
                (∀ i : Fin k, inSimplexLogBin R x (a i) (u i)) then
              (∏ i : Fin k, (g (a i)) ^ 2) / (∏ i : Fin k, (Nat.totient (u i) : ℝ))
            else 0) =
            if u ∈ Fintype.piFinset (fun i : Fin k => simplexLogBinFinset R W x (a i)) then
              ∏ i : Fin k, ((g (a i)) ^ 2 * (1 / (Nat.totient (u i) : ℝ)))
            else 0 := by
          intro u hu
          have hmem_iff :
              (∀ i : Fin k, inSimplexLogBin R x (a i) (u i)) ↔
                u ∈ Fintype.piFinset (fun i : Fin k => simplexLogBinFinset R W x (a i)) := by
            rw [Fintype.mem_piFinset]
            exact forall_congr' fun i => hbin_iff (a i) (u i) (Fintype.mem_piFinset.mp hu i)
          by_cases hb : ∀ i : Fin k, inSimplexLogBin R x (a i) (u i)
          · rw [if_pos ⟨hc, hb⟩, if_pos (hmem_iff.mp hb), Finset.prod_mul_distrib,
              Finset.prod_div_distrib, Finset.prod_const_one, div_eq_mul_one_div]
          · rw [if_neg (fun h => hb h.2), if_neg (fun h => hb (hmem_iff.mpr h))]
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
        have hsub_pi :
            Fintype.piFinset (fun i : Fin k => simplexLogBinFinset R W x (a i)) ⊆
              Fintype.piFinset (fun _ : Fin k => S_W) := fun u hu =>
          Fintype.mem_piFinset.mpr fun i => hbin_sub_SW (a i) (Fintype.mem_piFinset.mp hu i)
        have hfilt_eq :
            (Fintype.piFinset (fun _ : Fin k => S_W)).filter
              (fun u => u ∈ Fintype.piFinset (fun i : Fin k => simplexLogBinFinset R W x (a i))) =
            Fintype.piFinset (fun i : Fin k => simplexLogBinFinset R W x (a i)) :=
          Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hsub_pi)
        rw [hfilt_eq,
          (Finset.prod_univ_sum (fun i : Fin k => simplexLogBinFinset R W x (a i))
            (fun (i : Fin k) (u : ℕ) => (g (a i)) ^ 2 * (1 / (Nat.totient u : ℝ)))).symm]
        refine Finset.prod_congr rfl fun i _ => Finset.mul_sum _ _ _
      · rw [if_neg hc]
        symm
        exact Finset.sum_eq_zero fun u _ => if_neg (fun h => hc h.1)
    -- On `u ∈ U_cop`, `(maynardDiscreteSimplexY u)^2 / ∏ φ(u_i) = cellWeight u` EXACTLY!
    have hpt_cop : ∀ u ∈ U_cop,
        (maynardDiscreteSimplexY k L R W x g u) ^ 2 / (∏ i : Fin k, (Nat.totient (u i) : ℝ)) =
          cellWeight u := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_pi, hpair_u⟩
      rw [(maynardDiscreteSimplexY_properties (W := W) hR hx hg_nn u).2.2]
      by_cases hmem : u ∈ maynardSupportSet k R W
      · rw [if_pos hmem, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs
        · rfl
        · exact zero_div _
      · rw [if_neg hmem, zero_div]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases hcond :
            (∑ i : Fin k, x (a i).succ) ≤ 1 ∧ (∀ i : Fin k, inSimplexLogBin R x (a i) (u i))
        · exfalso
          have hprod_le := (inSimplexLogBin_properties hR hx).2.2 a u hcond.1 hcond.2
          have hu_mem : u ∈ maynardSupportSet k R W :=
            mem_maynardSupportSet_of_coords
              (fun i => Finset.mem_Icc.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hu_pi i)).1)
              hprod_le
              (fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hu_pi i)).2.1)
              (fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hu_pi i)).2.2)
              hpair_u
          exact hmem hu_mem
        · exact if_neg hcond
    have hcw_nn : ∀ u : Fin k → ℕ, 0 ≤ cellWeight u := fun u =>
      Finset.sum_nonneg fun a _ => by
        split_ifs
        · exact div_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _)
            (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
        · exact le_rfl
    have hcw_le : ∀ u : Fin k → ℕ,
        cellWeight u ≤ G ^ (2 * k) * (∏ i : Fin k, (1 / (Nat.totient (u i) : ℝ))) := by
      intro u
      have hdisj := (inSimplexLogBin_properties hR hx).2.1
      have hinv :
          1 / (∏ i : Fin k, (Nat.totient (u i) : ℝ)) =
            ∏ i : Fin k, (1 / (Nat.totient (u i) : ℝ)) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one]
      by_cases hex : ∃ a₀ : Fin k → Fin L, ∀ i : Fin k, inSimplexLogBin R x (a₀ i) (u i)
      · obtain ⟨a₀, ha₀⟩ := hex
        have huniq : ∀ a : Fin k → Fin L,
            (∀ i : Fin k, inSimplexLogBin R x (a i) (u i)) → a = a₀ :=
          fun a ha => funext fun i => hdisj (a i) (a₀ i) (u i) (ha i) (ha₀ i)
        have hsingle : cellWeight u =
            if (∑ i : Fin k, x (a₀ i).succ) ≤ 1 then
              (∏ i : Fin k, (g (a₀ i)) ^ 2) / (∏ i : Fin k, (Nat.totient (u i) : ℝ))
            else 0 := by
          dsimp [cellWeight]
          rw [Finset.sum_eq_single a₀]
          · by_cases hc : (∑ i : Fin k, x (a₀ i).succ) ≤ 1
            · rw [if_pos ⟨hc, ha₀⟩, if_pos hc]
            · rw [if_neg (fun h => hc h.1), if_neg hc]
          · intro a _ ha_ne
            rw [if_neg (fun h => ha_ne (huniq a h.2))]
          · intro hnot
            exact absurd (Finset.mem_univ a₀) hnot
        rw [hsingle]
        split_ifs
        · rw [div_eq_mul_one_div, hinv]
          refine mul_le_mul_of_nonneg_right ?_
            (Finset.prod_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
          have hg2_le : (∏ i : Fin k, (g (a₀ i)) ^ 2) ≤ (G ^ 2) ^ k := by
            calc (∏ i : Fin k, (g (a₀ i)) ^ 2)
                ≤ ∏ _i : Fin k, G ^ 2 :=
                  Finset.prod_le_prod (fun _ _ => sq_nonneg _) fun i _ =>
                    pow_le_pow_left₀ (hg_nn (a₀ i))
                      (Finset.single_le_sum (fun m _ => hg_nn m) (Finset.mem_univ (a₀ i))) 2
              _ = (G ^ 2) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rwa [← pow_mul] at hg2_le
        · exact mul_nonneg (pow_nonneg hG_nn _)
            (Finset.prod_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
      · have h0 : cellWeight u = 0 :=
          Finset.sum_eq_zero fun a _ => if_neg (fun h => hex ⟨a, h.2⟩)
        rw [h0]
        exact mul_nonneg (pow_nonneg hG_nn _)
          (Finset.prod_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
    let U_non := (Fintype.piFinset (fun _ : Fin k => S_W)).filter
      (fun u => ¬ ∀ i j : Fin k, i ≠ j → Nat.Coprime (u i) (u j))
    have hBox_split :
        Box_main = (∑ u ∈ U_cop, cellWeight u) + (∑ u ∈ U_non, cellWeight u) := by
      rw [hBox_as_u]
      exact (Finset.sum_filter_add_sum_filter_not
        (Fintype.piFinset (fun _ : Fin k => S_W))
        (fun u => ∀ i j : Fin k, i ≠ j → Nat.Coprime (u i) (u j)) cellWeight).symm
    rw [Finset.sum_congr rfl hpt_cop]
    refine ⟨?_, ?_⟩
    · rw [hBox_split]
      linarith [Finset.sum_nonneg (fun u (_ : u ∈ U_non) => hcw_nn u)]
    · rw [hBox_split, add_sub_cancel_left]
      have hdrop := piFinset_nonCoprime_drop_le (ι := Fin k) (R := R) (W := W) hw rfl
        (fun _ => S_W) (fun _ => Finset.Subset.refl _)
        U_non (fun u hu => Finset.mem_filter.mp hu)
        (fun _ u => 1 / (Nat.totient u : ℝ))
        (fun _ _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
        (fun _ g hg => by
          have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
          have ht_pos : (0 : ℝ) < (Nat.totient g : ℝ) :=
            Nat.cast_pos.mpr (Nat.totient_pos.mpr hg1)
          have ht_le : (Nat.totient g : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.totient_le g
          calc 1 / (Nat.totient g : ℝ)
              = (Nat.totient g : ℝ) / (Nat.totient g : ℝ) ^ 2 := by
                  have hne := ne_of_gt ht_pos; field_simp
            _ ≤ (g : ℝ) / (Nat.totient g : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right ht_le (sq_nonneg _))
        (fun _ g _ e _ hcop => by
          dsimp only
          rw [Nat.totient_mul hcop, Nat.cast_mul]
          exact le_of_eq (by ring))
      rw [Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hSW_sum] at hdrop
      calc (∑ u ∈ U_non, cellWeight u)
          ≤ ∑ u ∈ U_non, (G ^ (2 * k) * (∏ i : Fin k, (1 / (Nat.totient (u i) : ℝ)))) :=
            Finset.sum_le_sum fun u _ => hcw_le u
        _ = G ^ (2 * k) * (∑ u ∈ U_non, (∏ i : Fin k, (1 / (Nat.totient (u i) : ℝ)))) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ G ^ (2 * k) * (((k : ℝ) ^ 2 * (2 / Real.sqrt (w : ℝ))) * S_tot ^ k) :=
            mul_le_mul_of_nonneg_left hdrop (pow_nonneg hG_nn _)
        _ = (2 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ k := by ring
  -- Step 3: Enclose `Box_main` between `(1 - k * δ) * M_log^k * I_k(F)` and `(1 + 2 * k * δ) * M_log^k * I_k(F)`
  have hBox_enclose :
      (1 - (k : ℝ) * δ) * M_log ^ k * maynardBoxIntegralI k L x g ≤ Box_main ∧
      Box_main ≤ (1 + 2 * (k : ℝ) * δ) * M_log ^ k * maynardBoxIntegralI k L x g := by
    have hδ_le1 : δ ≤ 1 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hpow_lo : 1 - (k : ℝ) * δ ≤ (1 - δ) ^ k :=
      one_sub_mul_le_one_sub_pow k (le_of_lt hδ_pos) hδ_le1
    have hpow_hi : (1 + δ) ^ k ≤ 1 + 2 * (k : ℝ) * δ := by
      have hb := one_add_pow_sub_one_le_two_mul k (le_of_lt hδ_pos) hkδ
      linarith
    have hI_nn : 0 ≤ maynardBoxIntegralI k L x g := by
      unfold maynardBoxIntegralI
      refine Finset.sum_nonneg fun a _ => ?_
      split_ifs
      · exact Finset.prod_nonneg fun i _ =>
          mul_nonneg (le_of_lt (simplexBinWidth_pos hx (a i))) (sq_nonneg _)
      · exact le_rfl
    have hBox_lo : ((1 - δ) * M_log) ^ k * maynardBoxIntegralI k L x g ≤ Box_main := by
      dsimp [Box_main]
      unfold maynardBoxIntegralI
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases hc : (∑ i : Fin k, x (a i).succ) ≤ 1
      · rw [if_pos hc, if_pos hc]
        have hconst_prod :
            ((1 - δ) * M_log) ^ k *
              (∏ i : Fin k, simplexBinWidth x (a i) * (g (a i)) ^ 2) =
            ∏ i : Fin k, ((g (a i)) ^ 2 * ((1 - δ) * (M_log * simplexBinWidth x (a i)))) := by
          have hc_eq : ((1 - δ) * M_log) ^ k = ∏ _i : Fin k, ((1 - δ) * M_log) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hc_eq, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => by ring
        rw [hconst_prod]
        refine Finset.prod_le_prod
          (fun i _ => mul_nonneg (sq_nonneg _)
            (mul_nonneg (by linarith) (mul_nonneg hM_nn (le_of_lt (simplexBinWidth_pos hx (a i))))))
          fun i _ => mul_le_mul_of_nonneg_left
            (sqfree_coprime_bin_rel_bounds hW hR hL hx hδ_bin (a i)).1 (sq_nonneg _)
      · rw [if_neg hc, if_neg hc, mul_zero]
    have hBox_hi : Box_main ≤ ((1 + δ) * M_log) ^ k * maynardBoxIntegralI k L x g := by
      dsimp [Box_main]
      unfold maynardBoxIntegralI
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases hc : (∑ i : Fin k, x (a i).succ) ≤ 1
      · rw [if_pos hc, if_pos hc]
        have hconst_prod :
            ((1 + δ) * M_log) ^ k *
              (∏ i : Fin k, simplexBinWidth x (a i) * (g (a i)) ^ 2) =
            ∏ i : Fin k, ((g (a i)) ^ 2 * ((1 + δ) * (M_log * simplexBinWidth x (a i)))) := by
          have hc_eq : ((1 + δ) * M_log) ^ k = ∏ _i : Fin k, ((1 + δ) * M_log) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hc_eq, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => by ring
        rw [hconst_prod]
        refine Finset.prod_le_prod
          (fun i _ => mul_nonneg (sq_nonneg _)
            (Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)))
          fun i _ => mul_le_mul_of_nonneg_left
            (sqfree_coprime_bin_rel_bounds hW hR hL hx hδ_bin (a i)).2 (sq_nonneg _)
      · rw [if_neg hc, if_neg hc, mul_zero]
    rw [mul_pow] at hBox_lo hBox_hi
    refine ⟨?_, ?_⟩
    · exact le_trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow_lo (pow_nonneg hM_nn k)) hI_nn)
        hBox_lo
    · exact le_trans hBox_hi
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow_hi (pow_nonneg hM_nn k)) hI_nn)
  -- Combine `hQ₁_split`, `hdiag_eq`, `hoff_abs_le`, `hU_vs_Box`, and `hBox_enclose`
  have hoff_bds := abs_le.mp hoff_abs_le
  have h1_out :
      maynardS1QuadraticForm k R W (maynardSimplexLambda k L R W x g) ≤
        (1 + 2 * (k : ℝ) * δ) * M_log ^ k * maynardBoxIntegralI k L x g +
          (4 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ k := by
    rw [hQ₁_split, hdiag_eq]
    linarith [hU_vs_Box.1, hBox_enclose.2, hoff_bds.2]
  have h2_out :
      (1 - (k : ℝ) * δ) * M_log ^ k * maynardBoxIntegralI k L x g -
        (6 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ k ≤
      maynardS1QuadraticForm k R W (maynardSimplexLambda k L R W x g) := by
    rw [hQ₁_split, hdiag_eq]
    have hsum6 :
        (6 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ k =
          (2 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ k +
            (4 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ)) * G ^ (2 * k) * S_tot ^ k := by
      ring
    linarith [hU_vs_Box.2, hBox_enclose.1, hoff_bds.1, hsum6]
  exact ⟨h1_out, h2_out⟩

/-!
## 2. `PrimeThetaDistributionLevel θ`, Unconditional Character Orthogonality Variance, Cauchy–Schwarz Divisor Elimination, & `S₂` `totientMinusTwo` Diagonalization
-/

/-- Chebyshev prime logarithm sum in the arithmetic progression `p ≡ a (mod q)` up to `Y`:
`θ(Y; q, a) = ∑_{1 ≤ p ≤ ⌊Y⌋, Prime p, p % q = a % q} ln p`. -/
def chebyshevThetaAP (Y : ℝ) (q a : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 (Nat.floor Y)).filter (fun p => Nat.Prime p ∧ p % q = a % q),
    Real.log (p : ℝ)

lemma chebyshevThetaAP_nonneg (Y : ℝ) (q a : ℕ) : 0 ≤ chebyshevThetaAP Y q a := by
  unfold chebyshevThetaAP
  refine Finset.sum_nonneg fun p hp => ?_
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le
  exact Real.log_nonneg hp1

/-- Computable `Finset ℕ` of reduced residue representatives in `[1, q]` coprime to `q`. -/
def coprimeResidueFinset (q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)

lemma one_mem_coprimeResidueFinset {q : ℕ} (hq : 1 ≤ q) : 1 ∈ coprimeResidueFinset q :=
  Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hq⟩, Nat.coprime_one_left q⟩

/-- Maximum progression discrepancy `max_{1 ≤ a ≤ q, (a, q) = 1} |θ(Y; q, a) - Y / φ(q)|` (`0` at `q = 0`). -/
def maxChebyshevThetaAPError (Y : ℝ) (q : ℕ) : ℝ :=
  if hq : 1 ≤ q then
    (coprimeResidueFinset q).sup' ⟨1, one_mem_coprimeResidueFinset hq⟩
      (fun a => |chebyshevThetaAP Y q a - Y / (Nat.totient q : ℝ)|)
  else 0

/-- **Textbook Unweighted Level of Distribution `θ` for Primes in Arithmetic Progressions**:
For every logarithmic exponent `A > 0`, there exist a modulus back-off exponent `B ≥ 0` and a
constant `C > 0` such that for all `Y ≥ 2`,
`∑_{1 ≤ q ≤ ⌊Y^θ / (1 + ln Y)^B⌋} max_{(a, q) = 1} |θ(Y; q, a) - Y / φ(q)| ≤ C * Y / (1 + ln Y)^A`. -/
def PrimeThetaDistributionLevel (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, 0 < C ∧
    ∀ Y : ℝ, 2 ≤ Y →
      (∑ q ∈ Finset.Icc 1 (Nat.floor (Y ^ θ / (1 + Real.log Y) ^ B)),
        maxChebyshevThetaAPError Y q) ≤
      C * Y / (1 + Real.log Y) ^ A

/-- **The 1965 Bombieri–Vinogradov Theorem** (`θ = 1 / 2`, unweighted primes in arithmetic progressions). -/
def BombieriVinogradovTheorem : Prop :=
  PrimeThetaDistributionLevel (1 / 2)

lemma maxChebyshevThetaAPError_nonneg (Y : ℝ) (q : ℕ) :
    0 ≤ maxChebyshevThetaAPError Y q := by
  unfold maxChebyshevThetaAPError
  by_cases hq : 1 ≤ q
  · rw [dif_pos hq]
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun a => |chebyshevThetaAP Y q a - Y / (Nat.totient q : ℝ)|)
        (one_mem_coprimeResidueFinset hq))
  · rw [dif_neg hq]

/-- Because `chebyshevThetaAP Y q a` depends only on `a % q`, **every** integer `a : ℕ` (of any size)
coprime to `q` (`1 ≤ q`) satisfies `|chebyshevThetaAP Y q a - Y / φ(q)| ≤ maxChebyshevThetaAPError Y q`. -/
lemma chebyshevThetaAP_error_le_max (Y : ℝ) {q : ℕ} (hq : 1 ≤ q) {a : ℕ}
    (hcop : Nat.Coprime a q) :
    |chebyshevThetaAP Y q a - Y / (Nat.totient q : ℝ)| ≤ maxChebyshevThetaAPError Y q := by
  unfold maxChebyshevThetaAPError
  rw [dif_pos hq]
  rcases eq_or_lt_of_le hq with h1 | hq2
  · subst h1
    have hcongr : chebyshevThetaAP Y 1 a = chebyshevThetaAP Y 1 1 := by
      unfold chebyshevThetaAP
      simp [Nat.mod_one]
    rw [hcongr]
    exact Finset.le_sup' (f := fun b => |chebyshevThetaAP Y 1 b - Y / (Nat.totient 1 : ℝ)|)
      (one_mem_coprimeResidueFinset le_rfl)
  · let r := a % q
    have hr_lt : r < q := Nat.mod_lt a (by omega)
    have hr_cop : Nat.Coprime r q := by
      rw [Nat.coprime_iff_gcd_eq_one]
      calc Nat.gcd (a % q) q = Nat.gcd q a := (Nat.gcd_rec q a).symm
        _ = Nat.gcd a q := Nat.gcd_comm q a
        _ = 1 := hcop.gcd_eq_one
    have hr_ne0 : r ≠ 0 := by
      intro hr0
      have hdvd : q ∣ a := Nat.dvd_of_mod_eq_zero hr0
      have hq1 : q ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl
      have := Nat.le_of_dvd one_pos hq1
      omega
    have hr_mem : r ∈ coprimeResidueFinset q :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_of_lt hr_lt⟩, hr_cop⟩
    have hcongr : chebyshevThetaAP Y q a = chebyshevThetaAP Y q r := by
      unfold chebyshevThetaAP
      have hmod : r % q = a % q := Nat.mod_mod a q
      simp_rw [hmod]
    rw [hcongr]
    exact Finset.le_sup' (f := fun b => |chebyshevThetaAP Y q b - Y / (Nat.totient q : ℝ)|) hr_mem

/-- Elementary PNT-free upper bound on `maxChebyshevThetaAPError Y q` for squarefree `q` (`1 ≤ q ≤ Y`):
`maxChebyshevThetaAPError Y q ≤ (Y / q) * (totientAsymptoticConst 1 + 3 * ln Y)`. -/
lemma maxChebyshevThetaAPError_sqfree_le {Y : ℝ} {q : ℕ}
    (hY : 2 ≤ Y) (hq : 1 ≤ q) (hqY : (q : ℝ) ≤ Y) (hsf : Squarefree q) :
    maxChebyshevThetaAPError Y q ≤
      (Y / (q : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y) := by
  have hY0 : 0 ≤ Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg hY1
  unfold maxChebyshevThetaAPError
  rw [dif_pos hq]
  refine Finset.sup'_le _ _ fun a _ => ?_
  -- Bound `chebyshevThetaAP Y q a ≤ (2 * Y / q) * ln Y`
  let P_qa := (Finset.Icc 1 (Nat.floor Y)).filter (fun p => Nat.Prime p ∧ p % q = a % q)
  have htheta_nn : 0 ≤ chebyshevThetaAP Y q a := chebyshevThetaAP_nonneg Y q a
  have hcard_le : (P_qa.card : ℝ) ≤ 2 * Y / (q : ℝ) := by
    have hinj_card : P_qa.card ≤ (Finset.range (Nat.floor Y / q + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun m => m / q) ?_ ?_
      · intro m hm
        dsimp only
        have hm_le : m ≤ Nat.floor Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).1).2
        have hdiv_le : m / q ≤ Nat.floor Y / q := Nat.div_le_div_right hm_le
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
      · intro m₁ hm₁ m₂ hm₂ hdiv_eq
        dsimp only at hdiv_eq
        have hmod1 : m₁ % q = a % q := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).2.2
        have hmod2 : m₂ % q = a % q := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).2.2
        calc m₁ = q * (m₁ / q) + m₁ % q := (Nat.div_add_mod m₁ q).symm
          _ = q * (m₂ / q) + m₂ % q := by rw [hdiv_eq, hmod1, hmod2]
          _ = m₂ := Nat.div_add_mod m₂ q
    rw [Finset.card_range] at hinj_card
    have hdiv_r : ((Nat.floor Y / q : ℕ) : ℝ) ≤ Y / (q : ℝ) := by
      have hmul_nat : (Nat.floor Y / q) * q ≤ Nat.floor Y := Nat.div_mul_le_self _ _
      have hmul_r : ((Nat.floor Y / q : ℕ) : ℝ) * (q : ℝ) ≤ Y :=
        le_trans (by exact_mod_cast hmul_nat) (Nat.floor_le hY0)
      exact (le_div_iff₀ hq_pos).mpr hmul_r
    have h1_le_Yq : 1 ≤ Y / (q : ℝ) := (one_le_div hq_pos).mpr hqY
    calc (P_qa.card : ℝ) ≤ ((Nat.floor Y / q + 1 : ℕ) : ℝ) := by exact_mod_cast hinj_card
      _ = ((Nat.floor Y / q : ℕ) : ℝ) + 1 := by push_cast; ring
      _ ≤ Y / (q : ℝ) + Y / (q : ℝ) := by linarith
      _ = 2 * Y / (q : ℝ) := by ring
  have htheta_le : chebyshevThetaAP Y q a ≤ (2 * Y / (q : ℝ)) * Real.log Y := by
    calc chebyshevThetaAP Y q a
        ≤ ∑ _p ∈ P_qa, Real.log Y := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pos : (0 : ℝ) < (p : ℝ) :=
            Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          have hp_le_Y : (p : ℝ) ≤ Y :=
            le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
              (Nat.floor_le hY0)
          exact Real.log_le_log hp_pos hp_le_Y
      _ = (P_qa.card : ℝ) * Real.log Y := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Y / (q : ℝ)) * Real.log Y := mul_le_mul_of_nonneg_right hcard_le hlogY_nn
  -- Bound `Y / φ(q) ≤ (Y / q) * (totientAsymptoticConst 1 + ln Y)` using `Squarefree q`
  have hmain_nn : 0 ≤ Y / (Nat.totient q : ℝ) :=
    div_nonneg hY0 (Nat.cast_nonneg _)
  have hq_tot_le : (q : ℝ) / (Nat.totient q : ℝ) ≤ totientAsymptoticConst 1 + Real.log Y := by
    rw [sqfree_div_totient_eq_sum_divisors hq hsf]
    have hsub :
        q.divisors ⊆
          (Finset.Icc 1 (Nat.floor Y)).filter (fun u => Squarefree u ∧ Nat.Coprime u 1) := by
      intro u hu
      have hu_pos : 1 ≤ u := Nat.pos_of_mem_divisors hu
      have hu_le_q : u ≤ q := Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hu)
      have hu_fl : u ≤ Nat.floor Y :=
        (Nat.le_floor_iff hY0).mpr (le_trans (by exact_mod_cast hu_le_q) hqY)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hu_pos, hu_fl⟩,
         hsf.squarefree_of_dvd (Nat.dvd_of_mem_divisors hu),
         Nat.coprime_one_right u⟩
    have hS1_le : sqfreeCoprimeTotientSum 1 Y ≤ totientAsymptoticConst 1 + Real.log Y := by
      have h := (abs_le.mp (sqfree_coprime_inv_totient_log_approx le_rfl hY1)).2
      simp only [Nat.totient_one, Nat.cast_one, div_self one_ne_zero, one_mul] at h
      linarith
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)))
      hS1_le
  have hmain_le :
      Y / (Nat.totient q : ℝ) ≤ (Y / (q : ℝ)) * (totientAsymptoticConst 1 + Real.log Y) := by
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hid : Y / (Nat.totient q : ℝ) = (Y / (q : ℝ)) * ((q : ℝ) / (Nat.totient q : ℝ)) := by
      field_simp
    rw [hid]
    exact mul_le_mul_of_nonneg_left hq_tot_le (div_nonneg hY0 (le_of_lt hq_pos))
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [htheta_nn, hmain_le,
      show (Y / (q : ℝ)) * (totientAsymptoticConst 1 + Real.log Y) +
          (2 * Y / (q : ℝ)) * Real.log Y =
        (Y / (q : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y) by ring,
      mul_nonneg (div_nonneg (by linarith : 0 ≤ 2 * Y) (le_of_lt hq_pos)) hlogY_nn]
  · have hC1_nn : 0 ≤ totientAsymptoticConst 1 + Real.log Y :=
      add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl)) hlogY_nn
    linarith [htheta_le, hmain_nn,
      show (Y / (q : ℝ)) * (totientAsymptoticConst 1 + Real.log Y) +
          (2 * Y / (q : ℝ)) * Real.log Y =
        (Y / (q : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y) by ring,
      mul_nonneg (div_nonneg hY0 (le_of_lt hq_pos)) hC1_nn]

/-- `ℂ` contains primitive `n`-th roots of unity and cyclic `rootsOfUnity n ℂ` for every `n ≠ 0`. -/
lemma complex_hasEnoughRootsOfUnity (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n where
  prim := ⟨_, Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  cyc := rootsOfUnity.isCyclic ℂ n

/-- Twisted Chebyshev Dirichlet character sum `θ(Y, χ) = ∑_{p ≤ ⌊Y⌋, Prime p} χ(p) · ln p`. -/
def chebyshevThetaChar (Y : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 (Nat.floor Y)).filter Nat.Prime,
    χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ)

/-- **Unconditional Dirichlet Character Orthogonality Parseval & Barban–Davenport–Halberstam Variance Identity**:
For **every** modulus `q ≥ 1` and threshold `Y : ℝ` (with **zero** analytic hypotheses):
1. **Parseval Identity**:
   `φ(q) · ∑_{u ∈ (ZMod q)ˣ} θ(Y; q, u)^2 = ∑_{χ mod q} |θ(Y, χ)|^2`;
2. **Centered Non-Principal Character Variance Identity**:
   `φ(q) · ∑_{u ∈ (ZMod q)ˣ} (θ(Y; q, u) - (∑_{v ∈ (ZMod q)ˣ} θ(Y; q, v)) / φ(q))^2 = ∑_{χ ≠ χ₀ mod q} |θ(Y, χ)|^2`. -/
theorem chebyshevThetaAP_dirichlet_character_variance {q : ℕ} [NeZero q] (Y : ℝ) :
    (Nat.totient q : ℝ) *
        (∑ u : (ZMod q)ˣ, (chebyshevThetaAP Y q (u : ZMod q).val) ^ 2) =
      (∑ χ : DirichletCharacter ℂ q, Complex.normSq (chebyshevThetaChar Y χ)) ∧
    (Nat.totient q : ℝ) *
        (∑ u : (ZMod q)ˣ,
          (chebyshevThetaAP Y q (u : ZMod q).val -
            (∑ v : (ZMod q)ˣ, chebyshevThetaAP Y q (v : ZMod q).val) /
              (Nat.totient q : ℝ)) ^ 2) =
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        Complex.normSq (chebyshevThetaChar Y χ)) := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have htot_pos : 0 < Nat.totient q := Nat.totient_pos.mpr hq
  haveI : NeZero (Nat.totient q) := ⟨Nat.ne_of_gt htot_pos⟩
  haveI : HasEnoughRootsOfUnity ℂ (Nat.totient q) :=
    complex_hasEnoughRootsOfUnity (Nat.totient q)
  have hdvd_exp : Monoid.exponent (ZMod q)ˣ ∣ Nat.totient q := by
    rw [← ZMod.card_units_eq_totient q]
    exact Group.exponent_dvd_card
  haveI : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod q)ˣ) :=
    HasEnoughRootsOfUnity.of_dvd ℂ hdvd_exp
  let P_all := (Finset.Icc 1 (Nat.floor Y)).filter Nat.Prime
  let P_cop := (Finset.Icc 1 (Nat.floor Y)).filter (fun p => Nat.Prime p ∧ Nat.Coprime p q)
  -- Restrict `chebyshevThetaChar Y χ` to `P_cop` since `χ(p) = 0` when `¬ Coprime p q`
  have hchar_cop : ∀ χ : DirichletCharacter ℂ q,
      chebyshevThetaChar Y χ =
        ∑ p ∈ P_cop, χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ) := by
    intro χ
    unfold chebyshevThetaChar
    symm
    refine Finset.sum_subset
      (fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩)
      fun p hp_all hp_not => ?_
    have hnc : ¬ Nat.Coprime p q := fun hc =>
      hp_not (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp_all).1,
        (Finset.mem_filter.mp hp_all).2, hc⟩)
    have hnu : ¬ IsUnit (p : ZMod q) := fun hu => hnc ((ZMod.isUnit_iff_coprime p q).mp hu)
    rw [MulChar.map_nonunit χ hnu, zero_mul]
  -- On units `a : ZMod q`, `starRingEnd ℂ (χ a) = χ (a⁻¹)`
  have hconj_unit : ∀ (χ : DirichletCharacter ℂ q) {a : ZMod q},
      IsUnit a → (starRingEnd ℂ) (χ a) = χ a⁻¹ := by
    intro χ a ha
    let m := Fintype.card (ZMod q)ˣ
    have hm_pos : 0 < m := Fintype.card_pos
    have ha_pow : a ^ m = 1 := by
      rw [← ha.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
    have hχ_pow : (χ a) ^ m = 1 := by
      rw [← map_pow, ha_pow, map_one]
    have hnsq1 : Complex.normSq (χ a) = 1 :=
      (pow_left_inj₀ (Complex.normSq_nonneg _) zero_le_one (Nat.ne_of_gt hm_pos)).mp
        (by rw [← map_pow, hχ_pow, Complex.normSq_one, one_pow])
    have hconj_mul : (starRingEnd ℂ) (χ a) * χ a = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, hnsq1, Complex.ofReal_one]
    have hinv_mul : χ a⁻¹ * χ a = 1 := by
      rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit ha a).mpr rfl, map_one]
    have hχ_ne : χ a ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hconj_mul
      exact zero_ne_one hconj_mul
    exact mul_right_cancel₀ hχ_ne (hconj_mul.trans hinv_mul.symm)
  -- Express `chebyshevThetaAP Y q u.val.val` as the `P_cop`-fiber over `u : (ZMod q)ˣ`
  have hfiber_u : ∀ u : (ZMod q)ˣ,
      chebyshevThetaAP Y q (u : ZMod q).val =
        ∑ p ∈ P_cop, if (p : ZMod q) = (u : ZMod q) then Real.log (p : ℝ) else 0 := by
    intro u
    unfold chebyshevThetaAP
    rw [← Finset.sum_filter]
    congr 1
    ext p
    simp only [P_cop, Finset.mem_filter]
    constructor
    · rintro ⟨hp_icc, hp_pr, hmod⟩
      have heq_z : (p : ZMod q) = (u : ZMod q) := by
        have h1 : (p : ZMod q) = (((u : ZMod q).val : ℕ) : ZMod q) :=
          (ZMod.natCast_eq_natCast_iff' p (u : ZMod q).val q).mpr hmod
        rwa [ZMod.natCast_zmod_val] at h1
      have hcop_p : Nat.Coprime p q :=
        (ZMod.isUnit_iff_coprime p q).mp (heq_z.symm ▸ u.isUnit)
      exact ⟨⟨hp_icc, hp_pr, hcop_p⟩, heq_z⟩
    · rintro ⟨⟨hp_icc, hp_pr, _⟩, heq_z⟩
      have h1 : (p : ZMod q) = (((u : ZMod q).val : ℕ) : ZMod q) := by
        rwa [ZMod.natCast_zmod_val]
      exact ⟨hp_icc, hp_pr, (ZMod.natCast_eq_natCast_iff' p (u : ZMod q).val q).mp h1⟩
  -- Sum `(chebyshevThetaAP Y q u.val.val)^2` over `u : (ZMod q)ˣ`
  have hsum_u_sq :
      (∑ u : (ZMod q)ˣ, (chebyshevThetaAP Y q (u : ZMod q).val) ^ 2) =
        ∑ p₁ ∈ P_cop, ∑ p₂ ∈ P_cop,
          if (p₁ : ZMod q) = (p₂ : ZMod q) then
            Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ)
          else 0 := by
    simp_rw [hfiber_u, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    have hp₁_cop : Nat.Coprime p₁ q := (Finset.mem_filter.mp hp₁).2.2
    let u₁ : (ZMod q)ˣ := ZMod.unitOfCoprime p₁ hp₁_cop
    have hu₁_coe : (u₁ : ZMod q) = (p₁ : ZMod q) := ZMod.coe_unitOfCoprime p₁ hp₁_cop
    rw [Finset.sum_eq_single u₁]
    · rw [if_pos hu₁_coe.symm]
      by_cases h12 : (p₁ : ZMod q) = (p₂ : ZMod q)
      · rw [if_pos (h12.symm.trans hu₁_coe.symm), if_pos h12]
      · rw [if_neg (fun h => h12 (hu₁_coe.symm.trans h.symm)), if_neg h12, mul_zero]
    · intro u _ hu_ne
      have hne_z : (p₁ : ZMod q) ≠ (u : ZMod q) := fun hz =>
        hu_ne (Units.ext ( hz.symm.trans hu₁_coe.symm))
      rw [if_neg hne_z, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ u₁) hnot
  -- Sum `(Complex.normSq (chebyshevThetaChar Y χ) : ℂ)` over `χ` via `DirichletCharacter.sum_char_inv_mul_char_eq`
  have hparseval_C :
      (∑ χ : DirichletCharacter ℂ q, (Complex.normSq (chebyshevThetaChar Y χ) : ℂ)) =
        ((Nat.totient q : ℝ) : ℂ) *
          ((∑ u : (ZMod q)ˣ, (chebyshevThetaAP Y q (u : ZMod q).val) ^ 2 : ℝ) : ℂ) := by
    have hpt_χ : ∀ χ : DirichletCharacter ℂ q,
        (Complex.normSq (chebyshevThetaChar Y χ) : ℂ) =
          ∑ p₁ ∈ P_cop, ∑ p₂ ∈ P_cop,
            (((Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) : ℝ) : ℂ) *
              (χ (p₁ : ZMod q)⁻¹ * χ (p₂ : ZMod q))) := by
      intro χ
      rw [Complex.normSq_eq_conj_mul_self, hchar_cop χ, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
      have hp₁_u : IsUnit (p₁ : ZMod q) :=
        (ZMod.isUnit_iff_coprime p₁ q).mpr (Finset.mem_filter.mp hp₁).2.2
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [map_mul, hconj_unit χ hp₁_u, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    simp_rw [hpt_χ]
    rw [Finset.sum_comm]
    have hswap2 :
        (∑ p₁ ∈ P_cop, ∑ χ : DirichletCharacter ℂ q, ∑ p₂ ∈ P_cop,
          (((Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) : ℝ) : ℂ) *
            (χ (p₁ : ZMod q)⁻¹ * χ (p₂ : ZMod q)))) =
        ∑ p₁ ∈ P_cop, ∑ p₂ ∈ P_cop, ∑ χ : DirichletCharacter ℂ q,
          (((Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) : ℝ) : ℂ) *
            (χ (p₁ : ZMod q)⁻¹ * χ (p₂ : ZMod q))) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap2, hsum_u_sq, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    have hp₁_u : IsUnit (p₁ : ZMod q) :=
      (ZMod.isUnit_iff_coprime p₁ q).mpr (Finset.mem_filter.mp hp₁).2.2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hp₁_u (p₂ : ZMod q)]
    by_cases h12 : (p₁ : ZMod q) = (p₂ : ZMod q)
    · rw [if_pos h12, if_pos h12, Complex.ofReal_natCast]
      ring
    · rw [if_neg h12, if_neg h12, Complex.ofReal_zero, mul_zero, mul_zero]
  have hparseval :
      (Nat.totient q : ℝ) *
        (∑ u : (ZMod q)ˣ, (chebyshevThetaAP Y q (u : ZMod q).val) ^ 2) =
      ∑ χ : DirichletCharacter ℂ q, Complex.normSq (chebyshevThetaChar Y χ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← hparseval_C, Complex.ofReal_sum]
  refine ⟨hparseval, ?_⟩
  -- Principal character term `χ = 1`
  have hprin :
      Complex.normSq (chebyshevThetaChar Y (1 : DirichletCharacter ℂ q)) =
        (∑ u : (ZMod q)ˣ, chebyshevThetaAP Y q (u : ZMod q).val) ^ 2 := by
    have hsum_u :
        (∑ u : (ZMod q)ˣ, chebyshevThetaAP Y q (u : ZMod q).val) =
          ∑ p ∈ P_cop, Real.log (p : ℝ) := by
      simp_rw [hfiber_u]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_cop : Nat.Coprime p q := (Finset.mem_filter.mp hp).2.2
      let up : (ZMod q)ˣ := ZMod.unitOfCoprime p hp_cop
      rw [Finset.sum_eq_single up]
      · rw [if_pos (ZMod.coe_unitOfCoprime p hp_cop).symm]
      · intro u _ hu_ne
        have hne_z : (p : ZMod q) ≠ (u : ZMod q) := fun hz =>
          hu_ne (Units.ext (hz.symm.trans (ZMod.coe_unitOfCoprime p hp_cop).symm))
        rw [if_neg hne_z]
      · intro hnot
        exact absurd (Finset.mem_univ up) hnot
    have h1_val :
        chebyshevThetaChar Y (1 : DirichletCharacter ℂ q) =
          ((∑ p ∈ P_cop, Real.log (p : ℝ) : ℝ) : ℂ) := by
      rw [hchar_cop 1]
      push_cast
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_u : IsUnit (p : ZMod q) :=
        (ZMod.isUnit_iff_coprime p q).mpr (Finset.mem_filter.mp hp).2.2
      rw [MulChar.one_apply hp_u, one_mul]
    rw [h1_val, Complex.normSq_ofReal, ← sq, hsum_u]
  -- Algebraic variance identity after subtracting `χ = 1`
  have herase := Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ q))
    (fun χ => Complex.normSq (chebyshevThetaChar Y χ)) (Finset.mem_univ 1)
  let S_θ : ℝ := ∑ v : (ZMod q)ˣ, chebyshevThetaAP Y q (v : ZMod q).val
  have hcard_u : ((Finset.univ : Finset (ZMod q)ˣ).card : ℝ) = (Nat.totient q : ℝ) := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient q]
  have htot_ne : (Nat.totient q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt htot_pos)
  have hvar_alg :
      (Nat.totient q : ℝ) *
        (∑ u : (ZMod q)ˣ, (chebyshevThetaAP Y q (u : ZMod q).val - S_θ / (Nat.totient q : ℝ)) ^ 2) =
      (Nat.totient q : ℝ) *
        (∑ u : (ZMod q)ˣ, (chebyshevThetaAP Y q (u : ZMod q).val) ^ 2) - S_θ ^ 2 := by
    have hexp :
        (∑ u : (ZMod q)ˣ, (chebyshevThetaAP Y q (u : ZMod q).val - S_θ / (Nat.totient q : ℝ)) ^ 2) =
          (∑ u : (ZMod q)ˣ, (chebyshevThetaAP Y q (u : ZMod q).val) ^ 2) -
            (2 * (S_θ / (Nat.totient q : ℝ)) * S_θ -
              (Finset.univ : Finset (ZMod q)ˣ).card * (S_θ / (Nat.totient q : ℝ)) ^ 2) := by
      have hpt :
          (∑ u : (ZMod q)ˣ,
            (chebyshevThetaAP Y q (u : ZMod q).val - S_θ / (Nat.totient q : ℝ)) ^ 2) =
          ∑ u : (ZMod q)ˣ,
            ((chebyshevThetaAP Y q (u : ZMod q).val) ^ 2 -
              (2 * (S_θ / (Nat.totient q : ℝ)) * chebyshevThetaAP Y q (u : ZMod q).val -
                (S_θ / (Nat.totient q : ℝ)) ^ 2)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul]
    rw [hexp, hcard_u]
    field_simp
    ring
  dsimp only [S_θ] at hvar_alg
  dsimp only at herase
  linarith [hparseval, hprin, herase, hvar_alg]

/-- Squarefree prime-factor count convolution `((N + 1) : ℝ)^ω(m) = ∑_{d ∣ m} (N : ℝ)^ω(m / d)`
for every squarefree positive integer `m`. -/
lemma sqfree_pow_primeFactors_conv (N : ℕ) {m : ℕ} (hm : 1 ≤ m) (hsf : Squarefree m) :
    ((N + 1 : ℕ) : ℝ) ^ m.primeFactors.card =
      ∑ d ∈ m.divisors, ((N : ℝ) ^ (m / d).primeFactors.card) := by
  revert hsf
  refine nat_pos_primePow_coprime_induction
    (P := fun n => Squarefree n →
      ((N + 1 : ℕ) : ℝ) ^ n.primeFactors.card =
        ∑ d ∈ n.divisors, ((N : ℝ) ^ (n / d).primeFactors.card))
    (fun _ => by simp) ?_ ?_ m hm
  · intro p e hp he hsf_pe
    have he1 : e = 1 := (Nat.squarefree_pow_iff hp.ne_one (by omega)).mp hsf_pe |>.2
    subst he1
    rw [pow_one, hp.primeFactors, Finset.card_singleton, pow_one,
      hp.divisors, Finset.sum_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos,
      hp.primeFactors, Finset.card_singleton, pow_one, Nat.primeFactors_one, Finset.card_empty,
      pow_zero]
    push_cast
    ring
  · intro a b ha hb hcop iha ihb hsf_ab
    rcases (Nat.squarefree_mul_iff.mp hsf_ab).2 with ⟨hsfa, hsfb⟩
    have hdisj : Disjoint a.primeFactors b.primeFactors := hcop.disjoint_primeFactors
    rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hdisj, pow_add, iha hsfa, ihb hsfb]
    have hconv := dirichletConv_mul_of_coprime
      (α := fun _ => (1 : ℝ))
      (β := fun e => (N : ℝ) ^ e.primeFactors.card)
      (fun _ _ _ => by ring)
      (fun e₁ e₂ hc => by
        dsimp only
        rw [hc.primeFactors_mul, Finset.card_union_of_disjoint hc.disjoint_primeFactors, pow_add])
      ha hb hcop
    simpa [one_mul] using hconv.symm

/-- For every squarefree positive integer `m`, `(m.divisors.card : ℝ) = 2 ^ m.primeFactors.card`. -/
lemma sqfree_card_divisors_eq_two_pow {m : ℕ} (hm : 1 ≤ m) (hsf : Squarefree m) :
    (m.divisors.card : ℝ) = (2 : ℝ) ^ m.primeFactors.card := by
  have h1 := sqfree_pow_primeFactors_conv 1 hm hsf
  simp only [Nat.cast_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2] at h1
  exact h1.symm

/-- **Squarefree Divisor-Power Harmonic Bound** (for Cauchy–Schwarz divisor elimination):
For every `N : ℕ` and `M ≥ 1`,
`∑_{1 ≤ Q' ≤ M, Squarefree Q'} (N^ω(Q') / Q') ≤ (1 + ln M)^N`. -/
theorem sum_sqfree_pow_primeFactors_div_le (N : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    (∑ Q' ∈ (Finset.Icc 1 M).filter Squarefree,
      ((N : ℝ) ^ Q'.primeFactors.card / (Q' : ℝ))) ≤
    (1 + Real.log (M : ℝ)) ^ N := by
  let S_M := (Finset.Icc 1 M).filter Squarefree
  have h1_mem : 1 ∈ S_M :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hM⟩, squarefree_one⟩
  induction N with
  | zero =>
    rw [pow_zero]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro Q' hQ' hne1
      have hQ'_pos : 1 ≤ Q' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hQ').1).1
      have hmin_mem : Q'.minFac ∈ Q'.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, Nat.minFac_dvd Q', by omega⟩
      have hcard_ne0 : Q'.primeFactors.card ≠ 0 :=
        Finset.card_ne_zero.mpr ⟨Q'.minFac, hmin_mem⟩
      rw [Nat.cast_zero, zero_pow hcard_ne0, zero_div]
    · intro hnot
      exact absurd h1_mem hnot
  | succ N ih =>
    have hpt : ∀ Q' ∈ S_M,
        (((N + 1 : ℕ) : ℝ) ^ Q'.primeFactors.card / (Q' : ℝ)) =
          ∑ d ∈ Q'.divisors,
            ((1 / (d : ℝ)) * ((N : ℝ) ^ (Q' / d).primeFactors.card / ((Q' / d : ℕ) : ℝ))) := by
      intro Q' hQ'
      rcases Finset.mem_filter.mp hQ' with ⟨hQ'_icc, hsf_Q'⟩
      have hQ'1 : 1 ≤ Q' := (Finset.mem_Icc.mp hQ'_icc).1
      rw [sqfree_pow_primeFactors_conv N hQ'1 hsf_Q', Finset.sum_div]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hmul : (Q' : ℝ) = (d : ℝ) * ((Q' / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
      rw [hmul]
      ring
    rw [Finset.sum_congr rfl hpt]
    -- Map `⟨Q', d⟩` (`Q' ∈ S_M, d ∈ Q'.divisors`) injectively into `Icc 1 M ×ˢ S_M` via `(d, Q' / d)`
    let Sig := S_M.sigma (fun Q' => Q'.divisors)
    let φ_pair : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    have hmaps : ∀ x ∈ Sig, φ_pair x ∈ Finset.Icc 1 M ×ˢ S_M := by
      intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hQ'S, hd_div⟩
      rcases Finset.mem_filter.mp hQ'S with ⟨hQ'_icc, hsf_Q'⟩
      rcases Finset.mem_Icc.mp hQ'_icc with ⟨hQ'1, hQ'M⟩
      have hd_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hd_div
      have hd_pos : 1 ≤ x.2 := Nat.pos_of_mem_divisors hd_div
      have hd_le : x.2 ≤ M := le_trans (Nat.le_of_dvd hQ'1 hd_dvd) hQ'M
      have hq_pos : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd hQ'1 hd_dvd) hd_pos
      have hq_le : x.1 / x.2 ≤ M := le_trans (Nat.div_le_self _ _) hQ'M
      have hq_sf : Squarefree (x.1 / x.2) :=
        hsf_Q'.squarefree_of_dvd (Nat.div_dvd_of_dvd hd_dvd)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, hq_sf⟩⟩
    have hinj : ∀ x₁ ∈ Sig, ∀ x₂ ∈ Sig, φ_pair x₁ = φ_pair x₂ → x₁ = x₂ := by
      intro x₁ hx₁ x₂ hx₂ hφ
      have hd1 : x₁.2 ∣ x₁.1 := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₁).2
      have hd2 : x₂.2 ∣ x₂.1 := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₂).2
      have heq2 : x₁.2 = x₂.2 := (Prod.mk.inj hφ).1
      have heq_q : x₁.1 / x₁.2 = x₂.1 / x₂.2 := (Prod.mk.inj hφ).2
      have heq1 : x₁.1 = x₂.1 := by
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq_q, heq2]
      cases x₁; cases x₂
      dsimp at heq1 heq2
      subst heq1; subst heq2
      rfl
    have hsig_le :
        (∑ Q' ∈ S_M, ∑ d ∈ Q'.divisors,
          ((1 / (d : ℝ)) * ((N : ℝ) ^ (Q' / d).primeFactors.card / ((Q' / d : ℕ) : ℝ)))) ≤
        ∑ p ∈ Finset.Icc 1 M ×ˢ S_M,
          ((1 / (p.1 : ℝ)) * ((N : ℝ) ^ p.2.primeFactors.card / (p.2 : ℝ))) := by
      have hsig_eq :
          (∑ Q' ∈ S_M, ∑ d ∈ Q'.divisors,
            ((1 / (d : ℝ)) * ((N : ℝ) ^ (Q' / d).primeFactors.card / ((Q' / d : ℕ) : ℝ)))) =
          ∑ x ∈ Sig,
            ((1 / (x.2 : ℝ)) * ((N : ℝ) ^ (x.1 / x.2).primeFactors.card / ((x.1 / x.2 : ℕ) : ℝ))) :=
        (Finset.sum_sigma S_M (fun Q' => Q'.divisors)
          (fun x : Σ _ : ℕ, ℕ =>
            (1 / (x.2 : ℝ)) * ((N : ℝ) ^ (x.1 / x.2).primeFactors.card / ((x.1 / x.2 : ℕ) : ℝ)))).symm
      rw [hsig_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun p _ => ?_
      have hcongr :
          (∑ x ∈ Sig.filter (fun x => φ_pair x = p),
            ((1 / (x.2 : ℝ)) * ((N : ℝ) ^ (x.1 / x.2).primeFactors.card / ((x.1 / x.2 : ℕ) : ℝ)))) =
          ((Sig.filter (fun x => φ_pair x = p)).card : ℝ) *
            ((1 / (p.1 : ℝ)) * ((N : ℝ) ^ p.2.primeFactors.card / (p.2 : ℝ))) := by
        have h1 : ∀ x ∈ Sig.filter (fun x => φ_pair x = p),
            ((1 / (x.2 : ℝ)) * ((N : ℝ) ^ (x.1 / x.2).primeFactors.card / ((x.1 / x.2 : ℕ) : ℝ))) =
              ((1 / (p.1 : ℝ)) * ((N : ℝ) ^ p.2.primeFactors.card / (p.2 : ℝ))) := by
          intro x hx
          have heq : φ_pair x = p := (Finset.mem_filter.mp hx).2
          have hfst : x.2 = p.1 := (Prod.mk.inj heq).1
          have hsnd : x.1 / x.2 = p.2 := (Prod.mk.inj heq).2
          rw [hsnd, hfst]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      have hcard_le1 : (Sig.filter (fun x => φ_pair x = p)).card ≤ 1 :=
        Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ =>
          hinj x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1
            ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
      have hval_nn : 0 ≤ (1 / (p.1 : ℝ)) * ((N : ℝ) ^ p.2.primeFactors.card / (p.2 : ℝ)) :=
        mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
          (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
      calc ((Sig.filter (fun x => φ_pair x = p)).card : ℝ) * _
          ≤ 1 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le1) hval_nn
        _ = _ := one_mul _
    calc (∑ Q' ∈ S_M, ∑ d ∈ Q'.divisors,
            ((1 / (d : ℝ)) * ((N : ℝ) ^ (Q' / d).primeFactors.card / ((Q' / d : ℕ) : ℝ))))
        ≤ ∑ p ∈ Finset.Icc 1 M ×ˢ S_M,
            ((1 / (p.1 : ℝ)) * ((N : ℝ) ^ p.2.primeFactors.card / (p.2 : ℝ))) := hsig_le
      _ = (∑ d ∈ Finset.Icc 1 M, (1 / (d : ℝ))) *
            (∑ e ∈ S_M, ((N : ℝ) ^ e.primeFactors.card / (e : ℝ))) := by
          rw [Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum]
      _ ≤ (1 + Real.log (M : ℝ)) * (1 + Real.log (M : ℝ)) ^ N :=
          mul_le_mul (harmonic_Icc_le_one_add_log hM) ih
            (Finset.sum_nonneg fun _ _ =>
              div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
            (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hM)))
      _ = (1 + Real.log (M : ℝ)) ^ (N + 1) := by rw [pow_succ']

/-- `Nat.lcm` preserves `Squarefree`. -/
lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  let g := Nat.gcd a b
  let c := b / g
  have hgc : g * c = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  rcases Nat.squarefree_mul_iff.mp (hgc.symm ▸ hb) with ⟨hcop_gc, _, hsf_c⟩
  have hcop_ac : Nat.Coprime a c := by
    refine Nat.coprime_of_dvd' fun p hp hpa hpc => ?_
    have hpb : p ∣ b := dvd_trans hpc ⟨g, by rw [mul_comm, hgc]⟩
    have hpg : p ∣ g := Nat.dvd_gcd hpa hpb
    exact hcop_gc.gcd_eq_one ▸ Nat.dvd_gcd hpg hpc
  have hlcm_eq : Nat.lcm a b = a * c := by
    unfold Nat.lcm
    exact Nat.mul_div_assoc a (Nat.gcd_dvd_right a b)
  rw [hlcm_eq]
  exact Nat.squarefree_mul_iff.mpr ⟨hcop_ac, ha, hsf_c⟩

/-- `m₀`-th coordinate prime-numerator bilinear `S₂` quadratic form
`𝒬₂^{(m₀)}(λ) = ∑_{d₁, d₂ ∈ 𝒟_k(R, W), d₁ m₀ = 1, d₂ m₀ = 1, pairwise coprime lcm} λ_{d₁} λ_{d₂} / ∏_i φ(lcm(d_{1,i}, d_{2,i}))`. -/
def maynardS2CoordQuadraticForm (k R W : ℕ) (m₀ : Fin k) (lam : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d₁ ∈ (maynardSupportSet k R W).filter (fun d => d m₀ = 1),
    ∑ d₂ ∈ (maynardSupportSet k R W).filter (fun d => d m₀ = 1),
      if ∀ i j : Fin k, i ≠ j →
          Nat.Coprime (Nat.lcm (d₁ i) (d₂ i)) (Nat.lcm (d₁ j) (d₂ j)) then
        lam d₁ * lam d₂ / (∏ i : Fin k, (Nat.totient (Nat.lcm (d₁ i) (d₂ i)) : ℝ))
      else 0

/-- Standalone Cauchy–Schwarz divisor-elimination lemma on `sqfreeCoprimeFinset (R^2) W`. -/
lemma sqfreeCoprime_cauchy_schwarz_theta_error (k : ℕ) {R W : ℕ} {Y Y₂ : ℝ}
    (hR : 1 ≤ R) (hW_pos : 1 ≤ W) (hW_sf : Squarefree W)
    (hY2 : 2 ≤ Y) (hYY2 : Y ≤ Y₂) (hWRY : ((W * R ^ 2 : ℕ) : ℝ) ≤ Y) :
    (∑ Q' ∈ sqfreeCoprimeFinset (R ^ 2) W,
      ((Q'.divisors.card : ℝ) ^ (2 * k)) * maxChebyshevThetaAPError Y (W * Q')) ^ 2 ≤
    (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (2 ^ (4 * k)) *
      ((Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) *
        (∑ q ∈ Finset.Icc 1 (W * R ^ 2), maxChebyshevThetaAPError Y q)) := by
  let S_R2 := sqfreeCoprimeFinset (R ^ 2) W
  have hR2_pos : 1 ≤ R ^ 2 := by rw [sq]; exact Nat.mul_pos hR hR
  have hY0 : 0 ≤ Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hY₂0 : 0 ≤ Y₂ := le_trans hY0 hYY2
  let f_cs : ℕ → ℝ := fun Q' => ((Q'.divisors.card : ℝ) ^ (2 * k)) / Real.sqrt (Q' : ℝ)
  let g_cs : ℕ → ℝ := fun Q' => Real.sqrt (Q' : ℝ) * maxChebyshevThetaAPError Y (W * Q')
  have hfg_eq : ∀ Q' ∈ S_R2,
      ((Q'.divisors.card : ℝ) ^ (2 * k)) * maxChebyshevThetaAPError Y (W * Q') =
        f_cs Q' * g_cs Q' := by
    intro Q' hQ'
    have hQ'1 : 1 ≤ Q' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hQ').1).1
    have hsq_ne : Real.sqrt (Q' : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hQ'1))
    dsimp [f_cs, g_cs]
    field_simp
  rw [Finset.sum_congr rfl hfg_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_R2 f_cs g_cs
  have hf_sq_le :
      (∑ Q' ∈ S_R2, (f_cs Q') ^ 2) ≤ (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (2 ^ (4 * k)) := by
    have hpt_f : ∀ Q' ∈ S_R2,
        (f_cs Q') ^ 2 = (((2 ^ (4 * k) : ℕ) : ℝ) ^ Q'.primeFactors.card) / (Q' : ℝ) := by
      intro Q' hQ'
      rcases Finset.mem_filter.mp hQ' with ⟨hQ'_icc, hsf_Q', _⟩
      have hQ'1 : 1 ≤ Q' := (Finset.mem_Icc.mp hQ'_icc).1
      dsimp [f_cs]
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg Q'), sqfree_card_divisors_eq_two_pow hQ'1 hsf_Q']
      congr 1
      rw [← pow_mul, ← pow_mul]
      push_cast
      rw [← pow_mul]
      congr 1
      ring
    rw [Finset.sum_congr rfl hpt_f]
    have hsub_sf : S_R2 ⊆ (Finset.Icc 1 (R ^ 2)).filter Squarefree := fun Q' hQ' =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hQ').1, (Finset.mem_filter.mp hQ').2.1⟩
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_sf
        (fun _ _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)))
      (sum_sqfree_pow_primeFactors_div_le (2 ^ (4 * k)) hR2_pos)
  have hg_sq_le :
      (∑ Q' ∈ S_R2, (g_cs Q') ^ 2) ≤
        (Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) *
          (∑ q ∈ Finset.Icc 1 (W * R ^ 2), maxChebyshevThetaAPError Y q) := by
    have hpt_g : ∀ Q' ∈ S_R2,
        (g_cs Q') ^ 2 ≤
          (Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) *
            maxChebyshevThetaAPError Y (W * Q') := by
      intro Q' hQ'
      rcases Finset.mem_filter.mp hQ' with ⟨hQ'_icc, hsf_Q', hcp_Q'⟩
      rcases Finset.mem_Icc.mp hQ'_icc with ⟨hQ'1, hQ'_le⟩
      dsimp [g_cs]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Q'), sq]
      have hWQ'_pos : 1 ≤ W * Q' := Nat.mul_pos hW_pos hQ'1
      have hWQ'_le_Y : ((W * Q' : ℕ) : ℝ) ≤ Y :=
        le_trans (by exact_mod_cast Nat.mul_le_mul_left W hQ'_le) hWRY
      have hWQ'_sf : Squarefree (W * Q') :=
        Nat.squarefree_mul_iff.mpr ⟨hcp_Q'.symm, hW_sf, hsf_Q'⟩
      have htriv := maxChebyshevThetaAPError_sqfree_le hY2 hWQ'_pos hWQ'_le_Y hWQ'_sf
      have hW_ne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hQ'_ne : (Q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul_Q' :
          (Q' : ℝ) * ((Y / ((W * Q' : ℕ) : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y)) =
            (Y / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y) := by
        push_cast
        field_simp
      have hlog_le : Real.log Y ≤ Real.log Y₂ := Real.log_le_log (by linarith) hYY2
      have hC1_nn : 0 ≤ totientAsymptoticConst 1 + 3 * Real.log Y :=
        add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl))
          (mul_nonneg (by norm_num) (Real.log_nonneg hY1))
      have hYW_le :
          (Y / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y) ≤
            (Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) :=
        mul_le_mul
          (div_le_div_of_nonneg_right hYY2 (Nat.cast_nonneg W))
          (by linarith) hC1_nn
          (div_nonneg hY₂0 (Nat.cast_nonneg W))
      have hE_nn := maxChebyshevThetaAPError_nonneg Y (W * Q')
      calc (Q' : ℝ) * (maxChebyshevThetaAPError Y (W * Q') * maxChebyshevThetaAPError Y (W * Q'))
          = ((Q' : ℝ) * maxChebyshevThetaAPError Y (W * Q')) * maxChebyshevThetaAPError Y (W * Q') :=
            (mul_assoc _ _ _).symm
        _ ≤ ((Q' : ℝ) * ((Y / ((W * Q' : ℕ) : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y))) *
              maxChebyshevThetaAPError Y (W * Q') :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left htriv (Nat.cast_nonneg Q')) hE_nn
        _ = ((Y / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y)) *
              maxChebyshevThetaAPError Y (W * Q') := by rw [hmul_Q']
        _ ≤ ((Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂)) *
              maxChebyshevThetaAPError Y (W * Q') :=
            mul_le_mul_of_nonneg_right hYW_le hE_nn
    have hinj_W :
        (∑ Q' ∈ S_R2, maxChebyshevThetaAPError Y (W * Q')) ≤
          ∑ q ∈ Finset.Icc 1 (W * R ^ 2), maxChebyshevThetaAPError Y q := by
      have hmaps_W : ∀ Q' ∈ S_R2, W * Q' ∈ Finset.Icc 1 (W * R ^ 2) := fun Q' hQ' =>
        Finset.mem_Icc.mpr
          ⟨Nat.mul_pos hW_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hQ').1).1,
           Nat.mul_le_mul_left W (Finset.mem_Icc.mp (Finset.mem_filter.mp hQ').1).2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_W]
      refine Finset.sum_le_sum fun q _ => ?_
      have hcongr :
          (∑ Q' ∈ S_R2.filter (fun Q' => W * Q' = q), maxChebyshevThetaAPError Y (W * Q')) =
            ((S_R2.filter (fun Q' => W * Q' = q)).card : ℝ) * maxChebyshevThetaAPError Y q := by
        have h1 : ∀ Q' ∈ S_R2.filter (fun Q' => W * Q' = q),
            maxChebyshevThetaAPError Y (W * Q') = maxChebyshevThetaAPError Y q :=
          fun _ h => congrArg (maxChebyshevThetaAPError Y) (Finset.mem_filter.mp h).2
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      have hle1 : (S_R2.filter (fun Q' => W * Q' = q)).card ≤ 1 :=
        Finset.card_le_one.mpr fun Q₁ h1 Q₂ h2 =>
          Nat.eq_of_mul_eq_mul_left hW_pos
            ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
      calc ((S_R2.filter (fun Q' => W * Q' = q)).card : ℝ) * maxChebyshevThetaAPError Y q
          ≤ 1 * maxChebyshevThetaAPError Y q :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hle1)
              (maxChebyshevThetaAPError_nonneg Y q)
        _ = maxChebyshevThetaAPError Y q := one_mul _
    have hcoef_nn : 0 ≤ (Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) :=
      mul_nonneg (div_nonneg hY₂0 (Nat.cast_nonneg W))
        (add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl))
          (mul_nonneg (by norm_num) (Real.log_nonneg (le_trans hY1 hYY2))))
    calc (∑ Q' ∈ S_R2, (g_cs Q') ^ 2)
        ≤ ∑ Q' ∈ S_R2,
            ((Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) *
              maxChebyshevThetaAPError Y (W * Q')) := Finset.sum_le_sum hpt_g
      _ = (Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) *
            (∑ Q' ∈ S_R2, maxChebyshevThetaAPError Y (W * Q')) := (Finset.mul_sum _ _ _).symm
      _ ≤ (Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) *
            (∑ q ∈ Finset.Icc 1 (W * R ^ 2), maxChebyshevThetaAPError Y q) :=
          mul_le_mul_of_nonneg_left hinj_W hcoef_nn
  exact le_trans hcs
    (mul_le_mul hf_sq_le hg_sq_le
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hR2_pos))) _))

/-- Exact bijection identifying `{m ∈ Icc X (2*X) | m % Q' = r₀ ∧ Prime (W * m + c)}` with
`chebyshevThetaAP ((2 * W * X + c : ℕ) : ℝ) (W * Q') (W * r₀ + c) - chebyshevThetaAP ((W * X + c - 1 : ℕ) : ℝ) (W * Q') (W * r₀ + c)`. -/
lemma sum_Icc_mod_prime_log_eq_chebyshevThetaAP_sub {W Q' X r₀ c : ℕ}
    (hW_pos : 1 ≤ W) (hX1 : 1 ≤ X) (hr₀_lt : r₀ < Q') :
    (∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => m % Q' = r₀),
      if Nat.Prime (W * m + c) then Real.log ((W * m + c : ℕ) : ℝ) else 0) =
    chebyshevThetaAP ((2 * W * X + c : ℕ) : ℝ) (W * Q') (W * r₀ + c) -
      chebyshevThetaAP ((W * X + c - 1 : ℕ) : ℝ) (W * Q') (W * r₀ + c) := by
  let Y₂_nat : ℕ := 2 * W * X + c
  let Y₁_nat : ℕ := W * X + c - 1
  let a₀ : ℕ := W * r₀ + c
  have hY₁_le_Y₂ : Y₁_nat ≤ Y₂_nat := by
    dsimp [Y₁_nat, Y₂_nat]
    have h1 : W * X ≤ W * (2 * X) := Nat.mul_le_mul_left W (by omega)
    have h2 : W * (2 * X) = 2 * W * X := by ring
    omega
  rw [← Finset.sum_filter, Finset.filter_filter]
  unfold chebyshevThetaAP
  rw [Nat.floor_natCast Y₂_nat, Nat.floor_natCast Y₁_nat]
  let P₂ := (Finset.Icc 1 Y₂_nat).filter
    (fun pr => Nat.Prime pr ∧ pr % (W * Q') = a₀ % (W * Q'))
  let P₁ := (Finset.Icc 1 Y₁_nat).filter
    (fun pr => Nat.Prime pr ∧ pr % (W * Q') = a₀ % (W * Q'))
  have hP1_sub : P₁ ⊆ P₂ := fun pr hpr =>
    Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hpr).1).1,
        le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hpr).1).2 hY₁_le_Y₂⟩,
       (Finset.mem_filter.mp hpr).2⟩
  rw [← Finset.sum_sdiff_eq_sub hP1_sub]
  refine Finset.sum_bij (fun m _ => W * m + c) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    dsimp only
    rcases Finset.mem_filter.mp hm with ⟨hm_icc, hm_mod, hm_pr⟩
    rcases Finset.mem_Icc.mp hm_icc with ⟨hm_lo, hm_hi⟩
    have hWX_pos : 1 ≤ W * X := Nat.mul_pos hW_pos hX1
    have hWm_lo : W * X ≤ W * m := Nat.mul_le_mul_left W hm_lo
    have hWm_hi : W * m ≤ 2 * W * X := by
      calc W * m ≤ W * (2 * X) := Nat.mul_le_mul_left W hm_hi
        _ = 2 * W * X := by ring
    refine Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp [Y₂_nat]; omega⟩, hm_pr, ?_⟩, ?_⟩
    · have hm_div := (Nat.div_add_mod m Q').symm
      rw [hm_mod] at hm_div
      have hexp : W * m + c = (W * Q') * (m / Q') + a₀ := by
        conv_lhs => rw [hm_div]
        dsimp [a₀]
        ring
      rw [hexp, Nat.mul_add_mod]
    · intro hmem1
      have hle1 : W * m + c ≤ Y₁_nat :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem1).1).2
      dsimp [Y₁_nat] at hle1
      omega
  · intro m₁ _ m₂ _ heq
    dsimp only at heq
    exact Nat.eq_of_mul_eq_mul_left hW_pos (by omega)
  · intro pr hpr
    rcases Finset.mem_sdiff.mp hpr with ⟨hpr2, hnot1⟩
    rcases Finset.mem_filter.mp hpr2 with ⟨hpr_icc2, hpr_prime, hpr_mod⟩
    have hpr_le2 : pr ≤ Y₂_nat := (Finset.mem_Icc.mp hpr_icc2).2
    have hpr_gt1 : Y₁_nat < pr := by
      by_contra hle1
      push_neg at hle1
      exact hnot1 (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpr_icc2).1, hle1⟩, hpr_prime, hpr_mod⟩)
    have hWX_pos : 1 ≤ W * X := Nat.mul_pos hW_pos hX1
    have hpr_ge_lo : W * X + c ≤ pr := by dsimp [Y₁_nat] at hpr_gt1; omega
    let k_m := pr - c
    have hk_eq : k_m + c = pr := by dsimp [k_m]; omega
    have hmod_W : pr % W = c % W := by
      calc pr % W = (pr % (W * Q')) % W :=
            (Nat.mod_mod_of_dvd pr (dvd_mul_right W Q')).symm
        _ = (a₀ % (W * Q')) % W := by rw [hpr_mod]
        _ = a₀ % W := Nat.mod_mod_of_dvd a₀ (dvd_mul_right W Q')
        _ = (W * r₀ + c) % W := rfl
        _ = c % W := Nat.mul_add_mod W r₀ c
    have hW_dvd_km : W ∣ k_m := by
      have hmeq : c ≡ k_m + c [MOD W] := by
        change c % W = (k_m + c) % W
        rw [hk_eq, hmod_W]
      have hd := (Nat.modEq_iff_dvd' (by omega : c ≤ k_m + c)).mp hmeq
      simpa [Nat.add_sub_cancel] using hd
    let m := k_m / W
    have hWm : W * m = k_m := Nat.mul_div_cancel' hW_dvd_km
    have hm_pr_eq : W * m + c = pr := by omega
    have hm_lo : X ≤ m := by
      have : W * X ≤ W * m := by omega
      exact Nat.le_of_mul_le_mul_left this hW_pos
    have hm_hi : m ≤ 2 * X := by
      dsimp [Y₂_nat] at hpr_le2
      have h2WX : 2 * W * X = W * (2 * X) := by ring
      have : W * m ≤ W * (2 * X) := by omega
      exact Nat.le_of_mul_le_mul_left this hW_pos
    have hm_mod : m % Q' = r₀ := by
      rcases le_total m r₀ with hle | hge
      · have hmeq : W * m + c ≡ W * r₀ + c [MOD W * Q'] := by
          change (W * m + c) % (W * Q') = (W * r₀ + c) % (W * Q')
          rw [hm_pr_eq]
          exact hpr_mod
        have hWm_le : W * m + c ≤ W * r₀ + c := Nat.add_le_add_right (Nat.mul_le_mul_left W hle) c
        have hd := (Nat.modEq_iff_dvd' hWm_le).mp hmeq
        have hdiff_eq : (W * r₀ + c) - (W * m + c) = W * (r₀ - m) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hdiff_eq] at hd
        have hQ'_dvd : Q' ∣ (r₀ - m) := Nat.dvd_of_mul_dvd_mul_left hW_pos hd
        rcases Nat.eq_zero_or_pos (r₀ - m) with h0 | hpos
        · have hmr : m = r₀ := by omega
          rw [hmr, Nat.mod_eq_of_lt hr₀_lt]
        · exfalso
          have := Nat.le_of_dvd hpos hQ'_dvd
          omega
      · have hmeq : W * r₀ + c ≡ W * m + c [MOD W * Q'] := by
          change (W * r₀ + c) % (W * Q') = (W * m + c) % (W * Q')
          rw [hm_pr_eq]
          exact hpr_mod.symm
        have hWr_le : W * r₀ + c ≤ W * m + c := Nat.add_le_add_right (Nat.mul_le_mul_left W hge) c
        have hd := (Nat.modEq_iff_dvd' hWr_le).mp hmeq
        have hdiff_eq : (W * m + c) - (W * r₀ + c) = W * (m - r₀) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hdiff_eq] at hd
        rcases Nat.dvd_of_mul_dvd_mul_left hW_pos hd with ⟨t, ht⟩
        have hm_eq : m = Q' * t + r₀ := by omega
        rw [hm_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀_lt]
    exact ⟨m, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩, hm_mod, hm_pr_eq.symm ▸ hpr_prime⟩, hm_pr_eq⟩

/-- **Cauchy–Schwarz Divisor-Eliminated `S₂` Progression Approximation**:
Along any `W`-tricked admissible progression `n = W * m + b₀` (`w ≥ max_i h_i`, `W = ∏_{p ≤ w} p`),
for any coordinate `m₀ : Fin k`, sieve scale `1 ≤ R` with `R ^ 2 < X` (so `2 ≤ X`), and profile
`lam` supported on `maynardSupportSet k R W` with `∀ d, |lam d| ≤ Λ_max` (`0 ≤ Λ_max`), let
`Y₂ = 2 * W * X + b₀ + h m₀` and `Y₁ = W * X + b₀ + h m₀ - 1`. Then the `ln p`-weighted prime sum
`S₂^{(m₀), log} = ∑_{m ∈ Icc X (2*X)} ν(W * m + b₀) · 1_{Prime(W * m + b₀ + h m₀)} · ln(W * m + b₀ + h m₀)`
satisfies:
`|S₂^{(m₀), log} - ((W * X + 1) / φ(W)) · maynardS2CoordQuadraticForm k R W m₀ lam|^2 ≤
  4 * Λ_max^4 * (1 + ln (R^2))^(2^(4 * k)) * (Y₂ / W) * (totientAsymptoticConst 1 + 3 * ln Y₂) *
    ((∑_{q ∈ Icc 1 (W * R^2)} maxChebyshevThetaAPError Y₂ q) +
      (∑_{q ∈ Icc 1 (W * R^2)} maxChebyshevThetaAPError Y₁ q))`. -/
theorem maynard_s2_progression_approx {k w b₀ R W X : ℕ} {Λ_max : ℝ}
    {h : Fin k → ℕ} (m₀ : Fin k)
    (hR : 1 ≤ R) (hX3 : 3 ≤ X) (hR2_lt : R ^ 2 < X)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p)
    (hinj : Function.Injective h) (hdiam : ∀ i : Fin k, h i ≤ w)
    (havoid : ∀ m : ℕ, ∀ p ∈ (Finset.Icc 2 w).filter Nat.Prime, ∀ i : Fin k,
      ¬ (p ∣ (W * m + b₀ + h i)))
    {lam : (Fin k → ℕ) → ℝ}
    (hsupp : ∀ d : Fin k → ℕ, d ∉ maynardSupportSet k R W → lam d = 0)
    (hΛ_nn : 0 ≤ Λ_max) (hlam_le : ∀ d : Fin k → ℕ, |lam d| ≤ Λ_max) :
    let Y₂ : ℝ := ((2 * W * X + b₀ + h m₀ : ℕ) : ℝ)
    let Y₁ : ℝ := ((W * X + b₀ + h m₀ - 1 : ℕ) : ℝ)
    ((∑ m ∈ Finset.Icc X (2 * X),
        maynardTupleWeight k R h lam (W * m + b₀) *
          (if Nat.Prime (W * m + b₀ + h m₀) then
            Real.log ((W * m + b₀ + h m₀ : ℕ) : ℝ)
          else 0)) -
      (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) *
        maynardS2CoordQuadraticForm k R W m₀ lam) ^ 2 ≤
    4 * Λ_max ^ 4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (2 ^ (4 * k)) *
      (Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) *
      ((∑ q ∈ Finset.Icc 1 (W * R ^ 2), maxChebyshevThetaAPError Y₂ q) +
        (∑ q ∈ Finset.Icc 1 (W * R ^ 2), maxChebyshevThetaAPError Y₁ q)) := by
  have hW_pos : 1 ≤ W := by
    rw [hW_eq]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have hW_sf : Squarefree W := by
    rw [hW_eq]
    have hfin : ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → Squarefree (∏ p ∈ P, p) := by
      intro P
      induction P using Finset.induction_on with
      | empty => intro _; simp
      | @insert p P' hp_not ih =>
        intro hP
        have hp : Nat.Prime p := hP p (Finset.mem_insert_self p P')
        have hP' : ∀ q ∈ P', Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ P', q) :=
          Nat.Coprime.prod_right fun q hq =>
            (hp.coprime_iff_not_dvd).mpr fun hdvd =>
              hp_not (((hP' q hq).eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one ▸ hq)
        rw [Finset.prod_insert hp_not]
        exact Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, ih hP'⟩
    exact hfin _ fun p hp => (Finset.mem_filter.mp hp).2
  let Y₂_nat : ℕ := 2 * W * X + b₀ + h m₀
  let Y₁_nat : ℕ := W * X + b₀ + h m₀ - 1
  let Y₂ : ℝ := (Y₂_nat : ℝ)
  let Y₁ : ℝ := (Y₁_nat : ℝ)
  have hWX_ge3 : 3 ≤ W * X := by nlinarith
  have hY₁_nat_ge2 : 2 ≤ Y₁_nat := by dsimp [Y₁_nat]; omega
  have hY₁_le_Y₂_nat : Y₁_nat ≤ Y₂_nat := by
    dsimp [Y₁_nat, Y₂_nat]
    have h2WX : W * X ≤ 2 * W * X := by nlinarith
    omega
  have hWR2_le_Y₁ : W * R ^ 2 ≤ Y₁_nat := by
    dsimp [Y₁_nat]
    have h1 : R ^ 2 + 1 ≤ X := by omega
    have h2 : W * R ^ 2 + W ≤ W * X := by nlinarith [Nat.mul_le_mul_left W h1]
    omega
  have hY₁_ge2 : (2 : ℝ) ≤ Y₁ := by dsimp [Y₁]; exact_mod_cast hY₁_nat_ge2
  have hY₁_le_Y₂ : Y₁ ≤ Y₂ := by dsimp [Y₁, Y₂]; exact_mod_cast hY₁_le_Y₂_nat
  have hY₂_ge2 : (2 : ℝ) ≤ Y₂ := le_trans hY₁_ge2 hY₁_le_Y₂
  have hY₂_sub_Y₁ : Y₂ - Y₁ = ((W * X + 1 : ℕ) : ℝ) := by
    dsimp [Y₂, Y₁, Y₂_nat, Y₁_nat]
    have h1 : 1 ≤ W * X + b₀ + h m₀ := by omega
    rw [Nat.cast_sub h1]
    push_cast
    ring
  -- Step 1: Expand `S₂_log` over `D × D` and collapse to `D₁ × D₁` (`d m₀ = 1`)
  let D := maynardSupportSet k R W
  let D₁ := D.filter (fun d => d m₀ = 1)
  have hamp : ∀ n : ℕ,
      maynardTupleAmplitude k R h lam n =
        ∑ d ∈ D, if ∀ i : Fin k, d i ∣ (n + h i) then lam d else 0 := by
    intro n
    unfold maynardTupleAmplitude
    have hsub : D ⊆ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 R) :=
      fun _ hd => (Finset.mem_filter.mp hd).1
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hprod_le : (∏ i : Fin k, d i) ≤ R := (maynardSupportSet_coords hd).2.1
      by_cases hdvd : ∀ i : Fin k, d i ∣ (n + h i)
      · rw [if_pos ⟨hprod_le, hdvd⟩, if_pos hdvd]
      · rw [if_neg (fun h' => hdvd h'.2), if_neg hdvd]
    · intro d _ hd_not
      rw [hsupp d hd_not, ite_self]
  let mPrimeLog : ℕ → ℝ := fun m =>
    if Nat.Prime (W * m + b₀ + h m₀) then Real.log ((W * m + b₀ + h m₀ : ℕ) : ℝ) else 0
  have hexp_D1 :
      (∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀) * mPrimeLog m) =
        ∑ d₁ ∈ D₁, ∑ d₂ ∈ D₁,
          lam d₁ * lam d₂ *
            (∑ m ∈ (Finset.Icc X (2 * X)).filter
                (fun m => ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (W * m + b₀ + h i)),
              mPrimeLog m) := by
    have hpt_m : ∀ m ∈ Finset.Icc X (2 * X),
        maynardTupleWeight k R h lam (W * m + b₀) * mPrimeLog m =
          ∑ d₁ ∈ D, ∑ d₂ ∈ D,
            if ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (W * m + b₀ + h i) then
              lam d₁ * lam d₂ * mPrimeLog m
            else 0 := by
      intro m _
      unfold maynardTupleWeight
      rw [hamp (W * m + b₀), sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      have hdvd_iff :
          ((∀ i : Fin k, d₁ i ∣ (W * m + b₀ + h i)) ∧
           (∀ i : Fin k, d₂ i ∣ (W * m + b₀ + h i))) ↔
          (∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (W * m + b₀ + h i)) :=
        ⟨fun ⟨h1, h2⟩ i => Nat.lcm_dvd (h1 i) (h2 i),
         fun hl => ⟨fun i => dvd_trans (Nat.dvd_lcm_left _ _) (hl i),
           fun i => dvd_trans (Nat.dvd_lcm_right _ _) (hl i)⟩⟩
      by_cases h1 : ∀ i : Fin k, d₁ i ∣ (W * m + b₀ + h i)
      · by_cases h2 : ∀ i : Fin k, d₂ i ∣ (W * m + b₀ + h i)
        · rw [if_pos h1, if_pos h2, if_pos (hdvd_iff.mp ⟨h1, h2⟩)]
        · rw [if_pos h1, if_neg h2, mul_zero, zero_mul, if_neg (fun hl => h2 (hdvd_iff.mpr hl).2)]
      · rw [if_neg h1, zero_mul, zero_mul, if_neg (fun hl => h1 (hdvd_iff.mpr hl).1)]
    rw [Finset.sum_congr rfl hpt_m, Finset.sum_comm]
    have hswap :
        (∑ d₁ ∈ D, ∑ m ∈ Finset.Icc X (2 * X), ∑ d₂ ∈ D,
          if ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (W * m + b₀ + h i) then
            lam d₁ * lam d₂ * mPrimeLog m
          else 0) =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D,
          lam d₁ * lam d₂ *
            (∑ m ∈ (Finset.Icc X (2 * X)).filter
                (fun m => ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (W * m + b₀ + h i)),
              mPrimeLog m) := by
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
    rw [hswap]
    -- Vanishing whenever `d₁ m₀ ≠ 1` or `d₂ m₀ ≠ 1` because `2 ≤ lcm(d₁ m₀, d₂ m₀) ≤ R^2 < X ≤ p`
    have hvanish : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
        (d₁ m₀ ≠ 1 ∨ d₂ m₀ ≠ 1) →
          (∑ m ∈ (Finset.Icc X (2 * X)).filter
              (fun m => ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (W * m + b₀ + h i)),
            mPrimeLog m) = 0 := by
      intro d₁ hd₁ d₂ hd₂ hne_or
      rcases maynardSupportSet_coords hd₁ with ⟨hb1, _, _, _, _⟩
      rcases maynardSupportSet_coords hd₂ with ⟨hb2, _, _, _, _⟩
      refine Finset.sum_eq_zero fun m hm => ?_
      rcases Finset.mem_filter.mp hm with ⟨hm_icc, hdvd_all⟩
      have hmX : X ≤ m := (Finset.mem_Icc.mp hm_icc).1
      dsimp [mPrimeLog]
      by_cases hpr : Nat.Prime (W * m + b₀ + h m₀)
      · exfalso
        let q0 := Nat.lcm (d₁ m₀) (d₂ m₀)
        have hq0_dvd : q0 ∣ (W * m + b₀ + h m₀) := hdvd_all m₀
        have hq0_ne1 : q0 ≠ 1 := by
          intro h1
          rcases hne_or with h1_ne | h2_ne
          · exact h1_ne (Nat.eq_one_of_dvd_one (h1 ▸ Nat.dvd_lcm_left _ _))
          · exact h2_ne (Nat.eq_one_of_dvd_one (h1 ▸ Nat.dvd_lcm_right _ _))
        have hq0_le : q0 ≤ R ^ 2 := by
          calc Nat.lcm (d₁ m₀) (d₂ m₀)
              ≤ d₁ m₀ * d₂ m₀ :=
                Nat.le_of_dvd (Nat.mul_pos (hb1 m₀).1 (hb2 m₀).1) (Nat.lcm_dvd_mul _ _)
            _ ≤ R * R := Nat.mul_le_mul (hb1 m₀).2 (hb2 m₀).2
            _ = R ^ 2 := (sq R).symm
        have hp_gt : R ^ 2 < W * m + b₀ + h m₀ :=
          lt_of_lt_of_le hR2_lt (by nlinarith)
        rcases hpr.eq_one_or_self_of_dvd q0 hq0_dvd with h1 | hself
        · exact hq0_ne1 h1
        · omega
      · exact if_neg hpr
    have hinner_D1 : ∀ d₁ ∈ D,
        (∑ d₂ ∈ D,
          lam d₁ * lam d₂ *
            (∑ m ∈ (Finset.Icc X (2 * X)).filter
                (fun m => ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (W * m + b₀ + h i)),
              mPrimeLog m)) =
        ∑ d₂ ∈ D₁,
          lam d₁ * lam d₂ *
            (∑ m ∈ (Finset.Icc X (2 * X)).filter
                (fun m => ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (W * m + b₀ + h i)),
              mPrimeLog m) := by
      intro d₁ hd₁
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d₂ hd₂ hd₂_not => ?_
      have hne1 : d₂ m₀ ≠ 1 := fun h1 => hd₂_not (Finset.mem_filter.mpr ⟨hd₂, h1⟩)
      rw [hvanish d₁ hd₁ d₂ hd₂ (Or.inr hne1), mul_zero]
    rw [Finset.sum_congr rfl hinner_D1]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun d₁ hd₁ hd₁_not => ?_
    have hne1 : d₁ m₀ ≠ 1 := fun h1 => hd₁_not (Finset.mem_filter.mpr ⟨hd₁, h1⟩)
    refine Finset.sum_eq_zero fun d₂ hd₂ => ?_
    rw [hvanish d₁ hd₁ d₂ (Finset.mem_filter.mp hd₂).1 (Or.inl hne1), mul_zero]
  -- Step 2: Pointwise progression-difference bound on `D₁ × D₁`
  let P_pairs := (D₁ ×ˢ D₁).filter (fun p =>
    ∀ i j : Fin k, i ≠ j →
      Nat.Coprime (Nat.lcm (p.1 i) (p.2 i)) (Nat.lcm (p.1 j) (p.2 j)))
  let φ_Q : (Fin k → ℕ) × (Fin k → ℕ) → ℕ := fun p =>
    ∏ i : Fin k, Nat.lcm (p.1 i) (p.2 i)
  have hdiff_le_pairs :
      |(∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀) * mPrimeLog m) -
        (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) *
          maynardS2CoordQuadraticForm k R W m₀ lam| ≤
      Λ_max ^ 2 *
        ∑ p ∈ P_pairs,
          (maxChebyshevThetaAPError Y₂ (W * φ_Q p) + maxChebyshevThetaAPError Y₁ (W * φ_Q p)) := by
    rw [hexp_D1]
    unfold maynardS2CoordQuadraticForm
    have hrhs_mul :
        (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) *
          (∑ d₁ ∈ D₁, ∑ d₂ ∈ D₁,
            if ∀ i j : Fin k, i ≠ j →
                Nat.Coprime (Nat.lcm (d₁ i) (d₂ i)) (Nat.lcm (d₁ j) (d₂ j)) then
              lam d₁ * lam d₂ / (∏ i : Fin k, (Nat.totient (Nat.lcm (d₁ i) (d₂ i)) : ℝ))
            else 0) =
        ∑ d₁ ∈ D₁, ∑ d₂ ∈ D₁,
          (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) *
            (if ∀ i j : Fin k, i ≠ j →
                Nat.Coprime (Nat.lcm (d₁ i) (d₂ i)) (Nat.lcm (d₁ j) (d₂ j)) then
              lam d₁ * lam d₂ / (∏ i : Fin k, (Nat.totient (Nat.lcm (d₁ i) (d₂ i)) : ℝ))
            else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    rw [hrhs_mul, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [← Finset.sum_product']
    have hpt_pair : ∀ p ∈ D₁ ×ˢ D₁,
        |(p.1 |> lam) * (p.2 |> lam) *
            (∑ m ∈ (Finset.Icc X (2 * X)).filter
                (fun m => ∀ i : Fin k, Nat.lcm (p.1 i) (p.2 i) ∣ (W * m + b₀ + h i)),
              mPrimeLog m) -
          (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) *
            (if ∀ i j : Fin k, i ≠ j →
                Nat.Coprime (Nat.lcm (p.1 i) (p.2 i)) (Nat.lcm (p.1 j) (p.2 j)) then
              lam p.1 * lam p.2 / (∏ i : Fin k, (Nat.totient (Nat.lcm (p.1 i) (p.2 i)) : ℝ))
            else 0)| ≤
        if ∀ i j : Fin k, i ≠ j →
            Nat.Coprime (Nat.lcm (p.1 i) (p.2 i)) (Nat.lcm (p.1 j) (p.2 j)) then
          Λ_max ^ 2 *
            (maxChebyshevThetaAPError Y₂ (W * φ_Q p) + maxChebyshevThetaAPError Y₁ (W * φ_Q p))
        else 0 := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_filter.mp hp1 with ⟨hd₁, hd₁_m0⟩
      rcases Finset.mem_filter.mp hp2 with ⟨hd₂, hd₂_m0⟩
      rcases maynardSupportSet_coords hd₁ with ⟨hb1, _, _, hcW1, _⟩
      rcases maynardSupportSet_coords hd₂ with ⟨hb2, _, _, hcW2, _⟩
      let q : Fin k → ℕ := fun i => Nat.lcm (p.1 i) (p.2 i)
      have hq_pos : ∀ i : Fin k, 1 ≤ q i := fun i => Nat.lcm_pos (hb1 i).1 (hb2 i).1
      have hq_cpW : ∀ i : Fin k, Nat.Coprime (q i) W := fun i =>
        ((hcW1 i).mul_left (hcW2 i)).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
      have havoid' : ∀ m : ℕ, ∀ pr ∈ (Finset.Icc 2 w).filter Nat.Prime, ∀ i : Fin k,
          ¬ (pr ∣ ((∏ p' ∈ (Finset.Icc 2 w).filter Nat.Prime, p') * m + b₀ + h i)) := by
        rwa [← hW_eq]
      rcases wTrick_divisor_system_crt_collapse hinj hdiam havoid' q hq_pos with ⟨hcrt_nec, hcrt_suf⟩
      rw [← hW_eq] at hcrt_nec hcrt_suf
      by_cases hpair : ∀ i j : Fin k, i ≠ j → Nat.Coprime (q i) (q j)
      · rw [if_pos hpair, if_pos hpair]
        obtain ⟨r₀, hr₀_lt, hr₀_iff⟩ := hcrt_suf ⟨hq_cpW, hpair⟩
        let Q' := φ_Q p
        have hQ'_eq : Q' = ∏ i : Fin k, q i := rfl
        have hQ'_pos : 1 ≤ Q' := Nat.succ_le_of_lt (Finset.prod_pos fun i _ => hq_pos i)
        have hQ'_cpW : Nat.Coprime Q' W := Nat.Coprime.prod_left fun i _ => hq_cpW i
        have hQ'_tot : Nat.totient Q' = ∏ i : Fin k, Nat.totient (q i) :=
          (pairwise_coprime_prod_properties Finset.univ q
            (fun i _ j _ hij => hpair i j hij)).2.1
        have hWQ'_pos : 1 ≤ W * Q' := Nat.mul_pos hW_pos hQ'_pos
        have hWQ'_tot : (Nat.totient (W * Q') : ℝ) =
            (Nat.totient W : ℝ) * (∏ i : Fin k, (Nat.totient (q i) : ℝ)) := by
          rw [Nat.totient_mul hQ'_cpW.symm, hQ'_tot, Nat.cast_mul, Nat.cast_prod]
        let a₀ : ℕ := W * r₀ + b₀ + h m₀
        have ha₀_cop : Nat.Coprime a₀ (W * Q') := by
          have hlin := wTrick_linearForms_pairwise_coprime hinj hdiam havoid' r₀
          dsimp only at hlin
          rw [← hW_eq] at hlin
          have haW : Nat.Coprime a₀ W := hlin.1 m₀
          have hr₀_sol : ∀ i : Fin k, q i ∣ (W * r₀ + b₀ + h i) :=
            (hr₀_iff r₀).mpr (Nat.mod_eq_of_lt hr₀_lt)
          have haQ' : Nat.Coprime a₀ Q' := by
            refine Nat.Coprime.prod_right fun i _ => ?_
            by_cases hi : i = m₀
            · rw [hi]
              have hqm0 : q m₀ = 1 := by dsimp [q]; rw [hd₁_m0, hd₂_m0]; simp
              change Nat.Coprime a₀ (q m₀)
              rw [hqm0]; exact Nat.coprime_one_right _
            · exact (hlin.2 m₀ i (Ne.symm hi)).coprime_dvd_right (hr₀_sol i)
          exact Nat.Coprime.mul_right haW haQ'
        have hm_sum_eq :
            (∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => ∀ i : Fin k, q i ∣ (W * m + b₀ + h i)),
              mPrimeLog m) =
            chebyshevThetaAP Y₂ (W * Q') a₀ - chebyshevThetaAP Y₁ (W * Q') a₀ := by
          have hfilt1 :
              (Finset.Icc X (2 * X)).filter (fun m => ∀ i : Fin k, q i ∣ (W * m + b₀ + h i)) =
                (Finset.Icc X (2 * X)).filter (fun m => m % Q' = r₀) :=
            Finset.filter_congr fun m _ => hr₀_iff m
          rw [hfilt1]
          have hpt_c : ∀ m : ℕ, mPrimeLog m =
              (if Nat.Prime (W * m + (b₀ + h m₀)) then
                Real.log ((W * m + (b₀ + h m₀) : ℕ) : ℝ)
              else 0) := fun m => by
            dsimp [mPrimeLog]
            rw [Nat.add_assoc]
          rw [Finset.sum_congr rfl (fun m _ => hpt_c m)]
          have hsub_th := sum_Icc_mod_prime_log_eq_chebyshevThetaAP_sub
            (c := b₀ + h m₀) hW_pos (by omega : 1 ≤ X) hr₀_lt
          have hY2_c : 2 * W * X + (b₀ + h m₀) = Y₂_nat := (Nat.add_assoc _ _ _).symm
          have hY1_c : W * X + (b₀ + h m₀) - 1 = Y₁_nat :=
            congrArg (· - 1) (Nat.add_assoc _ _ _).symm
          have ha0_c : W * r₀ + (b₀ + h m₀) = a₀ := (Nat.add_assoc _ _ _).symm
          rw [hY2_c, hY1_c, ha0_c] at hsub_th
          exact hsub_th
        rw [hm_sum_eq]
        have htotW_ne : (Nat.totient W : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hW_pos))
        have hprod_tot_ne : (∏ i : Fin k, (Nat.totient (q i) : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ =>
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr (hq_pos i)))
        have hmain_split :
            (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) *
              (lam p.1 * lam p.2 / (∏ i : Fin k, (Nat.totient (q i) : ℝ))) =
            lam p.1 * lam p.2 *
              (Y₂ / (Nat.totient (W * Q') : ℝ) - Y₁ / (Nat.totient (W * Q') : ℝ)) := by
          rw [← hY₂_sub_Y₁, hWQ'_tot]
          field_simp
          try ring
        change |lam p.1 * lam p.2 *
            (chebyshevThetaAP Y₂ (W * Q') a₀ - chebyshevThetaAP Y₁ (W * Q') a₀) -
          (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) *
            (lam p.1 * lam p.2 / (∏ i : Fin k, (Nat.totient (q i) : ℝ)))| ≤ _
        rw [hmain_split]
        have hrew :
            lam p.1 * lam p.2 *
                (chebyshevThetaAP Y₂ (W * Q') a₀ - chebyshevThetaAP Y₁ (W * Q') a₀) -
              lam p.1 * lam p.2 *
                (Y₂ / (Nat.totient (W * Q') : ℝ) - Y₁ / (Nat.totient (W * Q') : ℝ)) =
            (lam p.1 * lam p.2) *
              ((chebyshevThetaAP Y₂ (W * Q') a₀ - Y₂ / (Nat.totient (W * Q') : ℝ)) -
                (chebyshevThetaAP Y₁ (W * Q') a₀ - Y₁ / (Nat.totient (W * Q') : ℝ))) := by
          ring
        rw [hrew, abs_mul, abs_mul]
        have hlam12 : |lam p.1| * |lam p.2| ≤ Λ_max ^ 2 := by
          rw [sq]
          exact mul_le_mul (hlam_le p.1) (hlam_le p.2) (abs_nonneg _) hΛ_nn
        have herr12 :
            |(chebyshevThetaAP Y₂ (W * Q') a₀ - Y₂ / (Nat.totient (W * Q') : ℝ)) -
              (chebyshevThetaAP Y₁ (W * Q') a₀ - Y₁ / (Nat.totient (W * Q') : ℝ))| ≤
            maxChebyshevThetaAPError Y₂ (W * Q') + maxChebyshevThetaAPError Y₁ (W * Q') := by
          have ht := abs_sub
            (chebyshevThetaAP Y₂ (W * Q') a₀ - Y₂ / (Nat.totient (W * Q') : ℝ))
            (chebyshevThetaAP Y₁ (W * Q') a₀ - Y₁ / (Nat.totient (W * Q') : ℝ))
          have he2 := chebyshevThetaAP_error_le_max Y₂ hWQ'_pos ha₀_cop
          have he1 := chebyshevThetaAP_error_le_max Y₁ hWQ'_pos ha₀_cop
          linarith
        exact mul_le_mul hlam12 herr12 (abs_nonneg _) (sq_nonneg Λ_max)
      · rw [if_neg hpair, if_neg hpair, mul_zero, sub_zero]
        have hempty :
            (Finset.Icc X (2 * X)).filter (fun m => ∀ i : Fin k, q i ∣ (W * m + b₀ + h i)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro m _ hm
          exact hpair (hcrt_nec ⟨m, hm⟩).2
        change |lam p.1 * lam p.2 *
          (∑ m ∈ (Finset.Icc X (2 * X)).filter (fun m => ∀ i : Fin k, q i ∣ (W * m + b₀ + h i)),
            mPrimeLog m)| ≤ 0
        rw [hempty, Finset.sum_empty, mul_zero, abs_zero]
    calc |∑ p ∈ D₁ ×ˢ D₁, _|
        ≤ ∑ p ∈ D₁ ×ˢ D₁, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ D₁ ×ˢ D₁,
            (if ∀ i j : Fin k, i ≠ j →
                Nat.Coprime (Nat.lcm (p.1 i) (p.2 i)) (Nat.lcm (p.1 j) (p.2 j)) then
              Λ_max ^ 2 *
                (maxChebyshevThetaAPError Y₂ (W * φ_Q p) + maxChebyshevThetaAPError Y₁ (W * φ_Q p))
            else 0) := Finset.sum_le_sum hpt_pair
      _ = Λ_max ^ 2 *
            ∑ p ∈ P_pairs,
              (maxChebyshevThetaAPError Y₂ (W * φ_Q p) + maxChebyshevThetaAPError Y₁ (W * φ_Q p)) := by
          rw [← Finset.sum_filter, ← Finset.mul_sum]
  -- Step 3: Group `P_pairs` fibers over `Q' ∈ sqfreeCoprimeFinset (R ^ 2) W` (`fiber card ≤ d(Q')^(2 * k)`)
  let S_R2 := sqfreeCoprimeFinset (R ^ 2) W
  have hmaps_Q : ∀ p ∈ P_pairs, φ_Q p ∈ S_R2 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_prod, hpair⟩
    rcases Finset.mem_product.mp hp_prod with ⟨hp1, hp2⟩
    rcases maynardSupportSet_coords (Finset.mem_filter.mp hp1).1 with ⟨hb1, hpr1, hsf1, hcW1, _⟩
    rcases maynardSupportSet_coords (Finset.mem_filter.mp hp2).1 with ⟨hb2, hpr2, hsf2, hcW2, _⟩
    have hq_pos : ∀ i : Fin k, 1 ≤ Nat.lcm (p.1 i) (p.2 i) :=
      fun i => Nat.lcm_pos (hb1 i).1 (hb2 i).1
    have hQ'_pos : 1 ≤ φ_Q p := Nat.succ_le_of_lt (Finset.prod_pos fun i _ => hq_pos i)
    have hQ'_le : φ_Q p ≤ R ^ 2 := maynardTupleWeight_combined_modulus_le_sq hpr1 hpr2
    have hfin_sf : ∀ S : Finset (Fin k),
        Squarefree (∏ i ∈ S, Nat.lcm (p.1 i) (p.2 i)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i₀ S' hi₀_not ih =>
        rw [Finset.prod_insert hi₀_not]
        have hcop_i : Nat.Coprime (Nat.lcm (p.1 i₀) (p.2 i₀))
            (∏ j ∈ S', Nat.lcm (p.1 j) (p.2 j)) :=
          Nat.Coprime.prod_right fun j hj => hpair i₀ j (fun h => hi₀_not (h ▸ hj))
        exact Nat.squarefree_mul_iff.mpr ⟨hcop_i, squarefree_lcm (hsf1 i₀) (hsf2 i₀), ih⟩
    have hQ'_cpW : Nat.Coprime (φ_Q p) W :=
      Nat.Coprime.prod_left fun i _ =>
        ((hcW1 i).mul_left (hcW2 i)).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hQ'_pos, hQ'_le⟩, hfin_sf Finset.univ, hQ'_cpW⟩
  have hfib_card : ∀ Q' ∈ S_R2,
      ((P_pairs.filter (fun p => φ_Q p = Q')).card : ℝ) ≤ (Q'.divisors.card : ℝ) ^ (2 * k) := by
    intro Q' hQ'
    have hQ'_pos : 1 ≤ Q' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hQ').1).1
    let Box_div := Fintype.piFinset (fun _ : Fin k => Q'.divisors)
    have hsub_box : P_pairs.filter (fun p => φ_Q p = Q') ⊆ Box_div ×ˢ Box_div := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_mem, hQ_eq⟩
      refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,
        Fintype.mem_piFinset.mpr fun i => ?_⟩
      · refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
        rw [← hQ_eq]
        exact dvd_trans (Nat.dvd_lcm_left _ _)
          (Finset.dvd_prod_of_mem (fun j => Nat.lcm (p.1 j) (p.2 j)) (Finset.mem_univ i))
      · refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
        rw [← hQ_eq]
        exact dvd_trans (Nat.dvd_lcm_right _ _)
          (Finset.dvd_prod_of_mem (fun j => Nat.lcm (p.1 j) (p.2 j)) (Finset.mem_univ i))
    have hcard_le := Finset.card_le_card hsub_box
    rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hcard_le
    have hr : ((P_pairs.filter (fun p => φ_Q p = Q')).card : ℝ) ≤
        ((Q'.divisors.card ^ k * Q'.divisors.card ^ k : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    push_cast at hr
    rwa [← pow_add, ← two_mul] at hr
  have hsum_pairs_le :
      (∑ p ∈ P_pairs,
        (maxChebyshevThetaAPError Y₂ (W * φ_Q p) + maxChebyshevThetaAPError Y₁ (W * φ_Q p))) ≤
      (∑ Q' ∈ S_R2, ((Q'.divisors.card : ℝ) ^ (2 * k)) * maxChebyshevThetaAPError Y₂ (W * Q')) +
        (∑ Q' ∈ S_R2, ((Q'.divisors.card : ℝ) ^ (2 * k)) * maxChebyshevThetaAPError Y₁ (W * Q')) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_fiberwise_of_maps_to hmaps_Q]
    refine Finset.sum_le_sum fun Q' hQ' => ?_
    have hcongr :
        (∑ p ∈ P_pairs.filter (fun p => φ_Q p = Q'),
          (maxChebyshevThetaAPError Y₂ (W * φ_Q p) + maxChebyshevThetaAPError Y₁ (W * φ_Q p))) =
        ((P_pairs.filter (fun p => φ_Q p = Q')).card : ℝ) *
          (maxChebyshevThetaAPError Y₂ (W * Q') + maxChebyshevThetaAPError Y₁ (W * Q')) := by
      have h1 : ∀ p ∈ P_pairs.filter (fun p => φ_Q p = Q'),
          maxChebyshevThetaAPError Y₂ (W * φ_Q p) + maxChebyshevThetaAPError Y₁ (W * φ_Q p) =
            maxChebyshevThetaAPError Y₂ (W * Q') + maxChebyshevThetaAPError Y₁ (W * Q') := by
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hcongr, ← mul_add]
    exact mul_le_mul_of_nonneg_right (hfib_card Q' hQ')
      (add_nonneg (maxChebyshevThetaAPError_nonneg Y₂ _) (maxChebyshevThetaAPError_nonneg Y₁ _))
  -- Step 4: Apply `sqfreeCoprime_cauchy_schwarz_theta_error` at `Y₂` and `Y₁`
  have hWR2_Y₁ : ((W * R ^ 2 : ℕ) : ℝ) ≤ Y₁ := by dsimp [Y₁]; exact_mod_cast hWR2_le_Y₁
  have hWR2_Y₂ : ((W * R ^ 2 : ℕ) : ℝ) ≤ Y₂ := le_trans hWR2_Y₁ hY₁_le_Y₂
  have hcs2 := sqfreeCoprime_cauchy_schwarz_theta_error k hR hW_pos hW_sf hY₂_ge2 le_rfl hWR2_Y₂
  have hcs1 := sqfreeCoprime_cauchy_schwarz_theta_error k hR hW_pos hW_sf hY₁_ge2 hY₁_le_Y₂ hWR2_Y₁
  let A₂ := ∑ Q' ∈ S_R2, ((Q'.divisors.card : ℝ) ^ (2 * k)) * maxChebyshevThetaAPError Y₂ (W * Q')
  let A₁ := ∑ Q' ∈ S_R2, ((Q'.divisors.card : ℝ) ^ (2 * k)) * maxChebyshevThetaAPError Y₁ (W * Q')
  have habs_tot :
      |(∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀) * mPrimeLog m) -
        (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) *
          maynardS2CoordQuadraticForm k R W m₀ lam| ≤
      Λ_max ^ 2 * (A₂ + A₁) :=
    le_trans hdiff_le_pairs (mul_le_mul_of_nonneg_left hsum_pairs_le (sq_nonneg Λ_max))
  have hsq_tot :
      ((∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀) * mPrimeLog m) -
        (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) *
          maynardS2CoordQuadraticForm k R W m₀ lam) ^ 2 ≤
      Λ_max ^ 4 * (2 * (A₂ ^ 2 + A₁ ^ 2)) := by
    have h1 :
        |(∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀) * mPrimeLog m) -
          (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) *
            maynardS2CoordQuadraticForm k R W m₀ lam| ^ 2 ≤
        (Λ_max ^ 2 * (A₂ + A₁)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs_tot 2
    rw [sq_abs] at h1
    have h2 : (A₂ + A₁) ^ 2 ≤ 2 * (A₂ ^ 2 + A₁ ^ 2) := by
      nlinarith [sq_nonneg (A₂ - A₁)]
    have h3 : (Λ_max ^ 2 * (A₂ + A₁)) ^ 2 = Λ_max ^ 4 * (A₂ + A₁) ^ 2 := by ring
    exact le_trans h1 (by rw [h3]; exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hΛ_nn 4))
  let K_cs := (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (2 ^ (4 * k)) *
    ((Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂))
  let E_sum := (∑ q ∈ Finset.Icc 1 (W * R ^ 2), maxChebyshevThetaAPError Y₂ q) +
    (∑ q ∈ Finset.Icc 1 (W * R ^ 2), maxChebyshevThetaAPError Y₁ q)
  have hR2_pos : 1 ≤ R ^ 2 := by rw [sq]; exact Nat.mul_pos hR hR
  have hY₂0 : 0 ≤ Y₂ := le_trans (by norm_num) hY₂_ge2
  have hY₂1 : 1 ≤ Y₂ := le_trans (by norm_num) hY₂_ge2
  have hK_nn : 0 ≤ K_cs :=
    mul_nonneg
      (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hR2_pos))) _)
      (mul_nonneg (div_nonneg hY₂0 (Nat.cast_nonneg W))
        (add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl))
          (mul_nonneg (by norm_num) (Real.log_nonneg hY₂1))))
  have hE_nn : 0 ≤ E_sum :=
    add_nonneg
      (Finset.sum_nonneg fun _ _ => maxChebyshevThetaAPError_nonneg Y₂ _)
      (Finset.sum_nonneg fun _ _ => maxChebyshevThetaAPError_nonneg Y₁ _)
  have hKE_nn : 0 ≤ K_cs * E_sum := mul_nonneg hK_nn hE_nn
  have hA12 : 2 * (A₂ ^ 2 + A₁ ^ 2) ≤ 4 * (K_cs * E_sum) := by
    have hsum_raw : A₂ ^ 2 + A₁ ^ 2 ≤ K_cs * E_sum := by
      have hadd := add_le_add hcs2 hcs1
      have hfactor :
          (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (2 ^ (4 * k)) *
              ((Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) *
                (∑ q ∈ Finset.Icc 1 (W * R ^ 2), maxChebyshevThetaAPError Y₂ q)) +
            (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (2 ^ (4 * k)) *
              ((Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) *
                (∑ q ∈ Finset.Icc 1 (W * R ^ 2), maxChebyshevThetaAPError Y₁ q)) =
          K_cs * E_sum := by
        dsimp [K_cs, E_sum]
        ring
      rwa [hfactor] at hadd
    linarith [hsum_raw, hKE_nn]
  have hmul4 :
      Λ_max ^ 4 * (2 * (A₂ ^ 2 + A₁ ^ 2)) ≤ Λ_max ^ 4 * (4 * (K_cs * E_sum)) :=
    mul_le_mul_of_nonneg_left hA12 (pow_nonneg hΛ_nn 4)
  have hfinal_eq :
      Λ_max ^ 4 * (4 * (K_cs * E_sum)) =
        4 * Λ_max ^ 4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (2 ^ (4 * k)) *
          (Y₂ / (W : ℝ)) * (totientAsymptoticConst 1 + 3 * Real.log Y₂) * E_sum := by
    dsimp [K_cs]
    ring
  rw [hfinal_eq] at hmul4
  exact le_trans hsq_tot hmul4

/-!
### `totientMinusTwo` (`weightMinusTwo` Bridge) & Exact Multidimensional `S₂` Diagonalization
-/

/-- Exact totient GCD–LCM product identity `φ(gcd(a, b)) * φ(lcm(a, b)) = φ(a) * φ(b)` for `a, b ≥ 1`. -/
lemma totient_gcd_mul_totient_lcm {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.totient (Nat.gcd a b) * Nat.totient (Nat.lcm a b) = Nat.totient a * Nat.totient b := by
  let g := Nat.gcd a b
  let l := Nat.lcm a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hl_ne : l ≠ 0 := Nat.ne_of_gt (Nat.lcm_pos ha hb)
  have hg_dvd_l : g ∣ l := dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_lcm_left a b)
  have hpf_eq : (g * l).primeFactors = l.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, mul_eq_zero, Nat.ne_of_gt hg_pos, hl_ne, or_self,
      not_false_eq_true, and_true]
    refine ⟨fun ⟨hp, hd⟩ => ⟨hp, ?_⟩, fun ⟨hp, hd⟩ => ⟨hp, dvd_mul_of_dvd_right hd g⟩⟩
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact dvd_trans h1 hg_dvd_l
    · exact h2
  have htot_gl : Nat.totient (g * l) = g * Nat.totient l := by
    rw [Nat.totient_eq_div_primeFactors_mul (g * l), hpf_eq,
      Nat.mul_div_assoc g (Nat.prod_primeFactors_dvd l), mul_assoc,
      ← Nat.totient_eq_div_primeFactors_mul l]
  have hmul := Nat.totient_gcd_mul_totient_mul a b
  change Nat.totient g * Nat.totient (a * b) = Nat.totient a * Nat.totient b * g at hmul
  rw [← Nat.gcd_mul_lcm a b] at hmul
  change Nat.totient g * Nat.totient (g * l) = Nat.totient a * Nat.totient b * g at hmul
  rw [htot_gl] at hmul
  have hcomm : (Nat.totient g * Nat.totient l) * g = (Nat.totient a * Nat.totient b) * g := by
    calc (Nat.totient g * Nat.totient l) * g = Nat.totient g * (g * Nat.totient l) := by ring
      _ = (Nat.totient a * Nat.totient b) * g := hmul
  exact Nat.eq_of_mul_eq_mul_right hg_pos hcomm

/-- Shifted Euler totient factor `φ_2(u) = ∏_{p ∈ u.primeFactors} (p - 2)`, dual to `weightMinusTwo`. -/
def totientMinusTwo (u : ℕ) : ℝ :=
  ∏ p ∈ u.primeFactors, ((p : ℝ) - 2)

lemma totientMinusTwo_one : totientMinusTwo 1 = 1 := by
  simp [totientMinusTwo]

lemma totientMinusTwo_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    totientMinusTwo (a * b) = totientMinusTwo a * totientMinusTwo b := by
  unfold totientMinusTwo
  rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]

/-- Direct reciprocal bridge to `weightMinusTwo` (`1 / (p - 2)` from `ChainMultiplicativeConsolidated.lean`)
on every odd integer `u` (`Coprime u 2`): `1 / totientMinusTwo u = ∏_{p ∈ u.primeFactors} weightMinusTwo p`. -/
theorem totientMinusTwo_inv_eq_prod_weightMinusTwo {u : ℕ} (hodd : Nat.Coprime u 2) :
    1 / totientMinusTwo u = ∏ p ∈ u.primeFactors, weightMinusTwo p := by
  unfold totientMinusTwo
  have hpt : ∀ p ∈ u.primeFactors, weightMinusTwo p = 1 / ((p : ℝ) - 2) := by
    intro p hp
    have hp_ne2 : p ≠ 2 := by
      intro h2
      subst h2
      have h2u : 2 ∣ u := (Nat.mem_primeFactors.mp hp).2.1
      have h21 : 2 ∣ 1 := hodd.gcd_eq_one ▸ Nat.dvd_gcd h2u dvd_rfl
      omega
    unfold weightMinusTwo
    rw [if_neg hp_ne2]
  rw [Finset.prod_congr rfl hpt, Finset.prod_div_distrib, Finset.prod_const_one]

/-- Exact Möbius-dual divisor identity `∑_{u ∈ g.divisors} totientMinusTwo u = φ(g)` for **every**
squarefree positive integer `g ≥ 1`. -/
theorem sum_divisors_totientMinusTwo {g : ℕ} (hg1 : 1 ≤ g) (hsf : Squarefree g) :
    (∑ u ∈ g.divisors, totientMinusTwo u) = (Nat.totient g : ℝ) := by
  revert hsf
  refine nat_pos_primePow_coprime_induction
    (P := fun n => Squarefree n → (∑ u ∈ n.divisors, totientMinusTwo u) = (Nat.totient n : ℝ))
    (fun _ => by simp [totientMinusTwo]) ?_ ?_ g hg1
  · intro p e hp he hsf_pe
    have he1 : e = 1 := (Nat.squarefree_pow_iff hp.ne_one (by omega)).mp hsf_pe |>.2
    subst he1
    rw [pow_one, hp.divisors, Finset.sum_pair hp.one_lt.ne, totientMinusTwo_one,
      Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
    unfold totientMinusTwo
    rw [hp.primeFactors, Finset.prod_singleton]
    ring
  · intro a b ha hb hcop iha ihb hsf_ab
    rcases (Nat.squarefree_mul_iff.mp hsf_ab).2 with ⟨hsfa, hsfb⟩
    rw [Nat.totient_mul hcop, Nat.cast_mul, ← iha hsfa, ← ihb hsfb]
    have hconv := dirichletConv_mul_of_coprime
      (α := totientMinusTwo)
      (β := fun _ => (1 : ℝ))
      (fun _ _ hc => totientMinusTwo_mul_of_coprime hc)
      (fun _ _ _ => by ring)
      ha hb hcop
    simpa [mul_one] using hconv

/-- Pointwise & summed bounds on the diagonalized `S₂` kernel
`ω₂(u) = totientMinusTwo u * u^2 / φ(u)^4` for `u ∈ sqfreeCoprimeFinset R W`. -/
theorem totientMinusTwo_kernel_bounds {u : ℕ} (hu1 : 1 ≤ u) (hsf : Squarefree u) :
    0 ≤ totientMinusTwo u ∧
    (Nat.Coprime u 2 →
      1 / (Nat.totient u : ℝ) ≤ totientMinusTwo u * (u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 4) ∧
    totientMinusTwo u * (u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 4 ≤
      (u : ℝ) / (Nat.totient u : ℝ) ^ 2 ∧
    totientMinusTwo u * (u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 4 ≤
      ∑ d ∈ u.divisors,
        (((d : ℝ) ^ 2 / (Nat.totient d : ℝ) ^ 4) * (1 / (Nat.totient (u / d) : ℝ))) := by
  have hnn : 0 ≤ totientMinusTwo u := by
    unfold totientMinusTwo
    refine Finset.prod_nonneg fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    linarith
  have hu_prod : (u : ℝ) = ∏ p ∈ u.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
    rw [Nat.cast_prod]
  have htot_prod : (Nat.totient u : ℝ) = ∏ p ∈ u.primeFactors, ((p : ℝ) - 1) := by
    have hnat : Nat.totient u = ∏ p ∈ u.primeFactors, (p - 1) := by
      rw [Nat.totient_eq_div_primeFactors_mul u, Nat.prod_primeFactors_of_squarefree hsf,
        Nat.div_self hu1, one_mul]
    rw [hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.one_le, Nat.cast_one]
  have hkern_prod :
      totientMinusTwo u * (u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 4 =
        ∏ p ∈ u.primeFactors, (((p : ℝ) - 2) * (p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 4) := by
    unfold totientMinusTwo
    rw [hu_prod, htot_prod, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
      ← Finset.prod_div_distrib]
  -- (1) Pointwise lower bound `1 / φ(u) ≤ ω₂(u)` for odd squarefree `u`
  have hlo : Nat.Coprime u 2 →
      1 / (Nat.totient u : ℝ) ≤ totientMinusTwo u * (u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 4 := by
    intro hodd
    have hinv_tot : 1 / (Nat.totient u : ℝ) = ∏ p ∈ u.primeFactors, (1 / ((p : ℝ) - 1)) := by
      rw [htot_prod, Finset.prod_div_distrib, Finset.prod_const_one]
    rw [hinv_tot, hkern_prod]
    refine Finset.prod_le_prod
      (fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
        exact one_div_nonneg.mpr (by linarith))
      fun p hp => ?_
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hpu, _⟩
    have hp_ne2 : p ≠ 2 := by
      intro h2; subst h2
      have : 2 ∣ 1 := hodd.gcd_eq_one ▸ Nat.dvd_gcd hpu dvd_rfl
      omega
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have := hp_pr.two_le
      exact_mod_cast (by omega : 3 ≤ p)
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ hp1_pos (pow_pos hp1_pos 4), one_mul]
    have hdiff :
        ((p : ℝ) - 2) * (p : ℝ) ^ 2 * ((p : ℝ) - 1) - ((p : ℝ) - 1) ^ 4 =
          ((p : ℝ) - 1) * ((p : ℝ) * ((p : ℝ) - 3) + 1) := by ring
    have hpos_r : 0 ≤ ((p : ℝ) - 1) * ((p : ℝ) * ((p : ℝ) - 3) + 1) :=
      mul_nonneg (le_of_lt hp1_pos) (add_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_one)
    linarith
  -- (2) Pointwise upper bound `ω₂(u) ≤ u / φ(u)^2`
  have hhi_top :
      totientMinusTwo u * (u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 4 ≤
        (u : ℝ) / (Nat.totient u : ℝ) ^ 2 := by
    have hrhs_prod :
        (u : ℝ) / (Nat.totient u : ℝ) ^ 2 =
          ∏ p ∈ u.primeFactors, ((p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
      rw [hu_prod, htot_prod, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    rw [hkern_prod, hrhs_prod]
    refine Finset.prod_le_prod
      (fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
        exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (pow_nonneg (by linarith) 4))
      fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ (pow_pos hp1_pos 4) (pow_pos hp1_pos 2)]
    have hdiff :
        (p : ℝ) * ((p : ℝ) - 1) ^ 4 - ((p : ℝ) - 2) * (p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2 =
          (p : ℝ) * ((p : ℝ) - 1) ^ 2 := by ring
    have hnn_r : 0 ≤ (p : ℝ) * ((p : ℝ) - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  -- (3) Convolution bound `ω₂(u) ≤ ∑_{d ∣ u} (d^2 / φ(d)^4) * (1 / φ(u / d))` by induction on `u`
  have hconv_le :
      totientMinusTwo u * (u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 4 ≤
        ∑ d ∈ u.divisors,
          (((d : ℝ) ^ 2 / (Nat.totient d : ℝ) ^ 4) * (1 / (Nat.totient (u / d) : ℝ))) := by
    revert hsf
    refine nat_pos_primePow_coprime_induction
      (P := fun n => Squarefree n →
        totientMinusTwo n * (n : ℝ) ^ 2 / (Nat.totient n : ℝ) ^ 4 ≤
          ∑ d ∈ n.divisors,
            (((d : ℝ) ^ 2 / (Nat.totient d : ℝ) ^ 4) * (1 / (Nat.totient (n / d) : ℝ))))
      (fun _ => by simp [totientMinusTwo]) ?_ ?_ u hu1
    · intro p e hp he hsf_pe
      have he1 : e = 1 := (Nat.squarefree_pow_iff hp.ne_one (by omega)).mp hsf_pe |>.2
      subst he1
      rw [pow_one, hp.divisors, Finset.sum_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos,
        Nat.totient_one, Nat.totient_prime hp, Nat.cast_one, Nat.cast_sub hp.one_le, Nat.cast_one]
      unfold totientMinusTwo
      rw [hp.primeFactors, Finset.prod_singleton]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hrhs_simp :
          ((1 : ℝ) ^ 2 / (1 : ℝ) ^ 4) * (1 / ((p : ℝ) - 1)) +
              ((p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 4) * (1 / (1 : ℝ)) =
            (((p : ℝ) - 1) ^ 3 + (p : ℝ) ^ 2) / ((p : ℝ) - 1) ^ 4 := by
        have hne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hp1_pos
        field_simp
      rw [hrhs_simp]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg (le_of_lt hp1_pos) 4)
      have hdiff : (((p : ℝ) - 1) ^ 3 + (p : ℝ) ^ 2) - ((p : ℝ) - 2) * (p : ℝ) ^ 2 =
          3 * (p : ℝ) - 1 := by ring
      linarith
    · intro a b ha hb hcop iha ihb hsf_ab
      rcases (Nat.squarefree_mul_iff.mp hsf_ab).2 with ⟨hsfa, hsfb⟩
      have hfac_lhs :
          totientMinusTwo (a * b) * ((a * b : ℕ) : ℝ) ^ 2 / (Nat.totient (a * b) : ℝ) ^ 4 =
            (totientMinusTwo a * (a : ℝ) ^ 2 / (Nat.totient a : ℝ) ^ 4) *
              (totientMinusTwo b * (b : ℝ) ^ 2 / (Nat.totient b : ℝ) ^ 4) := by
        rw [totientMinusTwo_mul_of_coprime hcop, Nat.totient_mul hcop]
        push_cast
        ring
      have hfac_rhs := dirichletConv_mul_of_coprime
        (α := fun d => (d : ℝ) ^ 2 / (Nat.totient d : ℝ) ^ 4)
        (β := fun e => 1 / (Nat.totient e : ℝ))
        (fun d₁ d₂ hc => by dsimp only; rw [Nat.totient_mul hc]; push_cast; ring)
        (fun e₁ e₂ hc => by dsimp only; rw [Nat.totient_mul hc]; push_cast; ring)
        ha hb hcop
      have hnn_a : 0 ≤ totientMinusTwo a * (a : ℝ) ^ 2 / (Nat.totient a : ℝ) ^ 4 := by
        refine div_nonneg (mul_nonneg ?_ (sq_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) 4)
        unfold totientMinusTwo
        exact Finset.prod_nonneg fun p hp =>
          sub_nonneg.mpr (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le)
      have hnn_b : 0 ≤ totientMinusTwo b * (b : ℝ) ^ 2 / (Nat.totient b : ℝ) ^ 4 := by
        refine div_nonneg (mul_nonneg ?_ (sq_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) 4)
        unfold totientMinusTwo
        exact Finset.prod_nonneg fun p hp =>
          sub_nonneg.mpr (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le)
      rw [hfac_lhs, hfac_rhs]
      exact mul_le_mul (iha hsfa) (ihb hsfb) hnn_b
        (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 4))
            (one_div_nonneg.mpr (Nat.cast_nonneg _)))
  exact ⟨hnn, hlo, hhi_top, hconv_le⟩

/-- Summed upper bound `∑_{u ∈ sqfreeCoprimeFinset R W} ω₂(u) ≤ 2 * sqfreeCoprimeTotientSum W R` (`w ≥ 7`). -/
lemma sum_sqfreeCoprimeFinset_totientMinusTwo_kernel_le {w R W : ℕ}
    (hw : 7 ≤ w) (hR : 1 ≤ R)
    (hW_eq : W = ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p) :
    (∑ u ∈ sqfreeCoprimeFinset R W,
      (totientMinusTwo u * (u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 4)) ≤
    2 * sqfreeCoprimeTotientSum W (R : ℝ) := by
  let S_W := sqfreeCoprimeFinset R W
  have hpt : ∀ u ∈ S_W,
      totientMinusTwo u * (u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 4 ≤
        ∑ d ∈ u.divisors,
          (((d : ℝ) ^ 2 / (Nat.totient d : ℝ) ^ 4) * (1 / (Nat.totient (u / d) : ℝ))) :=
    fun u hu =>
      (totientMinusTwo_kernel_bounds
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
        (Finset.mem_filter.mp hu).2.1).2.2.2
  let Sig := S_W.sigma (fun u => u.divisors)
  let φ_pair : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
  have hmaps : ∀ x ∈ Sig, φ_pair x ∈ S_W ×ˢ S_W := by
    intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨huS, hd_div⟩
    rcases Finset.mem_filter.mp huS with ⟨hu_icc, hsf_u, hcp_u⟩
    rcases Finset.mem_Icc.mp hu_icc with ⟨hu1, huR⟩
    have hd_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hd_div
    have hd_pos : 1 ≤ x.2 := Nat.pos_of_mem_divisors hd_div
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd_pos, le_trans (Nat.le_of_dvd hu1 hd_dvd) huR⟩,
         hsf_u.squarefree_of_dvd hd_dvd, hcp_u.coprime_dvd_left hd_dvd⟩,
       Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu1 hd_dvd) hd_pos,
          le_trans (Nat.div_le_self _ _) huR⟩,
         hsf_u.squarefree_of_dvd (Nat.div_dvd_of_dvd hd_dvd),
         hcp_u.coprime_dvd_left (Nat.div_dvd_of_dvd hd_dvd)⟩⟩
  have hinj : ∀ x₁ ∈ Sig, ∀ x₂ ∈ Sig, φ_pair x₁ = φ_pair x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hφ
    have hd1 : x₁.2 ∣ x₁.1 := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₁).2
    have hd2 : x₂.2 ∣ x₂.1 := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₂).2
    have heq2 : x₁.2 = x₂.2 := (Prod.mk.inj hφ).1
    have heq_q : x₁.1 / x₁.2 = x₂.1 / x₂.2 := (Prod.mk.inj hφ).2
    have heq1 : x₁.1 = x₂.1 := by
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq_q, heq2]
    cases x₁; cases x₂; dsimp at heq1 heq2; subst heq1; subst heq2; rfl
  have hsig_le :
      (∑ u ∈ S_W, ∑ d ∈ u.divisors,
        (((d : ℝ) ^ 2 / (Nat.totient d : ℝ) ^ 4) * (1 / (Nat.totient (u / d) : ℝ)))) ≤
      (∑ d ∈ S_W, ((d : ℝ) ^ 2 / (Nat.totient d : ℝ) ^ 4)) *
        (∑ e ∈ S_W, (1 / (Nat.totient e : ℝ))) := by
    have hsig_eq :
        (∑ u ∈ S_W, ∑ d ∈ u.divisors,
          (((d : ℝ) ^ 2 / (Nat.totient d : ℝ) ^ 4) * (1 / (Nat.totient (u / d) : ℝ)))) =
        ∑ x ∈ Sig,
          (((x.2 : ℝ) ^ 2 / (Nat.totient x.2 : ℝ) ^ 4) * (1 / (Nat.totient (x.1 / x.2) : ℝ))) :=
      (Finset.sum_sigma S_W (fun u => u.divisors)
        (fun x : Σ _ : ℕ, ℕ =>
          ((x.2 : ℝ) ^ 2 / (Nat.totient x.2 : ℝ) ^ 4) * (1 / (Nat.totient (x.1 / x.2) : ℝ)))).symm
    have hprod_eq :
        (∑ d ∈ S_W, ((d : ℝ) ^ 2 / (Nat.totient d : ℝ) ^ 4)) *
          (∑ e ∈ S_W, (1 / (Nat.totient e : ℝ))) =
        ∑ p ∈ S_W ×ˢ S_W,
          (((p.1 : ℝ) ^ 2 / (Nat.totient p.1 : ℝ) ^ 4) * (1 / (Nat.totient p.2 : ℝ))) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
    rw [hsig_eq, hprod_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun p _ => ?_
    have hcongr :
        (∑ x ∈ Sig.filter (fun x => φ_pair x = p),
          (((x.2 : ℝ) ^ 2 / (Nat.totient x.2 : ℝ) ^ 4) * (1 / (Nat.totient (x.1 / x.2) : ℝ)))) =
        ((Sig.filter (fun x => φ_pair x = p)).card : ℝ) *
          (((p.1 : ℝ) ^ 2 / (Nat.totient p.1 : ℝ) ^ 4) * (1 / (Nat.totient p.2 : ℝ))) := by
      have h1 : ∀ x ∈ Sig.filter (fun x => φ_pair x = p),
          (((x.2 : ℝ) ^ 2 / (Nat.totient x.2 : ℝ) ^ 4) * (1 / (Nat.totient (x.1 / x.2) : ℝ))) =
            (((p.1 : ℝ) ^ 2 / (Nat.totient p.1 : ℝ) ^ 4) * (1 / (Nat.totient p.2 : ℝ))) := by
        intro x hx
        have heq := (Finset.mem_filter.mp hx).2
        have h1' : x.2 = p.1 := (Prod.mk.inj heq).1
        have h2' : x.1 / x.2 = p.2 := (Prod.mk.inj heq).2
        rw [h2', h1']
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    have hle1 : (Sig.filter (fun x => φ_pair x = p)).card ≤ 1 :=
      Finset.card_le_one.mpr fun x₁ h1 x₂ h2 =>
        hinj x₁ (Finset.mem_filter.mp h1).1 x₂ (Finset.mem_filter.mp h2).1
          ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    have hv_nn : 0 ≤ ((p.1 : ℝ) ^ 2 / (Nat.totient p.1 : ℝ) ^ 4) * (1 / (Nat.totient p.2 : ℝ)) :=
      mul_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 4))
        (one_div_nonneg.mpr (Nat.cast_nonneg _))
    calc ((Sig.filter (fun x => φ_pair x = p)).card : ℝ) * _
        ≤ 1 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hle1) hv_nn
      _ = _ := one_mul _
  have hd_sum_le2 : (∑ d ∈ S_W, ((d : ℝ) ^ 2 / (Nat.totient d : ℝ) ^ 4)) ≤ 2 := by
    have h1_mem : 1 ∈ S_W :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one, Nat.coprime_one_left W⟩
    rw [← Finset.add_sum_erase S_W _ h1_mem]
    have her_eq :
        S_W.erase 1 = (Finset.Icc 2 R).filter (fun s => Squarefree s ∧ Nat.Coprime s W) := by
      ext u
      simp only [S_W, sqfreeCoprimeFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hne1, ⟨hu1, huR⟩, hcond⟩; exact ⟨⟨by omega, huR⟩, hcond⟩
      · rintro ⟨⟨hu2, huR⟩, hcond⟩; exact ⟨by omega, ⟨by omega, huR⟩, hcond⟩
    rw [her_eq, hW_eq]
    have htail := (sum_sqfree_coprime_sieve_tail_le (R := R) hw).2
    have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (w : ℝ) := by
      have hw4 : (2 : ℝ) ^ 2 ≤ (w : ℝ) := by
        have hw7 : (7 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
        linarith
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt hw4
    have h2_div_le1 : 2 / Real.sqrt (w : ℝ) ≤ 1 :=
      (div_le_one (lt_of_lt_of_le (by norm_num) hsqrt_ge2)).mpr hsqrt_ge2
    have h1_val : (1 : ℝ) ^ 2 / (Nat.totient 1 : ℝ) ^ 4 = 1 := by simp
    linarith
  rw [← sum_sqfreeCoprimeFinset_eq_totientSum R W]
  exact le_trans (Finset.sum_le_sum hpt)
    (le_trans hsig_le
      (mul_le_mul_of_nonneg_right hd_sum_le2
        (Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))))

/-- 1D squarefree interval Möbius-totient identity
`∑_{u ∈ r.divisors, a ∣ u} μ(u) * u / φ(u) = μ(r) * a / φ(r)` for squarefree `r ≥ 1` with `a ∣ r`. -/
lemma sum_moebius_mul_div_totient_interval_dvd {a r : ℕ}
    (ha : 1 ≤ a) (hr : 1 ≤ r) (hsf : Squarefree r) (hdvd : a ∣ r) :
    (∑ u ∈ r.divisors.filter (fun u => a ∣ u),
      (((ArithmeticFunction.moebius u : ℤ) : ℝ) * (u : ℝ) / (Nat.totient u : ℝ))) =
    ((ArithmeticFunction.moebius r : ℤ) : ℝ) * (a : ℝ) / (Nat.totient r : ℝ) := by
  have hbase : ∀ {c : ℕ}, 1 ≤ c → Squarefree c →
      (∑ e ∈ c.divisors,
        (((ArithmeticFunction.moebius e : ℤ) : ℝ) * (e : ℝ) / (Nat.totient e : ℝ))) =
      ((ArithmeticFunction.moebius c : ℤ) : ℝ) / (Nat.totient c : ℝ) := by
    intro c hc1 hsf_c
    revert hsf_c
    refine nat_pos_primePow_coprime_induction
      (P := fun n => Squarefree n →
        (∑ e ∈ n.divisors,
          (((ArithmeticFunction.moebius e : ℤ) : ℝ) * (e : ℝ) / (Nat.totient e : ℝ))) =
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (Nat.totient n : ℝ))
      (fun _ => by simp) ?_ ?_ c hc1
    · intro p e hp he hsf_pe
      have he1 : e = 1 := (Nat.squarefree_pow_iff hp.ne_one (by omega)).mp hsf_pe |>.2
      subst he1
      rw [pow_one, hp.divisors, Finset.sum_pair hp.one_lt.ne, Nat.totient_one, Nat.totient_prime hp,
        ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
        Nat.cast_sub hp.one_le]
      push_cast
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hne : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    · intro n₁ n₂ hn1 hn2 hcop ih1 ih2 hsf12
      rcases (Nat.squarefree_mul_iff.mp hsf12).2 with ⟨hsf1, hsf2⟩
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        Nat.totient_mul hcop, Int.cast_mul, Nat.cast_mul, ← div_mul_div_comm,
        ← ih1 hsf1, ← ih2 hsf2]
      have hconv := dirichletConv_mul_of_coprime
        (α := fun e => ((ArithmeticFunction.moebius e : ℤ) : ℝ) * (e : ℝ) / (Nat.totient e : ℝ))
        (β := fun _ => (1 : ℝ))
        (fun e₁ e₂ hc => by
          dsimp only
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
            Nat.totient_mul hc]
          push_cast; ring)
        (fun _ _ _ => by ring)
        hn1 hn2 hcop
      simpa [mul_one] using hconv
  let c := r / a
  have hac : a * c = r := Nat.mul_div_cancel' hdvd
  have hc_pos : 1 ≤ c := Nat.div_pos (Nat.le_of_dvd hr hdvd) ha
  rcases Nat.squarefree_mul_iff.mp (hac.symm ▸ hsf) with ⟨hcop_ac, _, hsf_c⟩
  have hbij :
      (∑ u ∈ r.divisors.filter (fun u => a ∣ u),
        (((ArithmeticFunction.moebius u : ℤ) : ℝ) * (u : ℝ) / (Nat.totient u : ℝ))) =
      (((ArithmeticFunction.moebius a : ℤ) : ℝ) * (a : ℝ) / (Nat.totient a : ℝ)) *
        (∑ e ∈ c.divisors,
          (((ArithmeticFunction.moebius e : ℤ) : ℝ) * (e : ℝ) / (Nat.totient e : ℝ))) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun e _ => a * e) ?_ ?_ ?_ ?_
    · intro e he
      dsimp only
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩, dvd_mul_right a e⟩
      rw [← hac]
      exact mul_dvd_mul_left a (Nat.dvd_of_mem_divisors he)
    · intro e₁ _ e₂ _ h
      dsimp only at h
      exact Nat.eq_of_mul_eq_mul_left ha h
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_div, hau⟩
      let e := u / a
      have hae : a * e = u := Nat.mul_div_cancel' hau
      have he_dvd_c : e ∣ c := by
        rcases Nat.dvd_of_mem_divisors hu_div with ⟨m, hm⟩
        refine ⟨m, Nat.eq_of_mul_eq_mul_left ha ?_⟩
        calc a * c = r := hac
          _ = u * m := hm
          _ = a * (e * m) := by rw [← hae]; ring
      exact ⟨e, Nat.mem_divisors.mpr ⟨he_dvd_c, by omega⟩, hae⟩
    · intro e he
      dsimp only
      have hcop_e : Nat.Coprime a e := hcop_ac.coprime_dvd_right (Nat.dvd_of_mem_divisors he)
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_e,
        Nat.totient_mul hcop_e]
      push_cast
      ring
  rw [hbij, hbase hc_pos hsf_c]
  conv_rhs => rw [← hac]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ac,
    Nat.totient_mul hcop_ac]
  push_cast
  ring

/-- **Exact Multidimensional `S₂` Coordinate Möbius-Totient Inversion of `maynardSimplexLambda`**:
For every coordinate `m₀ : Fin k` and positive tuple `A : Fin k → ℕ` (`∀ i, 1 ≤ A i`) with `A m₀ = 1`,
`∑_{d ∈ 𝒟_k(R, W), d m₀ = 1, ∀ i, A i ∣ d i} λ_d / (∏_i φ(d_i)) =
  (∏_i A_i) · ∑_{r ∈ 𝒟_k(R, W), ∀ i, A i ∣ r i} (∏_{i ≠ m₀} μ(r_i) / φ(r_i)^2) · (y_r / φ(r_{m₀}))`. -/
theorem maynardSimplexLambda_s2_coord_inversion {k L R W : ℕ}
    (m₀ : Fin k) (x : Fin (L + 1) → ℝ) (g : Fin L → ℝ)
    {A : Fin k → ℕ} (hA_pos : ∀ i : Fin k, 1 ≤ A i) (hA_m0 : A m₀ = 1) :
    (∑ d ∈ (maynardSupportSet k R W).filter (fun d => d m₀ = 1 ∧ ∀ i : Fin k, A i ∣ d i),
      maynardSimplexLambda k L R W x g d / (∏ i : Fin k, (Nat.totient (d i) : ℝ))) =
    (∏ i : Fin k, (A i : ℝ)) *
      (∑ r ∈ (maynardSupportSet k R W).filter (fun r => ∀ i : Fin k, A i ∣ r i),
        (∏ i ∈ Finset.univ.erase m₀,
          (((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / (Nat.totient (r i) : ℝ) ^ 2)) *
        (maynardDiscreteSimplexY k L R W x g r / (Nat.totient (r m₀) : ℝ))) := by
  let D_filt := (maynardSupportSet k R W).filter (fun d => d m₀ = 1 ∧ ∀ i : Fin k, A i ∣ d i)
  have hpt : ∀ d ∈ D_filt,
      maynardSimplexLambda k L R W x g d / (∏ i : Fin k, (Nat.totient (d i) : ℝ)) =
        ∑ r ∈ maynardSupportSet k R W,
          if ∀ i : Fin k, d i ∣ r i then
            (∏ i : Fin k, (((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) * (d i : ℝ) /
              (Nat.totient (d i) : ℝ))) *
              (maynardDiscreteSimplexY k L R W x g r / (∏ i : Fin k, (Nat.totient (r i) : ℝ)))
          else 0 := by
    intro d hd
    have hd_mem : d ∈ maynardSupportSet k R W := (Finset.mem_filter.mp hd).1
    unfold maynardSimplexLambda
    rw [if_pos hd_mem, Finset.prod_div_distrib, mul_div_right_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hdr : ∀ i : Fin k, d i ∣ r i
    · rw [if_pos hdr, if_pos hdr]
    · rw [if_neg hdr, if_neg hdr, mul_zero]
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r hr => ?_
  rcases maynardSupportSet_coords hr with ⟨hr_bds, _, hr_sf, _, _⟩
  by_cases hAr : ∀ i : Fin k, A i ∣ r i
  · rw [if_pos hAr]
    let box := Fintype.piFinset (fun i : Fin k =>
      if i = m₀ then ({1} : Finset ℕ) else (r i).divisors.filter (fun u => A i ∣ u))
    have hset_eq : D_filt.filter (fun d => ∀ i : Fin k, d i ∣ r i) = box := by
      ext d
      simp only [D_filt, box, Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨_, hdm0, hAd⟩, hdr⟩ i
        by_cases hi : i = m₀
        · rw [if_pos hi, hi, Finset.mem_singleton]
          exact hdm0
        · rw [if_neg hi]
          exact Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨hdr i, Nat.ne_of_gt (hr_bds i).1⟩, hAd i⟩
      · intro hbox
        have hdm0 : d m₀ = 1 := by
          have hm := hbox m₀
          rw [if_pos rfl, Finset.mem_singleton] at hm
          exact hm
        have hd_pos_dvd : ∀ i : Fin k, 1 ≤ d i ∧ d i ∣ r i := by
          intro i
          have hi_m := hbox i
          by_cases hi : i = m₀
          · rw [hi, hdm0]
            exact ⟨le_rfl, one_dvd _⟩
          · rw [if_neg hi] at hi_m
            have hdiv := (Finset.mem_filter.mp hi_m).1
            exact ⟨Nat.pos_of_mem_divisors hdiv, Nat.dvd_of_mem_divisors hdiv⟩
        have hAd : ∀ i : Fin k, A i ∣ d i := by
          intro i
          have hi_m := hbox i
          by_cases hi : i = m₀
          · rw [hi, hA_m0, hdm0]
          · rw [if_neg hi] at hi_m
            exact (Finset.mem_filter.mp hi_m).2
        exact ⟨⟨maynardSupportSet_of_dvd hr hd_pos_dvd, hdm0, hAd⟩, fun i => (hd_pos_dvd i).2⟩
    rw [← Finset.sum_filter, hset_eq, ← Finset.sum_mul]
    have hpi :
        (∑ d ∈ box,
          (∏ i : Fin k, (((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) * (d i : ℝ) /
            (Nat.totient (d i) : ℝ)))) =
        ∏ i : Fin k,
          (∑ u ∈ (if i = m₀ then ({1} : Finset ℕ) else (r i).divisors.filter (fun u => A i ∣ u)),
            (((ArithmeticFunction.moebius u : ℤ) : ℝ) * (u : ℝ) / (Nat.totient u : ℝ))) :=
      (Finset.prod_univ_sum
        (fun i : Fin k => if i = m₀ then ({1} : Finset ℕ) else (r i).divisors.filter (fun u => A i ∣ u))
        (fun (_ : Fin k) (u : ℕ) =>
          (((ArithmeticFunction.moebius u : ℤ) : ℝ) * (u : ℝ) / (Nat.totient u : ℝ)))).symm
    rw [hpi]
    have h1d : ∀ i : Fin k,
        (∑ u ∈ (if i = m₀ then ({1} : Finset ℕ) else (r i).divisors.filter (fun u => A i ∣ u)),
          (((ArithmeticFunction.moebius u : ℤ) : ℝ) * (u : ℝ) / (Nat.totient u : ℝ))) =
        if i = m₀ then 1
        else ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) * (A i : ℝ) / (Nat.totient (r i) : ℝ) := by
      intro i
      by_cases hi : i = m₀
      · rw [if_pos hi, if_pos hi, Finset.sum_singleton]
        simp
      · rw [if_neg hi, if_neg hi]
        exact sum_moebius_mul_div_totient_interval_dvd (hA_pos i) (hr_bds i).1 (hr_sf i) (hAr i)
    simp_rw [h1d]
    rw [← Finset.mul_prod_erase Finset.univ
        (fun i : Fin k => if i = m₀ then (1 : ℝ)
          else ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) * (A i : ℝ) / (Nat.totient (r i) : ℝ))
        (Finset.mem_univ m₀),
      ← Finset.mul_prod_erase Finset.univ (fun i : Fin k => (Nat.totient (r i) : ℝ))
        (Finset.mem_univ m₀),
      ← Finset.mul_prod_erase Finset.univ (fun i : Fin k => (A i : ℝ))
        (Finset.mem_univ m₀)]
    rw [if_pos rfl, one_mul, hA_m0, Nat.cast_one, one_mul]
    have herase_prod :
        (∏ i ∈ Finset.univ.erase m₀,
          (if i = m₀ then (1 : ℝ)
            else ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) * (A i : ℝ) / (Nat.totient (r i) : ℝ))) =
        (∏ i ∈ Finset.univ.erase m₀, (A i : ℝ)) *
          (∏ i ∈ Finset.univ.erase m₀,
            (((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / (Nat.totient (r i) : ℝ))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [if_neg (Finset.mem_erase.mp hi).1]
      ring
    rw [herase_prod]
    have hsq_erase :
        (∏ i ∈ Finset.univ.erase m₀,
          (((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / (Nat.totient (r i) : ℝ) ^ 2)) =
        (∏ i ∈ Finset.univ.erase m₀,
          (((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / (Nat.totient (r i) : ℝ))) /
        (∏ i ∈ Finset.univ.erase m₀, (Nat.totient (r i) : ℝ)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [div_div, sq]
    rw [hsq_erase]
    ring
  · rw [if_neg hAr]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hAd : ∀ i : Fin k, A i ∣ d i := (Finset.mem_filter.mp hd).2.2
    rw [if_neg (fun hdr => hAr fun i => dvd_trans (hAd i) (hdr i))]

/-- Ambient `(u, s)` product space for `S₂` diagonalization at coordinate `m₀ : Fin k`
(`u m₀ = 1` and `s p = 1` whenever `p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀`). -/
def s2AmbientSet (k R W : ℕ) (m₀ : Fin k) : Finset ((Fin k → ℕ) × (Fin k × Fin k → ℕ)) :=
  Fintype.piFinset (fun i : Fin k => if i = m₀ then ({1} : Finset ℕ) else sqfreeCoprimeFinset R W) ×ˢ
    Fintype.piFinset (fun p : Fin k × Fin k =>
      if p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀ then ({1} : Finset ℕ) else sqfreeCoprimeFinset R W)

/-- Pairwise-coprime `(u, s)` configuration space for `S₂` diagonalization at coordinate `m₀`. -/
def s2ConfigSet (k R W : ℕ) (m₀ : Fin k) : Finset ((Fin k → ℕ) × (Fin k × Fin k → ℕ)) :=
  (s2AmbientSet k R W m₀).filter (fun c =>
    (∀ i j : Fin k, i ≠ j → Nat.Coprime (c.1 i) (c.1 j)) ∧
    (∀ (i : Fin k) (p : Fin k × Fin k), Nat.Coprime (c.1 i) (c.2 p)) ∧
    (∀ p₁ p₂ : Fin k × Fin k, p₁ ≠ p₂ → Nat.Coprime (c.2 p₁) (c.2 p₂)))

/-- Marginal `S₂` linear factor `Z^{(m₀)}(A)` emerging from `maynardSimplexLambda_s2_coord_inversion`. -/
def s2MarginalZ (k L R W : ℕ) (m₀ : Fin k) (x : Fin (L + 1) → ℝ) (g : Fin L → ℝ)
    (A : Fin k → ℕ) : ℝ :=
  (∏ i : Fin k, (A i : ℝ)) *
    (∑ r ∈ (maynardSupportSet k R W).filter (fun r => ∀ i : Fin k, A i ∣ r i),
      (∏ i ∈ Finset.univ.erase m₀,
        (((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / (Nat.totient (r i) : ℝ) ^ 2)) *
      (maynardDiscreteSimplexY k L R W x g r / (Nat.totient (r m₀) : ℝ)))

/-- **Exact Closed-Form Multidimensional Diagonalization of `maynardS2CoordQuadraticForm`**:
For every `k, L, R, W : ℕ`, `m₀ : Fin k`, `x : Fin (L + 1) → ℝ`, and `g : Fin L → ℝ`,
`maynardS2CoordQuadraticForm k R W m₀ (maynardSimplexLambda k L R W x g)` equals
`∑_{c ∈ s2ConfigSet k R W m₀} (∏_i totientMinusTwo (c.1 i)) · (∏_p μ(c.2 p)) · Z^{(m₀)}(A₁(c)) · Z^{(m₀)}(A₂(c))`. -/
theorem maynardS2CoordQuadraticForm_diagonalization (k L R W : ℕ) (m₀ : Fin k)
    (x : Fin (L + 1) → ℝ) (g : Fin L → ℝ) :
    maynardS2CoordQuadraticForm k R W m₀ (maynardSimplexLambda k L R W x g) =
      ∑ c ∈ s2ConfigSet k R W m₀,
        (∏ i : Fin k, totientMinusTwo (c.1 i)) *
        (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)) *
        s2MarginalZ k L R W m₀ x g (s1LeftTuple c) *
        s2MarginalZ k L R W m₀ x g (s1RightTuple c) := by
  let D₁ := (maynardSupportSet k R W).filter (fun d => d m₀ = 1)
  let lam := maynardSimplexLambda k L R W x g
  have hterm_exp : ∀ d₁ ∈ D₁, ∀ d₂ ∈ D₁,
      (if ∀ i j : Fin k, i ≠ j →
          Nat.Coprime (Nat.lcm (d₁ i) (d₂ i)) (Nat.lcm (d₁ j) (d₂ j)) then
        lam d₁ * lam d₂ / (∏ i : Fin k, (Nat.totient (Nat.lcm (d₁ i) (d₂ i)) : ℝ))
      else 0) =
      ∑ c ∈ s2ConfigSet k R W m₀,
        if (∀ i : Fin k, s1LeftTuple c i ∣ d₁ i) ∧ (∀ j : Fin k, s1RightTuple c j ∣ d₂ j) then
          (∏ i : Fin k, totientMinusTwo (c.1 i)) *
            (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)) *
            (lam d₁ / (∏ i : Fin k, (Nat.totient (d₁ i) : ℝ))) *
            (lam d₂ / (∏ j : Fin k, (Nat.totient (d₂ j) : ℝ)))
        else 0 := by
    intro d₁ hd₁D d₂ hd₂D
    rcases Finset.mem_filter.mp hd₁D with ⟨hd₁, hd₁_m0⟩
    rcases Finset.mem_filter.mp hd₂D with ⟨hd₂, hd₂_m0⟩
    rcases maynardSupportSet_coords hd₁ with ⟨hb1, _, hsf1, hcpW1, hpair1⟩
    rcases maynardSupportSet_coords hd₂ with ⟨hb2, _, hsf2, hcpW2, hpair2⟩
    -- Expand `1 / ∏ φ(lcm(d₁ i, d₂ i))` via `totient_gcd_mul_totient_lcm` and `sum_divisors_totientMinusTwo`
    have hlcm_tot_inv :
        1 / (∏ i : Fin k, (Nat.totient (Nat.lcm (d₁ i) (d₂ i)) : ℝ)) =
          (1 / ((∏ i : Fin k, (Nat.totient (d₁ i) : ℝ)) * (∏ j : Fin k, (Nat.totient (d₂ j) : ℝ)))) *
            (∑ u ∈ Fintype.piFinset (fun i : Fin k => (Nat.gcd (d₁ i) (d₂ i)).divisors),
              (∏ i : Fin k, totientMinusTwo (u i))) := by
      have hgcd_prod :
          (∏ i : Fin k, (Nat.totient (Nat.gcd (d₁ i) (d₂ i)) : ℝ)) *
            (∏ i : Fin k, (Nat.totient (Nat.lcm (d₁ i) (d₂ i)) : ℝ)) =
          (∏ i : Fin k, (Nat.totient (d₁ i) : ℝ)) * (∏ j : Fin k, (Nat.totient (d₂ j) : ℝ)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        exact_mod_cast totient_gcd_mul_totient_lcm (hb1 i).1 (hb2 i).1
      have htot2_sum :
          (∏ i : Fin k, (Nat.totient (Nat.gcd (d₁ i) (d₂ i)) : ℝ)) =
            ∑ u ∈ Fintype.piFinset (fun i : Fin k => (Nat.gcd (d₁ i) (d₂ i)).divisors),
              (∏ i : Fin k, totientMinusTwo (u i)) := by
        have hpt_i : ∀ i : Fin k,
            (Nat.totient (Nat.gcd (d₁ i) (d₂ i)) : ℝ) =
              ∑ u ∈ (Nat.gcd (d₁ i) (d₂ i)).divisors, totientMinusTwo u := fun i =>
          (sum_divisors_totientMinusTwo
            (Nat.gcd_pos_of_pos_left _ (hb1 i).1)
            ((hsf1 i).squarefree_of_dvd (Nat.gcd_dvd_left _ _))).symm
        simp_rw [hpt_i]
        exact Finset.prod_univ_sum
          (fun i : Fin k => (Nat.gcd (d₁ i) (d₂ i)).divisors)
          (fun (_ : Fin k) (u : ℕ) => totientMinusTwo u)
      have hd1_ne : (∏ i : Fin k, (Nat.totient (d₁ i) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ =>
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr (hb1 i).1))
      have hd2_ne : (∏ j : Fin k, (Nat.totient (d₂ j) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ =>
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr (hb2 j).1))
      have hlcm_ne : (∏ i : Fin k, (Nat.totient (Nat.lcm (d₁ i) (d₂ i)) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ =>
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr (Nat.lcm_pos (hb1 i).1 (hb2 i).1)))
      have hgcd_ne : (∏ i : Fin k, (Nat.totient (Nat.gcd (d₁ i) (d₂ i)) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ =>
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left _ (hb1 i).1)))
      rw [← htot2_sum, ← hgcd_prod]
      field_simp
    -- Cross-coprimality indicator (note `p.1 = m₀ ∨ p.2 = m₀ ⟹ Coprime (d₁ p.1) (d₂ p.2)` automatically!)
    let pairBox := Fintype.piFinset (fun p : Fin k × Fin k =>
      if p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀ then ({1} : Finset ℕ)
      else (Nat.gcd (d₁ p.1) (d₂ p.2)).divisors)
    have hcop_ind :
        (if ∀ i j : Fin k, i ≠ j →
            Nat.Coprime (Nat.lcm (d₁ i) (d₂ i)) (Nat.lcm (d₁ j) (d₂ j)) then (1 : ℝ) else 0) =
        ∑ s ∈ pairBox, (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) := by
      have hiff := lcm_pairwise_coprime_iff_offDiag hd₁ hd₂
      have hlhs :
          (if ∀ i j : Fin k, i ≠ j →
              Nat.Coprime (Nat.lcm (d₁ i) (d₂ i)) (Nat.lcm (d₁ j) (d₂ j)) then (1 : ℝ) else 0) =
          ∏ p : Fin k × Fin k,
            (if p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀ then (1 : ℝ)
             else if Nat.Coprime (d₁ p.1) (d₂ p.2) then 1 else 0) := by
        by_cases hall : ∀ p : Fin k × Fin k, p.1 ≠ p.2 → Nat.Coprime (d₁ p.1) (d₂ p.2)
        · rw [if_pos (hiff.mpr hall)]
          symm
          refine Finset.prod_eq_one fun p _ => ?_
          by_cases hp : p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀
          · rw [if_pos hp]
          · rw [if_neg hp, if_pos (hall p (fun h => hp (Or.inl h)))]
        · rw [if_neg (fun h => hall (hiff.mp h))]
          push_neg at hall
          obtain ⟨p₀, hp₀_ne, hp₀_nc⟩ := hall
          have hp₀_not : ¬ (p₀.1 = p₀.2 ∨ p₀.1 = m₀ ∨ p₀.2 = m₀) := by
            rintro (h12 | h1m | h2m)
            · exact hp₀_ne h12
            · rw [h1m, hd₁_m0] at hp₀_nc
              exact hp₀_nc (Nat.coprime_one_left _)
            · rw [h2m, hd₂_m0] at hp₀_nc
              exact hp₀_nc (Nat.coprime_one_right _)
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
          rw [if_neg hp₀_not, if_neg hp₀_nc]
      rw [hlhs]
      have hpt_p : ∀ p : Fin k × Fin k,
          (if p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀ then (1 : ℝ)
           else if Nat.Coprime (d₁ p.1) (d₂ p.2) then 1 else 0) =
          ∑ u ∈ (if p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀ then ({1} : Finset ℕ)
            else (Nat.gcd (d₁ p.1) (d₂ p.2)).divisors),
            ((ArithmeticFunction.moebius u : ℤ) : ℝ) := by
        intro p
        by_cases hp : p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀
        · rw [if_pos hp, if_pos hp, Finset.sum_singleton]; simp
        · rw [if_neg hp, if_neg hp]
          exact (sum_divisors_moebius_eq_ite (Nat.gcd_pos_of_pos_left _ (hb1 p.1).1)).symm
      simp_rw [hpt_p]
      exact Finset.prod_univ_sum
        (fun p : Fin k × Fin k =>
          if p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀ then ({1} : Finset ℕ)
          else (Nat.gcd (d₁ p.1) (d₂ p.2)).divisors)
        (fun (_ : Fin k × Fin k) (u : ℕ) => ((ArithmeticFunction.moebius u : ℤ) : ℝ))
    let uBox := Fintype.piFinset (fun i : Fin k => (Nat.gcd (d₁ i) (d₂ i)).divisors)
    have hset_eq :
        uBox ×ˢ pairBox =
          (s2ConfigSet k R W m₀).filter (fun c =>
            (∀ i : Fin k, s1LeftTuple c i ∣ d₁ i) ∧
            (∀ j : Fin k, s1RightTuple c j ∣ d₂ j)) := by
      ext c
      simp only [uBox, pairBox, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_filter]
      constructor
      · rintro ⟨hu, hs⟩
        have hu_d1 : ∀ i : Fin k, c.1 i ∣ d₁ i := fun i =>
          dvd_trans (Nat.dvd_of_mem_divisors (hu i)) (Nat.gcd_dvd_left _ _)
        have hu_d2 : ∀ i : Fin k, c.1 i ∣ d₂ i := fun i =>
          dvd_trans (Nat.dvd_of_mem_divisors (hu i)) (Nat.gcd_dvd_right _ _)
        have hs_d1 : ∀ p : Fin k × Fin k, c.2 p ∣ d₁ p.1 := fun p => by
          have hsp := hs p
          by_cases hp : p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀
          · rw [if_pos hp, Finset.mem_singleton] at hsp
            rw [hsp]; exact one_dvd _
          · rw [if_neg hp] at hsp
            exact dvd_trans (Nat.dvd_of_mem_divisors hsp) (Nat.gcd_dvd_left _ _)
        have hs_d2 : ∀ p : Fin k × Fin k, c.2 p ∣ d₂ p.2 := fun p => by
          have hsp := hs p
          by_cases hp : p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀
          · rw [if_pos hp, Finset.mem_singleton] at hsp
            rw [hsp]; exact one_dvd _
          · rw [if_neg hp] at hsp
            exact dvd_trans (Nat.dvd_of_mem_divisors hsp) (Nat.gcd_dvd_right _ _)
        have hc_amb : c ∈ s2AmbientSet k R W m₀ := by
          refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,
            Fintype.mem_piFinset.mpr fun p => ?_⟩
          · by_cases hi : i = m₀
            · rw [if_pos hi, Finset.mem_singleton]
              have hd_one : c.1 m₀ ∣ 1 := hd₁_m0 ▸ hu_d1 m₀
              rw [hi]; exact Nat.eq_one_of_dvd_one hd_one
            · rw [if_neg hi]
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (hu i),
                  le_trans (Nat.le_of_dvd (hb1 i).1 (hu_d1 i)) (hb1 i).2⟩,
                 (hsf1 i).squarefree_of_dvd (hu_d1 i),
                 (hcpW1 i).coprime_dvd_left (hu_d1 i)⟩
          · have hsp := hs p
            by_cases hp : p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀
            · rw [if_pos hp] at hsp ⊢; exact hsp
            · rw [if_neg hp] at hsp ⊢
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hsp,
                  le_trans (Nat.le_of_dvd (hb1 p.1).1 (hs_d1 p)) (hb1 p.1).2⟩,
                 (hsf1 p.1).squarefree_of_dvd (hs_d1 p),
                 (hcpW1 p.1).coprime_dvd_left (hs_d1 p)⟩
        have hcp_uu : ∀ i j : Fin k, i ≠ j → Nat.Coprime (c.1 i) (c.1 j) := fun i j hij =>
          ((hpair1 i j hij).coprime_dvd_left (hu_d1 i)).coprime_dvd_right (hu_d1 j)
        have hcp_us : ∀ (i : Fin k) (p : Fin k × Fin k), Nat.Coprime (c.1 i) (c.2 p) := by
          intro i p
          by_cases hp_triv : p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀
          · have hsp := hs p
            rw [if_pos hp_triv, Finset.mem_singleton] at hsp
            rw [hsp]; exact Nat.coprime_one_right _
          · by_cases hip : i = p.1
            · rw [hip]
              exact ((hpair2 p.1 p.2 (fun h => hp_triv (Or.inl h))).coprime_dvd_left
                (hu_d2 p.1)).coprime_dvd_right (hs_d2 p)
            · exact ((hpair1 i p.1 hip).coprime_dvd_left (hu_d1 i)).coprime_dvd_right (hs_d1 p)
        have hcp_ss : ∀ p₁ p₂ : Fin k × Fin k, p₁ ≠ p₂ → Nat.Coprime (c.2 p₁) (c.2 p₂) := by
          intro p₁ p₂ hne
          by_cases ht1 : p₁.1 = p₁.2 ∨ p₁.1 = m₀ ∨ p₁.2 = m₀
          · have h1 := hs p₁
            rw [if_pos ht1, Finset.mem_singleton] at h1
            rw [h1]; exact Nat.coprime_one_left _
          · by_cases ht2 : p₂.1 = p₂.2 ∨ p₂.1 = m₀ ∨ p₂.2 = m₀
            · have h2 := hs p₂
              rw [if_pos ht2, Finset.mem_singleton] at h2
              rw [h2]; exact Nat.coprime_one_right _
            · by_cases hfst : p₁.1 = p₂.1
              · have hsnd : p₁.2 ≠ p₂.2 := fun hs2 => hne (Prod.ext hfst hs2)
                exact ((hpair2 p₁.2 p₂.2 hsnd).coprime_dvd_left (hs_d2 p₁)).coprime_dvd_right (hs_d2 p₂)
              · exact ((hpair1 p₁.1 p₂.1 hfst).coprime_dvd_left (hs_d1 p₁)).coprime_dvd_right (hs_d1 p₂)
        have hleft_dvd : ∀ i : Fin k, s1LeftTuple c i ∣ d₁ i := by
          intro i
          unfold s1LeftTuple
          refine (Nat.Coprime.prod_right fun j _ => hcp_us i (i, j)).mul_dvd_of_dvd_of_dvd (hu_d1 i) ?_
          exact ((pairwise_coprime_prod_properties Finset.univ (fun j => c.2 (i, j))
            (fun j₁ _ j₂ _ hj => hcp_ss (i, j₁) (i, j₂) (fun h => hj (Prod.mk.inj h).2))).1
            (d₁ i)).mpr (fun j _ => hs_d1 (i, j))
        have hright_dvd : ∀ j : Fin k, s1RightTuple c j ∣ d₂ j := by
          intro j
          unfold s1RightTuple
          refine (Nat.Coprime.prod_right fun i _ => hcp_us j (i, j)).mul_dvd_of_dvd_of_dvd (hu_d2 j) ?_
          exact ((pairwise_coprime_prod_properties Finset.univ (fun i => c.2 (i, j))
            (fun i₁ _ i₂ _ hi => hcp_ss (i₁, j) (i₂, j) (fun h => hi (Prod.mk.inj h).1))).1
            (d₂ j)).mpr (fun i _ => hs_d2 (i, j))
        exact ⟨Finset.mem_filter.mpr ⟨hc_amb, hcp_uu, hcp_us, hcp_ss⟩, hleft_dvd, hright_dvd⟩
      · rintro ⟨hc_cfg, hleft_dvd, hright_dvd⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hc_cfg).1 with ⟨_, hc_s_amb⟩
        refine ⟨fun i => ?_, fun p => ?_⟩
        · exact Nat.mem_divisors.mpr
            ⟨Nat.dvd_gcd (dvd_trans (dvd_mul_right _ _) (hleft_dvd i))
              (dvd_trans (dvd_mul_right _ _) (hright_dvd i)),
             Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (hb1 i).1)⟩
        · by_cases hp : p.1 = p.2 ∨ p.1 = m₀ ∨ p.2 = m₀
          · have hsp := Fintype.mem_piFinset.mp hc_s_amb p
            rw [if_pos hp] at hsp ⊢; exact hsp
          · rw [if_neg hp]
            have hs1 : c.2 p ∣ d₁ p.1 :=
              dvd_trans (dvd_trans
                (Finset.dvd_prod_of_mem (fun j => c.2 (p.1, j)) (Finset.mem_univ p.2))
                (dvd_mul_left _ (c.1 p.1))) (hleft_dvd p.1)
            have hs2 : c.2 p ∣ d₂ p.2 :=
              dvd_trans (dvd_trans
                (Finset.dvd_prod_of_mem (fun i => c.2 (i, p.2)) (Finset.mem_univ p.1))
                (dvd_mul_left _ (c.1 p.2))) (hright_dvd p.2)
            exact Nat.mem_divisors.mpr
              ⟨Nat.dvd_gcd hs1 hs2, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (hb1 p.1).1)⟩
    have hrew_if :
        (if ∀ i j : Fin k, i ≠ j →
            Nat.Coprime (Nat.lcm (d₁ i) (d₂ i)) (Nat.lcm (d₁ j) (d₂ j)) then
          lam d₁ * lam d₂ / (∏ i : Fin k, (Nat.totient (Nat.lcm (d₁ i) (d₂ i)) : ℝ))
        else 0) =
        (if ∀ i j : Fin k, i ≠ j →
            Nat.Coprime (Nat.lcm (d₁ i) (d₂ i)) (Nat.lcm (d₁ j) (d₂ j)) then (1 : ℝ) else 0) *
          (lam d₁ * lam d₂ * (1 / (∏ i : Fin k, (Nat.totient (Nat.lcm (d₁ i) (d₂ i)) : ℝ)))) := by
      split_ifs <;> ring
    rw [hrew_if, hcop_ind, hlcm_tot_inv]
    have hprod_sums :
        (∑ s ∈ pairBox, (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ))) *
          (lam d₁ * lam d₂ *
            ((1 / ((∏ i : Fin k, (Nat.totient (d₁ i) : ℝ)) * (∏ j : Fin k, (Nat.totient (d₂ j) : ℝ)))) *
              (∑ u ∈ uBox, (∏ i : Fin k, totientMinusTwo (u i))))) =
        ∑ c ∈ uBox ×ˢ pairBox,
          ((∏ i : Fin k, totientMinusTwo (c.1 i)) *
            (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)) *
            (lam d₁ / (∏ i : Fin k, (Nat.totient (d₁ i) : ℝ))) *
            (lam d₂ / (∏ j : Fin k, (Nat.totient (d₂ j) : ℝ)))) := by
      have hcomm_mul :
          (∑ s ∈ pairBox, (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ))) *
            (lam d₁ * lam d₂ *
              ((1 / ((∏ i : Fin k, (Nat.totient (d₁ i) : ℝ)) * (∏ j : Fin k, (Nat.totient (d₂ j) : ℝ)))) *
                (∑ u ∈ uBox, (∏ i : Fin k, totientMinusTwo (u i))))) =
          ((∑ u ∈ uBox, (∏ i : Fin k, totientMinusTwo (u i))) *
            (∑ s ∈ pairBox, (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)))) *
            ((lam d₁ / (∏ i : Fin k, (Nat.totient (d₁ i) : ℝ))) *
              (lam d₂ / (∏ j : Fin k, (Nat.totient (d₂ j) : ℝ)))) := by
        ring
      rw [hcomm_mul, Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hprod_sums, hset_eq, Finset.sum_filter]
  -- Swap `(d₁, d₂) ∈ D₁ × D₁` inside `c ∈ s2ConfigSet k R W m₀` and apply `maynardSimplexLambda_s2_coord_inversion`
  unfold maynardS2CoordQuadraticForm
  change (∑ d₁ ∈ D₁, ∑ d₂ ∈ D₁, _) = _
  rw [Finset.sum_congr rfl (fun d₁ hd₁ => Finset.sum_congr rfl (fun d₂ hd₂ => hterm_exp d₁ hd₁ d₂ hd₂))]
  have hswap1 :
      (∑ d₁ ∈ D₁, ∑ d₂ ∈ D₁, ∑ c ∈ s2ConfigSet k R W m₀,
        if (∀ i : Fin k, s1LeftTuple c i ∣ d₁ i) ∧ (∀ j : Fin k, s1RightTuple c j ∣ d₂ j) then
          (∏ i : Fin k, totientMinusTwo (c.1 i)) *
            (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)) *
            (lam d₁ / (∏ i : Fin k, (Nat.totient (d₁ i) : ℝ))) *
            (lam d₂ / (∏ j : Fin k, (Nat.totient (d₂ j) : ℝ)))
        else 0) =
      ∑ c ∈ s2ConfigSet k R W m₀,
        ((∏ i : Fin k, totientMinusTwo (c.1 i)) *
          (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ))) *
        (∑ d₁ ∈ D₁.filter (fun d₁ => ∀ i : Fin k, s1LeftTuple c i ∣ d₁ i),
          lam d₁ / (∏ i : Fin k, (Nat.totient (d₁ i) : ℝ))) *
        (∑ d₂ ∈ D₁.filter (fun d₂ => ∀ j : Fin k, s1RightTuple c j ∣ d₂ j),
          lam d₂ / (∏ j : Fin k, (Nat.totient (d₂ j) : ℝ))) := by
    have h1 : ∀ d₁ ∈ D₁,
        (∑ d₂ ∈ D₁, ∑ c ∈ s2ConfigSet k R W m₀,
          if (∀ i : Fin k, s1LeftTuple c i ∣ d₁ i) ∧ (∀ j : Fin k, s1RightTuple c j ∣ d₂ j) then
            (∏ i : Fin k, totientMinusTwo (c.1 i)) *
              (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)) *
              (lam d₁ / (∏ i : Fin k, (Nat.totient (d₁ i) : ℝ))) *
              (lam d₂ / (∏ j : Fin k, (Nat.totient (d₂ j) : ℝ)))
          else 0) =
        ∑ c ∈ s2ConfigSet k R W m₀, ∑ d₂ ∈ D₁,
          if (∀ i : Fin k, s1LeftTuple c i ∣ d₁ i) ∧ (∀ j : Fin k, s1RightTuple c j ∣ d₂ j) then
            (∏ i : Fin k, totientMinusTwo (c.1 i)) *
              (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)) *
              (lam d₁ / (∏ i : Fin k, (Nat.totient (d₁ i) : ℝ))) *
              (lam d₂ / (∏ j : Fin k, (Nat.totient (d₂ j) : ℝ)))
          else 0 := fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_filter (s := D₁), Finset.sum_filter (s := D₁), mul_assoc, Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    by_cases hL : ∀ i : Fin k, s1LeftTuple c i ∣ d₁ i
    · by_cases hR' : ∀ j : Fin k, s1RightTuple c j ∣ d₂ j
      · rw [if_pos ⟨hL, hR'⟩, if_pos hL, if_pos hR']; ring
      · rw [if_neg (fun h => hR' h.2), if_pos hL, if_neg hR', mul_zero, mul_zero]
    · rw [if_neg (fun h => hL h.1), if_neg hL, zero_mul, mul_zero]
  rw [hswap1]
  refine Finset.sum_congr rfl fun c hc => ?_
  rcases Finset.mem_product.mp (Finset.mem_filter.mp hc).1 with ⟨hc_u, hc_s⟩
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
    unfold s1LeftTuple
    rw [hu_m0, one_mul]
    refine Finset.prod_eq_one fun j _ => ?_
    have hj := Fintype.mem_piFinset.mp hc_s (m₀, j)
    rw [if_pos (Or.inr (Or.inl rfl)), Finset.mem_singleton] at hj
    exact hj
  have hA2_m0 : s1RightTuple c m₀ = 1 := by
    unfold s1RightTuple
    rw [hu_m0, one_mul]
    refine Finset.prod_eq_one fun i _ => ?_
    have hi := Fintype.mem_piFinset.mp hc_s (i, m₀)
    rw [if_pos (Or.inr (Or.inr rfl)), Finset.mem_singleton] at hi
    exact hi
  have hD1_filt : ∀ A : Fin k → ℕ,
      D₁.filter (fun d => ∀ i : Fin k, A i ∣ d i) =
        (maynardSupportSet k R W).filter (fun d => d m₀ = 1 ∧ ∀ i : Fin k, A i ∣ d i) :=
    fun _ => Finset.filter_filter _ _ _
  rw [hD1_filt (s1LeftTuple c), hD1_filt (s1RightTuple c)]
  dsimp only [lam]
  rw [maynardSimplexLambda_s2_coord_inversion m₀ x g hA1_pos hA1_m0,
    maynardSimplexLambda_s2_coord_inversion m₀ x g hA2_pos hA2_m0]
  unfold s2MarginalZ
  ring



end

end F1.ThetaLinkModel
