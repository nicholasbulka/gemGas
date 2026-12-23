import ShtukaMultiplicity.FixedFiveMultiscale_candidate

/-!
# Fixed five. Centered determinant layers, log-free linear/quadratic transfer, and GCD Gram helpers

> **STATUS: ACTIVE FRONTIER (Centered Determinant Layers `C(N)`, Trapezoid Bias Decomposition, Log-Free `O(√t)` Split-LCM & `δ ≥ 0` Transfer, & Smith Totient GCD Factorization — Zero Tensor-Network Vocabulary)**

This module bridges `FixedFiveMultiscale_candidate` to `FixedFiveGCDGram_candidate`, providing:
* The centered cutoff error `cutoffError t = log G(t) - t / 2`, centered layer sum `centeredLayers N`,
  floor loss `layerFloorLoss N`, and deterministic bias `layerBias N` together with the trapezoid
  upper bound `layer_harmonic_trapezoid` and `layerBias_decomposition`.
* The log-free prime-power bound `splitLCM_log_linear` (`O(√t)`) and log-free dyadic root-weight sum,
  yielding `centeredEstimate_iff_signedEstimate` across all `0 ≤ δ` (including `δ = 0`) and
  `centeredBound_implies_RH_and_betaGRH`.
* Real Möbius `muR`, Smith's Euler-totient GCD quadratic-form identity `gcd_gram_eq`, and the
  interval multiple-counting bound `count_multiples_error`.
-/

namespace F1.ThetaLinkModel.FixedFive.Multi

open Finset
noncomputable section

/-! ## Centered determinant layers and deterministic trapezoid bias -/

/-- Centered logarithm of the prime-free determinant/LCM cutoff statistic `G(t)`. -/
def cutoffError (t : ℕ) : ℝ :=
  Real.log (splitLCM t : ℝ) - (t : ℝ) / 2

/-- Sum of centered determinant-layer discrepancies across `j ∈ (N, 5 N]`. -/
def centeredLayers (N : ℕ) : ℝ :=
  ∑ j ∈ Ioc N (5 * N), cutoffError (layerCut N j)

/-- Sum of fractional parts lost when flooring `5 N (N + 1)² / j` to `layerCut N j`. -/
def layerFloorLoss (N : ℕ) : ℝ :=
  ∑ j ∈ Ioc N (5 * N),
    (5 * (N : ℝ) * ((N : ℝ) + 1) ^ 2 / (j : ℝ) - (layerCut N j : ℝ))

/-- Deterministic gap between the base-five exponent target and half the sum of layer cutoffs. -/
def layerBias (N : ℕ) : ℝ :=
  5 * (N : ℝ) * (((N : ℝ) + 1) ^ 2 - 1) * (Real.log 5 / 2) -
    ∑ j ∈ Ioc N (5 * N), (layerCut N j : ℝ) / 2

theorem centeredLayers_sub_layerBias (N : ℕ) :
    Real.log (detLayers N : ℝ) -
      5 * (N : ℝ) * (((N : ℝ) + 1) ^ 2 - 1) * (Real.log 5 / 2) =
    centeredLayers N - layerBias N := by
  unfold detLayers centeredLayers cutoffError layerBias
  rw [Nat.cast_prod, Real.log_prod (fun _ _ => Nat.cast_ne_zero.mpr (splitLCM_pos _).ne'),
    sum_sub_distrib]
  ring

theorem layerFloorLoss_bounds {N : ℕ} (_hn : 1 ≤ N) :
    0 ≤ layerFloorLoss N ∧ layerFloorLoss N ≤ 4 * (N : ℝ) := by
  unfold layerFloorLoss
  constructor
  · refine sum_nonneg fun j hj => sub_nonneg.mpr ?_
    have hj0 : (0 : ℝ) < (j : ℝ) := by
      exact_mod_cast (Nat.zero_le N).trans_lt (mem_Ioc.mp hj).1
    rw [le_div_iff₀ hj0]
    have hle : layerCut N j * j ≤ 5 * N * (N + 1) ^ 2 := Nat.div_mul_le_self _ _
    exact_mod_cast hle
  · refine (sum_le_card_nsmul _ _ (1 : ℝ) fun j hj => ?_).trans ?_
    · have hjpos : 0 < j := (Nat.zero_le N).trans_lt (mem_Ioc.mp hj).1
      have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hjpos
      rw [sub_le_iff_le_add, div_le_iff₀ hj0]
      have hlt : 5 * N * (N + 1) ^ 2 < (layerCut N j + 1) * j := by
        unfold layerCut
        rw [Nat.add_mul, one_mul, Nat.mul_comm (5 * N * (N + 1) ^ 2 / j) j]
        have := Nat.mod_lt (5 * N * (N + 1) ^ 2) hjpos
        have := Nat.div_add_mod (5 * N * (N + 1) ^ 2) j
        omega
      have hle : (5 * (N : ℝ) * ((N : ℝ) + 1) ^ 2) ≤ ((layerCut N j : ℝ) + 1) * (j : ℝ) := by
        exact_mod_cast hlt.le
      linarith
    · rw [Nat.card_Ioc, show 5 * N - N = 4 * N by omega, nsmul_eq_mul, mul_one]
      push_cast
      exact le_rfl

private theorem trapezoid_step_bounds {a : ℝ} (ha : 0 < a) :
    0 ≤ (1 / a + 1 / (a + 1)) / 2 - (Real.log (a + 1) - Real.log a) ∧
    (1 / a + 1 / (a + 1)) / 2 - (Real.log (a + 1) - Real.log a) ≤
      (1 / a ^ 2 - 1 / (a + 1) ^ 2) / 12 := by
  let x := 1 / (2 * a + 1)
  have ha1 : 0 < a + 1 := by linarith
  have h2a1 : 0 < 2 * a + 1 := by linarith
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : x < 1 := by
    dsimp [x]
    rw [div_lt_iff₀ h2a1]
    linarith
  have hr : (1 + x) / (1 - x) = (a + 1) / a := by
    rw [div_eq_iff (by linarith : 1 - x ≠ 0)]
    dsimp [x]
    field_simp [ha.ne', h2a1.ne']
    ring
  have hlo := Real.sum_range_le_log_div hx.le hx1 2
  rw [hr, Real.log_div ha1.ne' ha.ne'] at hlo
  norm_num [sum_range_succ] at hlo
  have hhi := Real.log_div_le_sum_range_add hx.le hx1 1
  rw [hr, Real.log_div ha1.ne' ha.ne'] at hhi
  norm_num [sum_range_succ] at hhi
  have hd : 0 < 1 - x ^ 2 := by nlinarith
  have he1 : (1 / a + 1 / (a + 1)) / 2 = 2 * x / (1 - x ^ 2) := by
    rw [eq_div_iff hd.ne']
    dsimp [x]
    field_simp [ha.ne', ha1.ne', h2a1.ne']
    ring
  have he2 : (1 / a ^ 2 - 1 / (a + 1) ^ 2) / 12 = 4 * x ^ 3 / (3 * (1 - x ^ 2) ^ 2) := by
    have hd2 : (3 * (1 - x ^ 2) ^ 2) ≠ 0 := by positivity
    rw [eq_div_iff hd2]
    dsimp [x]
    field_simp [ha.ne', ha1.ne', h2a1.ne']
    ring
  constructor
  · have hpos : 2 * (x + x ^ 3 / (1 - x ^ 2)) = 2 * x / (1 - x ^ 2) := by
      field_simp [hd.ne']
      ring
    linarith
  · have hstep : 2 * x / (1 - x ^ 2) - 2 * (x + x ^ 3 / 3) ≤
        4 * x ^ 3 / (3 * (1 - x ^ 2) ^ 2) := by
      have hden2 : 0 < 3 * (1 - x ^ 2) ^ 2 := by positivity
      rw [div_sub' hd.ne', div_le_div_iff₀ hd hden2]
      have hx3 : 0 ≤ x ^ 3 := by positivity
      have hx5 : 0 ≤ x ^ 5 := by positivity
      have hx7 : 0 ≤ x ^ 7 := by positivity
      nlinarith
    linarith

private theorem trapezoid_prefix_bounds {N M : ℕ} (hn : 1 ≤ N) (hm : N ≤ M) :
    0 ≤ (∑ j ∈ Ioc N M, (1 : ℝ) / (j : ℝ)) + (1 / (N : ℝ) - 1 / (M : ℝ)) / 2 -
        (Real.log (M : ℝ) - Real.log (N : ℝ)) ∧
    (∑ j ∈ Ioc N M, (1 : ℝ) / (j : ℝ)) + (1 / (N : ℝ) - 1 / (M : ℝ)) / 2 -
        (Real.log (M : ℝ) - Real.log (N : ℝ)) ≤
      (1 / (N : ℝ) ^ 2 - 1 / (M : ℝ) ^ 2) / 12 := by
  induction M, hm using Nat.le_induction with
  | base => simp
  | succ M hm ih =>
    have hs := trapezoid_step_bounds (a := (M : ℝ)) (by exact_mod_cast hn.trans hm)
    rw [sum_Ioc_succ_top hm, Nat.cast_succ]
    exact ⟨by linarith only [ih.1, hs.1], by linarith only [ih.2, hs.2]⟩

theorem layer_harmonic_trapezoid {N : ℕ} (hn : 1 ≤ N) :
    0 ≤ (∑ j ∈ Ioc N (5 * N), (1 : ℝ) / (j : ℝ)) + 2 / (5 * (N : ℝ)) - Real.log 5 ∧
    (∑ j ∈ Ioc N (5 * N), (1 : ℝ) / (j : ℝ)) + 2 / (5 * (N : ℝ)) - Real.log 5 ≤
      2 / (25 * (N : ℝ) ^ 2) := by
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hn
  have h := trapezoid_prefix_bounds hn (show N ≤ 5 * N by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hn0.ne',
    add_sub_cancel_right,
    show (1 / (N : ℝ) - 1 / (5 * (N : ℝ))) / 2 = 2 / (5 * (N : ℝ)) by field_simp; ring,
    show (1 / (N : ℝ) ^ 2 - 1 / (5 * (N : ℝ)) ^ 2) / 12 = 2 / (25 * (N : ℝ) ^ 2) by
      field_simp; ring] at h
  exact h

theorem layerBias_decomposition {N : ℕ} (hn : 1 ≤ N) :
    layerBias N =
      ((N : ℝ) + 1) ^ 2 - (5 * Real.log 5 / 2) * (N : ℝ) + layerFloorLoss N / 2 -
        (5 * (N : ℝ) * ((N : ℝ) + 1) ^ 2 / 2) *
          ((∑ j ∈ Ioc N (5 * N), (1 : ℝ) / (j : ℝ)) + 2 / (5 * (N : ℝ)) - Real.log 5) := by
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hn
  unfold layerBias layerFloorLoss
  have hsum : (∑ j ∈ Ioc N (5 * N), 5 * (N : ℝ) * ((N : ℝ) + 1) ^ 2 / (j : ℝ)) =
      (5 * (N : ℝ) * ((N : ℝ) + 1) ^ 2) * ∑ j ∈ Ioc N (5 * N), (1 : ℝ) / (j : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => by ring
  rw [sum_sub_distrib, hsum, ← sum_div]
  field_simp [hn0.ne']
  ring

theorem layerBias_bounds {N : ℕ} (hn : 1 ≤ N) :
    -(2 * (N : ℝ)) ≤ layerBias N ∧ layerBias N ≤ ((N : ℝ) + 1) ^ 2 + 2 * (N : ℝ) := by
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hfl := layerFloorLoss_bounds hn
  have htrap := layer_harmonic_trapezoid hn
  have hdecomp := layerBias_decomposition hn
  have hlog5 : Real.log 5 ≤ 17 / 10 := by
    have h54 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    have h2 := Real.log_two_lt_d9
    have hmul : Real.log 5 = Real.log (5 / 4) + 2 * Real.log 2 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, Nat.cast_ofNat] using Real.log_pow 2 2
      rw [← h4, ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  constructor
  · have hfac : 0 ≤ 5 * (N : ℝ) * ((N : ℝ) + 1) ^ 2 / 2 := by positivity
    have he : 5 * (N : ℝ) * ((N : ℝ) + 1) ^ 2 / 2 * (2 / (25 * (N : ℝ) ^ 2)) =
        (N : ℝ) / 5 + 2 / 5 + 1 / (5 * (N : ℝ)) := by field_simp [hn0.ne']; ring
    have hinv : 1 / (5 * (N : ℝ)) ≤ 1 / 5 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hprod := (mul_le_mul_of_nonneg_left htrap.2 hfac).trans_eq he
    have h5N := mul_le_mul_of_nonneg_right hlog5 hn0.le
    have hexp : ((N : ℝ) + 1) ^ 2 = (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1 := by ring
    have hsq : (N : ℝ) ^ 2 ≥ (N : ℝ) := by nlinarith
    linarith
  · have hfac : 0 ≤ 5 * (N : ℝ) * ((N : ℝ) + 1) ^ 2 / 2 := by positivity
    have hprod := mul_nonneg hfac htrap.1
    have hlog0 : 0 ≤ Real.log 5 * (N : ℝ) :=
      mul_nonneg (Real.log_nonneg (by norm_num)) hn0.le
    linarith

/-! ## Log-free `O(√t)` prime-power bound on `splitLCM` -/

private theorem interval_lcm_prime_pow {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 m) :
    p ^ (s.lcm id).factorization p ≤ m := by
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | @insert a s _ ih =>
    have ha := mem_Icc.mp (hs (mem_insert_self a s))
    have hs' : s ⊆ Icc 1 m := fun x hx => hs (mem_insert_of_mem hx)
    have hl : s.lcm id ≠ 0 :=
      lcm_ne_zero_iff.mpr fun x hx => Nat.ne_of_gt (mem_Icc.mp (hs' hx)).1
    have ha' : a ≠ 0 := Nat.ne_of_gt ha.1
    rw [lcm_insert]
    change p ^ (Nat.lcm a (s.lcm id)).factorization p ≤ m
    rw [Nat.factorization_lcm ha' hl, Finsupp.sup_apply]
    rcases le_total (a.factorization p) ((s.lcm id).factorization p) with h | h
    · rw [sup_eq_right.mpr h]
      exact ih hs'
    · rw [sup_eq_left.mpr h]
      exact (Nat.le_of_dvd ha.1 ((hp.pow_dvd_iff_le_factorization ha').mpr le_rfl)).trans ha.2

theorem prime_pow_dvd_splitLCM {t p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    p ^ r ∣ splitLCM t ↔ p ^ r ≤ t ∧ (p = 2 ∨ p % 4 = 1) := by
  constructor
  · intro hd
    have hpr1 : 1 < p ^ r := one_lt_pow₀ hp.one_lt hr.ne'
    have ht : 1 ≤ t := by
      by_contra! h0
      have ht0 : t = 0 := by omega
      subst ht0
      have hd1 : p ^ r ∣ 1 := by simpa [splitLCM, Ratios.rootProduct] using hd
      exact hpr1.ne' (Nat.eq_one_of_dvd_one hd1)
    have hl : (Icc 1 t).lcm id ≠ 0 :=
      lcm_ne_zero_iff.mpr fun x hx => Nat.ne_of_gt (mem_Icc.mp hx).1
    have hd_lcm : p ^ r ∣ (Icc 1 t).lcm id := hd.trans (Nat.gcd_dvd_left _ _)
    have hr_le : r ≤ ((Icc 1 t).lcm id).factorization p :=
      (hp.pow_dvd_iff_le_factorization hl).mp hd_lcm
    have hpow : p ^ r ≤ t :=
      (Nat.pow_le_pow_right hp.pos hr_le).trans (interval_lcm_prime_pow ht hp _ (Subset.refl _))
    refine ⟨hpow, ?_⟩
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      have hpt : p ≤ t := (le_self_pow₀ hp.one_le hr.ne').trans hpow
      have hp_dvd : p ∣ splitLCM t := (dvd_pow_self p hr.ne').trans hd
      exact Or.inr ((dvd_splitLCM_iff hp hp_gt2 hpt).mp hp_dvd)
  · rintro ⟨hpow, hmod⟩
    rw [splitLCM, Nat.dvd_gcd_iff]
    refine ⟨dvd_lcm (f := id) (mem_Icc.mpr ⟨one_le_pow₀ hp.one_le, hpow⟩), ?_⟩
    rcases hmod with rfl | hmod1
    · have h2r : 2 * r ≤ 2 ^ r := by
        clear hpow hr
        induction r with
        | zero => simp
        | succ k ih =>
          rcases k with _ | k
          · norm_num
          · have h2 : 2 ≤ 2 ^ (k + 1) :=
              le_trans (by norm_num) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos k))
            rw [pow_succ]
            omega
      have hinj : Set.InjOn (fun k => 2 * k + 1) (range r : Set ℕ) :=
        fun a _ b _ h => by dsimp only at h; omega
      have hsub : (range r).image (fun k => 2 * k + 1) ⊆ range t := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
        have hk' := mem_range.mp hk
        exact mem_range.mpr (by omega)
      unfold Ratios.rootProduct
      refine (?_ : 2 ^ r ∣ ∏ x ∈ (range r).image (fun k => 2 * k + 1), (x ^ 2 + 1)).trans
        (prod_dvd_prod_of_subset _ _ _ hsub)
      rw [prod_image hinj, show 2 ^ r = ∏ _k ∈ range r, 2 by rw [prod_const, card_range]]
      exact prod_dvd_prod_of_dvd _ _ fun k _ => ⟨2 * k ^ 2 + 2 * k + 1, by ring⟩
    · have hp2 : 2 < p := by have := hp.two_le; omega
      suffices hhensel : ∀ k : ℕ, 1 ≤ k → ∃ x < p ^ k, p ^ k ∣ x ^ 2 + 1 by
        obtain ⟨x, hxlt, hxdvd⟩ := hhensel r hr
        unfold Ratios.rootProduct
        exact hxdvd.trans (dvd_prod_of_mem _ (mem_range.mpr (hxlt.trans_le hpow)))
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        have hdvd1 : p ∣ Ratios.rootProduct p :=
          (Ratios.dvd_rootProduct_iff hp hp2 le_rfl).mpr hmod1
        unfold Ratios.rootProduct at hdvd1
        obtain ⟨x, hx, hxd⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp hdvd1
        exact ⟨x, by simpa using mem_range.mp hx, by simpa using hxd⟩
      | succ k hk ih =>
        obtain ⟨x, hxlt, m, hm⟩ := ih
        haveI : Fact p.Prime := ⟨hp⟩
        have hpx : ¬ p ∣ x := by
          intro hpx
          have hp_pk : p ∣ p ^ k := dvd_pow_self p (by omega)
          have h1 : p ∣ x ^ 2 + 1 := hp_pk.trans ⟨m, hm⟩
          have h2 : p ∣ x ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hpx x
          exact hp.not_dvd_one ((Nat.dvd_add_right h2).mp h1)
        let a : ZMod p := ((2 * x : ℕ) : ZMod p)
        have h2x_ne : a ≠ 0 := by
          intro h0
          have hd2x : p ∣ 2 * x := (ZMod.natCast_eq_zero_iff (2 * x) p).mp h0
          rcases hp.dvd_mul.mp hd2x with hd2 | hdx
          · have := Nat.le_of_dvd (by decide) hd2; omega
          · exact hpx hdx
        let u : ZMod p := -((m : ZMod p) * a⁻¹)
        let t₀ : ℕ := u.val
        have ht₀_lt : t₀ < p := ZMod.val_lt u
        have hcong : p ∣ m + 2 * x * t₀ := by
          rw [← ZMod.natCast_eq_zero_iff]
          have htu : (t₀ : ZMod p) = u := ZMod.natCast_zmod_val u
          have hmul : a * a⁻¹ = 1 := ZMod.mul_inv_of_unit a (IsUnit.mk0 a h2x_ne)
          have hcast : ((m + 2 * x * t₀ : ℕ) : ZMod p) = (m : ZMod p) + a * (t₀ : ZMod p) := by
            dsimp [a]; push_cast; ring
          rw [hcast, htu]
          dsimp [u]
          calc (m : ZMod p) + a * -((m : ZMod p) * a⁻¹)
              = (m : ZMod p) - (m : ZMod p) * (a * a⁻¹) := by ring
            _ = 0 := by rw [hmul, mul_one, sub_self]
        obtain ⟨q, hq⟩ := hcong
        refine ⟨x + t₀ * p ^ k, ?_, ?_⟩
        · calc x + t₀ * p ^ k < p ^ k + t₀ * p ^ k := Nat.add_lt_add_right hxlt _
            _ = (t₀ + 1) * p ^ k := by ring
            _ ≤ p * p ^ k := Nat.mul_le_mul_right _ ht₀_lt
            _ = p ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
        · have hexp : (x + t₀ * p ^ k) ^ 2 + 1 =
              (x ^ 2 + 1) + 2 * x * t₀ * p ^ k + t₀ ^ 2 * p ^ (2 * k) := by ring
          rw [hexp, hm]
          have h2k : p ^ (k + 1) ∣ t₀ ^ 2 * p ^ (2 * k) :=
            (pow_dvd_pow p (by omega : k + 1 ≤ 2 * k)).trans (dvd_mul_left _ _)
          have hfirst : p ^ k * m + 2 * x * t₀ * p ^ k = p ^ k * (m + 2 * x * t₀) := by ring
          rw [hfirst, hq, show p ^ k * (p * q) = p ^ (k + 1) * q by rw [pow_succ]; ring]
          exact dvd_add (dvd_mul_right _ _) h2k

theorem splitLCM_log_linear (t : ℕ) :
    Real.log (splitLCM t : ℝ) ≤
      (∑ p ∈ (Icc 1 t).filter (fun p => p.Prime ∧ p % 4 = 1), Real.log (p : ℝ)) +
        8 * (Real.sqrt (t : ℝ) * Real.log 4) := by
  have hlog4_ge1 : (1 : ℝ) ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_gt_d9]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [splitLCM, Ratios.rootProduct]
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hprod_self :
      (∏ p ∈ (splitLCM t).primeFactors, p ^ (splitLCM t).factorization p) = splitLCM t :=
    Nat.factorization_prod_pow_eq_self (splitLCM_pos t).ne'
  have hlog_eq : Real.log (splitLCM t : ℝ) =
      ∑ p ∈ (splitLCM t).primeFactors, ((splitLCM t).factorization p : ℝ) * Real.log (p : ℝ) := by
    conv_lhs => rw [← hprod_self]
    rw [Nat.cast_prod, Real.log_prod]
    · refine sum_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hpow_le (p : ℕ) (hp : p.Prime) : p ^ (splitLCM t).factorization p ≤ t := by
    have hl : (Icc 1 t).lcm id ≠ 0 :=
      lcm_ne_zero_iff.mpr fun x hx => Nat.ne_of_gt (mem_Icc.mp hx).1
    have hd : splitLCM t ∣ (Icc 1 t).lcm id := Nat.gcd_dvd_left _ _
    have he := (Nat.factorization_le_iff_dvd (splitLCM_pos t).ne' hl).mpr hd p
    exact (Nat.pow_le_pow_right hp.pos he).trans (interval_lcm_prime_pow ht hp _ (Subset.refl _))
  let F := (splitLCM t).primeFactors
  have hodd_split {p : ℕ} (hp : p ∈ F) (hp2 : p ≠ 2) :
      p ∈ (Icc 1 t).filter (fun p => p.Prime ∧ p % 4 = 1) := by
    obtain ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have h2lt : 2 < p := lt_of_le_of_ne hpr.two_le (Ne.symm hp2)
    have hpt : p ≤ t := by
      have he1 : 1 ≤ (splitLCM t).factorization p :=
        (hpr.dvd_iff_one_le_factorization (splitLCM_pos t).ne').mp hdvd
      exact (le_self_pow₀ hpr.one_le (by omega)).trans (hpow_le p hpr)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le, hpt⟩, hpr,
      (dvd_splitLCM_iff hpr h2lt hpt).mp hdvd⟩
  have h2_bound : (if 2 ∈ F then ((splitLCM t).factorization 2 : ℝ) * Real.log ((2 : ℕ) : ℝ) else 0) ≤
      2 * Real.sqrt (t : ℝ) := by
    split
    · have h2p : 2 ^ (splitLCM t).factorization 2 ≤ t := hpow_le 2 Nat.prime_two
      have hlog2t : ((splitLCM t).factorization 2 : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤ Real.log (t : ℝ) := by
        have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (splitLCM t).factorization 2)
          (by exact_mod_cast h2p : ((2 : ℝ) ^ (splitLCM t).factorization 2) ≤ (t : ℝ))
        simpa [Real.log_pow] using this
      have hlog_sqrt : Real.log (t : ℝ) ≤ 2 * Real.sqrt (t : ℝ) := by
        have h := Real.log_le_rpow_div htR.le (by norm_num : (0 : ℝ) < 1 / 2)
        rw [Real.sqrt_eq_rpow]
        linarith
      exact hlog2t.trans hlog_sqrt
    · positivity
  let F_odd := F.erase 2
  have hsum_split :
      (∑ p ∈ F, ((splitLCM t).factorization p : ℝ) * Real.log (p : ℝ)) =
      (if 2 ∈ F then ((splitLCM t).factorization 2 : ℝ) * Real.log ((2 : ℕ) : ℝ) else 0) +
        ∑ p ∈ F_odd, ((splitLCM t).factorization p : ℝ) * Real.log (p : ℝ) := by
    dsimp [F_odd]
    by_cases h2 : 2 ∈ F
    · rw [if_pos h2, ← add_sum_erase F (fun p => ((splitLCM t).factorization p : ℝ) * Real.log (p : ℝ)) h2]
      norm_num
    · rw [if_neg h2, zero_add, erase_eq_of_notMem h2]
  have hk1 : (∑ p ∈ F_odd, Real.log (p : ℝ)) ≤
      ∑ p ∈ (Icc 1 t).filter (fun p => p.Prime ∧ p % 4 = 1), Real.log (p : ℝ) := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le)
    intro p hp
    exact hodd_split (mem_of_mem_erase hp) (ne_of_mem_erase hp)
  let F2 := F_odd.filter (fun p => 2 ≤ (splitLCM t).factorization p)
  have hk2 : (∑ p ∈ F2, Real.log (p : ℝ)) ≤ Real.log 4 * Real.sqrt (t : ℝ) := by
    have hp_le : ∀ p ∈ F2, Nat.Prime p ∧ p ≤ Nat.sqrt t := by
      intro p hp
      obtain ⟨hpo, he2⟩ := mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hpo)
      refine ⟨hpr, Nat.le_sqrt'.mpr ?_⟩
      exact (Nat.pow_le_pow_right hpr.pos he2).trans (hpow_le p hpr)
    have hch := prime_log_half (Nat.sqrt t) F2 hp_le
    have hs : (Nat.sqrt t : ℝ) ≤ Real.sqrt (t : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' t)
    have hmul := mul_le_mul_of_nonneg_right hs (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
    linarith
  let F3 := F_odd.filter (fun p => 3 ≤ (splitLCM t).factorization p)
  have hk3 : (∑ p ∈ F3, (((splitLCM t).factorization p - 2 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
      3 * Real.sqrt (t : ℝ) := by
    let y := Nat.findGreatest (fun k => k ^ 3 ≤ t) t
    have hy_pow : y ^ 3 ≤ t :=
      Nat.findGreatest_spec (P := fun k => k ^ 3 ≤ t) (Nat.zero_le t) (by simp)
    have hF3_sub : F3 ⊆ (Icc 1 y).filter Odd := by
      intro p hp
      obtain ⟨hpo, he3⟩ := mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hpo)
      have hp2 : p ≠ 2 := ne_of_mem_erase hpo
      have hp_odd : Odd p := hpr.eq_two_or_odd'.resolve_left hp2
      have hp3 : p ^ 3 ≤ t := (Nat.pow_le_pow_right hpr.pos he3).trans (hpow_le p hpr)
      have hpt : p ≤ t := (le_self_pow₀ hpr.one_le (by decide : 3 ≠ 0)).trans hp3
      have hpy : p ≤ y := Nat.le_findGreatest hpt hp3
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le, hpy⟩, hp_odd⟩
    have hcard_F3 : (F3.card : ℝ) ≤ (y : ℝ) / 2 := by
      rcases eq_or_ne F3 ∅ with h0 | hne
      · rw [h0]; simp; positivity
      · have hsub5 : F3 ⊆ (Icc 5 y).filter Odd := by
          intro p hp
          have hm := hF3_sub hp
          have hpr := Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)
          have hmod := (mem_filter.mp (hodd_split (mem_of_mem_erase (mem_filter.mp hp).1)
            (ne_of_mem_erase (mem_filter.mp hp).1))).2.2
          have hge5 : 5 ≤ p := by have := hpr.two_le; omega
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hge5, (mem_Icc.mp (mem_filter.mp hm).1).2⟩,
            (mem_filter.mp hm).2⟩
        have hinj_half : ((Icc 5 y).filter Odd).card ≤ (Icc 2 (y / 2)).card := by
          refine Finset.card_le_card_of_injOn (fun p => p / 2) ?_ ?_
          · intro p hp
            dsimp only
            obtain ⟨hI, _⟩ := mem_filter.mp (mem_coe.mp hp)
            obtain ⟨h5, hpy⟩ := mem_Icc.mp hI
            exact mem_coe.mpr (mem_Icc.mpr ⟨by omega, Nat.div_le_div_right hpy⟩)
          · intro p₁ hp₁ p₂ hp₂ heq
            dsimp only at heq
            have ho₁ := Nat.odd_iff.mp (mem_filter.mp (mem_coe.mp hp₁)).2
            have ho₂ := Nat.odd_iff.mp (mem_filter.mp (mem_coe.mp hp₂)).2
            omega
        have hcard_le : F3.card ≤ y / 2 := by
          have := (card_le_card hsub5).trans hinj_half
          rw [Nat.card_Icc] at this
          omega
        have h2 : (F3.card : ℝ) ≤ ((y / 2 : ℕ) : ℝ) := by exact_mod_cast hcard_le
        exact h2.trans Nat.cast_div_le
    have hterm_le : ∀ p ∈ F3,
        (((splitLCM t).factorization p - 2 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
          6 * (t : ℝ) ^ ((1 : ℝ) / 6) := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)
      have hp_pow := hpow_le p hpr
      have hle_e : (((splitLCM t).factorization p - 2 : ℕ) : ℝ) ≤
          ((splitLCM t).factorization p : ℝ) := by
        exact_mod_cast Nat.sub_le _ 2
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have he_log : ((splitLCM t).factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log (t : ℝ) := by
        have := Real.log_le_log (pow_pos hp0 _)
          (by exact_mod_cast hp_pow : (p : ℝ) ^ (splitLCM t).factorization p ≤ (t : ℝ))
        simpa [Real.log_pow] using this
      have hlog_rpow : Real.log (t : ℝ) ≤ 6 * (t : ℝ) ^ ((1 : ℝ) / 6) := by
        have := Real.log_le_rpow_div htR.le (by norm_num : (0 : ℝ) < 1 / 6)
        linarith
      exact (mul_le_mul_of_nonneg_right hle_e hlogp_nn).trans (he_log.trans hlog_rpow)
    have hy_rpow : (y : ℝ) ≤ (t : ℝ) ^ ((1 : ℝ) / 3) := by
      by_cases hy0 : y = 0
      · rw [hy0]; simp; positivity
      · have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hy0
        have hy3 : (y : ℝ) ^ (3 : ℕ) ≤ (t : ℝ) := by exact_mod_cast hy_pow
        have h1 := Real.rpow_le_rpow (by positivity) hy3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast (y : ℝ) 3, ← Real.rpow_mul hy_pos.le] at h1
        norm_num at h1
        simpa using h1
    calc (∑ p ∈ F3, (((splitLCM t).factorization p - 2 : ℕ) : ℝ) * Real.log (p : ℝ))
        ≤ F3.card • (6 * (t : ℝ) ^ ((1 : ℝ) / 6)) := sum_le_card_nsmul _ _ _ hterm_le
      _ ≤ ((y : ℝ) / 2) * (6 * (t : ℝ) ^ ((1 : ℝ) / 6)) := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard_F3 (by positivity)
      _ ≤ ((t : ℝ) ^ ((1 : ℝ) / 3) / 2) * (6 * (t : ℝ) ^ ((1 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hy_rpow zero_le_two) (by positivity)
      _ = 3 * ((t : ℝ) ^ ((1 : ℝ) / 3) * (t : ℝ) ^ ((1 : ℝ) / 6)) := by ring
      _ = 3 * Real.sqrt (t : ℝ) := by
          rw [← Real.rpow_add htR, show (1 : ℝ) / 3 + 1 / 6 = 1 / 2 by norm_num,
            ← Real.sqrt_eq_rpow]
  have hF_odd_bound :
      (∑ p ∈ F_odd, ((splitLCM t).factorization p : ℝ) * Real.log (p : ℝ)) ≤
      (∑ p ∈ F_odd, Real.log (p : ℝ)) + (∑ p ∈ F2, Real.log (p : ℝ)) +
        (∑ p ∈ F3, (((splitLCM t).factorization p - 2 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
    dsimp [F2, F3]
    rw [sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp (mem_of_mem_erase hp)
    have he1 : 1 ≤ (splitLCM t).factorization p :=
      (hpr.dvd_iff_one_le_factorization (splitLCM_pos t).ne').mp hdvd
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
    by_cases he2 : 2 ≤ (splitLCM t).factorization p
    · by_cases he3 : 3 ≤ (splitLCM t).factorization p
      · rw [if_pos he2, if_pos he3]
        have hcast : ((splitLCM t).factorization p : ℝ) =
            2 + (((splitLCM t).factorization p - 2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.add_sub_of_le he2).symm
        rw [hcast]
        linarith
      · have he_eq2 : (splitLCM t).factorization p = 2 := by omega
        rw [if_pos he2, if_neg he3, he_eq2]
        push_cast
        linarith
    · have he_eq1 : (splitLCM t).factorization p = 1 := by omega
      have hnot3 : ¬ 3 ≤ (splitLCM t).factorization p := by omega
      rw [if_neg he2, if_neg hnot3, he_eq1]
      push_cast
      linarith
  rw [hlog_eq, hsum_split]
  have hsqrt_nn : 0 ≤ Real.sqrt (t : ℝ) := Real.sqrt_nonneg _
  have h1_le_log4_sqrt : Real.sqrt (t : ℝ) ≤ Real.log 4 * Real.sqrt (t : ℝ) :=
    le_mul_of_one_le_left hsqrt_nn hlog4_ge1
  have hcomm : Real.log 4 * Real.sqrt (t : ℝ) = Real.sqrt (t : ℝ) * Real.log 4 := mul_comm _ _
  linarith

/-! ## Log-free dyadic root-weight sum and `δ ≥ 0` centered/signed equivalence -/

private theorem prime_log_div_sqrt_dyadic (z : ℕ) :
    (∑ p ∈ (Icc 1 z).filter Nat.Prime, Real.log (p : ℝ) / Real.sqrt (p : ℝ)) ≤
      16 * Real.sqrt (z : ℝ) := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases hz2 : z < 2
    · have hemp : (Icc 1 z).filter Nat.Prime = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
        have h1 := (mem_filter.mp hp).2.two_le
        have h2 := (mem_Icc.mp (mem_filter.mp hp).1).2
        omega
      rw [hemp, sum_empty]
      positivity
    · have hI : Icc 1 z = Icc 1 (z / 2) ∪ Ioc (z / 2) z := by
        ext p
        simp only [mem_union, mem_Icc, mem_Ioc]
        omega
      have hsplit : (Icc 1 z).filter Nat.Prime =
          ((Icc 1 (z / 2)).filter Nat.Prime) ∪ ((Ioc (z / 2) z).filter Nat.Prime) := by
        rw [hI, filter_union]
      have hdisj : Disjoint ((Icc 1 (z / 2)).filter Nat.Prime)
          ((Ioc (z / 2) z).filter Nat.Prime) := by
        refine disjoint_left.mpr fun p h1 h2 => ?_
        exact (mem_Ioc.mp (mem_filter.mp h2).1).1.not_ge (mem_Icc.mp (mem_filter.mp h1).1).2
      rw [hsplit, sum_union hdisj]
      have hlow := ih (z / 2) (by omega)
      have hband : (∑ p ∈ (Ioc (z / 2) z).filter Nat.Prime,
          Real.log (p : ℝ) / Real.sqrt (p : ℝ)) ≤ 4 * Real.sqrt (z : ℝ) := by
        have hz_pos : 0 < Real.sqrt (z : ℝ) :=
          Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < z by omega))
        have hterm : ∀ p ∈ (Ioc (z / 2) z).filter Nat.Prime,
            Real.log (p : ℝ) / Real.sqrt (p : ℝ) ≤
              Real.log (p : ℝ) / (Real.sqrt (z : ℝ) / 2) := by
          intro p hp
          obtain ⟨hI, hpr⟩ := mem_filter.mp hp
          obtain ⟨hlo, _⟩ := mem_Ioc.mp hI
          have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
          have hzp : (z : ℝ) ≤ 4 * (p : ℝ) := by
            exact_mod_cast (show z ≤ 4 * p by omega)
          have hsqrt_le : Real.sqrt (z : ℝ) / 2 ≤ Real.sqrt (p : ℝ) := by
            rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
            refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
            linarith
          exact div_le_div_of_nonneg_left hlogp (div_pos hz_pos two_pos) hsqrt_le
        refine (sum_le_sum hterm).trans ?_
        simp_rw [div_eq_mul_inv]
        rw [← sum_mul]
        have hch := prime_log_half z ((Ioc (z / 2) z).filter Nat.Prime) (fun p hp =>
          ⟨(mem_filter.mp hp).2, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩)
        have hlog4 : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
          linarith [Real.log_two_lt_d9]
        calc (∑ x ∈ (Ioc (z / 2) z).filter Nat.Prime, Real.log (x : ℝ)) *
              (Real.sqrt (z : ℝ) / 2)⁻¹
            ≤ ((z : ℝ) * 2) * (2 / Real.sqrt (z : ℝ)) := by
              rw [inv_div]
              exact mul_le_mul_of_nonneg_right
                (hch.trans (mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg z)))
                (by positivity)
          _ = 4 * Real.sqrt (z : ℝ) := by
              field_simp [hz_pos.ne']
              rw [Real.sq_sqrt (Nat.cast_nonneg z)]
              ring
      have hs : Real.sqrt ((z / 2 : ℕ) : ℝ) ≤ 3 / 4 * Real.sqrt (z : ℝ) := by
        have hle : ((z / 2 : ℕ) : ℝ) * 2 ≤ (z : ℝ) := by exact_mod_cast Nat.div_mul_le_self z 2
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg z)]
        linarith
      linarith

private theorem weight_root_sum_linear (M : ℕ) :
    (∑ p ∈ tentPrimes (M ^ 2), weight p * (2 * Real.sqrt p)) ≤ 96 * (M : ℝ) := by
  have hsub : tentPrimes (M ^ 2) ⊆ (Icc 1 (5 * M ^ 2)).filter Nat.Prime :=
    fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
  have hnn : ∀ p ∈ (Icc 1 (5 * M ^ 2)).filter Nat.Prime, p ∉ tentPrimes (M ^ 2) →
      0 ≤ weight p * (2 * Real.sqrt p) := by
    intro p hp _
    have hpr := (mem_filter.mp hp).2
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
    exact mul_nonneg
      (mul_nonneg (dwork_artinHasse_second_ghost_slope hpr.two_le).1.1.le hlogp)
      (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  calc (∑ p ∈ tentPrimes (M ^ 2), weight p * (2 * Real.sqrt p))
      ≤ ∑ p ∈ (Icc 1 (5 * M ^ 2)).filter Nat.Prime,
          2 * (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) := by
        refine (sum_le_sum_of_subset_of_nonneg hsub hnn).trans ?_
        refine sum_le_sum fun p hp => ?_
        have hpr := (mem_filter.mp hp).2
        have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
        have hw : weight p ≤ Real.log (p : ℝ) / (p : ℝ) := by
          unfold weight
          rw [div_eq_inv_mul, ← one_div]
          exact mul_le_mul_of_nonneg_right (dwork_artinHasse_second_ghost_slope hpr.two_le).1.2.le hlogp
        calc weight p * (2 * Real.sqrt p)
            ≤ (Real.log (p : ℝ) / (p : ℝ)) * (2 * Real.sqrt p) :=
              mul_le_mul_of_nonneg_right hw (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
          _ = 2 * (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) := by
              have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp0.le
              have hrp : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
              field_simp [hp0.ne', hrp]
              rw [hsq]
    _ = 2 * ∑ p ∈ (Icc 1 (5 * M ^ 2)).filter Nat.Prime,
          Real.log (p : ℝ) / Real.sqrt (p : ℝ) := by rw [← mul_sum]
    _ ≤ 2 * (16 * Real.sqrt ((5 * M ^ 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (prime_log_div_sqrt_dyadic _) zero_le_two
    _ ≤ 96 * (M : ℝ) := by
        have hs : Real.sqrt ((5 * M ^ 2 : ℕ) : ℝ) ≤ 3 * (M : ℝ) := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          push_cast
          nlinarith [sq_nonneg (M : ℝ)]
        linarith

private theorem centeredLayers_vs_signedPrefix_quadratic {N : ℕ} (hN : 1 ≤ N) :
    |centeredLayers N - 5 * (N : ℝ) * signedPrefix N| ≤ 2000 * (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hdisc_le_tent :
      (∑ p ∈ prefixPrimes N, weight p * (prefixKernel N p : ℝ)) ≤
        tent ((N + 1) ^ 2) + 96 * (N : ℝ) := by
    have hw (p : ℕ) (hp : p.Prime) : 0 ≤ weight p :=
      mul_nonneg (dwork_artinHasse_second_ghost_slope hp.two_le).1.1.le
        (Real.log_nonneg (by exact_mod_cast hp.one_le))
    have ht : prefixPrimes N ⊆ tentPrimes ((N + 1) ^ 2) := by
      have hsq : N ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ N) 2
      intro p hp
      obtain ⟨hpI, hp'⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_Icc.mp hpI
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, by omega⟩, hp'⟩
    calc (∑ p ∈ prefixPrimes N, weight p * (prefixKernel N p : ℝ))
        ≤ ∑ p ∈ prefixPrimes N, (tentLength ((N + 1) ^ 2) p * weight p +
            weight p * (2 * Real.sqrt p)) := by
          refine sum_le_sum fun p hp => ?_
          have hp' := (mem_filter.mp hp).2.1
          have h := mul_le_mul_of_nonneg_left (prefixKernel_le_tentLength N p hp'.one_le) (hw p hp')
          linarith
      _ ≤ tent ((N + 1) ^ 2) + ∑ p ∈ tentPrimes (N ^ 2), weight p * (2 * Real.sqrt p) := by
          rw [sum_add_distrib]
          refine add_le_add ?_ le_rfl
          exact sum_le_sum_of_subset_of_nonneg ht fun p hp _ =>
            mul_nonneg (le_max_left _ _) (hw p (mem_filter.mp hp).2.1)
      _ ≤ tent ((N + 1) ^ 2) + 96 * (N : ℝ) := add_le_add le_rfl (weight_root_sum_linear N)
  have htent_le_disc :
      tent ((N + 1) ^ 2) ≤
        (∑ p ∈ prefixPrimes N, weight p * (prefixKernel N p : ℝ)) + 192 * (N : ℝ) := by
    rw [prefix_sum_extend]
    calc tent ((N + 1) ^ 2)
        ≤ ∑ p ∈ tentPrimes ((N + 1) ^ 2),
            (weight p * (prefixKernel N p : ℝ) + weight p * (2 * Real.sqrt p)) := by
          refine sum_le_sum fun p hp => ?_
          have hpr := (mem_filter.mp hp).2.1
          have hw : 0 ≤ weight p :=
            mul_nonneg (dwork_artinHasse_second_ghost_slope hpr.two_le).1.1.le
              (Real.log_nonneg (by exact_mod_cast hpr.one_le))
          have h := mul_le_mul_of_nonneg_left (tentLength_le_prefixKernel N p hpr.one_le) hw
          linarith
      _ ≤ (∑ p ∈ tentPrimes ((N + 1) ^ 2), weight p * (prefixKernel N p : ℝ)) +
            96 * ((N + 1 : ℕ) : ℝ) := by
          rw [sum_add_distrib]
          exact add_le_add le_rfl (weight_root_sum_linear (N + 1))
      _ ≤ (∑ p ∈ tentPrimes ((N + 1) ^ 2), weight p * (prefixKernel N p : ℝ)) + 192 * (N : ℝ) := by
          push_cast
          linarith
  obtain ⟨hterr_lo, hterr_hi⟩ := tentProduct_error_linear hN
  have hterr_hi' : tent ((N + 1) ^ 2) - Real.log (tentProduct N : ℝ) / (5 * (N : ℝ)) ≤ 8 * (N : ℝ) := by
    have h1 : 2 * ((N : ℝ) + 1) ≤ 4 * (N : ℝ) := by linarith
    have h2 := mul_le_mul h1 hlog4 (Real.log_nonneg (by norm_num)) (by positivity)
    linarith
  obtain ⟨hlay_lo, hlay_hi⟩ := layer_log_bounds_quadratic hN
  rw [← layer_identity hN] at hlay_lo hlay_hi
  have hdet_lo : Real.log (tentProduct N : ℝ) ≤ Real.log (detLayers N : ℝ) := by
    unfold detLayers
    rw [Nat.cast_prod, Real.log_prod (fun _ _ => Nat.cast_ne_zero.mpr (splitLCM_pos _).ne')]
    exact hlay_lo.trans (sum_le_sum fun j _ => (splitLCM_log_bounds _).1)
  have hdet_hi : Real.log (detLayers N : ℝ) ≤ Real.log (tentProduct N : ℝ) + 520 * (N : ℝ) ^ 2 := by
    unfold detLayers
    rw [Nat.cast_prod, Real.log_prod (fun _ _ => Nat.cast_ne_zero.mpr (splitLCM_pos _).ne')]
    have hper : ∀ j ∈ Ioc N (5 * N),
        Real.log (splitLCM (layerCut N j) : ℝ) ≤
          (∑ p ∈ (Icc 1 (layerCut N j)).filter (fun p => p.Prime ∧ p % 4 = 1),
            Real.log (p : ℝ)) + 80 * (N : ℝ) := by
      intro j hj
      have hcut : (layerCut N j : ℝ) ≤ 5 * ((N : ℝ) + 1) ^ 2 := by exact_mod_cast layerCut_le hj
      have hsqrt : Real.sqrt (layerCut N j : ℝ) ≤ 5 * (N : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have hlin := splitLCM_log_linear (layerCut N j)
      have hm1 := mul_le_mul_of_nonneg_left hlog4 (Real.sqrt_nonneg (layerCut N j : ℝ))
      have hm2 := mul_le_mul_of_nonneg_right hsqrt (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hsum_per : (∑ j ∈ Ioc N (5 * N), Real.log (splitLCM (layerCut N j) : ℝ)) ≤
        (∑ j ∈ Ioc N (5 * N), ∑ p ∈ (Icc 1 (layerCut N j)).filter
          (fun p => p.Prime ∧ p % 4 = 1), Real.log (p : ℝ)) + 320 * (N : ℝ) ^ 2 := by
      refine (sum_le_sum hper).trans ?_
      rw [sum_add_distrib, sum_const, Nat.card_Ioc, show 5 * N - N = 4 * N by omega, nsmul_eq_mul]
      push_cast
      linarith
    have h100 := mul_le_mul_of_nonneg_left hlog4 (by positivity : (0 : ℝ) ≤ 100 * (N : ℝ) ^ 2)
    linarith
  have hcb := centeredLayers_sub_layerBias N
  have hbias := layerBias_bounds hN
  have hsp : signedPrefix N =
      (∑ p ∈ prefixPrimes N, weight p * (prefixKernel N p : ℝ)) -
        (((N : ℝ) + 1) ^ 2 - 1) * (Real.log 5 / 2) := signed_prefix_identity N
  have hbias_lo : -(2 * (N : ℝ) ^ 2) ≤ layerBias N := by
    have : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    linarith [hbias.1]
  have hbias_hi : layerBias N ≤ 6 * (N : ℝ) ^ 2 := by
    have : ((N : ℝ) + 1) ^ 2 + 2 * (N : ℝ) ≤ 6 * (N : ℝ) ^ 2 := by nlinarith
    exact hbias.2.trans this
  have hmul_tent : 5 * (N : ℝ) * (Real.log (tentProduct N : ℝ) / (5 * (N : ℝ))) =
      Real.log (tentProduct N : ℝ) := by field_simp [hN0.ne']
  have h5sp : 5 * (N : ℝ) * signedPrefix N =
      5 * (N : ℝ) * (∑ p ∈ prefixPrimes N, weight p * (prefixKernel N p : ℝ)) -
        5 * (N : ℝ) * (((N : ℝ) + 1) ^ 2 - 1) * (Real.log 5 / 2) := by
    rw [hsp]; ring
  apply abs_le.mpr
  constructor
  · have hm1 := mul_le_mul_of_nonneg_left hdisc_le_tent (by positivity : (0 : ℝ) ≤ 5 * (N : ℝ))
    have hm2 := mul_le_mul_of_nonneg_left hterr_hi' (by positivity : (0 : ℝ) ≤ 5 * (N : ℝ))
    rw [mul_add, ← mul_assoc, show 5 * (N : ℝ) * 96 * (N : ℝ) = 480 * (N : ℝ) ^ 2 by ring] at hm1
    rw [mul_sub, hmul_tent, show 5 * (N : ℝ) * (8 * (N : ℝ)) = 40 * (N : ℝ) ^ 2 by ring] at hm2
    linarith
  · have hm1 := mul_le_mul_of_nonneg_left htent_le_disc (by positivity : (0 : ℝ) ≤ 5 * (N : ℝ))
    have hm2 := mul_le_mul_of_nonneg_left hterr_lo (by positivity : (0 : ℝ) ≤ 5 * (N : ℝ))
    rw [mul_add, show 5 * (N : ℝ) * (192 * (N : ℝ)) = 960 * (N : ℝ) ^ 2 by ring] at hm1
    rw [mul_sub, hmul_tent, mul_zero] at hm2
    linarith

def CenteredEstimate (Q : ℕ → Prop) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → Q N → centeredLayers N ≤ K * (N : ℝ) ^ (2 + δ)

def SignedEstimate (Q : ℕ → Prop) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → Q N → signedPrefix N ≤ K * (N : ℝ) ^ (1 + δ)

theorem centeredEstimate_iff_signedEstimate {δ : ℝ} (hδ : 0 ≤ δ) :
    CenteredEstimate (fun _ => True) δ ↔ SignedEstimate (fun _ => True) δ := by
  constructor
  · rintro ⟨K, hK, hb⟩
    refine ⟨(K + 2000) / 5, by positivity, fun N hN hQ => ?_⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
    have hpow : 2000 * (N : ℝ) ^ 2 ≤ 2000 * (N : ℝ) ^ (2 + δ) :=
      mul_le_mul_of_nonneg_left
        (by simpa only [Real.rpow_two] using
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (2 : ℝ) ≤ 2 + δ))
        (by norm_num)
    have hsplit : (N : ℝ) ^ (2 + δ) = (N : ℝ) * (N : ℝ) ^ (1 + δ) := by
      rw [show (2 : ℝ) + δ = 1 + (1 + δ) by ring, Real.rpow_add hN0, Real.rpow_one]
    have hdiff := (abs_le.mp (centeredLayers_vs_signedPrefix_quadratic hN)).1
    have hcen := hb N hN hQ
    have h5 : 5 * (N : ℝ) * signedPrefix N ≤ (K + 2000) * (N : ℝ) ^ (2 + δ) := by
      linarith
    rw [hsplit] at h5
    exact le_of_mul_le_mul_left
      (by linarith : (5 * (N : ℝ)) * signedPrefix N ≤
        (5 * (N : ℝ)) * (((K + 2000) / 5) * (N : ℝ) ^ (1 + δ)))
      (by positivity : (0 : ℝ) < 5 * (N : ℝ))
  · rintro ⟨K, hK, hb⟩
    refine ⟨5 * K + 2000, by positivity, fun N hN hQ => ?_⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
    have hpow : 2000 * (N : ℝ) ^ 2 ≤ 2000 * (N : ℝ) ^ (2 + δ) :=
      mul_le_mul_of_nonneg_left
        (by simpa only [Real.rpow_two] using
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (2 : ℝ) ≤ 2 + δ))
        (by norm_num)
    have hsplit : (N : ℝ) ^ (2 + δ) = (N : ℝ) * (N : ℝ) ^ (1 + δ) := by
      rw [show (2 : ℝ) + δ = 1 + (1 + δ) by ring, Real.rpow_add hN0, Real.rpow_one]
    have hdiff := (abs_le.mp (centeredLayers_vs_signedPrefix_quadratic hN)).2
    have hsig : 5 * (N : ℝ) * signedPrefix N ≤ 5 * K * (N : ℝ) ^ (2 + δ) := by
      have hm := mul_le_mul_of_nonneg_left (hb N hN hQ) (by positivity : (0 : ℝ) ≤ 5 * (N : ℝ))
      rw [hsplit]
      linarith
    linarith

def CenteredBound : Prop :=
  ∀ δ : ℝ, 0 < δ → CenteredEstimate (fun N => ∃ m : ℕ, N = m ^ 2) δ

theorem centeredBound_implies_RH_and_betaGRH (H : CenteredBound) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH := by
  apply signedBound_implies_RH_and_betaGRH
  apply sparseSignedBound_iff_signedBound.mp
  intro δ hδ
  obtain ⟨K, hK, hb⟩ := H δ hδ
  refine ⟨(K + 2000) / 5, by positivity, fun N hN hsq => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
  have hpow : 2000 * (N : ℝ) ^ 2 ≤ 2000 * (N : ℝ) ^ (2 + δ) :=
    mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_two] using
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (2 : ℝ) ≤ 2 + δ))
      (by norm_num)
  have hsplit : (N : ℝ) ^ (2 + δ) = (N : ℝ) * (N : ℝ) ^ (1 + δ) := by
    rw [show (2 : ℝ) + δ = 1 + (1 + δ) by ring, Real.rpow_add hN0, Real.rpow_one]
  have hdiff := (abs_le.mp (centeredLayers_vs_signedPrefix_quadratic hN)).1
  have hcen := hb N hN hsq
  have h5 : 5 * (N : ℝ) * signedPrefix N ≤ (K + 2000) * (N : ℝ) ^ (2 + δ) := by
    linarith
  rw [hsplit] at h5
  exact le_of_mul_le_mul_left
    (by linarith : (5 * (N : ℝ)) * signedPrefix N ≤
      (5 * (N : ℝ)) * (((K + 2000) / 5) * (N : ℝ) ^ (1 + δ)))
    (by positivity : (0 : ℝ) < 5 * (N : ℝ))

/-! ## Möbius cast, Smith Euler-totient GCD Gram identity, and multiple counting -/

/-- Real-valued Möbius arithmetic function. -/
def muR (n : ℕ) : ℝ := (ArithmeticFunction.moebius n : ℝ)

/-- Smith's Euler-totient diagonalization of the finite GCD quadratic form. -/
theorem gcd_gram_eq (z : ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, (Nat.gcd d e : ℝ) * w d * w e) =
      ∑ f ∈ Icc 1 z, (Nat.totient f : ℝ) *
        (∑ d ∈ Icc 1 z, if f ∣ d then w d else 0) ^ 2 := by
  have hgcd_tot {d e : ℕ} (hd : d ∈ Icc 1 z) (_he : e ∈ Icc 1 z) :
      (Nat.gcd d e : ℝ) =
        ∑ f ∈ Icc 1 z, if f ∣ d ∧ f ∣ e then (Nat.totient f : ℝ) else 0 := by
    have hd1 := (mem_Icc.mp hd).1
    have hdz := (mem_Icc.mp hd).2
    have hpos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd1
    have hset : (Icc 1 z).filter (fun f => f ∣ d ∧ f ∣ e) = (Nat.gcd d e).divisors := by
      ext f
      simp only [mem_filter, mem_Icc, Nat.mem_divisors, hpos.ne', ne_eq, not_false_eq_true,
        and_true, ← Nat.dvd_gcd_iff]
      refine ⟨fun h => h.2, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h hpos,
        (Nat.le_of_dvd hd1 (h.trans (Nat.gcd_dvd_left d e))).trans hdz⟩, h⟩⟩
    rw [← sum_filter, hset, ← Nat.cast_sum, Nat.sum_totient]
  calc (∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, (Nat.gcd d e : ℝ) * w d * w e)
      = ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
          ∑ f ∈ Icc 1 z, (Nat.totient f : ℝ) *
            ((if f ∣ d then w d else 0) * (if f ∣ e then w e else 0)) := by
        refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
        rw [hgcd_tot hd he, sum_mul, sum_mul]
        refine sum_congr rfl fun f _ => ?_
        by_cases hfd : f ∣ d <;> by_cases hfe : f ∣ e <;> simp [hfd, hfe, mul_assoc]
    _ = ∑ d ∈ Icc 1 z, ∑ f ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
          (Nat.totient f : ℝ) * ((if f ∣ d then w d else 0) * (if f ∣ e then w e else 0)) := by
        refine sum_congr rfl fun d _ => sum_comm
    _ = ∑ f ∈ Icc 1 z, ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
          (Nat.totient f : ℝ) * ((if f ∣ d then w d else 0) * (if f ∣ e then w e else 0)) :=
        sum_comm
    _ = ∑ f ∈ Icc 1 z, (Nat.totient f : ℝ) *
          (∑ d ∈ Icc 1 z, if f ∣ d then w d else 0) ^ 2 := by
        refine sum_congr rfl fun f _ => ?_
        simp_rw [sq, sum_mul_sum, mul_sum]

/-- Counting multiples of `m > 0` in a half-open interval `(a, b]` differs from `(b - a) / m`
by at most `1`. -/
theorem count_multiples_error {a b m : ℕ} (hab : a ≤ b) (hm : 0 < m) :
    |(∑ n ∈ Ioc a b, if m ∣ n then (1 : ℝ) else 0) - ((b : ℝ) - (a : ℝ)) / (m : ℝ)| ≤ 1 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hunion : Ioc 0 a ∪ Ioc a b = Ioc 0 b := by
    ext n
    simp only [mem_union, mem_Ioc]
    omega
  have hdisj : Disjoint (Ioc 0 a) (Ioc a b) :=
    disjoint_left.mpr fun _ h1 h2 => (mem_Ioc.mp h2).1.not_ge (mem_Ioc.mp h1).2
  have hcard : (∑ n ∈ Ioc a b, if m ∣ n then (1 : ℝ) else 0) =
      ((b / m : ℕ) : ℝ) - ((a / m : ℕ) : ℝ) := by
    have hsum_u :
        (∑ n ∈ Ioc 0 a, if m ∣ n then (1 : ℝ) else 0) +
          (∑ n ∈ Ioc a b, if m ∣ n then (1 : ℝ) else 0) =
        (∑ n ∈ Ioc 0 b, if m ∣ n then (1 : ℝ) else 0) := by
      rw [← sum_union hdisj, hunion]
    have h0a : (∑ n ∈ Ioc 0 a, if m ∣ n then (1 : ℝ) else 0) = ((a / m : ℕ) : ℝ) := by
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_one]
    have h0b : (∑ n ∈ Ioc 0 b, if m ∣ n then (1 : ℝ) else 0) = ((b / m : ℕ) : ℝ) := by
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_one]
    linarith
  rw [hcard]
  have ha_lo : ((a / m : ℕ) : ℝ) * (m : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.div_mul_le_self a m
  have ha_hi : (a : ℝ) < (((a / m : ℕ) : ℝ) + 1) * (m : ℝ) := by
    have : a < (a / m + 1) * m := by
      rw [Nat.add_mul, one_mul, Nat.mul_comm (a / m) m]
      have := Nat.mod_lt a hm
      have := Nat.div_add_mod a m
      omega
    exact_mod_cast this
  have hb_lo : ((b / m : ℕ) : ℝ) * (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.div_mul_le_self b m
  have hb_hi : (b : ℝ) < (((b / m : ℕ) : ℝ) + 1) * (m : ℝ) := by
    have : b < (b / m + 1) * m := by
      rw [Nat.add_mul, one_mul, Nat.mul_comm (b / m) m]
      have := Nat.mod_lt b hm
      have := Nat.div_add_mod b m
      omega
    exact_mod_cast this
  have h1 : (((b / m : ℕ) : ℝ) - ((a / m : ℕ) : ℝ) - ((b : ℝ) - (a : ℝ)) / (m : ℝ)) * (m : ℝ) =
      (((b / m : ℕ) : ℝ) * (m : ℝ) - (b : ℝ)) - (((a / m : ℕ) : ℝ) * (m : ℝ) - (a : ℝ)) := by
    field_simp [hmR.ne']
    ring
  apply abs_le.mpr
  constructor
  · exact le_of_mul_le_mul_right (by linarith) hmR
  · exact le_of_mul_le_mul_right (by linarith) hmR

end
end F1.ThetaLinkModel.FixedFive.Multi
