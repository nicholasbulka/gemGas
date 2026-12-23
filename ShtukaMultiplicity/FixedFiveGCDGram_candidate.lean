import ShtukaMultiplicity.FixedFiveCenteredLayers_candidate

/-!
# Fixed five. Optimal odd GCD weights and the signed discrepancy

> **STATUS: ACTIVE FRONTIER (Refined `278/125` Trapezoid Bias, Exact Odd-Support GCD Gram Minimizer `1 / H_z`, Unconditional `N³ / log N` Main-Term Saving vs. `N³ / 972` Entrywise Absolute Barrier, & Exact Cube-Root Semiprime Annihilation `SignedGramBound ↔ QuadraticUpper centeredLayers` — Zero Tensor-Network Vocabulary)**

This module imports the preceding centered-layer result unchanged. It
does not assume a growth estimate in its definitions. The last condition,
SignedGramBound, is equivalent to the open quadratic upper bound.

* The earlier 9/4 coefficient may be decreased to 278/125 with an
  additional positive 2/5 in the bias lower bound.
* gcdEnergy_odd_gap gives the exact square completion and oddOptimal
  realizes the minimum. oddMass_harmonic uses radical groups.
* splitMoment_eq preserves the signs in the progression counting errors.
  Small products of divisor indices cost at most the square root on a band.
* centeredLayers_le_gramTail isolates the weighted large-product sum and
  a main-term saving. entrywiseCost_not_quadratic excludes one particular
  triangle bound.
* After cube-root sifting, pairEnergy removes the distinct-pair contribution
  for the GCD minimizer. The alternative balancedPairWeight annihilates
  each distinct pair in the sample itself. Both constructions have a
  uniform quadratic comparison with the original centered statistic.
* signedGramBound_iff and signedGramBound_implies_RH_and_betaGRH summarize
  the conditional endgame.

Build with lake build ShtukaMultiplicity.FixedFiveGCDGram.
-/

/-! ## Refined deterministic bias -/

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset

/-- The reciprocal trapezoid error has an explicit fourth-order correction.
The difference of inverse fourth powers makes the lower bound telescope. -/
private theorem bias_reciprocal_step {a : ℝ} (ha : 0 < a) :
    (1/a^2 - 1/(a+1)^2)/12 - (1/a^4 - 1/(a+1)^4)/48 ≤
      (1/a + 1/(a+1))/2 - (Real.log (a+1) - Real.log a) := by
  let x := 1/(2*a+1)
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : x < 1 := by
    dsimp [x]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hr : (1+x)/(1-x) = (a+1)/a := by
    rw [div_eq_iff (by linarith : 1-x ≠ 0)]
    dsimp [x]
    field_simp
    ring
  have hu := Real.log_div_le_sum_range_add hx.le hx1 2
  rw [hr, Real.log_div (by positivity) ha.ne'] at hu
  norm_num [sum_range_succ] at hu
  have he : (1/a + 1/(a+1))/2 = 2*(x+x^3/3+x^5/(1-x^2)) + 4*x^3/3 := by
    have hd : 1-x^2 ≠ 0 := by nlinarith
    field_simp
    dsimp [x]
    field_simp
    ring
  have hq : (1/a^2 - 1/(a+1)^2)/12 - (1/a^4 - 1/(a+1)^4)/48 ≤ 4*x^3/3 := by
    dsimp [x]
    field_simp
    ring_nf
    nlinarith
  linarith only [he,hq,hu]

private theorem bias_reciprocal {N M : ℕ} (hn : 1 ≤ N) (hm : N ≤ M) :
    (1/(N:ℝ)^2 - 1/(M:ℝ)^2)/12 - (1/(N:ℝ)^4 - 1/(M:ℝ)^4)/48 ≤
      (∑ j ∈ Ioc N M, (1:ℝ)/(j:ℝ)) + (1/(N:ℝ) - 1/(M:ℝ))/2 -
        (Real.log (M:ℝ) - Real.log (N:ℝ)) := by
  induction M, hm using Nat.le_induction with
  | base => simp
  | succ M hm ih =>
    have hs := bias_reciprocal_step (a := (M:ℝ)) (by exact_mod_cast hn.trans hm)
    rw [sum_Ioc_succ_top hm, Nat.cast_succ]
    linarith only [ih,hs]

/-- The reciprocal trapezoid lower bound over all the layers. -/
theorem bias_trapezoid_lower {N : ℕ} (hn : 1 ≤ N) :
    2/(25*(N:ℝ)^2) - 13/(625*(N:ℝ)^4) ≤
      (∑ j ∈ Ioc N (5*N), (1:ℝ)/(j:ℝ)) + 2/(5*(N:ℝ)) - Real.log 5 := by
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have h := bias_reciprocal hn (show N ≤ 5*N by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hn0.ne',
    add_sub_cancel_right, show (1/(N:ℝ)-1/(5*(N:ℝ)))/2 = 2/(5*(N:ℝ)) by field_simp; ring,
    show (1/(N:ℝ)^2-1/(5*(N:ℝ))^2)/12 = 2/(25*(N:ℝ)^2) by field_simp; ring,
    show (1/(N:ℝ)^4-1/(5*(N:ℝ))^4)/48 = 13/(625*(N:ℝ)^4) by field_simp; ring] at h
  exact h

/-- After retaining the floor loss, the remaining error is between zero and O(1/N). -/
theorem layerBias_expansion {N : ℕ} (hn : 1 ≤ N) :
    let main := (N:ℝ)^2 - (5 * Real.log 5 / 2 - 9/5) * N + 3/5 - 1/(5*(N:ℝ)) +
      layerFloorLoss N/2
    main ≤ layerBias N ∧ layerBias N ≤ main + 13*((N:ℝ)+1)^2/(250*(N:ℝ)^3) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  dsimp only
  rw [layerBias_decomposition hn]
  have hfac : 0 ≤ 5*(N:ℝ)*((N:ℝ)+1)^2/2 := by positivity
  have he : 5*(N:ℝ)*((N:ℝ)+1)^2/2 * (2 / (25*(N:ℝ)^2)) =
      (N:ℝ)/5 + 2/5 + 1/(5*(N:ℝ)) := by field_simp; ring
  have hr : 5*(N:ℝ)*((N:ℝ)+1)^2/2 * (13/(625*(N:ℝ)^4)) =
      13*((N:ℝ)+1)^2/(250*(N:ℝ)^3) := by field_simp; ring
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_left (layer_harmonic_trapezoid hn).2 hfac]
  · linarith only [he,hr,mul_le_mul_of_nonneg_left (bias_trapezoid_lower hn) hfac]

theorem layerBias_refined {N : ℕ} (hn : 1 ≤ N) :
    (N:ℝ)^2 - (5*Real.log 5/2 - 9/5)*(N:ℝ) + 3/5 - 1/(5*(N:ℝ)) ≤ layerBias N := by
  exact (le_add_of_nonneg_right (div_nonneg (layerFloorLoss_bounds hn).1 zero_le_two)).trans
    (layerBias_expansion hn).1

private theorem bias_log_five : Real.log 5 ≤ (1006:ℝ)/625 := by
  have hu := Real.log_div_le_sum_range_add (by norm_num : (0:ℝ) ≤ 1/9)
    (by norm_num : (1:ℝ)/9 < 1) 2
  rw [show ((1:ℝ)+1/9)/(1-1/9) = 5/4 by norm_num, Real.log_div (by norm_num) (by norm_num),
    show Real.log 4 = 2 * Real.log 2 by
      simpa only [show (2:ℝ)^2 = 4 by norm_num, Nat.cast_ofNat] using Real.log_pow 2 2] at hu
  norm_num [sum_range_succ] at hu
  linarith only [hu, Real.log_two_lt_d9]

/-- The earlier coefficient 9/4 can be reduced to 278/125 = 2.224. -/
theorem layerBias_improved {N : ℕ} (hn : 1 ≤ N) :
    (N:ℝ)^2 - 278/125*(N:ℝ) + 2/5 ≤ layerBias N := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hr : 1/(5*(N:ℝ)) ≤ (1:ℝ)/5 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith only [layerBias_refined hn,hr,
    mul_le_mul_of_nonneg_right bias_log_five (by positivity : (0:ℝ) ≤ N)]

end F1.ThetaLinkModel.FixedFive.Multi

/-! ## Exact odd GCD minimum by inversion over multiples -/

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset
noncomputable section

/-- Finite quadratic form of the GCD matrix on the first z positive integers. -/
def gcdEnergy (z : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, (Nat.gcd d e:ℝ) * w d * w e

/-- The dual norm squared of evaluation at the first coordinate on odd support. -/
def oddMass (z : ℕ) : ℝ := ∑ f ∈ Icc 1 z, if Odd f then (muR f)^2 / (Nat.totient f:ℝ) else 0

/-- Finite zeta transform on the divisibility order, summing over multiples. -/
def gcdMultiples (z : ℕ) (w : ℕ → ℝ) (f : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 z, if f ∣ d then w d else 0

/-- The transposed Möbius transform, with no tail outside the box. -/
def mobiusBack (z : ℕ) (y : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 z, if d ∣ q then muR (q/d) * y q else 0

/-- Normalized minimizer of the GCD quadratic form on odd support. -/
def oddOptimal (z : ℕ) : ℕ → ℝ :=
  mobiusBack z (fun f => if Odd f then muR f / ((Nat.totient f:ℝ) * oddMass z) else 0)

theorem oddMass_one {z : ℕ} (hz : 1 ≤ z) : 1 ≤ oddMass z := by
  have h := single_le_sum (f := fun f : ℕ => if Odd f then (muR f)^2 / (Nat.totient f:ℝ) else 0)
    (fun _ _ => by dsimp only; split <;> positivity) (left_mem_Icc.mpr hz)
  simpa [muR, oddMass] using h

private theorem gcd_muR_divisor_sum (n : ℕ) :
    (∑ i ∈ n.divisors, muR i) = if n = 1 then 1 else 0 := by
  unfold muR
  rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  split <;> simp

/-- Complementary divisors q/d convert the interval f ∣ d ∣ q
into the full divisor set of q/f. -/
private theorem gcd_muR_interval_sum {z f q : ℕ} (hf : f ∈ Icc 1 z) (hq : q ∈ Icc 1 z) :
    (∑ d ∈ (Icc 1 z).filter (fun d => f ∣ d) with d ∣ q, muR (q / d)) =
      if f = q then 1 else 0 := by
  obtain ⟨hf1, _⟩ := mem_Icc.mp hf
  obtain ⟨hq1, hqz⟩ := mem_Icc.mp hq
  have hq0 : q ≠ 0 := by omega
  by_cases h : f ∣ q
  · have hqf : q / f ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hq1 h) hf1).ne'
    have he : q / f = 1 ↔ f = q := by
      refine ⟨Nat.eq_of_dvd_of_div_eq_one h, fun h' => ?_⟩
      rw [h', Nat.div_self hq1]
    simp only [← he]
    rw [← gcd_muR_divisor_sum]
    refine sum_nbij' (fun d => q/d) (fun i => q/i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      obtain ⟨hd', hdq⟩ := mem_filter.mp hd
      have hfd := (mem_filter.mp hd').2
      apply Nat.mem_divisors.mpr
      refine ⟨(Nat.dvd_div_iff_mul_dvd h).mpr ?_, hqf⟩
      exact (Nat.mul_dvd_mul_right hfd (q/d)).trans (by rw [Nat.mul_div_cancel' hdq])
    · intro i hi
      have hiq := Nat.dvd_trans (Nat.mem_divisors.mp hi).1 (Nat.div_dvd_of_dvd h)
      have hfi : f * i ∣ q := (Nat.dvd_div_iff_mul_dvd h).mp (Nat.mem_divisors.mp hi).1
      have hfd : f ∣ q / i := (Nat.dvd_div_iff_mul_dvd hiq).mpr (by rwa [Nat.mul_comm])
      have hpos := Nat.div_pos (Nat.le_of_dvd hq1 hiq) (Nat.pos_of_mem_divisors hi)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨hpos, (Nat.div_le_self _ _).trans hqz⟩, hfd⟩, Nat.div_dvd_of_dvd hiq⟩
    · exact fun d hd => Nat.div_div_self (mem_filter.mp hd).2 hq0
    · exact fun i hi => Nat.div_div_self
        ((Nat.mem_divisors.mp hi).1.trans (Nat.div_dvd_of_dvd h)) hq0
  · rw [if_neg (show f ≠ q by rintro rfl; exact h (dvd_refl _))]
    refine sum_eq_zero (fun d hd => ?_)
    obtain ⟨hd', hdq⟩ := mem_filter.mp hd
    exact (h ((mem_filter.mp hd').2.trans hdq)).elim

theorem gcdMultiples_mobiusBack {z f : ℕ} (hf : f ∈ Icc 1 z) (y : ℕ → ℝ) :
    gcdMultiples z (mobiusBack z y) f = y f := by
  unfold gcdMultiples
  rw [← sum_filter]
  unfold mobiusBack
  rw [sum_comm]
  calc
    _ = ∑ q ∈ Icc 1 z, if f = q then y q else 0 := by
      refine sum_congr rfl (fun q hq => ?_)
      rw [← sum_filter, ← sum_mul, gcd_muR_interval_sum hf hq]
      simp only [ite_mul, one_mul, zero_mul]
    _ = _ := by rw [sum_ite_eq, if_pos hf]

/-- Finite dual pairing for any real weights. -/
theorem gcdMultiples_dual {z : ℕ} (hz : 1 ≤ z) (w : ℕ → ℝ) :
    (∑ f ∈ Icc 1 z, muR f * gcdMultiples z w f) = w 1 := by
  simp only [gcdMultiples, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  calc
    _ = ∑ d ∈ Icc 1 z, if d = 1 then w d else 0 := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hd1, hdz⟩ := mem_Icc.mp hd
      have hset : (Icc 1 z).filter (fun f => f ∣ d) = d.divisors := by
        ext f
        constructor
        · exact fun h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, by omega⟩
        · intro h
          have hf := Nat.dvd_of_mem_divisors h
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,
            (Nat.le_of_dvd hd1 hf).trans hdz⟩,hf⟩
      rw [← sum_filter, ← sum_mul, hset, gcd_muR_divisor_sum]
      simp only [ite_mul, one_mul, zero_mul]
    _ = _ := by rw [sum_ite_eq', if_pos (left_mem_Icc.mpr hz)]

theorem gcdEnergy_eq (z : ℕ) (w : ℕ → ℝ) :
    gcdEnergy z w = ∑ f ∈ Icc 1 z, (Nat.totient f:ℝ) * (gcdMultiples z w f)^2 :=
  gcd_gram_eq z w

/-- A multiple of an even index cannot contribute to the odd inverse. -/
theorem oddOptimal_even (z d : ℕ) (hd : Even d) : oddOptimal z d = 0 := by
  unfold oddOptimal mobiusBack
  refine sum_eq_zero (fun q _ => ?_)
  by_cases h : d ∣ q
  · simp only [if_pos h, if_neg (Nat.not_odd_iff_even.mpr (hd.trans_dvd h)), mul_zero]
  · exact if_neg h

theorem oddOptimal_one {z : ℕ} (hz : 1 ≤ z) : oddOptimal z 1 = 1 := by
  have hM : 0 < oddMass z := zero_lt_one.trans_le (oddMass_one hz)
  rw [← gcdMultiples_dual hz (oddOptimal z)]
  calc
    _ = ∑ f ∈ Icc 1 z,
        (if Odd f then (muR f)^2 / (Nat.totient f:ℝ) else 0) / oddMass z := by
      refine sum_congr rfl fun f hf => ?_
      rw [oddOptimal, gcdMultiples_mobiusBack hf]
      split
      · rw [← mul_div_assoc, ← sq, div_mul_eq_div_div]
      · rw [mul_zero, zero_div]
    _ = _ := by
      rw [← sum_div]
      exact div_self hM.ne'

/-- Exact excess energy for any weights vanishing on even indices. -/
theorem gcdEnergy_odd_gap {z : ℕ} (hz : 1 ≤ z) (w : ℕ → ℝ)
    (hw : ∀ d, Even d → w d = 0) :
    gcdEnergy z w - (w 1)^2 / oddMass z =
      ∑ f ∈ Icc 1 z, (Nat.totient f:ℝ) *
        (gcdMultiples z w f - w 1 * gcdMultiples z (oddOptimal z) f)^2 := by
  have hM : 0 < oddMass z := zero_lt_one.trans_le (oddMass_one hz)
  symm
  calc
    _ = ∑ f ∈ Icc 1 z, ((Nat.totient f:ℝ) * (gcdMultiples z w f)^2 -
        (2*w 1 / oddMass z) * (muR f * gcdMultiples z w f) +
        ((w 1)^2 / oddMass z ^ 2) * (if Odd f then (muR f)^2 / (Nat.totient f:ℝ) else 0)) := by
      refine sum_congr rfl fun f hf => ?_
      have hφ : 0 < (Nat.totient f:ℝ) := Nat.cast_pos.mpr
        (Nat.totient_pos.mpr (mem_Icc.mp hf).1)
      rw [oddOptimal, gcdMultiples_mobiusBack hf]
      by_cases ho : Odd f
      · rw [if_pos ho, if_pos ho]
        field_simp
        ring
      · have he : gcdMultiples z w f = 0 := by
          unfold gcdMultiples
          refine sum_eq_zero fun d _ => ?_
          split
          · next h => exact hw d ((Nat.not_odd_iff_even.mp ho).trans_dvd h)
          · rfl
        rw [if_neg ho, if_neg ho, he]
        ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← gcdEnergy_eq, ← mul_sum, ← mul_sum,
        gcdMultiples_dual hz]
      change _ + ((w 1)^2 / oddMass z ^ 2) * oddMass z = _
      field_simp
      ring

/-- Lower bound with the sharp odd-support constant. -/
theorem gcdEnergy_odd_lower_bound {z : ℕ} (hz : 1 ≤ z) (w : ℕ → ℝ)
    (hw : ∀ d, Even d → w d = 0) :
    (w 1)^2 ≤ oddMass z * gcdEnergy z w := by
  have hM : 0 < oddMass z := zero_lt_one.trans_le (oddMass_one hz)
  rw [mul_comm, ← div_le_iff₀ hM, ← sub_nonneg, gcdEnergy_odd_gap hz w hw]
  exact sum_nonneg fun _ _ => by positivity

theorem gcdEnergy_oddOptimal {z : ℕ} (hz : 1 ≤ z) :
    gcdEnergy z (oddOptimal z) = 1 / oddMass z := by
  have hg := gcdEnergy_odd_gap hz _ (oddOptimal_even z)
  rw [oddOptimal_one hz, one_pow] at hg
  refine sub_eq_zero.mp (hg.trans (sum_eq_zero ?_))
  intro f _
  rw [one_mul, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]

end
end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset UniqueFactorizationMonoid
noncomputable section

/-- At a squarefree index, multiplicativity of the totient turns the
reciprocal divisor sum into the ordinary divisor sum of the totient. -/
private theorem sum_reciprocal_totient {f : ℕ} (hf : Squarefree f) :
    (∑ d ∈ f.divisors, (1:ℝ)/(Nat.totient d : ℝ)) = (f:ℝ)/(Nat.totient f : ℝ) := by
  have hpos : 0 < f := Nat.pos_of_ne_zero hf.ne_zero
  have hφ : (0:ℝ) < Nat.totient f := by exact_mod_cast Nat.totient_pos.mpr hpos
  rw [eq_div_iff hφ.ne', sum_mul]
  calc
    _ = ∑ d ∈ f.divisors, (Nat.totient (f/d) : ℝ) := by
      refine sum_congr rfl fun d hd => ?_
      have hdiv := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      have hcop := (Nat.squarefree_mul_iff.mp (hdiv.symm ▸ hf : Squarefree (d*(f/d)))).1
      have hmul := Nat.totient_mul hcop
      rw [hdiv] at hmul
      have hn : 0 < (Nat.totient d:ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd)
      rw [hmul, Nat.cast_mul]
      field_simp
    _ = _ := by rw [← Nat.cast_sum, Nat.sum_div_divisors, Nat.sum_totient]

/-- The reciprocal mass of positive integers with the same radical is at most
the reciprocal totient of that radical. Dividing each integer by its radical
reduces the range and leaves only radicals dividing the current one. -/
private theorem reciprocal_by_radical (z : ℕ) {f : ℕ} (hf : Squarefree f)
    (s : Finset ℕ) (hs : ∀ n ∈ s, 1 ≤ n ∧ n ≤ z ∧ radical n = f) :
    (∑ n ∈ s, (1:ℝ)/n) ≤ 1/(Nat.totient f:ℝ) := by
  induction z using Nat.strong_induction_on generalizing f s with
  | h z ih =>
    have hf0 : 0 < f := Nat.pos_of_ne_zero hf.ne_zero
    have hfr : (0:ℝ) < f := by exact_mod_cast hf0
    rcases s.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty]; positivity
    by_cases hf1 : f = 1
    · subst f
      have hsub : s ⊆ {1} := by
        intro n hn
        obtain ⟨h1,_,hr⟩ := hs n hn
        have h2 : ¬ 2 ≤ n := by rw [← Nat.two_le_radical_iff, hr]; omega
        exact mem_singleton.mpr (by omega)
      exact (sum_le_sum_of_subset_of_nonneg hsub (f := fun n : ℕ => (1:ℝ)/n)
        (fun _ _ _ => by positivity)).trans (by simp)
    obtain ⟨a, ha⟩ := hne
    have hz := (hs a ha).1.trans (hs a ha).2.1
    have hlt : z/f < z := Nat.div_lt_self hz (by omega)
    have hd (n : ℕ) (hn : n ∈ s) : f ∣ n :=
      (hs n hn).2.2 ▸ radical_dvd_self
    have hinj : Set.InjOn (fun n => n/f) (s : Set ℕ) := by
      intro x hx y hy hxy
      exact (Nat.mul_div_cancel' (hd x hx)).symm.trans
        ((congrArg (f * ·) hxy).trans (Nat.mul_div_cancel' (hd y hy)))
    let t := s.image fun n => n/f
    have ht (n : ℕ) (hn : n ∈ t) : 1 ≤ n ∧ n ≤ z/f ∧ radical n ∈ f.divisors := by
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
      obtain ⟨h1,hz',hr⟩ := hs m hm
      have hrad := radical_dvd_radical (Nat.div_dvd_of_dvd (hd m hm)) (by omega)
      rw [hr] at hrad
      exact ⟨Nat.div_pos (Nat.le_of_dvd h1 (hd m hm)) hf0,
        Nat.div_le_div_right hz', Nat.mem_divisors.mpr ⟨hrad,hf0.ne'⟩⟩
    calc
      _ = (1:ℝ)/f * ∑ n ∈ t, (1:ℝ)/n := by
        dsimp [t]
        rw [sum_image hinj, mul_sum]
        refine sum_congr rfl fun n hn => ?_
        rw [div_mul_div_comm, one_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (hd n hn)]
      _ ≤ (1:ℝ)/f * ∑ d ∈ f.divisors, (1:ℝ)/Nat.totient d := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← sum_fiberwise_of_maps_to (g := radical) (s := t) (t := f.divisors)
          (fun n hn => (ht n hn).2.2)]
        refine sum_le_sum fun d hdf => ?_
        have hdiv := Nat.mul_div_cancel' (Nat.mem_divisors.mp hdf).1
        have hsf := (Nat.squarefree_mul_iff.mp (hdiv.symm ▸ hf : Squarefree (d*(f/d)))).2.1
        apply ih (z/f) hlt hsf
        intro n hn
        obtain ⟨hnt,he⟩ := mem_filter.mp hn
        exact ⟨(ht n hnt).1,(ht n hnt).2.1,he⟩
      _ = _ := by rw [sum_reciprocal_totient hf]; field_simp

theorem oddMass_harmonic (z : ℕ) :
    (∑ n ∈ Icc 1 z, if Odd n then (1:ℝ)/(n:ℝ) else 0) ≤ oddMass z := by
  rw [oddMass, ← sum_filter, ← sum_filter]
  let s := (Icc 1 z).filter Odd
  have hmap (n : ℕ) (hn : n ∈ s) : radical n ∈ s := by
    obtain ⟨hI,ho⟩ := mem_filter.mp hn
    obtain ⟨h1,hz⟩ := mem_Icc.mp hI
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.radical_pos n,
      (Nat.le_of_dvd h1 radical_dvd_self).trans hz⟩,ho.of_dvd_nat radical_dvd_self⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_le_sum fun f _ => ?_
  by_cases hf : Squarefree f
  · have hμ : (muR f)^2 = 1 := by
      rw [muR, ArithmeticFunction.moebius_apply_of_squarefree hf]
      push_cast
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [hμ]
    apply reciprocal_by_radical z hf
    intro n hn
    obtain ⟨hn',he⟩ := mem_filter.mp hn
    obtain ⟨h1,hz⟩ := mem_Icc.mp (mem_filter.mp hn').1
    exact ⟨h1,hz,he⟩
  · have he : (s.filter fun n => radical n = f) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      exact hf ((mem_filter.mp hn).2 ▸ squarefree_radical)
    rw [he, sum_empty]
    positivity

end
end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi

open Finset

theorem odd_harmonic_one {z : ℕ} (hz : 1 ≤ z) :
    1 ≤ ∑ n ∈ Icc 1 z, if Odd n then (1:ℝ)/(n:ℝ) else 0 := by
  have h := single_le_sum (f := fun n : ℕ => if Odd n then (1:ℝ)/(n:ℝ) else 0)
    (fun n _ => by dsimp only; split <;> positivity) (left_mem_Icc.mpr hz)
  simpa using h

/-- At the kth odd endpoint, keep enough margin for the next even endpoint. -/
private theorem odd_harmonic_endpoint {k : ℕ} (hk : 1 ≤ k) :
    Real.log (4*(k:ℝ)+3) + 1/20 ≤
      2 * (∑ n ∈ Icc 1 (2*k-1), if Odd n then (1:ℝ)/(n:ℝ) else 0) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/15)
      (by norm_num : (1:ℝ)/15 < 1) 1
    rw [show (1+(1:ℝ)/15)/(1-1/15) = 8/7 by norm_num] at h
    norm_num [sum_range_succ] at h
    rw [Real.log_div (by norm_num) (by norm_num), show (8:ℝ) = 2^3 by norm_num,
      Real.log_pow, Nat.cast_ofNat] at h
    have h1 := odd_harmonic_one (z := 2*1-1) (by decide)
    rw [Nat.cast_one, show (4:ℝ)*1+3=7 by norm_num]
    linarith only [h1, h, Real.log_two_lt_d9]
  | succ k hk ih =>
    have hne : ¬Odd (2*k) := by
      rintro ⟨m,hm⟩
      omega
    have hodd : Odd (2*k+1) := ⟨k,rfl⟩
    have hs : (∑ n ∈ Icc 1 (2*(k+1)-1), if Odd n then (1:ℝ)/(n:ℝ) else 0) =
        (∑ n ∈ Icc 1 (2*k-1), if Odd n then (1:ℝ)/(n:ℝ) else 0) + 1/(2*(k:ℝ)+1) := by
      rw [show 2*(k+1)-1 = (2*k-1+1)+1 by omega, sum_Icc_succ_top (by omega),
        sum_Icc_succ_top (by omega), show 2*k-1+1=2*k by omega, if_neg hne, if_pos hodd, add_zero]
      push_cast
      rfl
    rw [hs, mul_add, Nat.cast_succ]
    refine le_trans ?_ (add_le_add_left ih _)
    rw [← sub_le_iff_le_add', add_sub_add_right_eq_sub, ← Real.log_div (by positivity) (by positivity)]
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    field_simp
    linarith

/-- The odd harmonic mass retains a uniform positive margin. -/
theorem odd_harmonic_strict (t : ℕ) (ht : 2 ≤ t) :
    Real.log (t:ℝ) + 1/20 ≤ 2 * (∑ n ∈ Icc 1 (t/2), if Odd n then (1:ℝ)/(n:ℝ) else 0) := by
  let k := (t/2+1)/2
  have hk : 1 ≤ k := by unfold k; omega
  have htk : t ≤ 4*k+3 := by unfold k; omega
  have hk' : 2*k-1 ≤ t/2 := by unfold k; omega
  have ht' : 0 < t := by omega
  refine (add_le_add_left (Real.log_le_log (by positivity : (0:ℝ) < t) (by exact_mod_cast htk :
    (t:ℝ) ≤ 4*(k:ℝ)+3)) _).trans ((odd_harmonic_endpoint hk).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hk')
    fun _ _ _ => by split <;> positivity

theorem odd_harmonic_log (t : ℕ) (ht : 2 ≤ t) :
    Real.log (t:ℝ) ≤ 2 * (∑ n ∈ Icc 1 (t/2), if Odd n then (1:ℝ)/(n:ℝ) else 0) :=
  (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/20)).trans (odd_harmonic_strict t ht)

end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset
noncomputable section

/-- For odd squarefree multiples q of d, all pairs (q,a) with a dividing d
give distinct quotients q/a. The local mass splits according to the totients
of the divisors a. -/
theorem oddMass_multiples_le (z d : ℕ) :
    (∑ q ∈ (Icc 1 z).filter (fun q => d ∣ q ∧ Odd q ∧ Squarefree q),
      (d:ℝ)/(Nat.totient q:ℝ)) ≤ oddMass z := by
  let S := (Icc 1 z).filter (fun q => d ∣ q ∧ Odd q ∧ Squarefree q)
  let G : ℕ × ℕ → ℕ := fun v => v.1 / v.2
  let M : ℕ → ℝ := fun t => if Odd t then (muR t)^2 / (Nat.totient t:ℝ) else 0
  have hpair {q a : ℕ} (hq : q ∈ S) (ha : a ∈ d.divisors) :
      a ∣ q ∧ a.Coprime (q/a) := by
    have hdiv := (Nat.dvd_of_mem_divisors ha).trans (mem_filter.mp hq).2.1
    refine ⟨hdiv, Nat.coprime_of_squarefree_mul ?_⟩
    rw [Nat.mul_div_cancel' hdiv]
    exact (mem_filter.mp hq).2.2.2
  have hsub : (S ×ˢ d.divisors).image G ⊆ Icc 1 z := by
    intro t ht
    obtain ⟨⟨q,a⟩, hv, rfl⟩ := mem_image.mp ht
    obtain ⟨hq,ha⟩ := mem_product.mp hv
    obtain ⟨hq₁,hqz⟩ := mem_Icc.mp (mem_filter.mp hq).1
    have haq := (hpair hq ha).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq₁ haq) (Nat.pos_of_mem_divisors ha),
      (Nat.div_le_self _ _).trans hqz⟩
  have hinj : Set.InjOn G ↑(S ×ˢ d.divisors) := by
    rintro ⟨q,a⟩ hqa ⟨r,b⟩ hrb he
    obtain ⟨hq,ha⟩ := mem_product.mp hqa
    obtain ⟨hr,hb⟩ := mem_product.mp hrb
    change q/a = r/b at he
    obtain ⟨haq,hca⟩ := hpair hq ha
    obtain ⟨hbr,hcb⟩ := hpair hr hb
    have hab : a ∣ b := by
      apply hca.dvd_of_dvd_mul_right
      rw [he, Nat.mul_div_cancel' hbr]
      exact (Nat.dvd_of_mem_divisors ha).trans (mem_filter.mp hr).2.1
    have hba : b ∣ a := by
      apply hcb.dvd_of_dvd_mul_right
      rw [← he, Nat.mul_div_cancel' haq]
      exact (Nat.dvd_of_mem_divisors hb).trans (mem_filter.mp hq).2.1
    obtain rfl := Nat.dvd_antisymm hab hba
    have he' := congrArg (fun t => a * t) he
    dsimp only at he'
    rw [Nat.mul_div_cancel' haq,Nat.mul_div_cancel' hbr] at he'
    exact Prod.ext he' rfl
  calc
    _ = ∑ t ∈ (S ×ˢ d.divisors).image G, M t := by
      rw [sum_image hinj, sum_product]
      refine sum_congr rfl (fun q hq => ?_)
      have hq' := (mem_filter.mp hq).2
      have hq₁ := (mem_Icc.mp (mem_filter.mp hq).1).1
      have hφ : 0 < (Nat.totient q:ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr hq₁)
      rw [div_eq_iff hφ.ne', sum_mul]
      calc
        _ = ∑ a ∈ d.divisors, (Nat.totient a:ℝ) := by rw [← Nat.cast_sum, Nat.sum_totient]
        _ = _ := by
          refine sum_congr rfl (fun a ha => ?_)
          obtain ⟨haq,hcop⟩ := hpair hq ha
          have hmul := Nat.totient_mul hcop
          rw [Nat.mul_div_cancel' haq] at hmul
          have ht : Squarefree (q/a) :=
            Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd haq) hq'.2.2
          have hμ : (muR (q/a))^2 = 1 := by
            unfold muR
            exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree ht
          have hto := hq'.2.1.of_dvd_nat (Nat.div_dvd_of_dvd haq)
          have hτ : (0:ℝ) < Nat.totient (q/a) :=
            Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero ht.ne_zero))
          dsimp only [M,G]
          rw [if_pos hto, hμ, hmul, Nat.cast_mul]
          field_simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
      dsimp only [M]; split <;> positivity

/-- Every coefficient of the optimal square majorant has absolute value ≤ 1. -/
theorem oddOptimal_scaled_le {z : ℕ} (hz : 1 ≤ z) (d : ℕ) :
    |(d:ℝ) * oddOptimal z d| ≤ 1 := by
  have hM := zero_lt_one.trans_le (oddMass_one hz)
  unfold oddOptimal mobiusBack
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ Icc 1 z, if d ∣ q ∧ Odd q ∧ Squarefree q then
        (d:ℝ)/(Nat.totient q:ℝ) / oddMass z else 0 := by
      refine sum_le_sum fun q hq => ?_
      by_cases hd : d ∣ q
      · by_cases ho : Odd q
        · by_cases hs : Squarefree q
          · have hμ : |muR q| = 1 := by
              unfold muR
              exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs
            have ht := Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hd) hs
            have hμ' : |muR (q/d)| = 1 := by
              unfold muR
              exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree ht
            simp only [hd, ho, hs, and_self, if_true, abs_mul, abs_div, hμ, hμ',
              abs_of_pos hM, Nat.abs_cast, ← mul_div_assoc, mul_one, div_div]
            exact le_rfl
          · have hμ : muR q = 0 := by simp [muR,
              ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
            simp [hd,ho,hs,hμ]
        · simp [hd,ho]
      · simp [hd]
    _ ≤ 1 := by
      rw [← sum_filter, ← sum_div, div_le_iff₀ hM, one_mul]
      exact oddMass_multiples_le z d

end
end F1.ThetaLinkModel.FixedFive.Multi

/-! ## Signed moment and the small-product estimate -/

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset

/-- Count multiples of l in the split residue class of a half-open interval. -/
noncomputable def splitCount (a b l : ℕ) : ℝ :=
  ∑ n ∈ Ioc a b, if n % 4 = 1 ∧ l ∣ n then (1:ℝ) else 0

/-- For odd l, a single shift takes the target class to zero modulo 4l.
The shift is independent of both endpoints. -/
theorem splitCount_shift {l : ℕ} (hl : Odd l) :
    ∃ s : ℕ, ∀ a b : ℕ, splitCount a b l =
      ∑ n ∈ Ioc (a+s) (b+s), if 4*l ∣ n then (1:ℝ) else 0 := by
  have hc : Nat.Coprime 4 l := (Nat.coprime_two_left.mpr hl).pow_left 2
  obtain ⟨s,hs,hs'⟩ : ∃ s : ℕ, s % 4 = 3 ∧ l ∣ s := by
    rcases hl with ⟨k,hk⟩
    by_cases h : l % 4 = 3
    · exact ⟨l,h,dvd_refl _⟩
    · exact ⟨l*3, by omega, dvd_mul_right _ _⟩
  have hd (n : ℕ) : n % 4 = 1 ∧ l ∣ n ↔ 4*l ∣ n+s := by
    have h4 : n % 4 = 1 ↔ 4 ∣ n+s := by omega
    rw [h4, Nat.dvd_add_iff_left hs']
    exact ⟨fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩⟩
  refine ⟨s, fun a b => ?_⟩
  unfold splitCount
  refine sum_nbij' (fun n => n+s) (fun n => n-s) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_Ioc] at hn ⊢
    omega
  · intro n hn
    simp only [mem_Ioc] at hn ⊢
    omega
  · intro n _
    exact Nat.add_sub_cancel _ _
  · intro n hn
    simp only [mem_Ioc] at hn
    exact Nat.sub_add_cancel (by omega : s ≤ n)
  · intro n _
    simp only [hd]

/-- Counting the split residue class only costs a unit of endpoint error. -/
theorem splitCount_error {a b l : ℕ} (hab : a ≤ b) (hl : Odd l) :
    |splitCount a b l - ((b:ℝ)-a)/(4*(l:ℝ))| ≤ 1 := by
  obtain ⟨s,hs⟩ := splitCount_shift hl
  have hl0 : 0 < l := by rcases hl with ⟨_, _⟩; omega
  have h := count_multiples_error (Nat.add_le_add_right hab s)
    (by positivity : 0 < 4*l)
  rw [hs]
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_sub_add_right_eq_sub] using h

end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset
noncomputable section

/-- A divisor sample with the scaling adapted to the GCD matrix. -/
def divisorSample (z : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 z, if d ∣ n then (d:ℝ)*w d else 0

/-- Second moment restricted to the rational progression 1 mod 4. -/
def splitMoment (a b z : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ n ∈ (Ioc a b).filter (fun n => n % 4 = 1), (divisorSample z w n)^2

/-- Signed error retaining the correlation between distinct pairs of divisors. -/
def splitRemainder (a b z : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
    (splitCount a b (Nat.lcm d e) - ((b:ℝ)-a)/(4*(Nat.lcm d e:ℝ))) *
      ((d:ℝ)*w d * ((e:ℝ)*w e))

theorem divisorSample_prime {z p : ℕ} (hz : 1 ≤ z) (hp : p.Prime) (hlt : z < p)
    {w : ℕ → ℝ} (hw : w 1 = 1) : divisorSample z w p = 1 := by
  unfold divisorSample
  rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hz⟩)]
  · simp [hw]
  · intro d hd hd1
    exact if_neg fun h => ((mem_Icc.mp hd).2.trans_lt hlt).ne
      (((Nat.dvd_prime hp).mp h).resolve_left hd1)

/-- Exact decomposition of the sample moment into the common-multiple
density and the signed boundary term. -/
theorem splitMoment_eq (a b z : ℕ) (w : ℕ → ℝ) :
    splitMoment a b z w = ((b:ℝ)-a)/4 * gcdEnergy z w + splitRemainder a b z w := by
  have hsum : splitMoment a b z w =
      ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
        splitCount a b (Nat.lcm d e) * ((d:ℝ)*w d * ((e:ℝ)*w e)) := by
    unfold splitMoment divisorSample
    simp_rw [sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_filter, splitCount, sum_mul]
    refine sum_congr rfl fun n _ => ?_
    by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [Nat.lcm_dvd_iff, hd, he]
  rw [hsum, gcdEnergy, splitRemainder, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have hl : (0:ℝ) < Nat.lcm d e := by
    exact_mod_cast Nat.lcm_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1
  have hde : (d:ℝ) * (e:ℝ) = (Nat.gcd d e:ℝ) * (Nat.lcm d e:ℝ) := by
    exact_mod_cast (Nat.gcd_mul_lcm d e).symm
  rw [mul_mul_mul_comm (d:ℝ) _ (e:ℝ), hde]
  field_simp
  ring

/-- A direct absolute majorant for the signed error when the weight is
supported on odd divisors. -/
theorem splitRemainder_abs_le {a b : ℕ} (hab : a ≤ b) (z : ℕ) (w : ℕ → ℝ)
    (hw : ∀ d : ℕ, Even d → w d = 0) :
    |splitRemainder a b z w| ≤ (∑ d ∈ Icc 1 z, |(d:ℝ)*w d|)^2 := by
  rw [splitRemainder, sq, sum_mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rcases Nat.even_or_odd d with hd|hd
  · simp [hw d hd]
  rcases Nat.even_or_odd e with he|he
  · simp [hw e he]
  have hl : Odd (Nat.lcm d e) :=
    Odd.of_dvd_nat (hd.mul he) (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  rw [abs_mul, abs_mul]
  exact mul_le_of_le_one_left (by positivity) (splitCount_error hab hl)

end
end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset
noncomputable section

/-- Cutoff for discarding divisor pairs by their product. -/
def productCut (t : ℕ) : ℕ := ⌊Real.sqrt t / (1+Real.log (t:ℝ))^2⌋₊

/-- The signed remainder from pairs strictly above the product cutoff. -/
def tailRemainder (a b z : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
    if d*e ≤ productCut b then 0 else
      (splitCount a b (Nat.lcm d e) - ((b:ℝ)-a)/(4*(Nat.lcm d e:ℝ))) *
        ((d:ℝ)*w d * ((e:ℝ)*w e))

private theorem reciprocal_prefix_upper {b : ℕ} (hb : 1 ≤ b) :
    (∑ d ∈ Icc 1 b, (d:ℝ)⁻¹) ≤ 1 + Real.log (b:ℝ) := by
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    have h := Real.log_le_sub_one_of_pos
      (show (0:ℝ) < (b:ℝ)/(b+1) by positivity)
    rw [Real.log_div hb'.ne' (by positivity),
      show (b:ℝ)/(b+1) - 1 = -((b:ℝ)+1)⁻¹ by field_simp; ring] at h
    rw [sum_Icc_succ_top (Nat.succ_pos _), Nat.cast_succ]
    linarith only [h, ih]

private theorem hyperbola_count_le (B : ℕ) {b z : ℕ} (hb : 1 ≤ b) (hz : z ≤ b) :
    (∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, if d*e ≤ B then (1:ℝ) else 0) ≤
      (B:ℝ) * (1+Real.log (b:ℝ)) := by
  calc
    _ ≤ ∑ d ∈ Icc 1 z, (B:ℝ) * (d:ℝ)⁻¹ := by
      refine sum_le_sum fun d hd => ?_
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      have hsub : (Icc 1 z).filter (fun e => d*e ≤ B) ⊆ Icc 1 (B/d) := by
        intro e he
        obtain ⟨he, hde⟩ := mem_filter.mp he
        exact mem_Icc.mpr ⟨(mem_Icc.mp he).1, (Nat.le_div_iff_mul_le hd0).mpr
          ((Nat.mul_comm e d).le.trans hde)⟩
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← div_eq_mul_inv]
      have hc := card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
      exact (Nat.cast_le.mpr hc).trans Nat.cast_div_le
    _ ≤ _ := by
      rw [← mul_sum]
      have hsub : Icc 1 z ⊆ Icc 1 b := fun d hd =>
        mem_Icc.mpr ⟨(mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans hz⟩
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
          (reciprocal_prefix_upper hb)) (by positivity)

/-- The discarded pairs cost at most the square root of the upper endpoint
after including the logarithmic weight. No cancellation between different
divisor pairs is needed for this part. -/
theorem small_pairs_abs {a b : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) (z : ℕ) (hz : z ≤ b)
    (w : ℕ → ℝ) (hw : ∀ d, Even d → w d = 0)
    (h₁ : ∀ d ∈ Finset.Icc 1 z, |(d:ℝ)*w d| ≤ 1) :
    |Real.log (b:ℝ) * (splitRemainder a b z w - tailRemainder a b z w)| ≤
      Real.sqrt (b:ℝ) := by
  have hlog := Real.log_nonneg (by exact_mod_cast hb : (1:ℝ) ≤ b)
  have hsmall : |splitRemainder a b z w - tailRemainder a b z w| ≤
      (productCut b:ℝ) * (1+Real.log (b:ℝ)) := by
    refine le_trans ?_ (hyperbola_count_le (productCut b) hb hz)
    rw [splitRemainder, tailRemainder, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
    by_cases hde : d*e ≤ productCut b
    · rw [if_pos hde, if_pos hde, sub_zero]
      rcases Nat.even_or_odd d with h|h
      · simp [hw d h]
      rcases Nat.even_or_odd e with h'|h'
      · simp [hw e h']
      have hl : Odd (Nat.lcm d e) :=
        Odd.of_dvd_nat (h.mul h') (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      rw [abs_mul, abs_mul]
      exact mul_le_one₀ (splitCount_error hab hl) (by positivity)
        (mul_le_one₀ (h₁ d hd) (abs_nonneg _) (h₁ e he))
    · simp [hde]
  rw [abs_mul, abs_of_nonneg hlog]
  have hcut : (productCut b : ℝ) ≤ Real.sqrt b / (1+Real.log (b:ℝ))^2 :=
    Nat.floor_le (by positivity)
  calc
    _ ≤ (1+Real.log (b:ℝ)) * ((productCut b : ℝ) * (1+Real.log (b:ℝ))) :=
      mul_le_mul (by linarith only) hsmall (abs_nonneg _) (by positivity)
    _ = (productCut b : ℝ) * (1+Real.log (b:ℝ))^2 := by ring
    _ ≤ _ := (le_div_iff₀ (by positivity)).mp hcut

end
end F1.ThetaLinkModel.FixedFive.Multi

/-! ## Sifting and summing the bands of each layer -/

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset
noncomputable section

/-- Logarithmic split-prime mass on a half-open dyadic band. -/
def bandTheta (t : ℕ) : ℝ :=
  ∑ p ∈ (Ioc (t/2) t).filter (fun p => p.Prime ∧ p % 4 = 1), Real.log (p:ℝ)

/-- Logarithmically weighted sample moment after removing factors up to y. -/
def siftLog (t y : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ n ∈ (Ioc (t/2) t).filter (fun n => n%4=1 ∧ Nat.Coprime n y.factorial),
    Real.log (n:ℝ) * (divisorSample (t/2) w n)^2

private theorem siftTerm_nonneg {t n : ℕ} (hn : n ∈ Ioc (t/2) t) (w : ℕ → ℝ) :
    0 ≤ Real.log (n:ℝ) * (divisorSample (t/2) w n)^2 := by
  have h1 : 1 ≤ n := (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1
  exact mul_nonneg (Real.log_nonneg (by exact_mod_cast h1)) (sq_nonneg _)

theorem siftLog_antitone {y v : ℕ} (t : ℕ) (w : ℕ → ℝ) (hy : y ≤ v) :
    siftLog t v w ≤ siftLog t y w := by
  unfold siftLog
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ hn _ => siftTerm_nonneg (mem_filter.mp hn).1 w
  intro n hn
  obtain ⟨hI,hmod,hcop⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hI,hmod,hcop.of_dvd_right (Nat.factorial_dvd_factorial hy)⟩

private theorem bandTheta_normalized {t : ℕ} (ht : 2 ≤ t)
    {w : ℕ → ℝ} (hw : w 1 = 1) :
    bandTheta t =
      ∑ p ∈ (Ioc (t/2) t).filter (fun p => p.Prime ∧ p % 4 = 1),
        Real.log (p:ℝ) * (divisorSample (t/2) w p)^2 := by
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hI,hp',_⟩ := mem_filter.mp hp
  rw [divisorSample_prime (by omega : 1 ≤ t/2) hp' (mem_Ioc.mp hI).1 hw, one_pow, mul_one]

private theorem bandPrime_survives {t y : ℕ} (hy : y ≤ t/2) :
    (Ioc (t/2) t).filter (fun p => p.Prime ∧ p % 4 = 1) ⊆
      (Ioc (t/2) t).filter (fun n => n%4=1 ∧ Nat.Coprime n y.factorial) := by
  intro p hp
  obtain ⟨hI,hp',hmod⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hI,hmod,hp'.coprime_iff_not_dvd.mpr ?_⟩
  have hlt := hy.trans_lt (mem_Ioc.mp hI).1
  clear hy
  induction y with
  | zero => simpa using hp'.not_dvd_one
  | succ y ih =>
    rw [Nat.factorial_succ, hp'.dvd_mul]
    exact not_or.mpr ⟨fun h => hlt.not_ge (Nat.le_of_dvd (Nat.succ_pos y) h), ih (by omega)⟩

/-- Every prime in the band survives and the remaining summands are nonnegative. -/
theorem bandTheta_le_siftLog {t y : ℕ} (ht : 2 ≤ t) (hy : y ≤ t/2)
    {w : ℕ → ℝ} (hw : w 1 = 1) : bandTheta t ≤ siftLog t y w := by
  rw [bandTheta_normalized ht hw, siftLog]
  exact sum_le_sum_of_subset_of_nonneg (bandPrime_survives hy)
    fun _ hn _ => siftTerm_nonneg (mem_filter.mp hn).1 w

/-- Sifting through the square root removes every composite in the band.
All larger sieve levels through the midpoint retain the same sum. -/
theorem siftLog_exact {t y : ℕ} (ht : 2 ≤ t) (hl : Nat.sqrt t ≤ y) (hy : y ≤ t/2)
    {w : ℕ → ℝ} (hw : w 1 = 1) : siftLog t y w = bandTheta t := by
  rw [bandTheta_normalized ht hw, siftLog]
  refine sum_congr (Subset.antisymm ?_ (bandPrime_survives hy)) (fun _ _ => rfl)
  intro n hn
  obtain ⟨hI,hmod,hcop⟩ := mem_filter.mp hn
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hI
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,?_,hmod⟩
  by_contra h
  have hfac : Nat.minFac n ≤ Nat.sqrt t :=
    Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) h).trans hhi)
  have hd := Nat.dvd_factorial (Nat.minFac_pos n) (hfac.trans hl)
  have hg := Nat.dvd_gcd (Nat.minFac_dvd n) hd
  rw [hcop.gcd_eq_one] at hg
  exact (Nat.minFac_prime (by omega : n ≠ 1)).not_dvd_one hg

theorem siftLog_sqrt {t : ℕ} (ht : 2 ≤ t) {w : ℕ → ℝ} (hw : w 1 = 1) :
    siftLog t (Nat.sqrt t) w = bandTheta t := by
  refine siftLog_exact ht le_rfl ?_ hw
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  by_cases h : Nat.sqrt t ≤ 1
  · omega
  · refine le_trans ?_ (Nat.sqrt_le' t)
    nlinarith

end
end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi

/-- Dyadic accumulation through every positive shell with upper endpoint at least two. -/
noncomputable def halves (F : ℕ → ℝ) (t : ℕ) : ℝ :=
  if t < 2 then 0 else F t + halves F (t/2)
termination_by t
decreasing_by omega

theorem halves_mono {F G : ℕ → ℝ} (h : ∀ t : ℕ, 2 ≤ t → F t ≤ G t) (t : ℕ) :
    halves F t ≤ halves G t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [halves.eq_def F t, halves.eq_def G t]
    split
    · exact le_rfl
    · exact add_le_add (h t (by omega)) (ih (t/2) (by omega))

theorem halves_sub (F G : ℕ → ℝ) (t : ℕ) :
    halves (fun n => F n - G n) t = halves F t - halves G t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [halves.eq_def (fun n => F n - G n) t, halves.eq_def F t, halves.eq_def G t]
    split
    · simp
    · rw [ih (t/2) (by omega)]
      ring

/-- The geometric tail costs at most four times the first square root. -/
theorem halves_sqrt (t : ℕ) :
    halves (fun n => Real.sqrt (n:ℝ)) t ≤ 4 * Real.sqrt (t:ℝ) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [halves]
    split
    · positivity
    · have hle : ((t/2 : ℕ):ℝ) * 2 ≤ (t:ℝ) := by exact_mod_cast Nat.div_mul_le_self t 2
      have hs : Real.sqrt ((t/2 : ℕ):ℝ) ≤ 3/4 * Real.sqrt (t:ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith [show (0:ℝ) ≤ t by positivity]
      linarith only [hs,ih (t/2) (by omega)]

theorem halves_nonneg {F : ℕ → ℝ} (h : ∀ n : ℕ, 2 ≤ n → 0 ≤ F n) (t : ℕ) :
    0 ≤ halves F t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [halves]
    split
    · exact le_rfl
    · exact add_nonneg (h t (by omega)) (ih (t/2) (by omega))

theorem halves_inc {F : ℕ → ℝ} (h : ∀ n : ℕ, 2 ≤ n → 0 ≤ F n) {t : ℕ} (ht : 2 ≤ t) :
    F t ≤ halves F t := by
  rw [halves, if_neg (not_lt.mpr ht)]
  exact le_add_of_nonneg_right (halves_nonneg h _)

end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
noncomputable section
open Finset

/-- Width of the integer band (floor(t/2),t]. -/
def bandWidth (t : ℕ) : ℝ := (t:ℝ) - ((t/2:ℕ):ℝ)

/-- Minimum of the density contribution, multiplied by the logarithmic
upper weight on the band, subtracted from the desired half-density. -/
def densitySaving (t : ℕ) : ℝ :=
  bandWidth t / 2 - Real.log (t:ℝ) * (bandWidth t / 4 * (1 / oddMass (t/2)))

/-- The signed common-multiple rounding error, weighted by the two optimal
coefficients. Only pairs above the explicit product cutoff remain. -/
def gramTail (t : ℕ) : ℝ :=
  Real.log (t:ℝ) * tailRemainder (t/2) t (t/2) (oddOptimal (t/2))

/-- The nonnegative excess in the second moment over a logarithmically
weighted sample after removing multiples of primes through y. -/
def momentSaving (t y : ℕ) : ℝ :=
  Real.log (t:ℝ) * splitMoment (t/2) t (t/2) (oddOptimal (t/2)) -
    siftLog t y (oddOptimal (t/2))

/-- Combined cost after both savings, still a signed quantity. -/
def netGram (level : ℕ → ℕ) (t : ℕ) : ℝ :=
  gramTail t - densitySaving t - momentSaving t (level t)

/-- The main term has the correct leading coefficient, with a strict
explicit saving on every band. -/
theorem densitySaving_lower {t : ℕ} (ht : 2 ≤ t) :
    (t:ℝ) / (4 * (1 + 20 * Real.log (t:ℝ))) ≤ densitySaving t := by
  have hL : 0 ≤ Real.log (t:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
  have hH := (odd_harmonic_strict t ht).trans
    (mul_le_mul_of_nonneg_left (oddMass_harmonic (t/2)) (by norm_num))
  have hpos : 0 < oddMass (t/2) := by linarith
  have ha : 2 * ((t/2:ℕ):ℝ) ≤ t := by exact_mod_cast (show 2 * (t/2) ≤ t by omega)
  have hw : (t:ℝ)/2 ≤ bandWidth t := by unfold bandWidth; linarith
  have hw0 : 0 ≤ bandWidth t := le_trans (by positivity) hw
  have hf : 1 / (1+20*Real.log (t:ℝ)) ≤
      1 - Real.log (t:ℝ) / (2 * oddMass (t/2)) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hH hL]
  calc
    _ = (t:ℝ)/4 * (1 / (1+20*Real.log (t:ℝ))) := by field_simp
    _ ≤ bandWidth t / 2 * (1 - Real.log (t:ℝ) / (2 * oddMass (t/2))) :=
      mul_le_mul (by linarith only [hw]) hf (by positivity) (by positivity)
    _ = _ := by unfold densitySaving; ring

theorem densitySaving_nonneg {t : ℕ} (ht : 2 ≤ t) : 0 ≤ densitySaving t := by
  have hL := Real.log_nonneg (show (1:ℝ) ≤ t by exact_mod_cast (show 1 ≤ t by omega))
  exact le_trans (by positivity) (densitySaving_lower ht)

theorem momentSaving_nonneg {t : ℕ} (ht : 2 ≤ t) (y : ℕ) :
    0 ≤ momentSaving t y := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ t by exact_mod_cast (show 1 ≤ t by omega))
  unfold momentSaving splitMoment siftLog
  rw [sub_nonneg, mul_sum]
  refine le_trans (b := ∑ n ∈ (Ioc (t/2) t).filter
    (fun n => n%4 = 1 ∧ Nat.Coprime n y.factorial),
    Real.log (t:ℝ) * (divisorSample (t/2) (oddOptimal (t/2)) n)^2) ?_ ?_
  · refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    obtain ⟨hl',hu⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hu)
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.1⟩

theorem netGram_antitone {u v : ℕ → ℕ} (huv : ∀ t, u t ≤ v t) (t : ℕ) :
    netGram v t ≤ netGram u t := by
  unfold netGram momentSaving
  exact sub_le_sub_left (sub_le_sub_left (siftLog_antitone _ _ (huv t)) _) _

/-- After completing the square, only the short-product contribution has
been discarded. This estimate is uniform in the chosen projection level. -/
theorem netGram_band_error {t : ℕ} (ht : 2 ≤ t) (level : ℕ → ℕ) :
    |siftLog t (level t) (oddOptimal (t/2)) - bandWidth t / 2 - netGram level t| ≤
      Real.sqrt (t:ℝ) := by
  have hz : 1 ≤ t/2 := by omega
  have h := small_pairs_abs (a := t/2) (b := t) (by omega) (by omega)
    (t/2) (by omega) _ (oddOptimal_even (t/2)) (fun d _ => oddOptimal_scaled_le hz d)
  unfold netGram gramTail densitySaving momentSaving
  rw [splitMoment_eq, gcdEnergy_oddOptimal hz]
  unfold bandWidth
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  ring

/-- The one-sided estimate is available for every level up to the midpoint. -/
theorem bandTheta_le_netGram {t : ℕ} (ht : 2 ≤ t) (level : ℕ → ℕ) (hy : level t ≤ t/2) :
    bandTheta t - bandWidth t/2 ≤ netGram level t + Real.sqrt (t:ℝ) := by
  have hp := bandTheta_le_siftLog ht hy (oddOptimal_one (by omega : 1 ≤ t/2))
  linarith only [hp, (abs_le.mp (netGram_band_error ht level)).2]

theorem netGram_sqrt_le_bandTheta {t : ℕ} (ht : 2 ≤ t) :
    netGram Nat.sqrt t - (bandTheta t - bandWidth t/2) ≤ Real.sqrt (t:ℝ) := by
  have h := (abs_le.mp (netGram_band_error ht Nat.sqrt)).1
  rw [siftLog_sqrt ht (oddOptimal_one (by omega : 1 ≤ t/2))] at h
  linarith only [h]

theorem sqrt_le_half {t : ℕ} (ht : 2 ≤ t) : Nat.sqrt t ≤ t/2 := by
  apply Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
  have h := Nat.sqrt_le' t
  by_cases hs : Nat.sqrt t ≤ 1
  · omega
  nlinarith

end
end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset
noncomputable section

def bandDefect (t : ℕ) := bandTheta t - bandWidth t / 2

/-- Telescoping the bands stops at one. Exactly t−1 integers contribute
to the subtraction of half the width. -/
theorem bandDefect_halves {t : ℕ} (ht : 1 ≤ t) :
    halves bandDefect t =
      (∑ p ∈ (Icc 1 t).filter (fun p => p.Prime ∧ p % 4 = 1), Real.log (p:ℝ)) -
        ((t:ℝ)-1)/2 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [halves]
    split
    · have : t = 1 := by omega
      subst t
      simp [Finset.filter_singleton, show ¬Nat.Prime 1 by decide]
    · have hle : t/2 ≤ t := by omega
      have hs : Icc 1 t = Icc 1 (t/2) ∪ Ioc (t/2) t := by
        ext p
        simp only [mem_Icc,mem_union,mem_Ioc]
        omega
      have hd : Disjoint (Icc 1 (t/2)) (Ioc (t/2) t) := by
        apply disjoint_left.mpr
        intro i ha hb
        exact (mem_Ioc.mp hb).1.not_ge (mem_Icc.mp ha).2
      rw [ih (t/2) (by omega) (by omega),hs,filter_union,
        sum_union (hd.mono (filter_subset _ _) (filter_subset _ _))]
      unfold bandDefect bandTheta bandWidth
      ring

/-- Contributions from powers beyond the split rational primes are bounded
by the square root of the layer cutoff. -/
theorem cutoff_vs_halves {t : ℕ} (ht : 1 ≤ t) :
    halves bandDefect t - 1/2 ≤ cutoffError t ∧
    cutoffError t ≤ halves bandDefect t + 12 * Real.sqrt (t:ℝ) := by
  rw [bandDefect_halves ht, cutoffError]
  have hl : Real.log 4 ≤ 3/2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  constructor
  · linarith only [splitLCM_log_lower t]
  · linarith only [splitLCM_log_linear t,
      mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (t:ℝ))]

/-- Evaluate a band function on precisely the indices appearing in the
determinant product and all their successive halvings. -/
def layerSum (N : ℕ) (F : ℕ → ℝ) :=
  ∑ j ∈ Ioc N (5*N), halves F (layerCut N j)

theorem layerSum_sub (N : ℕ) (F G : ℕ → ℝ) :
    layerSum N (fun t => F t - G t) = layerSum N F - layerSum N G := by
  simp only [layerSum, halves_sub, sum_sub_distrib]

theorem layerSum_mono {F G : ℕ → ℝ} (h : ∀ t : ℕ, 2 ≤ t → F t ≤ G t) (N : ℕ) :
    layerSum N F ≤ layerSum N G :=
  sum_le_sum fun _ _ => halves_mono h _

theorem layerCut_lower {N j : ℕ} (hj : j ∈ Ioc N (5*N)) : (N+1)^2 ≤ layerCut N j := by
  apply (Nat.le_div_iff_mul_le ((Nat.zero_le N).trans_lt (mem_Ioc.mp hj).1)).mpr
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (mem_Ioc.mp hj).2

theorem layerCut_size {N j : ℕ} (hn : 1 ≤ N) (hj : j ∈ Ioc N (5*N)) :
    2 ≤ layerCut N j ∧ Real.sqrt (layerCut N j:ℝ) ≤ 5 * (N:ℝ) := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hu : (layerCut N j : ℝ) ≤ 5 * ((N:ℝ)+1)^2 := by exact_mod_cast layerCut_le hj
  exact ⟨le_trans (by nlinarith : 2 ≤ (N+1)^2) (layerCut_lower hj),
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩⟩

private theorem layer_sum_bound {N : ℕ} (hn : 1 ≤ N) (F G : ℕ → ℝ)
    (K : ℝ) (hk : 0 ≤ K)
    (h : ∀ t : ℕ, 2 ≤ t → F t ≤ G t + K * Real.sqrt (t:ℝ)) :
    (∑ j ∈ Ioc N (5*N), F (layerCut N j)) ≤
    (∑ j ∈ Ioc N (5*N), G (layerCut N j)) + 20 * K * (N:ℝ)^2 := by
  rw [← sub_le_iff_le_add', ← sum_sub_distrib]
  refine (sum_le_card_nsmul _ _ (K * (5*(N:ℝ))) ?_).trans ?_
  · intro j hj
    obtain ⟨hl,hu⟩ := layerCut_size hn hj
    linarith only [h _ hl,mul_le_mul_of_nonneg_left hu hk]
  · rw [Nat.card_Ioc, show 5*N-N = 4*N by omega, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

/-- Apply the signed band discrepancy before summing over the layer product.
The sieve level is arbitrary up to the midpoint, including the constant zero. -/
theorem centeredLayers_le_netGram {N : ℕ} (hn : 1 ≤ N) (level : ℕ → ℕ)
    (hy : ∀ t : ℕ, 2 ≤ t → level t ≤ t/2) :
    centeredLayers N ≤ layerSum N (netGram level) + 320 * (N:ℝ)^2 := by
  have h (t : ℕ) (ht : 2 ≤ t) : cutoffError t ≤
      halves (netGram level) t + 16 * Real.sqrt (t:ℝ) := by
    have hsub := halves_mono (F := fun s => bandDefect s - netGram level s)
      (G := fun s => Real.sqrt (s:ℝ)) (fun s hs => by
        unfold bandDefect
        linarith only [bandTheta_le_netGram hs level (hy s hs)]) t
    rw [halves_sub] at hsub
    linarith only [hsub, halves_sqrt t,(cutoff_vs_halves (by omega : 1 ≤ t)).2]
  simpa only [show (20:ℝ) * 16 = 320 by norm_num] using
    layer_sum_bound hn cutoffError (halves (netGram level)) 16 (by norm_num) h

/-- The full square-root projection recovers the endpoint in the other
direction as well. Constants account for omitted small divisor pairs and
the left endpoint of the dyadic decomposition. -/
theorem netGram_sqrt_le_centeredLayers {N : ℕ} (hn : 1 ≤ N) :
    layerSum N (netGram Nat.sqrt) ≤ centeredLayers N + 100 * (N:ℝ)^2 := by
  have h (t : ℕ) (ht : 2 ≤ t) :
      halves (netGram Nat.sqrt) t ≤ cutoffError t + 5 * Real.sqrt (t:ℝ) := by
    have hsub := halves_mono (F := fun s => netGram Nat.sqrt s - bandDefect s)
      (G := fun s => Real.sqrt (s:ℝ)) (fun _ h => netGram_sqrt_le_bandTheta h) t
    rw [halves_sub] at hsub
    have h1 : (1:ℝ) ≤ Real.sqrt (t:ℝ) :=
      Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (show 1 ≤ t by omega))
    linarith only [hsub,h1,halves_sqrt t,(cutoff_vs_halves (by omega : 1 ≤ t)).1]
  simpa only [show (20:ℝ) * 5 = 100 by norm_num] using
    layer_sum_bound hn (halves (netGram Nat.sqrt)) cutoffError 5 (by norm_num) h

end
end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
noncomputable section
open Finset

/-- The GCD main term has a certified margin on the entire layer product.
Using just the top band of each layer already produces this much. -/
theorem densitySaving_layers {N : ℕ} (hn : 1 ≤ N) :
    (N:ℝ)^3 / (1+20 * Real.log (5 * ((N:ℝ)+1)^2)) ≤ layerSum N densitySaving := by
  let L := 1 + 20 * Real.log (5 * ((N:ℝ)+1)^2)
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h (j : ℕ) (hj : j ∈ Ioc N (5*N)) :
      (N:ℝ)^2 / (4*L) ≤ halves densitySaving (layerCut N j) := by
    let t := layerCut N j
    have ht : 2 ≤ t := (layerCut_size hn hj).1
    have hlo : ((N:ℝ)+1)^2 ≤ (t:ℝ) := by exact_mod_cast layerCut_lower hj
    have hhi : (t:ℝ) ≤ 5*((N:ℝ)+1)^2 := by exact_mod_cast layerCut_le hj
    have hlog : 0 ≤ Real.log (t:ℝ) := Real.log_nonneg (by nlinarith)
    have hlog' : Real.log (t:ℝ) ≤ Real.log (5*((N:ℝ)+1)^2) :=
      Real.log_le_log (by positivity) hhi
    refine le_trans ?_ ((densitySaving_lower ht).trans (halves_inc
      (fun _ hn => densitySaving_nonneg hn) ht))
    have hs : 4*(1+20*Real.log (t:ℝ)) ≤ 4*L := by dsimp [L]; linarith
    have hden : 0 < 4 * (1+20*Real.log (t:ℝ)) := by positivity
    exact (div_le_div_of_nonneg_left (sq_nonneg (N:ℝ)) hden hs).trans
      (div_le_div_of_nonneg_right (by nlinarith : (N:ℝ)^2 ≤ t) hden.le)
  refine le_trans ?_ (sum_le_sum h)
  rw [sum_const, Nat.card_Ioc, show 5*N-N = 4*N by omega, nsmul_eq_mul]
  push_cast
  have hp : 0 < L := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 5*((N:ℝ)+1)^2 by nlinarith)
    dsimp [L]; linarith
  change (N:ℝ)^3/L ≤ _
  exact le_of_eq (by field_simp)

/-- A sufficient one-sided estimate involving only the signed large-pair
rounding errors, before retaining any correction from composite arguments. -/
theorem centeredLayers_le_gramTail {N : ℕ} (hn : 1 ≤ N) :
    centeredLayers N ≤ layerSum N gramTail -
      (N:ℝ)^3 / (1 + 20 * Real.log (5 * ((N:ℝ)+1)^2)) + 320*(N:ℝ)^2 := by
  apply (centeredLayers_le_netGram hn (fun _ => 0) (fun _ _ => Nat.zero_le _)).trans
  have hh : layerSum N (netGram (fun _ => 0)) ≤
      layerSum N (fun t => gramTail t - densitySaving t) :=
    layerSum_mono (fun t ht => sub_le_self _ (momentSaving_nonneg ht 0)) N
  rw [layerSum_sub] at hh
  linarith only [hh,densitySaving_layers hn]

/-- A fixed quadratic upper estimate for a real sequence. -/
def QuadraticUpper (A : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → A N ≤ K * (N:ℝ)^2

theorem quadraticUpper_iff_centeredEstimate :
    QuadraticUpper centeredLayers ↔ CenteredEstimate (fun _ => True) 0 := by
  simp only [QuadraticUpper, CenteredEstimate, forall_true_left, add_zero, Real.rpow_two]

theorem quadraticUpper_iff_linear_prefix :
    QuadraticUpper centeredLayers ↔
      ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → signedPrefix N ≤ K * (N:ℝ) := by
  rw [quadraticUpper_iff_centeredEstimate, centeredEstimate_iff_signedEstimate le_rfl]
  simp only [SignedEstimate, forall_true_left, add_zero, Real.rpow_one]

theorem quadraticUpper_implies_RH_and_betaGRH (h : QuadraticUpper centeredLayers) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH := by
  apply centeredBound_implies_RH_and_betaGRH
  obtain ⟨K,hK,hb⟩ := h
  intro δ hd
  refine ⟨K,hK,fun N hn _ => (hb N hn).trans ?_⟩
  have hg : (1:ℝ) ≤ N := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_left (by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hg
      (le_add_of_nonneg_right hd.le : (2:ℝ) ≤ 2+δ)) hK

theorem gramTail_sufficient
    (h : QuadraticUpper (fun N => layerSum N gramTail -
      (N:ℝ)^3 / (1 + 20 * Real.log (5 * ((N:ℝ)+1)^2)))) :
    QuadraticUpper centeredLayers := by
  obtain ⟨K,hK,hb⟩ := h
  refine ⟨K+320,by positivity,fun N hn => ?_⟩
  linarith only [centeredLayers_le_gramTail hn, hb N hn]

theorem netGram_sufficient {level : ℕ → ℕ} (hy : ∀ t : ℕ, 2 ≤ t → level t ≤ t/2)
    (h : QuadraticUpper (fun N => layerSum N (netGram level))) :
    QuadraticUpper centeredLayers := by
  obtain ⟨K,hK,hb⟩ := h
  refine ⟨K+320,by positivity,fun N hn => ?_⟩
  linarith only [centeredLayers_le_netGram hn _ hy, hb N hn]

theorem netGram_sqrt_iff :
    QuadraticUpper (fun N => layerSum N (netGram Nat.sqrt)) ↔
      QuadraticUpper centeredLayers := by
  refine ⟨netGram_sufficient (fun _ ht => sqrt_le_half ht), ?_⟩
  rintro ⟨K,hK,hb⟩
  refine ⟨K+100,by positivity,fun N hn => ?_⟩
  linarith only [netGram_sqrt_le_centeredLayers hn, hb N hn]

end
end F1.ThetaLinkModel.FixedFive.Multi

/-! ## Limit of the entrywise absolute majorant -/

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset
noncomputable section

/-- Taking absolute values before the totient transform can only increase
the sum. -/
theorem gcdMultiples_abs_le (z : ℕ) (w : ℕ → ℝ) :
    (∑ f ∈ Icc 1 z, (Nat.totient f:ℝ) * |gcdMultiples z w f|) ≤
    ∑ d ∈ Icc 1 z, |(d:ℝ) * w d| := by
  unfold gcdMultiples
  calc
    _ ≤ ∑ f ∈ Icc 1 z, (Nat.totient f:ℝ) *
        ∑ d ∈ Icc 1 z, |if f ∣ d then w d else 0| := by
      refine sum_le_sum fun f _ => ?_
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hd1, hdz⟩ := mem_Icc.mp hd
      have hset : (Icc 1 z).filter (fun f => f ∣ d) = d.divisors := by
        ext f
        constructor
        · exact fun h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, by omega⟩
        · intro h
          have hf := Nat.dvd_of_mem_divisors h
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,
            (Nat.le_of_dvd hd1 hf).trans hdz⟩,hf⟩
      simp only [apply_ite abs, abs_zero, mul_ite, mul_zero]
      rw [← sum_filter, ← sum_mul, hset, ← Nat.cast_sum, Nat.sum_totient, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

/-- The absolute cost of the minimizing weights includes one reciprocal
mass for each odd squarefree index. -/
theorem oddOptimal_cost_card {z : ℕ} (hz : 1 ≤ z) :
    (((Icc 1 z).filter fun n => Odd n ∧ Squarefree n).card:ℝ) / oddMass z ≤
      ∑ d ∈ Icc 1 z, |(d:ℝ) * oddOptimal z d| := by
  have hM : 0 < oddMass z := zero_lt_one.trans_le (oddMass_one hz)
  refine le_trans ?_ (gcdMultiples_abs_le z (oddOptimal z))
  rw [← mul_one (((Icc 1 z).filter fun n => Odd n ∧ Squarefree n).card:ℝ),
    mul_div_assoc, ← nsmul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun n : ℕ => Odd n ∧ Squarefree n) (Icc 1 z))
    (fun f _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)))
  exact le_of_eq (sum_congr rfl (fun f hf => by
    obtain ⟨hi,hodd,hs⟩ := mem_filter.mp hf
    have hp : (0:ℝ) < Nat.totient f := by
      exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hi).1
    have hmu : |muR f| = 1 := by
      unfold muR
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs
    rw [oddOptimal, gcdMultiples_mobiusBack hi, if_pos hodd, abs_div, hmu,
      abs_of_pos (mul_pos hp hM)]
    field_simp))

private theorem odd_squarefree_totient_sq {n : ℕ} (hn : 1 ≤ n) (ho : Odd n) (hs : Squarefree n) :
    n ≤ (Nat.totient n)^2 := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs, Nat.div_self hn,
    one_mul, ← prod_pow]
  calc
    _ = ∏ p ∈ n.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hs).symm
    _ ≤ _ := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      have hodd := Nat.odd_iff.mp (Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hp))
      have hp3 : 3 ≤ p := by omega
      have h1 : 2 ≤ p - 1 := by omega
      have h2 : p ≤ 2*(p-1) := by omega
      exact h2.trans (by rw [sq]; exact Nat.mul_le_mul_right _ h1)

/-- Each nonzero summand of the odd dual mass is at most 1/√n. -/
theorem oddMass_le_sqrt (z : ℕ) : oddMass z ≤ 2 * Real.sqrt z := by
  have hs (m : ℕ) : (∑ n ∈ Icc 1 m, 1 / Real.sqrt (n:ℝ)) ≤ 2 * Real.sqrt m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_Icc_succ_top (Nat.succ_pos _), Nat.cast_succ]
      have h0 : 0 < Real.sqrt ((m:ℝ)+1) := by positivity
      apply (add_le_add_left ih _).trans
      rw [← le_sub_iff_add_le', div_le_iff₀ h0]
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg m),
        Real.sq_sqrt (by positivity : (0:ℝ) ≤ m+1),
        sq_nonneg (Real.sqrt ((m:ℝ)+1) - Real.sqrt m)]
  refine le_trans (sum_le_sum fun n hn => ?_) (hs z)
  have hn1 := (mem_Icc.mp hn).1
  have hp : (0:ℝ) < n := by exact_mod_cast hn1
  split
  · next ho =>
    by_cases hsq : Squarefree n
    · have hm : (muR n)^2 = 1 := by
        unfold muR
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
      rw [hm]
      exact one_div_le_one_div_of_le (by positivity)
        (Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast odd_squarefree_totient_sq hn1 ho hsq⟩)
    · simp only [muR, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq,
        Int.cast_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_div]
      positivity
  · positivity

private theorem reciprocal_sq_tail_three (z : ℕ) :
    (∑ b ∈ Icc 3 z, 1/((b:ℝ)^2)) ≤ 4/9 := by
  by_cases hz : 3 ≤ z
  · rw [← sum_erase_add _ _ (left_mem_Icc.mpr hz), Icc_erase_left]
    have h := sum_Ioc_inv_sq_le_sub (α := ℝ) (by decide : (3:ℕ) ≠ 0) hz
    norm_num [one_div] at h ⊢
    linarith only [h, show (0:ℝ) ≤ (z:ℝ)⁻¹ by positivity]
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hz), sum_empty]
    norm_num

/-- The even indices occupy at most half the interval. Every other rejected
index is divisible by d² for some d ≥ 3. -/
theorem odd_squarefree_card_lower (z : ℕ) :
    (z:ℝ)/18 ≤ (((Icc 1 z).filter fun n => Odd n ∧ Squarefree n).card:ℝ) := by
  let S := Icc 1 z
  let f (d n : ℕ) : ℝ := if d ∣ n then 1 else 0
  have hcount (d : ℕ) : (∑ n ∈ S, f d n) ≤ (z:ℝ)/d := by
    have hs : S = Ioc 0 z := by ext n; simp [S, Nat.lt_iff_add_one_le]
    unfold f
    rw [hs, ← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_one]
    exact Nat.cast_div_le
  have hsquare : (∑ n ∈ S, ∑ d ∈ Icc 3 z, f (d*d) n) ≤ (z:ℝ)*(4/9) := by
    rw [sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal_sq_tail_three z) (Nat.cast_nonneg z))
    rw [mul_sum]
    refine sum_le_sum fun d _ => (hcount (d*d)).trans_eq ?_
    rw [Nat.cast_mul, sq, mul_one_div]
  let g (n : ℕ) : ℝ := if Odd n ∧ Squarefree n then 1 else 0
  have hcover : (∑ _n ∈ S, (1:ℝ)) ≤
      ∑ n ∈ S, (g n + f 2 n + ∑ d ∈ Icc 3 z, f (d*d) n) := by
    refine sum_le_sum fun n hn => ?_
    have hnn (d n : ℕ) : 0 ≤ f d n := by unfold f; split <;> norm_num
    have hgn : 0 ≤ g n := by unfold g; split <;> norm_num
    have hsum : 0 ≤ ∑ d ∈ Icc 3 z, f (d*d) n := sum_nonneg (fun d _ => hnn _ _)
    rcases Nat.even_or_odd n with he | ho
    · have h : f 2 n = 1 := if_pos (even_iff_two_dvd.mp he)
      linarith
    by_cases hs : Squarefree n
    · have h : g n = 1 := if_pos ⟨ho,hs⟩
      linarith [hnn 2 n]
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push_neg at hs
    obtain ⟨d, hp, hd⟩ := hs
    have hdn : d ∣ n := dvd_trans (dvd_mul_right d d) hd
    have hodd := Nat.odd_iff.mp (Odd.of_dvd_nat ho hdn)
    have h2 := hp.two_le
    obtain ⟨hn1,hnz⟩ := mem_Icc.mp hn
    have hmem := mem_Icc.mpr ⟨show 3 ≤ d by omega,(Nat.le_of_dvd hn1 hdn).trans hnz⟩
    have hh := single_le_sum (f := fun j => f (j*j) n) (fun _ _ => hnn _ _) hmem
    have h : f (d*d) n = 1 := if_pos hd
    linarith [hnn 2 n]
  rw [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, sum_add_distrib] at hcover
  have hcard : S.card = z := by simp [S]
  rw [hcard] at hcover
  have he := hcount 2
  norm_num at he
  unfold g at hcover
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hcover
  change (z:ℝ)/18 ≤ (((S.filter fun n => Odd n ∧ Squarefree n).card):ℝ)
  linarith only [he, hcover, hsquare]

/-- The absolute majorant for the signed error has at least linear size
in the level, even at the minimizing GCD weights. -/
theorem oddOptimal_absolute_barrier {z : ℕ} (hz : 1 ≤ z) :
    (z:ℝ)/1296 ≤ (∑ d ∈ Icc 1 z, |(d:ℝ) * oddOptimal z d|)^2 := by
  have h0 : (0:ℝ) < z := by exact_mod_cast hz
  have hM : 0 < oddMass z := zero_lt_one.trans_le (oddMass_one hz)
  have h : Real.sqrt z / 36 ≤ ∑ d ∈ Icc 1 z, |(d:ℝ) * oddOptimal z d| := by
    refine le_trans ?_ (oddOptimal_cost_card hz)
    rw [le_div_iff₀ hM]
    refine le_trans (mul_le_mul_of_nonneg_left (oddMass_le_sqrt z)
      (by positivity : 0 ≤ Real.sqrt z / 36)) ?_
    exact le_trans (le_of_eq (by nlinarith only [Real.sq_sqrt h0.le]))
      (odd_squarefree_card_lower z)
  exact le_trans (le_of_eq (by nlinarith only [Real.sq_sqrt h0.le]))
    (pow_le_pow_left₀ (by positivity) h 2)

end
end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset
noncomputable section

/-- Entrywise triangle majorant for the signed discrepancy. -/
def entrywiseCost (t : ℕ) : ℝ :=
  Real.log (t:ℝ) * (∑ d ∈ Icc 1 (t/2), |(d:ℝ) * oddOptimal (t/2) d|)^2

theorem entrywiseCost_nonneg {t : ℕ} (ht : 2 ≤ t) : 0 ≤ entrywiseCost t :=
  mul_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))) (sq_nonneg _)

/-- Even just the top band at every cutoff forces a cubic cost if the
individual counting errors are bounded by one before summing. -/
theorem entrywiseCost_cubic {N : ℕ} (hn : 1 ≤ N) :
    (N:ℝ)^3 / 972 ≤ layerSum N entrywiseCost := by
  have h (j : ℕ) (hj : j ∈ Ioc N (5*N)) :
      (N:ℝ)^2 / 3888 ≤ halves entrywiseCost (layerCut N j) := by
    let t := layerCut N j
    have ht : (N+1)^2 ≤ t := layerCut_lower hj
    have ht4 : 4 ≤ t := by nlinarith
    have hlog : 1 ≤ Real.log (t:ℝ) := by
      have hlog4 : 1 ≤ Real.log 4 := by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat]
        linarith only [Real.log_two_gt_d9]
      exact hlog4.trans (Real.log_le_log (by norm_num) (by exact_mod_cast ht4))
    have hs : (N:ℝ)^2 ≤ 3*((t/2:ℕ):ℝ) := by
      exact_mod_cast (show N^2 ≤ 3*(t/2) from
        (show N^2 ≤ t by nlinarith).trans (by omega))
    have hc : (N:ℝ)^2/3888 ≤ ((t/2:ℕ):ℝ)/1296 := by linarith only [hs]
    refine le_trans ?_ (halves_inc (F := entrywiseCost)
      (fun _ hu => entrywiseCost_nonneg hu) (show 2 ≤ t by omega))
    exact (hc.trans (oddOptimal_absolute_barrier (by omega : 1 ≤ t/2))).trans
      (le_mul_of_one_le_left (sq_nonneg _) hlog)
  refine le_trans ?_ (sum_le_sum h)
  rw [sum_const, Nat.card_Ioc, show 5*N-N = 4*N by omega, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

theorem entrywiseCost_not_quadratic :
    ¬ QuadraticUpper (fun N => layerSum N entrywiseCost) := by
  rintro ⟨K,hK,h⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (972*K)
  have hp : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hn : 1 ≤ N := by exact_mod_cast hp
  have hb := (entrywiseCost_cubic hn).trans (h N hn)
  linarith only [hb, mul_lt_mul_of_pos_right hN (show 0 < (N:ℝ)^2 by positivity)]

end
end F1.ThetaLinkModel.FixedFive.Multi

/-! ## Cube-root sifting and the two-factor contribution -/

namespace F1.ThetaLinkModel.FixedFive.Multi

/-- The largest integer whose cube does not exceed the layer cutoff. -/
def cubeLevel (t : ℕ) : ℕ := Nat.findGreatest (fun k => k^3 ≤ t) t

theorem cubeLevel_pow_le (t : ℕ) : cubeLevel t ^ 3 ≤ t :=
  Nat.findGreatest_spec (P := fun k => k^3 ≤ t) (Nat.zero_le t) (by simp)

theorem cubeLevel_bounds {t : ℕ} (ht : 2 ≤ t) :
    1 ≤ cubeLevel t ∧ cubeLevel t ≤ t/2 ∧ t < (cubeLevel t + 1)^3 := by
  have hpos : 1 ≤ cubeLevel t :=
    Nat.le_findGreatest (P := fun k => k^3 ≤ t) (by omega) (by simpa using (show 1 ≤ t by omega))
  have hhalf : cubeLevel t ≤ t/2 := by
    rcases eq_or_lt_of_le hpos with h | h
    · omega
    · have hsq : 2 ≤ cubeLevel t ^ 2 := (show 2 ≤ cubeLevel t by omega).trans (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) _)
      have hmul : 2 * cubeLevel t ≤ cubeLevel t ^ 3 := by
        rw [show 3 = 2 + 1 by rfl, pow_succ]
        exact Nat.mul_le_mul_right _ hsq
      have := hmul.trans (cubeLevel_pow_le t)
      omega
  exact ⟨hpos, hhalf, lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun k => k^3 ≤ t)
    (Nat.lt_succ_self (cubeLevel t)) (by omega))⟩

end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset

/-- Ordered factor pairs for the composite terms surviving a sieve of level y.
The weak ordering counts a prime square just once. -/
def roughPairs (t y : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc y (t/2)) ×ˢ (Ioc y (t/2))).filter
    (fun v => v.1 ≤ v.2 ∧ t/2 < v.1*v.2 ∧ v.1*v.2 ≤ t ∧
      (v.1*v.2)%4 = 1 ∧ Nat.Coprime (v.1*v.2) y.factorial)

private theorem rough_divisor_gt {n d y : ℕ} (hc : n.Coprime y.factorial)
    (hd : d ∣ n) (hd2 : 2 ≤ d) : y < d := by
  by_contra! h
  have hg := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) h)
  rw [hc.gcd_eq_one] at hg
  have := Nat.eq_one_of_dvd_one hg
  omega

private theorem rough_prime {t y p q : ℕ} (hy : 1 ≤ y) (hc : t < (y+1)^3)
    (hp : y < p) (hq : y < q) (hhi : p*q ≤ t) (hcop : Nat.Coprime (p*q) y.factorial) :
    p.Prime := by
  by_contra h
  have hmin := Nat.minFac_prime (show p ≠ 1 by omega)
  have hlt := rough_divisor_gt hcop ((Nat.minFac_dvd p).trans (dvd_mul_right _ _)) hmin.two_le
  have hsq : (y+1)^2 ≤ p :=
    (Nat.pow_le_pow_left hlt 2).trans (Nat.minFac_sq_le_self (by omega) h)
  apply hc.not_ge
  rw [pow_succ]
  exact (Nat.mul_le_mul hsq hq).trans hhi

/-- Three factors exceeding y cannot occur at the indicated scale. -/
theorem roughPairs_prime {t y : ℕ} (hy : 1 ≤ y) (hc : t < (y+1)^3)
    {v : ℕ × ℕ} (hv : v ∈ roughPairs t y) : Nat.Prime v.1 ∧ Nat.Prime v.2 := by
  obtain ⟨hI,_,_,hhi,_,hcop⟩ := mem_filter.mp hv
  obtain ⟨h1,h2⟩ := mem_product.mp hI
  have hp := (mem_Ioc.mp h1).1
  have hq := (mem_Ioc.mp h2).1
  refine ⟨rough_prime hy hc hp hq hhi hcop, ?_⟩
  rw [Nat.mul_comm] at hhi hcop
  exact rough_prime hy hc hq hp hhi hcop

private theorem indexed_pair_first {p q p' q' : ℕ} (hp : p.Prime) (hp' : p'.Prime)
    (hq' : q'.Prime) (hle' : p' ≤ q') (he : p*q = p'*q') : p' ≤ p := by
  have hd : p ∣ p'*q' := he ▸ dvd_mul_right p q
  rcases hp.dvd_mul.mp hd with h|h
  · exact ((Nat.prime_dvd_prime_iff_eq hp hp').mp h).symm.le
  · exact hle'.trans ((Nat.prime_dvd_prime_iff_eq hp hq').mp h).symm.le

private theorem ordered_pair_injective {t y : ℕ} (hy : 1 ≤ y) (hc : t < (y+1)^3)
    {v v' : ℕ × ℕ} (hv : v ∈ roughPairs t y) (hv' : v' ∈ roughPairs t y)
    (he : v.1*v.2 = v'.1*v'.2) : v = v' := by
  obtain ⟨hp,hq⟩ := roughPairs_prime hy hc hv
  obtain ⟨hp',hq'⟩ := roughPairs_prime hy hc hv'
  have he1 := le_antisymm
    (indexed_pair_first hp' hp hq (mem_filter.mp hv).2.1 he.symm)
    (indexed_pair_first hp hp' hq' (mem_filter.mp hv').2.1 he)
  rw [he1] at he
  exact Prod.ext he1 (Nat.eq_of_mul_eq_mul_left hp'.pos he)

/-- The entire extra mass from sifting only through the cube root is an
explicit sum over ordered prime pairs, including the diagonal. -/
theorem siftLog_pairs {t y : ℕ} (ht : 2 ≤ t) (hy : 1 ≤ y) (hyt : y ≤ t/2)
    (hc : t < (y+1)^3) {w : ℕ → ℝ} (hw : w 1 = 1) :
    siftLog t y w = bandTheta t +
      ∑ v ∈ roughPairs t y, Real.log ((v.1*v.2:ℕ):ℝ)*(divisorSample (t/2) w (v.1*v.2))^2 := by
  let s := (Ioc (t/2) t).filter (fun n => n%4=1 ∧ Nat.Coprime n y.factorial)
  unfold siftLog
  rw [← sum_filter_add_sum_filter_not s Nat.Prime]
  congr 1
  · have he : s.filter Nat.Prime =
        (Ioc (t/2) t).filter (fun p => p.Prime ∧ p%4=1) := by
      ext p
      constructor
      · intro hp
        obtain ⟨hi,hp⟩ := mem_filter.mp hp
        obtain ⟨hi,hm,_⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hi,hp,hm⟩
      · intro hp
        obtain ⟨hi,hp,hm⟩ := mem_filter.mp hp
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hm,hp.coprime_iff_not_dvd.mpr ?_⟩,hp⟩
        have hlt := hyt.trans_lt (mem_Ioc.mp hi).1
        suffices ∀ k < p, ¬ p ∣ k.factorial from this y hlt
        intro k
        induction k with
        | zero => simpa using fun _ : 0 < p => hp.not_dvd_one
        | succ k ih =>
          intro hk
          rw [Nat.factorial_succ, hp.dvd_mul]
          exact not_or.mpr ⟨fun h => hk.not_ge (Nat.le_of_dvd (Nat.succ_pos k) h), ih (by omega)⟩
    rw [he, bandTheta]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hi,hp,_⟩ := mem_filter.mp hp
    rw [divisorSample_prime ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (show 1*2 ≤ t from ht)) hp (mem_Ioc.mp hi).1 hw, one_pow, mul_one]
  · symm
    refine sum_bij (fun v _ => v.1*v.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro v hv
      obtain ⟨hp,hq⟩ := roughPairs_prime hy hc hv
      obtain ⟨_,_,hlo,hhi,hm,hcop⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,hm,hcop⟩,
        Nat.not_prime_mul hp.ne_one hq.ne_one⟩
    · exact fun _ hv _ hv' he => ordered_pair_injective hy hc hv hv' he
    · intro n hn
      obtain ⟨hi,hcomp⟩ := mem_filter.mp hn
      obtain ⟨hi,hm,hcop⟩ := mem_filter.mp hi
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
      let p := Nat.minFac n
      let q := n/p
      have he : p*q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hp : 2 ≤ p := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
      have hle : p ≤ q := Nat.minFac_le_div (by omega) hcomp
      have hp' : y < p := rough_divisor_gt hcop (Nat.minFac_dvd n) hp
      have hhi' : q ≤ t/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
        ((Nat.mul_le_mul_left q hp).trans (by rw [Nat.mul_comm,he]; exact hhi))
      refine ⟨(p,q), ?_, he⟩
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hp',hle.trans hhi'⟩,
        mem_Ioc.mpr ⟨hp'.trans_le hle,hhi'⟩⟩, hle, ?_⟩
      simp only [he]
      exact ⟨hlo,hhi,hm,hcop⟩

end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset

/-- The only proper positive divisors of a product of two primes
are one and either prime, counting a repeated prime only once. -/
private theorem pair_proper_divisors {z p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpz : p ≤ z) (hqz : q ≤ z) (hlt : z < p*q) :
    (Icc 1 z).filter (fun d => d ∣ p*q) = {1,p,q} := by
  ext d
  simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨_,hdz⟩, hd⟩
    by_cases h : p ∣ d
    · obtain ⟨a,rfl⟩ := h
      rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hd) with rfl|rfl
      · exact Or.inr (Or.inl (mul_one _))
      · exact (hlt.not_ge hdz).elim
    · have hcop := (hp.coprime_iff_not_dvd.mpr h).symm
      rcases (Nat.dvd_prime hq).mp (hcop.dvd_of_dvd_mul_left hd) with h1|he
      · exact Or.inl h1
      · exact Or.inr (Or.inr he)
  · rintro (rfl|rfl|rfl)
    · exact ⟨⟨le_rfl,hp.one_le.trans hpz⟩, one_dvd _⟩
    · exact ⟨⟨hp.one_le,hpz⟩, dvd_mul_right _ _⟩
    · exact ⟨⟨hq.one_le,hqz⟩, dvd_mul_left _ _⟩

/-- Exact semiprime response for arbitrary normalized weights. -/
theorem divisorSample_semiprime {z p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpz : p ≤ z) (hqz : q ≤ z) (hlt : z < p*q) {w : ℕ → ℝ} (hw : w 1 = 1) :
    divisorSample z w (p*q) =
      1 + (p:ℝ)*w p + (if p = q then 0 else (q:ℝ)*w q) := by
  rw [divisorSample, ← sum_filter, pair_proper_divisors hp hq hpz hqz hlt]
  rw [sum_insert (by simp [Ne.symm hp.ne_one, Ne.symm hq.ne_one] : 1 ∉ ({p,q} : Finset ℕ))]
  rcases eq_or_ne p q with rfl|hne
  · simp [hw]
  · rw [sum_insert (by simpa using hne : p ∉ ({q} : Finset ℕ)), sum_singleton,
      Nat.cast_one, hw, if_neg hne, mul_one, add_assoc]

/-- At every prime the optimal inverse coefficient has nonpositive sign. -/
theorem oddOptimal_prime_nonpos (z : ℕ) {p : ℕ} (hp : p.Prime) : oddOptimal z p ≤ 0 := by
  by_cases hz : 1 ≤ z
  · have hM := zero_lt_one.trans_le (oddMass_one hz)
    unfold oddOptimal mobiusBack
    refine sum_nonpos fun q _ => ?_
    dsimp only
    split
    · next h =>
      split
      · by_cases hs : Squarefree q
        · have hc : p.Coprime (q/p) :=
            Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' h])
          have he : muR q = -muR (q/p) := by
            have hmul := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc
            rw [Nat.mul_div_cancel' h, ArithmeticFunction.moebius_apply_prime hp, neg_one_mul] at hmul
            unfold muR
            exact_mod_cast hmul
          rw [he, ← mul_div_assoc, mul_neg, ← sq]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        · simp [muR, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
      · simp
    · exact le_rfl
  · simp [oddOptimal, mobiusBack, Icc_eq_empty_of_lt (lt_of_not_ge hz)]

/-- On a semiprime, the optimal sample is bounded by one in absolute value. -/
theorem divisorSample_semiprime_abs_le {z p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpz : p ≤ z) (hqz : q ≤ z) (hlt : z < p*q) :
    |divisorSample z (oddOptimal z) (p*q)| ≤ 1 := by
  have hz := hp.one_le.trans hpz
  rw [divisorSample_semiprime hp hq hpz hqz hlt (oddOptimal_one hz)]
  have hp0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg p) (oddOptimal_prime_nonpos z hp)
  have hq0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q) (oddOptimal_prime_nonpos z hq)
  have hpl := (abs_le.mp (oddOptimal_scaled_le hz p)).1
  have hql := (abs_le.mp (oddOptimal_scaled_le hz q)).1
  apply abs_le.mpr
  split <;> constructor <;> linarith only [hp0,hq0,hpl,hql]

end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset

/-- Every diagonal contribution comes from the square of a prime at most
√t. The elementary Chebyshev bound controls their total logarithmic mass. -/
theorem rough_diagonal_log_le {t : ℕ} (ht : 2 ≤ t) :
    (∑ v ∈ (roughPairs t (cubeLevel t)).filter (fun v => v.1 = v.2),
      Real.log ((v.1*v.2:ℕ):ℝ)) ≤ 2 * Real.sqrt (t:ℝ) * Real.log 4 := by
  obtain ⟨hy,_,hc⟩ := cubeLevel_bounds ht
  let s := (roughPairs t (cubeLevel t)).filter (fun v => v.1 = v.2)
  have hinj : Set.InjOn Prod.fst (s : Set (ℕ × ℕ)) := by
    intro v hv w hw he
    exact Prod.ext he ((mem_filter.mp hv).2.symm.trans (he.trans (mem_filter.mp hw).2))
  have hp (p : ℕ) (h : p ∈ s.image Prod.fst) : p.Prime ∧ p ≤ Nat.sqrt t := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨hv',he⟩ := mem_filter.mp hv
    refine ⟨(roughPairs_prime hy hc hv').1, Nat.le_sqrt'.mpr ?_⟩
    rw [sq, he]
    have hhi := (mem_filter.mp hv').2.2.2.1
    rwa [he] at hhi
  have hs : (Nat.sqrt t : ℝ) ≤ Real.sqrt (t:ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' t)
  calc
    _ = 2 * ∑ p ∈ s.image Prod.fst, Real.log (p:ℝ) := by
      rw [sum_image hinj, mul_sum]
      refine sum_congr rfl fun v hv => ?_
      rw [← (mem_filter.mp hv).2, ← sq, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    _ ≤ 2 * ((Nat.sqrt t : ℝ) * Real.log 4) :=
      mul_le_mul_of_nonneg_left (prime_log_half _ _ hp) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num))
        (Real.log_nonneg (by norm_num))

/-- For the optimal weights the whole diagonal correction is already on
the square-root scale, leaving only products of distinct primes. -/
theorem pair_diagonal_le {t : ℕ} (ht : 2 ≤ t) :
    (∑ v ∈ (roughPairs t (cubeLevel t)).filter (fun v => v.1 = v.2),
      Real.log ((v.1*v.2:ℕ):ℝ) *
        (divisorSample (t/2) (oddOptimal (t/2)) (v.1*v.2))^2) ≤
      2 * Real.sqrt (t:ℝ) * Real.log 4 := by
  obtain ⟨hy,_,hc⟩ := cubeLevel_bounds ht
  refine le_trans (sum_le_sum ?_) (rough_diagonal_log_le ht)
  intro v hv
  have hv' := (mem_filter.mp hv).1
  obtain ⟨hp,hq⟩ := roughPairs_prime hy hc hv'
  obtain ⟨hi,_,hlo,_⟩ := mem_filter.mp hv'
  obtain ⟨hi1,hi2⟩ := mem_product.mp hi
  have hb := divisorSample_semiprime_abs_le hp hq
    (mem_Ioc.mp hi1).2 (mem_Ioc.mp hi2).2 hlo
  have hpq : 1 ≤ v.1*v.2 := Nat.mul_pos hp.pos hq.pos
  apply mul_le_of_le_one_right (Real.log_nonneg (by exact_mod_cast hpq))
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hb 2

end F1.ThetaLinkModel.FixedFive.Multi

namespace F1.ThetaLinkModel.FixedFive.Multi
open Finset
noncomputable section

/-- Response to a sorted pair. At a square the single prime divisor
contributes once. -/
def pairResponse (w : ℕ → ℝ) (v : ℕ × ℕ) : ℝ :=
  1 + (v.1:ℝ)*w v.1 + if v.1 = v.2 then 0 else (v.2:ℝ)*w v.2

theorem pairResponse_eq {t : ℕ} (ht : 2 ≤ t) {w : ℕ → ℝ} (hw : w 1 = 1)
    {v : ℕ × ℕ} (hv : v ∈ roughPairs t (cubeLevel t)) :
    divisorSample (t/2) w (v.1*v.2) = pairResponse w v := by
  obtain ⟨hy,_,hc⟩ := cubeLevel_bounds ht
  obtain ⟨hp,hq⟩ := roughPairs_prime hy hc hv
  obtain ⟨hi,_,hlt,_⟩ := mem_filter.mp hv
  obtain ⟨hpz,hqz⟩ := mem_product.mp hi
  exact divisorSample_semiprime hp hq (mem_Ioc.mp hpz).2 (mem_Ioc.mp hqz).2 hlt hw

/-- Energy from distinct rough pairs. The index set is specified by inequalities,
a congruence and a gcd. No primality predicate occurs in this definition. -/
def pairEnergy (t : ℕ) : ℝ :=
  ∑ v ∈ (roughPairs t (cubeLevel t)).filter (fun v => v.1 ≠ v.2),
    Real.log ((v.1*v.2:ℕ):ℝ) * (pairResponse (oddOptimal (t/2)) v)^2

theorem pairEnergy_nonneg (t : ℕ) : 0 ≤ pairEnergy t := by
  refine sum_nonneg fun v hv => mul_nonneg (Real.log_nonneg ?_) (sq_nonneg _)
  have h := (mem_filter.mp (mem_filter.mp hv).1).2.2.1
  exact_mod_cast (show 1 ≤ v.1*v.2 by omega)

/-- The remaining signed discrepancy after removing the positive energy
of each distinct pair. -/
def correctedGram (t : ℕ) : ℝ := netGram cubeLevel t - pairEnergy t

theorem correctedGram_le (t : ℕ) : correctedGram t ≤ netGram cubeLevel t :=
  sub_le_self _ (pairEnergy_nonneg t)

/-- The correction leaves only the squares separating the two sieve levels. -/
theorem correctedGram_identity {t : ℕ} (ht : 2 ≤ t) :
    correctedGram t = netGram Nat.sqrt t +
      ∑ v ∈ (roughPairs t (cubeLevel t)).filter (fun v => v.1 = v.2),
        Real.log ((v.1*v.2:ℕ):ℝ) * (divisorSample (t/2) (oddOptimal (t/2)) (v.1*v.2))^2 := by
  obtain ⟨hy,hyt,hc⟩ := cubeLevel_bounds ht
  have h1 := oddOptimal_one (by omega : 1 ≤ t/2)
  have h := siftLog_pairs ht hy hyt hc h1
  rw [← sum_filter_add_sum_filter_not (roughPairs t (cubeLevel t))
    (fun v => v.1 = v.2)] at h
  have he : (∑ v ∈ (roughPairs t (cubeLevel t)).filter (fun v => ¬ v.1 = v.2),
      Real.log ((v.1*v.2:ℕ):ℝ) * (divisorSample (t/2) (oddOptimal (t/2)) (v.1*v.2))^2) =
      pairEnergy t := by
    refine sum_congr rfl fun v hv => ?_
    rw [pairResponse_eq ht h1 (mem_filter.mp hv).1]
  rw [he] at h
  unfold correctedGram netGram momentSaving
  rw [siftLog_sqrt ht h1, h]
  ring

theorem correctedGram_error {t : ℕ} (ht : 2 ≤ t) :
    0 ≤ correctedGram t - netGram Nat.sqrt t ∧
      correctedGram t - netGram Nat.sqrt t ≤ 3 * Real.sqrt (t:ℝ) := by
  rw [correctedGram_identity ht, add_sub_cancel_left]
  constructor
  · refine sum_nonneg fun v hv => mul_nonneg (Real.log_nonneg ?_) (sq_nonneg _)
    have h := (mem_filter.mp (mem_filter.mp hv).1).2.2.1
    exact_mod_cast (show 1 ≤ v.1*v.2 by omega)
  · have hl : Real.log 4 ≤ 3/2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith only [Real.log_two_lt_d9]
    linarith only [pair_diagonal_le ht, mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (t:ℝ))]

/-- A different choice of weights annihilates every off-diagonal rough pair
identically. This is a statement about the samples, independent of the
density minimization. -/
def balancedPairWeight (d : ℕ) : ℝ :=
  if d = 1 then 1 else -(1:ℝ)/(2*(d:ℝ))

theorem balancedPair_response {t : ℕ} (ht : 2 ≤ t)
    {v : ℕ × ℕ} (hv : v ∈ roughPairs t (cubeLevel t)) :
    divisorSample (t/2) balancedPairWeight (v.1*v.2) =
      if v.1 = v.2 then (1:ℝ)/2 else 0 := by
  obtain ⟨hy,_,hc⟩ := cubeLevel_bounds ht
  obtain ⟨hp,hq⟩ := roughPairs_prime hy hc hv
  have h1 : (v.1:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h2 : (v.2:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  rw [pairResponse_eq ht (by simp [balancedPairWeight] : balancedPairWeight 1 = 1) hv]
  simp only [pairResponse, balancedPairWeight, if_neg hp.ne_one, if_neg hq.ne_one]
  split <;> field_simp <;> ring

theorem balancedPair_exact {t : ℕ} (ht : 2 ≤ t) :
    siftLog t (cubeLevel t) balancedPairWeight = bandTheta t +
      (∑ v ∈ (roughPairs t (cubeLevel t)).filter (fun v => v.1 = v.2),
        Real.log ((v.1*v.2:ℕ):ℝ)) / 4 := by
  obtain ⟨hy,hyt,hc⟩ := cubeLevel_bounds ht
  rw [siftLog_pairs ht hy hyt hc (by simp [balancedPairWeight] : balancedPairWeight 1 = 1)]
  congr 1
  rw [sum_div, sum_filter]
  refine sum_congr rfl fun v hv => ?_
  rw [balancedPair_response ht hv]
  split <;> ring

theorem balancedPair_error {t : ℕ} (ht : 2 ≤ t) :
    0 ≤ siftLog t (cubeLevel t) balancedPairWeight - bandTheta t ∧
      siftLog t (cubeLevel t) balancedPairWeight - bandTheta t ≤
        Real.sqrt (t:ℝ) * Real.log 4 / 2 := by
  constructor
  · exact sub_nonneg.mpr (bandTheta_le_siftLog ht (cubeLevel_bounds ht).2.1
      (by simp [balancedPairWeight]))
  · rw [balancedPair_exact ht, add_sub_cancel_left]
    linarith only [rough_diagonal_log_le ht]

end
end F1.ThetaLinkModel.FixedFive.Multi

/-! ## Quadratic comparison and the remaining hypothesis -/

namespace F1.ThetaLinkModel.FixedFive.Multi
noncomputable section
open Finset

/-- Logarithmic mass after cube-root sifting with balanced divisor weights.
This involves neither an explicit split prime list nor an inverse matrix. -/
def balancedBand (t : ℕ) : ℝ :=
  siftLog t (cubeLevel t) balancedPairWeight - bandWidth t / 2

/-- A bandwise one-sided square-root error is an endpoint-size error
even after all halving operations and all 4N cutoffs. -/
theorem layerSum_cost {F G : ℕ → ℝ} {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ t : ℕ, 2 ≤ t → F t - G t ≤ K * Real.sqrt (t:ℝ))
    {N : ℕ} (hn : 1 ≤ N) :
    layerSum N F - layerSum N G ≤ 80 * K * (N:ℝ)^2 := by
  have hstep (t : ℕ) :
      halves F t - halves G t ≤ K * (4 * Real.sqrt (t:ℝ)) := by
    rw [← halves_sub]
    refine le_trans (halves_mono h t) ?_
    have hm (m : ℕ) : halves (fun n => K * Real.sqrt (n:ℝ)) m =
        K * halves (fun n => Real.sqrt (n:ℝ)) m := by
      induction m using Nat.strong_induction_on with
      | h m ih =>
        rw [halves.eq_def _ m, halves.eq_def (fun n => Real.sqrt (n:ℝ)) m]
        split
        · simp
        · rw [ih (m/2) (by omega), mul_add]
    rw [hm]
    exact mul_le_mul_of_nonneg_left (halves_sqrt t) hk
  unfold layerSum
  rw [← sum_sub_distrib]
  refine (sum_le_card_nsmul _ _ (K * (4*(5*(N:ℝ)))) ?_).trans ?_
  · intro j hj
    exact (hstep _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (layerCut_size hn hj).2 (by norm_num)) hk)
  · rw [Nat.card_Ioc, show 5*N-N = 4*N by omega, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

/-- Removing the distinct-pair term is compatible with the endpoint for
the unaltered GCD minimizer, with explicit constants in both directions. -/
theorem correctedGram_layers {N : ℕ} (hn : 1 ≤ N) :
    centeredLayers N ≤ layerSum N correctedGram + 320 * (N:ℝ)^2 ∧
    layerSum N correctedGram ≤ centeredLayers N + 340 * (N:ℝ)^2 := by
  constructor
  · refine (centeredLayers_le_netGram hn Nat.sqrt (fun _ ht => sqrt_le_half ht)).trans ?_
    exact add_le_add (layerSum_mono (fun _ ht =>
      sub_nonneg.mp (correctedGram_error ht).1) N) le_rfl
  · have h := layerSum_cost (F := correctedGram) (G := netGram Nat.sqrt)
      (by norm_num : (0:ℝ) ≤ 3) (fun _ ht => (correctedGram_error ht).2) hn
    linarith only [h,netGram_sqrt_le_centeredLayers hn]

/-- Direct comparison with the alternative normalized weights. This route
annihilates distinct pairs on the sampled integers before estimating sums. -/
theorem balancedBand_layers {N : ℕ} (hn : 1 ≤ N) :
    centeredLayers N ≤ layerSum N balancedBand + 240 * (N:ℝ)^2 ∧
    layerSum N balancedBand ≤ centeredLayers N + 82 * (N:ℝ)^2 := by
  have h₁ : layerSum N bandDefect ≤ layerSum N balancedBand := by
    refine layerSum_mono (fun t ht => ?_) _
    unfold bandDefect balancedBand
    linarith only [(balancedPair_error ht).1]
  have h₂ : layerSum N balancedBand - layerSum N bandDefect ≤ 80 * 1 * (N:ℝ)^2 := by
    refine layerSum_cost (by norm_num) ?_ hn
    intro t ht
    have hl : Real.log 4 ≤ 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith only [Real.log_two_lt_d9]
    unfold balancedBand bandDefect
    linarith only [(balancedPair_error ht).2,mul_le_mul_of_nonneg_left hl
      (Real.sqrt_nonneg (t:ℝ))]
  have hu : centeredLayers N - layerSum N bandDefect ≤ 240 * (N:ℝ)^2 := by
    unfold centeredLayers layerSum
    rw [← sum_sub_distrib]
    refine (sum_le_card_nsmul _ _ (60 * (N:ℝ)) ?_).trans ?_
    · intro j hj
      obtain ⟨hlt,hut⟩ := layerCut_size hn hj
      linarith only [hut,(cutoff_vs_halves (le_trans (by decide : 1 ≤ 2) hlt)).2]
    · rw [Nat.card_Ioc, show 5*N-N = 4*N by omega,nsmul_eq_mul]
      push_cast
      exact le_of_eq (by ring)
  have hl : layerSum N bandDefect - centeredLayers N ≤ 2 * (N:ℝ) := by
    unfold centeredLayers layerSum
    rw [← sum_sub_distrib]
    refine (sum_le_card_nsmul _ _ (1/2:ℝ) ?_).trans ?_
    · intro j hj
      have h := (layerCut_size hn hj).1
      linarith only [(cutoff_vs_halves (le_trans (by decide : 1 ≤ 2) h)).1]
    · rw [Nat.card_Ioc, show 5*N-N = 4*N by omega,nsmul_eq_mul]
      push_cast
      exact le_of_eq (by ring)
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  constructor
  · linarith only [hu,h₁]
  · nlinarith only [hl,h₂,show (N:ℝ) ≤ (N:ℝ)^2 by nlinarith]

theorem correctedGram_iff_quadraticUpper :
    QuadraticUpper (fun N => layerSum N correctedGram) ↔ QuadraticUpper centeredLayers := by
  constructor
  · rintro ⟨K,hK,h⟩
    refine ⟨K+320,by positivity,fun N hn => ?_⟩
    linarith only [h N hn,(correctedGram_layers hn).1]
  · rintro ⟨K,hK,h⟩
    refine ⟨K+340,by positivity,fun N hn => ?_⟩
    linarith only [h N hn,(correctedGram_layers hn).2]

theorem balancedBand_iff_quadraticUpper :
    QuadraticUpper (fun N => layerSum N balancedBand) ↔ QuadraticUpper centeredLayers := by
  constructor
  · rintro ⟨K,hK,h⟩
    refine ⟨K+240,by positivity,fun N hn => ?_⟩
    linarith only [h N hn,(balancedBand_layers hn).1]
  · rintro ⟨K,hK,h⟩
    refine ⟨K+82,by positivity,fun N hn => ?_⟩
    linarith only [h N hn,(balancedBand_layers hn).2]

/-- The unresolved signed estimate, with the off-diagonal pairs kept on
the right. The left side has no small-product divisor pairs. -/
def SignedGramBound : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
    layerSum N gramTail ≤ layerSum N densitySaving +
      layerSum N (fun t => momentSaving t (cubeLevel t)) +
      layerSum N pairEnergy + K * (N:ℝ)^2

theorem signedGramBound_iff : SignedGramBound ↔ QuadraticUpper centeredLayers := by
  rw [← correctedGram_iff_quadraticUpper]
  have he (N : ℕ) : layerSum N correctedGram = layerSum N gramTail -
      layerSum N densitySaving - layerSum N (fun t => momentSaving t (cubeLevel t)) -
      layerSum N pairEnergy := by
    unfold correctedGram netGram
    rw [layerSum_sub,layerSum_sub,layerSum_sub]
  constructor
  · rintro ⟨K,hK,h⟩
    refine ⟨K,hK,fun N hn => ?_⟩
    linarith only [he N,h N hn]
  · rintro ⟨K,hK,h⟩
    refine ⟨K,hK,fun N hn => ?_⟩
    linarith only [he N,h N hn]

theorem signedGramBound_implies_RH_and_betaGRH (h : SignedGramBound) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH :=
  quadraticUpper_implies_RH_and_betaGRH (signedGramBound_iff.mp h)

end
end F1.ThetaLinkModel.FixedFive.Multi
