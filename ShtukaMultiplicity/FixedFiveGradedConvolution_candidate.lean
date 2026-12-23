import ShtukaMultiplicity.FixedFiveGCDGram_candidate

/-!
# Graded Dirichlet convolution on a divisor box

> **STATUS: ACTIVE FRONTIER (Graded Dirichlet Convolution, Hankel/Poincaré GCD Contraction, Normalized Divisor Log-Trace, `s = 9/4` Block-Sum Equivalence, & Asymptotic Floor Drift — Zero Tensor-Network Buzzwords)**

The coefficients on d,e | m and k | m² encode e_d e_e = e_{de}.
On each prime axis these are ordinary polynomial multiplication coefficients.
Two extra pieces of data play different roles.

* Contracting the output with k ↦ gcd(k,m), reversing the second input
  and dividing by its reversed index gives the GCD form in FixedFiveGCDGram.
* The arithmetic grading d ↦ log d is additive on the support. Twice its
  mean on one input is log m, giving the exact centered statistic.
* Weighting the divisor d by d^s for any s ≥ 2 recovers the centered
  bound to within 4N log(2)/s, including s = 9/4. The source proves the
  power-sum statements. A separate mathematical argument interprets them
  in terms of direct sums of matrix multiplication tensors.

The unweighted schoolbook product count on the boxes m = splitLCM t
has a logarithm negligible compared with the arithmetic log mass, even
summed over all the layers. This comparison concerns these particular
boxes. No estimate on the signed centered error is assumed or proved.
-/

namespace F1.ThetaLinkModel.FixedFive.Multi.Graded
open Finset
noncomputable section

/-- Structure constants, with the finite index sets supplied separately. -/
def coeff (d e k : ℕ) : ℝ := if d * e = k then 1 else 0

/-- Polynomial multiplication on a prime axis, in zero-based indices. -/
theorem coeff_prime_axis {p : ℕ} (hp : 2 ≤ p) (i j k : ℕ) :
    coeff (p^i) (p^j) (p^k) = if i+j = k then 1 else 0 := by
  simp only [coeff, ← pow_add, (Nat.pow_right_injective hp).eq_iff]

/-- Products of two divisors stay in the output box. -/
theorem output_mem {m d e : ℕ} (hd : d ∈ m.divisors) (he : e ∈ m.divisors) :
    d * e ∈ (m^2).divisors := by
  obtain ⟨hdm, hm⟩ := Nat.mem_divisors.mp hd
  rw [Nat.mem_divisors, pow_two]
  exact ⟨mul_dvd_mul hdm (Nat.mem_divisors.mp he).1, mul_ne_zero hm hm⟩

/-- Equality of products splits over coprime boxes. -/
private theorem separate {a b x y r s : ℕ} (hab : a.Coprime b)
    (hx : x ∣ a) (hy : y ∣ b) (hr : r ∣ a) (hs : s ∣ b)
    (h : x * y = r * s) : x = r ∧ y = s := by
  have hxr : x ∣ r :=
    ((hab.coprime_dvd_left hx).coprime_dvd_right hs).dvd_of_dvd_mul_right
      (h ▸ dvd_mul_right x y)
  have hrx : r ∣ x :=
    ((hab.coprime_dvd_left hr).coprime_dvd_right hy).dvd_of_dvd_mul_right
      (h.symm ▸ dvd_mul_right r s)
  have hys : y ∣ s :=
    ((hab.symm.coprime_dvd_left hy).coprime_dvd_right hr).dvd_of_dvd_mul_left
      (h ▸ dvd_mul_left y x)
  have hsy : s ∣ y :=
    ((hab.symm.coprime_dvd_left hs).coprime_dvd_right hx).dvd_of_dvd_mul_left
      (h.symm ▸ dvd_mul_left s r)
  exact ⟨Nat.dvd_antisymm hxr hrx, Nat.dvd_antisymm hys hsy⟩

/-- Kronecker factorization of the structure constants on coprime boxes. -/
theorem coeff_coprime {a b d e k u v w : ℕ} (hab : a.Coprime b)
    (hd : d ∈ a.divisors) (he : e ∈ a.divisors) (hk : k ∈ (a^2).divisors)
    (hu : u ∈ b.divisors) (hv : v ∈ b.divisors) (hw : w ∈ (b^2).divisors) :
    coeff (d*u) (e*v) (k*w) = coeff d e k * coeff u v w := by
  have hiff : d*u*(e*v) = k*w ↔ d*e = k ∧ u*v = w := by
    rw [mul_mul_mul_comm]
    refine ⟨separate ((hab.pow_left 2).pow_right 2)
      (Nat.mem_divisors.mp (output_mem hd he)).1 (Nat.mem_divisors.mp (output_mem hu hv)).1
      (Nat.mem_divisors.mp hk).1 (Nat.mem_divisors.mp hw).1, ?_⟩
    rintro ⟨rfl,rfl⟩
    rfl
  simp only [coeff, hiff]
  split_ifs <;> try norm_num
  all_goals tauto

/-- The diagonal log operator is a derivation on the tensor support. -/
theorem grade_support {d e : ℕ} (hd : 0 < d) (he : 0 < e) (k : ℕ) :
    Real.log (k:ℝ) * coeff d e k =
      (Real.log (d:ℝ) + Real.log (e:ℝ)) * coeff d e k := by
  by_cases h : d*e = k
  · subst k
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  · simp [coeff, h]

/-- The output functional used below. -/
def contraction (m d u : ℕ) : ℝ :=
  ∑ k ∈ (m^2).divisors, coeff d u k * (Nat.gcd k m : ℝ)

theorem contraction_eq {m d u : ℕ} (hd : d ∈ m.divisors) (hu : u ∈ m.divisors) :
    contraction m d u = (Nat.gcd (d*u) m : ℝ) := by
  simp only [contraction, coeff, ite_mul, one_mul, zero_mul, sum_ite_eq, if_pos (output_mem hd hu)]

/-- Reverse e to m/e. The denominator cancels exactly over the integers. -/
theorem gcd_slice_integral {m d e : ℕ} (hd : d ∈ m.divisors) (he : e ∈ m.divisors) :
    contraction m d (m/e) = (Nat.gcd d e : ℝ) * ((m/e : ℕ):ℝ) := by
  obtain ⟨hem, hm⟩ := Nat.mem_divisors.mp he
  rw [contraction_eq hd (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hem, hm⟩)]
  have h := Nat.gcd_mul_right d (m/e) e
  rw [Nat.mul_div_cancel' hem] at h
  rw [h, Nat.cast_mul]

def gcdSlice (m d e : ℕ) : ℝ := contraction m d (m/e) / ((m/e : ℕ):ℝ)

theorem gcdSlice_eq {m d e : ℕ} (hd : d ∈ m.divisors) (he : e ∈ m.divisors) :
    gcdSlice m d e = (Nat.gcd d e : ℝ) := by
  have h := Nat.pos_of_mem_divisors
    (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp he).1,
      (Nat.mem_divisors.mp he).2⟩)
  rw [gcdSlice, gcd_slice_integral hd he, mul_div_cancel_right₀ _ (by positivity)]

/-- An ambient box for the actual initial-interval Gram form. -/
def ambient (z : ℕ) := (Icc 1 z).lcm id

theorem ambient_mem {d z : ℕ} (hd : d ∈ Icc 1 z) : d ∈ (ambient z).divisors := by
  exact Nat.mem_divisors.mpr ⟨dvd_lcm (f := id) hd,
    lcm_ne_zero_iff.mpr (fun _ hx => Nat.ne_of_gt (mem_Icc.mp hx).1)⟩

def sliceEnergy (z : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, gcdSlice (ambient z) d e * w d * w e

theorem sliceEnergy_eq (z : ℕ) (w : ℕ → ℝ) : sliceEnergy z w = gcdEnergy z w := by
  exact sum_congr rfl (fun _ hd => sum_congr rfl (fun _ he => by
    rw [gcdSlice_eq (ambient_mem hd) (ambient_mem he)]))

/-- The signed Möbius optimizer and its entire square-completion identity
carry over to the contracted tensor. -/
theorem sliceEnergy_odd_gap {z : ℕ} (hz : 1 ≤ z) (w : ℕ → ℝ)
    (hw : ∀ d, Even d → w d = 0) :
    sliceEnergy z w - (w 1)^2 / oddMass z =
      ∑ f ∈ Icc 1 z, (Nat.totient f:ℝ) *
        (gcdMultiples z w f - w 1 * gcdMultiples z (oddOptimal z) f)^2 := by
  rw [sliceEnergy_eq, gcdEnergy_odd_gap hz w hw]

/-- Twice the normalized trace of the arithmetic grading on one input. -/
def logMass (m : ℕ) : ℝ :=
  2 * (∑ d ∈ m.divisors, Real.log (d:ℝ)) / (m.divisors.card : ℝ)

theorem logMass_eq {m : ℕ} (hm : 0 < m) : logMass m = Real.log (m:ℝ) := by
  have hc : 0 < m.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩
  rw [logMass, div_eq_iff (by positivity), two_mul]
  conv_lhs =>
    rhs
    rw [← Nat.sum_div_divisors m (fun d => Real.log (d:ℝ))]
  rw [← sum_add_distrib]
  calc
    _ = ∑ _d ∈ m.divisors, Real.log (m:ℝ) := by
      refine sum_congr rfl (fun d hd => ?_)
      have hd0 := Nat.pos_of_mem_divisors hd
      have hdiv := (Nat.mem_divisors.mp hd).1
      have hu := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr
        ⟨Nat.div_dvd_of_dvd hdiv, hm.ne'⟩)
      rw [← Real.log_mul (by positivity) (by positivity), ← Nat.cast_mul, Nat.mul_div_cancel' hdiv]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem logMass_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    logMass (a*b) = logMass a + logMass b := by
  rw [logMass_eq (Nat.mul_pos ha hb), logMass_eq ha, logMass_eq hb,
    Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

/-- Identical local coefficient arrays can carry different arithmetic traces. -/
theorem distinct_grades {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) :
    (∀ i j k : ℕ, coeff (p^i) (p^j) (p^k) = coeff (q^i) (q^j) (q^k)) ∧
      logMass p < logMass q := by
  refine ⟨fun i j k => by rw [coeff_prime_axis hp, coeff_prime_axis (hp.trans hpq.le)], ?_⟩
  rw [logMass_eq (by omega : 0 < p), logMass_eq (by omega : 0 < q)]
  exact Real.log_lt_log (by positivity) (by exact_mod_cast hpq)

def centeredTrace (N : ℕ) : ℝ :=
  ∑ j ∈ Ioc N (5*N), (logMass (splitLCM (layerCut N j)) - (layerCut N j:ℝ)/2)

theorem centeredTrace_eq (N : ℕ) : centeredTrace N = centeredLayers N := by
  simp only [centeredTrace, centeredLayers, cutoffError, logMass_eq (splitLCM_pos _)]

theorem centeredTrace_iff : QuadraticUpper centeredTrace ↔ QuadraticUpper centeredLayers := by
  rw [funext centeredTrace_eq]

/-- The dimension of a full divisor box has sublinear logarithm in the
arithmetic grade. The constant absorbs only primes below exp (1 / η). -/
theorem log_card_divisors_le {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      Real.log (m.divisors.card : ℝ) ≤ η * Real.log (m : ℝ) + C := by
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.exp (1/η))
  let δ := η * Real.log 2
  have hδ : 0 < δ := mul_pos hη (Real.log_pos (by norm_num))
  let c := δ - 1 - Real.log δ
  have hc : 0 ≤ c := sub_nonneg.mpr (Real.log_le_sub_one_of_pos hδ)
  refine ⟨B * c, by positivity, fun m hm => ?_⟩
  have hp : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.factorization_prod_pow_eq_self hm.ne'
  have hl : Real.log (m:ℝ) =
      ∑ p ∈ m.primeFactors, (m.factorization p:ℝ) * Real.log p := by
    have he := congrArg (fun x : ℕ => Real.log (x:ℝ)) hp
    simp only [Nat.cast_prod, Nat.cast_pow] at he
    rw [Real.log_prod (fun p h => pow_ne_zero _ <|
      Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero)] at he
    simpa only [Real.log_pow] using he.symm
  have hcount : (∑ p ∈ m.primeFactors, if p < B then c else 0) ≤ (B:ℝ) * c := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hsub : m.primeFactors.filter (· < B) ⊆ range B :=
      fun p hp' => mem_range.mpr (mem_filter.mp hp').2
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_card hsub).trans_eq (card_range B))) hc
  rw [Nat.card_divisors hm.ne', Nat.cast_prod,
    Real.log_prod (fun p _ => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), hl, mul_sum]
  refine le_trans ?_ (add_le_add le_rfl hcount)
  rw [← sum_add_distrib]
  refine sum_le_sum fun p h => ?_
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
  simp only [Nat.cast_succ]
  let a : ℝ := m.factorization p
  have ha : 0 ≤ a := Nat.cast_nonneg _
  split
  · have hs := Real.log_le_sub_one_of_pos (mul_pos hδ (show 0 < a + 1 by positivity))
    rw [Real.log_mul hδ.ne' (by positivity)] at hs
    have hd : δ ≤ η * Real.log p :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) h2) hη.le
    change Real.log (a + 1) ≤ η * (a * Real.log p) + (δ - 1 - Real.log δ)
    linarith only [hs, mul_le_mul_of_nonneg_left hd ha]
  · rename_i hlarge
    have he : Real.exp (1/η) ≤ (p:ℝ) := hB.le.trans (Nat.cast_le.mpr (le_of_not_gt hlarge))
    have hs := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp, div_le_iff₀ hη] at hs
    change Real.log (a + 1) ≤ η * (a * Real.log p) + 0
    linarith only [Real.log_le_sub_one_of_pos (show 0 < a + 1 by positivity),
      mul_le_mul_of_nonneg_left hs ha]


/-! ## Direct sums with the arithmetic dimensions restored -/

/-- A divisor d contributes d^s. The definition uses exp to expose its grade. -/
def blockMass (s : ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, Real.exp (s * Real.log (d:ℝ))

private theorem square_tail (m : ℕ) :
    (∑ d ∈ Icc 1 m, 1/(d:ℝ)^2) ≤ 2 - 2/((m:ℝ)+1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos _), Nat.cast_succ]
    have ht : 1/((m:ℝ)+1)^2 ≤ 2/((m:ℝ)+1) - 2/((m:ℝ)+1+1) := by
      field_simp
      nlinarith
    linarith only [ih,ht]

/-- All the smaller blocks together cost at most one more largest block. -/
theorem blockMass_bounds {s : ℝ} (hs : 2 ≤ s) {m : ℕ} (hm : 0 < m) :
    Real.exp (s * Real.log (m:ℝ)) ≤ blockMass s m ∧
      blockMass s m ≤ Real.exp (s * Real.log (m:ℝ)) * 2 := by
  constructor
  · exact single_le_sum (f := fun d : ℕ => Real.exp (s * Real.log (d:ℝ)))
      (fun _ _ => (Real.exp_pos _).le) (Nat.mem_divisors_self m hm.ne')
  have hsums : (∑ d ∈ m.divisors, 1/(d:ℝ)^2) ≤ 2 := by
    have hsub : m.divisors ⊆ Icc 1 m :=
      fun _ hd => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      ((square_tail m).trans (sub_le_self _ (by positivity)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsums (Real.exp_pos _).le)
  unfold blockMass
  rw [← Nat.sum_div_divisors m (fun d => Real.exp (s * Real.log (d:ℝ))), mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd0 := Nat.pos_of_mem_divisors hd
  have he := Nat.dvd_of_mem_divisors hd
  have hu := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd he, hm.ne'⟩)
  have hlog : Real.log (m:ℝ) = Real.log ((m/d:ℕ):ℝ) + Real.log (d:ℝ) := by
    rw [← Real.log_mul (by positivity) (by positivity), ← Nat.cast_mul, Nat.div_mul_cancel he]
  have hpow : 1/(d:ℝ)^2 = Real.exp (-(2 * Real.log (d:ℝ))) := by
    rw [Real.exp_neg, one_div, show 2 * Real.log (d:ℝ) = Real.log ((d:ℝ)^2) by
      rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  rw [hpow, ← Real.exp_add, Real.exp_le_exp, hlog]
  linarith only [mul_le_mul_of_nonneg_right hs (Real.log_nonneg (show 1 ≤ (d:ℝ) by exact_mod_cast hd0))]

theorem blockLog_bounds {s : ℝ} (hs : 2 ≤ s) {m : ℕ} (hm : 0 < m) :
    Real.log (m:ℝ) ≤ Real.log (blockMass s m) / s ∧
      Real.log (blockMass s m) / s ≤ Real.log (m:ℝ) + Real.log 2 / s := by
  have hs0 : 0 < s := by linarith
  obtain ⟨hl,hu⟩ := blockMass_bounds hs hm
  have h₁ := Real.log_le_log (Real.exp_pos _) hl
  have h₂ := Real.log_le_log ((Real.exp_pos _).trans_le hl) hu
  rw [Real.log_exp] at h₁
  rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h₂
  rw [le_div_iff₀ hs0, div_le_iff₀ hs0, add_mul, div_mul_cancel₀ _ hs0.ne']
  constructor <;> linarith

/-- Center the log of the direct-sum power sum at the original cutoffs. -/
def blockLayers (s : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Ioc N (5*N),
    (Real.log (blockMass s (splitLCM (layerCut N j))) / s - (layerCut N j:ℝ)/2)

theorem blockLayers_bounds {s : ℝ} (hs : 2 ≤ s) (N : ℕ) :
    centeredLayers N ≤ blockLayers s N ∧
      blockLayers s N ≤ centeredLayers N + 4*N*(Real.log 2 / s) := by
  unfold centeredLayers cutoffError blockLayers
  constructor
  · exact sum_le_sum (fun _ _ => sub_le_sub (blockLog_bounds hs (splitLCM_pos _)).1 le_rfl)
  have hc : (∑ _j ∈ Ioc N (5*N), Real.log 2 / s) = 4*N*(Real.log 2 / s) := by
    rw [sum_const, Nat.card_Ioc, show 5*N-N = 4*N by omega, nsmul_eq_mul]
    push_cast
    rfl
  rw [← hc, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  linarith only [(blockLog_bounds hs (splitLCM_pos (layerCut N j))).2]

theorem blockLayers_iff {s : ℝ} (hs : 2 ≤ s) :
    QuadraticUpper (blockLayers s) ↔ QuadraticUpper centeredLayers := by
  constructor
  · rintro ⟨K,hK,h⟩
    exact ⟨K,hK,fun N hn => (blockLayers_bounds hs N).1.trans (h N hn)⟩
  · rintro ⟨K,hK,h⟩
    have hs0 : 0 < s := by linarith
    have hl : 0 ≤ Real.log 2 / s := div_nonneg (Real.log_nonneg (by norm_num)) hs0.le
    refine ⟨K + 4*(Real.log 2 / s), by positivity, fun N hn => ?_⟩
    have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
    have hsq : (N:ℝ) ≤ (N:ℝ)^2 := by nlinarith
    linarith only [(blockLayers_bounds hs N).2, h N hn, mul_le_mul_of_nonneg_right hsq hl]

/-- The numerical exponent 9/4 is one instance. This statement is about
finite power sums and does not import any tensor complexity theorem. -/
theorem nine_fourths_iff_signed :
    QuadraticUpper (blockLayers (9/4)) ↔ SignedGramBound :=
  (blockLayers_iff (by norm_num : (2:ℝ) ≤ 9/4)).trans signedGramBound_iff.symm

/-- Explicit sum of rank-one arrays, one per pair of input indices. -/
theorem schoolbook_decomposition {m d e : ℕ} (hd : d ∈ m.divisors) (he : e ∈ m.divisors)
    (k : ℕ) :
    coeff d e k = ∑ i ∈ m.divisors, ∑ j ∈ m.divisors,
      (if d = i then (1:ℝ) else 0) * (if e = j then (1:ℝ) else 0) * coeff i j k := by
  rw [sum_eq_single_of_mem d hd, sum_eq_single_of_mem e he]
  · simp
  · intro j _ hne
    simp [Ne.symm hne]
  · intro i _ hne
    simp [Ne.symm hne]

/-- Log of the product of the lengths of those decompositions.
A tensor product of the explicit decompositions multiplies their lengths. -/
def schoolbookLog (N : ℕ) : ℝ :=
  ∑ j ∈ Ioc N (5*N), 2 * Real.log ((splitLCM (layerCut N j)).divisors.card : ℝ)

theorem schoolbookLog_nonneg (N : ℕ) : 0 ≤ schoolbookLog N := by
  refine sum_nonneg (fun j _ => mul_nonneg zero_le_two (Real.log_nonneg ?_))
  have hc : 0 < (splitLCM (layerCut N j)).divisors.card :=
    card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (splitLCM_pos _).ne'⟩
  exact_mod_cast hc

/-- Every box at a sufficiently large scale contains any prescribed power of two.
No estimate on the distribution of odd split primes is used here. -/
theorem power_two_le_layer {N j r : ℕ} (hr : 0 < r) (hN : 2^r ≤ N)
    (hj : j ∈ Ioc N (5*N)) : 2^r ≤ splitLCM (layerCut N j) := by
  apply Nat.le_of_dvd (splitLCM_pos _)
  rw [prime_pow_dvd_splitLCM Nat.prime_two hr]
  refine ⟨hN.trans ?_, Or.inl rfl⟩
  obtain ⟨hj₁,hj₂⟩ := mem_Ioc.mp hj
  apply (Nat.le_div_iff_mul_le (by omega : 0 < j)).mpr
  calc
    N*j ≤ (N+1)^2 * (5*N) := Nat.mul_le_mul (by nlinarith) hj₂
    _ = _ := by ring

open Filter Asymptotics

/-- The unweighted logarithmic cost is little-o of the uncentered arithmetic
mass on the actual sequence of layer products. This is a one-sided obstruction
to identifying the two by a fixed constant. It gives no cancellation estimate. -/
theorem schoolbookLog_isLittleO :
    schoolbookLog =o[atTop] (fun N => Real.log (detLayers N : ℝ)) := by
  refine isLittleO_iff.mpr ?_
  intro ε hε
  obtain ⟨C, _, hC⟩ := log_card_divisors_le (show 0 < ε/4 by positivity)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨r, hr⟩ := exists_nat_gt (4*C / (ε * Real.log 2))
  have hlarge : 4*C ≤ ε * (((r+1:ℕ):ℝ) * Real.log 2) := by
    have hh := (div_lt_iff₀ (mul_pos hε hlog)).mp hr
    rw [Nat.cast_succ]
    linarith only [hh, mul_pos hε hlog]
  filter_upwards [eventually_ge_atTop (2^(r+1))] with N hN
  have hD : 1 ≤ (detLayers N : ℝ) := by exact_mod_cast detLayers_pos N
  rw [Real.norm_eq_abs, abs_of_nonneg (schoolbookLog_nonneg N),
    Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hD)]
  unfold detLayers schoolbookLog
  rw [Nat.cast_prod, Real.log_prod (fun j _ => Nat.cast_ne_zero.mpr (splitLCM_pos _).ne'), mul_sum]
  refine sum_le_sum (fun j hj => ?_)
  have hp : (2:ℝ)^(r+1) ≤ (splitLCM (layerCut N j):ℝ) := by
    exact_mod_cast power_two_le_layer (Nat.succ_pos r) hN hj
  have hm := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hm
  linarith only [hC _ (splitLCM_pos (layerCut N j)), hlarge,
    mul_le_mul_of_nonneg_left hm hε.le]

/-- The existing signed discrepancy condition is precisely the upper bound
for these centered traces. -/
theorem signedGramBound_iff_trace : SignedGramBound ↔ QuadraticUpper centeredTrace :=
  signedGramBound_iff.trans centeredTrace_iff.symm


/-! ## What the deterministic linear coefficient measures -/

/-- The coefficient for mean fractional part 1/2, since there are 4N terms. -/
def drift : ℝ := 5 * Real.log 5 / 2 - 14/5

/-- An exact finite comparison, including the sign of the floor contribution. -/
theorem drift_error {N : ℕ} (hn : 1 ≤ N) :
    |((N:ℝ)^2 - layerBias N) - drift * N + (layerFloorLoss N - 2*N)/2| ≤ 1 := by
  have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hpos : 0 < (N:ℝ) := zero_lt_one.trans_le h1
  have ha : 1/(5*(N:ℝ)) ≤ 1/5 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hb : 13*((N:ℝ)+1)^2/(250*(N:ℝ)^3) ≤ 2/5 := by
    rw [div_le_iff₀ (by positivity)]
    have hs : ((N:ℝ)+1)^2 ≤ (2*(N:ℝ))^2 := by gcongr; linarith
    nlinarith only [hs, sq_nonneg (N:ℝ), mul_le_mul_of_nonneg_left h1 (sq_nonneg (N:ℝ))]
  obtain ⟨hl,hu⟩ := layerBias_expansion hn
  unfold drift
  apply abs_le.mpr
  constructor <;> linarith only [ha,hb,hl,hu,show 0 ≤ 1/(5*(N:ℝ)) by positivity]

open scoped Topology

/-- The input is the mean fractional part estimate. The analytic proof of
that input is separate from this algebraic implication. -/
theorem drift_of_floor_mean
    (h : Tendsto (fun N : ℕ => layerFloorLoss N / (N:ℝ)) atTop (𝓝 2)) :
    Tendsto (fun N : ℕ => ((N:ℝ)^2 - layerBias N) / (N:ℝ)) atTop (𝓝 drift) := by
  let main := fun N : ℕ => drift - (layerFloorLoss N / (N:ℝ) - 2) / 2
  have hm : Tendsto main atTop (𝓝 drift) := by
    simpa only [main, sub_self, zero_div, sub_zero] using
      (tendsto_const_nhds (x := drift)).sub ((h.sub (tendsto_const_nhds (x := (2:ℝ)))).div_const 2)
  have hz := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  have hlow : Tendsto (fun N => main N - 1/(N:ℝ)) atTop (𝓝 drift) := by
    simpa only [sub_zero] using hm.sub hz
  have hupp : Tendsto (fun N => main N + 1/(N:ℝ)) atTop (𝓝 drift) := by
    simpa only [add_zero] using hm.add hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 1] with N hn
    have hpos : 0 < (N:ℝ) := by exact_mod_cast hn
    obtain ⟨hl,hu⟩ := abs_le.mp (drift_error hn)
    dsimp [main]
    field_simp
    linarith

end
end F1.ThetaLinkModel.FixedFive.Multi.Graded
