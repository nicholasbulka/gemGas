import ShtukaMultiplicity.FixedFiveHadamardProjector_candidate
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Balanced integral relations and fixed-base Gaussian pool chains

> **STATUS: ACTIVE FRONTIER (Balanced CRT Reblocking, Flat-Lift Dispersion, Universal Base-Five Gaussian Chain, & Zero-Deficit `TightPoolBound ↔ PresentationBound ↔ FactorialBound` Equivalence — Zero Tensor-Network Vocabulary)**

Write X = n², k = 5^u with u = floor(log₅ n), r = n³ and m = k r.
This file concerns the canonical full shell and the corresponding positive
windows in FixedFiveSquareFactorial. The asymptotic bound on the one-sided
arithmetic excess is still open.

* Distribute the copies of each accepted modulus to distinct least-loaded
  slots. The largest load is at most 5X times every other load.
  With floor(m/p) copies at p, the resulting diagonal D presents exactly
  the Hadamard projector image via CRT. Its squared column product is
  J(n)², the minimum among all covering presentations of every dimension.
  In particular PresentationBound is equivalent to FactorialBound.
* With one additional copy per accepted modulus, both conjugate rank
  drops cover the entire required slope. Rounding each diagonal entry up
  to a nearby multiple at a common scale gives strict trace dispersion.
* Theorem universal_chain chooses the Gaussian steps before the output
  integers. A seed supplies base-five digits to private coordinates.
  Paired multipliers 2+i and 2-i scale the active coordinates, followed
  by a fold and identity padding. The gross log cost fits k log(5)/2.
  The general seesaw identity recovers the transfer in the off-diagonal
  Gram block and preserves the seed Gram block.
* Theorems tight_pool and tight_pool_loss construct the imported witness
  on every full positive square window n ≥ 5. The pool has n³ rows, target
  rank n³, width at most kn³ and both real error fields zero. The declared
  seed allowance is 1000 n^12 exp(k excess(n)). Theorem seed_floor proves
  that exp(k excess(n)) is necessary whenever the two error fields vanish.
  The allowance can exceed the actual maximum row norm.

There is a distinction between the matrices and their proof data. The
factorial projector on all candidate moduli selects the factors used in
the seed. The proof chooses tie breaks and Gaussian factors existentially.
Only the steps of universal_chain are independent of the seed data.

Build from the project root after FixedFiveHadamardProjector with
`lake build ShtukaMultiplicity.FixedFiveBalancedPool`.
-/


namespace F1.ThetaLinkModel.FixedFive.Ratios
open Finset
open scoped Matrix

/-- Product of `2 × 2` Gaussian block determinants `i^2 + 1` for `0 ≤ i < m`. -/
def rootProduct (m : ℕ) : ℕ :=
  ∏ i ∈ Finset.range m, (i ^ 2 + 1)

theorem rootProduct_pos (m : ℕ) : 0 < rootProduct m :=
  Finset.prod_pos fun i _ => Nat.succ_pos (i ^ 2)

theorem dvd_rootProduct_iff {m p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hpm : p ≤ m) :
    p ∣ rootProduct m ↔ p % 4 = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  unfold rootProduct
  rw [Prime.dvd_finset_prod_iff hp.prime]
  constructor
  · rintro ⟨i, _, hdvd⟩
    have hz : ((i ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hz
    have hsq : IsSquare (-1 : ZMod p) := ⟨(i : ZMod p), by linear_combination -hz⟩
    have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
    omega
  · intro hmod
    have hne3 : p % 4 ≠ 3 := by omega
    obtain ⟨z, hz⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr hne3
    refine ⟨z.val, Finset.mem_range.mpr (lt_of_lt_of_le (ZMod.val_lt z) hpm), ?_⟩
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hz]
    ring

/-- Block-diagonal integral matrix of `2 × 2` Gaussian blocks `B_i = i I + R`. -/
def rootMatrix (m : ℕ) : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℤ :=
  Matrix.blockDiagonal fun i : Fin m => Hadamard.block i.val

theorem det_rootMatrix (m : ℕ) : (rootMatrix m).det = (rootProduct m : ℤ) := by
  rw [rootMatrix, Matrix.det_blockDiagonal]
  simp only [Hadamard.block_det]
  rw [rootProduct, Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun i : ℕ => ((i : ℤ) ^ 2 + 1)) m]
  refine Finset.prod_congr rfl fun i _ => ?_
  push_cast
  rfl

end F1.ThetaLinkModel.FixedFive.Ratios

namespace F1.ThetaLinkModel.FixedFive.Reblock
open Finset Hadamard

/-! ## Balancing copies among distinct slots -/

/-- Select k least-loaded distinct slots, taking a minimum of the remaining
slots at each step. Ties may be broken arbitrarily. -/
private theorem least_loaded {r k : ℕ} (load : Fin r → ℕ) (hk : k ≤ r) :
    ∃ t : Finset (Fin r), t.card = k ∧ ∀ i ∈ t, ∀ j ∉ t, load i ≤ load j := by
  induction k with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht, hmin⟩ := ih (by omega)
    have hne : (univ \ t).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ t), card_univ, Fintype.card_fin, ht]
      omega
    obtain ⟨u, hu, hmu⟩ := exists_min_image _ load hne
    refine ⟨insert u t, by rw [card_insert_of_notMem (mem_sdiff.mp hu).2, ht], ?_⟩
    intro i hi j hj
    have hj' : j ∉ t := fun h => hj (mem_insert_of_mem h)
    rcases mem_insert.mp hi with rfl | hi'
    · exact hmu j (mem_sdiff.mpr ⟨mem_univ _, hj'⟩)
    · exact hmin i hi' j hj'

/-- Give each new factor to its requested number of distinct least-loaded
slots. The ratio of any two loads stays bounded by the largest allowed factor. -/
theorem exists_balanced {r B : ℕ} (hB : 1 ≤ B) (s : Finset ℕ) (m w : ℕ → ℕ)
    (hm : ∀ d ∈ s, m d ≤ r) (hw : ∀ d ∈ s, 1 ≤ w d ∧ w d ≤ B) :
    ∃ a : ℕ → Finset (Fin r), (∀ d ∈ s, (a d).card = m d) ∧
      ∀ i j : Fin r, (∏ d ∈ s, if i ∈ a d then w d else 1) ≤
        B * (∏ d ∈ s, if j ∈ a d then w d else 1) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp [hB]⟩
  | @insert d s hd ih =>
    obtain ⟨a, hcard, hbal⟩ := ih
      (fun e he => hm e (mem_insert_of_mem he))
      (fun e he => hw e (mem_insert_of_mem he))
    let load (i : Fin r) := ∏ e ∈ s, if i ∈ a e then w e else 1
    obtain ⟨t, ht, hmin⟩ := least_loaded load (hm d (mem_insert_self _ _))
    let b : ℕ → Finset (Fin r) := fun e => if e = d then t else a e
    have hb : ∀ e ∈ s, b e = a e := by
      intro e he
      exact if_neg (fun (heq : e = d) => hd (heq ▸ he))
    refine ⟨b, ?_, ?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | he'
      · simpa [b] using ht
      · rw [hb e he']
        exact hcard e he'
    · have hstep (i : Fin r) :
          (∏ e ∈ insert d s, if i ∈ b e then w e else 1) =
            (if i ∈ t then w d else 1) * load i := by
        rw [prod_insert hd, show b d = t from if_pos rfl]
        congr 1
        exact prod_congr rfl fun e he => by rw [hb e he]
      intro i j
      rw [hstep, hstep]
      obtain ⟨hw1, hwB⟩ := hw d (mem_insert_self _ _)
      by_cases hi : i ∈ t
      · rw [if_pos hi]
        by_cases hj : j ∈ t
        · rw [if_pos hj, mul_left_comm B]
          exact Nat.mul_le_mul_left _ (hbal i j)
        · rw [if_neg hj, one_mul]
          exact Nat.mul_le_mul hwB (hmin i hi j hj)
      · rw [if_neg hi, one_mul]
        apply (hbal i j).trans
        apply Nat.mul_le_mul_left
        exact Nat.le_mul_of_pos_left _ (by split <;> omega)

/-- The largest column log is at most log B above the average column log. -/
theorem log_balanced {r B : ℕ} (hr : 0 < r) (hB : 1 ≤ B) (D : Fin r → ℕ)
    (hpos : ∀ i, 0 < D i) (hbal : ∀ i j, D i ≤ B * D j) (i : Fin r) :
    Real.log (D i : ℝ) ≤ Real.log (B : ℝ) + Real.log ((∏ j, D j : ℕ) : ℝ) / (r : ℝ) := by
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hb' : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hp (j : Fin r) : 0 < (D j : ℝ) := Nat.cast_pos.mpr (hpos j)
  have hterm (j : Fin r) : Real.log (D i : ℝ) - Real.log (B : ℝ) ≤ Real.log (D j : ℝ) := by
    have h := Real.log_le_log (hp i) (Nat.cast_le.mpr (hbal i j))
    rw [Nat.cast_mul, Real.log_mul hb'.ne' (hp j).ne'] at h
    linarith only [h]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at hsum
  rw [Nat.cast_prod, Real.log_prod (fun j _ => (hp j).ne')]
  linarith only [(le_div_iff₀ hr').mpr hsum]

/-- The multiplicative spread 5n² costs at most a subpower in log height. -/
theorem log_overhead {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hd : 0 < δ) :
    Real.log ((5 * n^2 : ℕ) : ℝ) ≤ (4 + 2 * δ⁻¹) * (n : ℝ) ^ δ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have hpow := Real.one_le_rpow hn' hd.le
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 δ)
  rw [Real.log_rpow hn0] at h
  have hlog : Real.log (n : ℝ) ≤ δ⁻¹ * (n : ℝ) ^ δ := by
    rw [← div_eq_inv_mul, le_div_iff₀ hd]
    linarith only [h]
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Nat.cast_ofNat]
  linarith only [hlog, hpow, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]

/-- Select factors by the arithmetic projector on all candidate moduli. -/
def ticket (X d : ℕ) : ℕ := if Hadamard.weight X d = 1 then d else 1

theorem ticket_eq {X d : ℕ} (hd : d ∈ sites X) :
    ticket X d = if d ∈ shell X then d else 1 := by
  have hs := (sites_spec hd).1
  haveI : Fact (1 < d) := ⟨by omega⟩
  rw [ticket, Hadamard.weight_eq hd]
  split <;> simp

theorem shell_sites (X : ℕ) : shell X ⊆ sites X := by
  intro p hp
  obtain ⟨h, hpr, hm⟩ := shell_spec hp
  have := hpr.two_le
  exact mem_filter.mpr ⟨mem_Ioc.mpr h, prime_six hpr (by omega)⟩

def shellProd (n : ℕ) : ℕ := ∏ p ∈ shell (n^2), p

/-- Each selected modulus uses distinct slots. The extra copy z = 1 will
remove the entire rounding deficit from the eventual rank estimate. -/
structure Packing (n z : ℕ) where
  slots : ℕ → Finset (Fin (rankSize n))
  D : Fin (rankSize n) → ℕ
  count : ∀ d ∈ sites (n^2), (slots d).card = copies n d + z
  pos : ∀ i, 0 < D i
  dv : ∀ p ∈ shell (n^2), ∀ i ∈ slots p, p ∣ D i
  balance : ∀ i j, D i ≤ (5*n^2) * D j
  product : (∏ i, D i) = J n * (shellProd n)^z

theorem exists_packing {n z : ℕ} (hn : 1 ≤ n) (hz : z ≤ 1) :
    Nonempty (Packing n z) := by
  have hr : 0 < rankSize n := Nat.pow_pos hn
  have h5 : 1 ≤ 5*n^2 := by nlinarith
  have hm : ∀ d ∈ sites (n^2), copies n d + z ≤ rankSize n := by
    intro d hd
    have hl := (sites_spec hd).1.1
    have hkd : steps n < d := (steps_le hn).trans_lt (by nlinarith)
    have hlt : copies n d < rankSize n := by
      unfold copies
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < d), mul_comm (steps n)]
      exact Nat.mul_lt_mul_of_pos_left hkd hr
    omega
  have hw : ∀ d ∈ sites (n^2), 1 ≤ ticket (n^2) d ∧ ticket (n^2) d ≤ 5*n^2 := by
    intro d hd
    have h := (sites_spec hd).1
    rw [ticket_eq hd]
    split <;> omega
  obtain ⟨s, hc, hbal⟩ := exists_balanced h5 (sites (n^2)) (fun d => copies n d + z)
    (ticket (n^2)) hm hw
  let D (i : Fin (rankSize n)) := ∏ d ∈ sites (n^2), if i ∈ s d then ticket (n^2) d else 1
  refine ⟨⟨s, D, hc, ?_, ?_, hbal, ?_⟩⟩
  · intro i
    refine prod_pos fun d hd => ?_
    split
    · exact (hw d hd).1
    · exact Nat.one_pos
  · intro p hp i hi
    have hd := shell_sites _ hp
    have h := dvd_prod_of_mem (fun d => if i ∈ s d then ticket (n^2) d else 1) hd
    dsimp only at h
    rw [if_pos hi, ticket_eq hd, if_pos hp] at h
    exact h
  · unfold D
    rw [prod_comm]
    calc
      _ = ∏ d ∈ sites (n^2), if d ∈ shell (n^2) then d ^ (copies n d + z) else 1 := by
        refine prod_congr rfl fun d hd => ?_
        rw [← prod_filter (fun i => i ∈ s d) (fun _ => ticket (n^2) d),
          filter_mem_eq_inter, univ_inter, prod_const, hc d hd, ticket_eq hd]
        split <;> simp
      _ = _ := by
        rw [← prod_filter (fun d => d ∈ shell (n^2)) (fun d => d ^ (copies n d + z)),
          filter_mem_eq_inter, inter_eq_right.mpr (shell_sites _)]
        simp only [pow_add, prod_mul_distrib, prod_pow, copies, J, shellProd]

theorem packing_column {n z : ℕ} (hn : 1 ≤ n) (P : Packing n z)
    (i : Fin (rankSize n)) :
    Real.log (P.D i : ℝ) ≤ Real.log ((5 * n^2 : ℕ) : ℝ) +
      Real.log ((J n * shellProd n ^ z : ℕ) : ℝ) / (rankSize n : ℝ) := by
  rw [← P.product]
  exact log_balanced (Nat.pow_pos hn) (by nlinarith) _ P.pos P.balance i

theorem extra_cost {n : ℕ} (hn : 5 ≤ n) :
    Real.log (shellProd n : ℝ) ≤ (rankSize n : ℝ) * Real.log ((5 * n^2 : ℕ) : ℝ) := by
  have hcard : (shell (n^2)).card ≤ rankSize n := by
    refine (card_le_card (filter_subset _ (Ioc (n^2) (5*n^2)))).trans ?_
    rw [Nat.card_Ioc, rankSize]
    refine (Nat.sub_le _ _).trans ?_
    have := Nat.mul_le_mul_left (n^2) hn
    nlinarith
  have hp : 0 < shellProd n := prod_pos fun _ h => (shell_spec h).2.1.pos
  have ub : shellProd n ≤ (5*n^2)^(rankSize n) := by
    refine le_trans (prod_le_prod' (s := shell (n^2)) (g := fun _ => 5*n^2)
      (fun p hp => (shell_spec hp).1.2)) ?_
    rw [prod_const]
    exact Nat.pow_le_pow_right (by nlinarith) hcard
  rw [← Real.log_pow, ← Nat.cast_pow]
  exact Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr ub)

theorem packed_max {n : ℕ} (hn : 5 ≤ n) (P : Packing n 1) :
    ∃ B : ℕ, 1 ≤ B ∧ (∀ i, P.D i ≤ B) ∧
      Real.log (B : ℝ) ≤ Real.log (J n : ℝ) / (rankSize n : ℝ) +
        2 * Real.log ((5*n^2 : ℕ) : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hr : 0 < rankSize n := Nat.pow_pos hn1
  obtain ⟨i, _, hi⟩ := exists_max_image univ P.D ⟨⟨0,hr⟩, mem_univ _⟩
  refine ⟨P.D i, P.pos i, fun j => hi j (mem_univ _), ?_⟩
  have h := packing_column hn1 P i
  have hp : 0 < shellProd n := prod_pos fun _ hm => (shell_spec hm).2.1.pos
  rw [pow_one, Nat.cast_mul (J n), Real.log_mul (Nat.cast_ne_zero.mpr (J_pos n).ne')
    (Nat.cast_ne_zero.mpr hp.ne'), add_div] at h
  have hcost := (div_le_iff₀ (Nat.cast_pos.mpr hr : (0 : ℝ) < rankSize n)).mpr
    ((extra_cost hn).trans_eq (mul_comm _ _))
  linarith only [h, hcost]

/-! ## CRT and optimal integral presentations -/

/-- Independent integral relations, one per coordinate. -/
def diag {r : ℕ} (D : Fin r → ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.diagonal (fun i => (D i : ℤ))

theorem diag_det {r : ℕ} (D : Fin r → ℕ) : (diag D).det = ↑(∏ i, D i) := by
  rw [diag, Matrix.det_diagonal, Nat.cast_prod]

theorem diag_column {r : ℕ} (D : Fin r → ℕ) (j : Fin r) :
    (∑ i : Fin r, (diag D i j : ℝ) ^ 2) = (D j : ℝ)^2 := by
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp [diag]
  · intro i _ hij
    simp [diag, Matrix.diagonal_apply_ne _ hij]

/-- Quotienting the source by relations in the kernel preserves the image. -/
theorem diag_descend {r : ℕ} {M : Type} [AddCommGroup M] (D : Fin r → ℕ)
    (g : (Fin r → ℤ) →+ M) (hg : ∀ x : Fin r → ℤ, g (fun i => (D i : ℤ) * x i) = 0) :
    ∃ f : Cok (diag D) →+ M, Set.range f = Set.range g := by
  let N := LinearMap.range (Matrix.toLin' (diag D))
  have h : N ≤ g.toIntLinearMap.ker := by
    rintro _ ⟨x, rfl⟩
    have he : Matrix.toLin' (diag D) x = fun i => (D i : ℤ) * x i := by
      rw [Matrix.toLin'_apply, diag]
      exact funext fun i => Matrix.mulVec_diagonal _ _ i
    rw [LinearMap.mem_ker, he]
    exact hg x
  refine ⟨(N.liftQ g.toIntLinearMap h).toAddMonoidHom, ?_⟩
  exact congrArg (fun S : Submodule ℤ M => (S : Set M)) (N.range_liftQ g.toIntLinearMap h)

/-- One integer realizes a prescribed residue at each selected prime. -/
private theorem crt_selected {T : Finset ℕ} (s : Finset ↥T)
    (hp : ∀ d ∈ s, Nat.Prime d.val) (z : ∀ d : ↥T, ZMod d.val) :
    ∃ x : ℕ, ∀ d ∈ s, (x : ZMod d.val) = z d := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun d hd => (Finset.notMem_empty d hd).elim⟩
  | @insert a s ha ih =>
    have hpa := hp a (Finset.mem_insert_self a s)
    have hps : ∀ d ∈ s, Nat.Prime d.val :=
      fun d hd => hp d (Finset.mem_insert_of_mem hd)
    obtain ⟨x, hx⟩ := ih hps
    have hc : Nat.Coprime a.val (∏ d ∈ s, d.val) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro d hd
      exact (Nat.coprime_primes hpa (hps d hd)).mpr
        (fun h => ha ((Subtype.ext h : a = d).symm ▸ hd))
    obtain ⟨k, hk, hk'⟩ := Nat.chineseRemainder hc (z a).val x
    refine ⟨k, fun d hd => ?_⟩
    rcases Finset.mem_insert.mp hd with rfl | hd
    · haveI : NeZero d.val := ⟨hpa.ne_zero⟩
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hk).trans (ZMod.natCast_zmod_val _)
    · have hkd := Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem (fun i : ↥T => i.val) hd) hk'
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hkd).trans (hx d hd)

/-- Distinct copies at a fixed prime use distinct coordinates. Different
primes can share coordinates by the Chinese remainder theorem. -/
theorem lift_coordinates {n r : ℕ}
    (a : ∀ d : ↥(sites (n^2)), Fin (copies n d.val) ↪ Fin r) (y : Space n) :
    ∃ x : Fin r → ℤ, ∀ d : ↥(sites (n^2)), d.val ∈ shell (n^2) →
      ∀ j : Fin (copies n d.val), (x (a d j) : ZMod d.val) = y d j := by
  let s := Finset.univ.filter (fun d : ↥(sites (n^2)) => d.val ∈ shell (n^2))
  have hp : ∀ d ∈ s, Nat.Prime d.val :=
    fun _ hd => (shell_spec (Finset.mem_filter.mp hd).2).2.1
  let z (i : Fin r) (d : ↥(sites (n^2))) : ZMod d.val :=
    Function.extend (a d) (y d) (fun _ => 0) i
  choose x hx using fun i => crt_selected s hp (z i)
  refine ⟨fun i => (x i : ℤ), fun d hd j => ?_⟩
  have hds : d ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
  rw [Int.cast_natCast, hx _ d hds]
  exact (a d).injective.extend_apply (y d) (fun _ => 0) j

/-- Allocate distinct rows to repeated copies of each modulus. Projection
kills inactive moduli, and CRT lifts all active residues simultaneously. -/
theorem diag_cover {n r : ℕ} (s : ℕ → Finset (Fin r)) (D : Fin r → ℕ)
    (hc : ∀ d ∈ sites (n^2), (s d).card = copies n d)
    (hv : ∀ p ∈ shell (n^2), ∀ i ∈ s p, p ∣ D i) :
    ∃ f : Cok (diag D) →+ Space n, Set.range f = Set.range (project n) := by
  let e (d : ↥(sites (n^2))) : Fin (copies n d.val) ≃ ↥(s d.val) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe (s d.val)).trans (hc d.val d.property))).symm
  let a (d : ↥(sites (n^2))) : Fin (copies n d.val) ↪ Fin r :=
    ⟨fun j => (e d j).val, fun _ _ h => (e d).injective (Subtype.ext h)⟩
  let reduce (x : Fin r → ℤ) : Space n := fun d j => (x (a d j) : ZMod d.val)
  let g : (Fin r → ℤ) →+ Space n :=
    { toFun := fun x => project n (reduce x)
      map_zero' := by
        funext d j
        simp [project, reduce, localMap]
      map_add' := by
        intro x y
        funext d j
        simp [project, reduce, localMap, mul_add] }
  have hg : ∀ x : Fin r → ℤ, g (fun i => (D i : ℤ) * x i) = 0 := by
    intro x
    funext d j
    change Hadamard.weight (n^2) d.val * (((D (a d j) : ℤ) * x (a d j) : ℤ) : ZMod d.val) = 0
    rw [weight_eq d.property]
    split
    next hp =>
      have hdiv := hv d.val hp (a d j) (e d j).property
      rw [Int.cast_mul, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hdiv,
        zero_mul, mul_zero]
    next => exact zero_mul _
  obtain ⟨f, hf⟩ := diag_descend D g hg
  refine ⟨f, hf.trans ?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨reduce x, rfl⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := lift_coordinates a y
    refine ⟨x, ?_⟩
    funext d j
    change Hadamard.weight (n^2) d.val * (x (a d j) : ZMod d.val) = Hadamard.weight (n^2) d.val * y d j
    rw [weight_eq d.property]
    split
    next hp => rw [hx d hp j]
    next => simp

/-- At z = 0 the diagonal presentation is exact in both metrics. Its
image is the projector image and its Hadamard product is the square of
the order of that image. Its rank is fixed in advance at n³. -/
theorem exact_presentation {n : ℕ} (hn : 1 ≤ n) :
    ∃ (D : Fin (rankSize n) → ℕ) (f : Cok (diag D) →+ Space n),
      (diag D).det = (J n : ℤ) ∧ Set.range f = Set.range (project n) ∧
      (∀ i, 0 < D i) ∧
      (∀ i, Real.log (D i : ℝ) ≤ Real.log ((5*n^2 : ℕ) : ℝ) +
          Real.log (J n : ℝ) / (rankSize n : ℝ)) ∧
      (∏ j, ∑ i, (diag D i j : ℝ)^2) = (J n : ℝ)^2 := by
  obtain ⟨P⟩ := exists_packing hn (by decide : 0 ≤ 1)
  obtain ⟨f, hf⟩ := diag_cover P.slots P.D P.count P.dv
  have hprod : (∏ i, P.D i) = J n := by simpa using P.product
  refine ⟨P.D, f, by rw [diag_det, hprod], hf, P.pos, ?_, ?_⟩
  · intro i
    simpa using packing_column hn P i
  · simp only [diag_column, prod_pow, ← Nat.cast_prod, hprod]

theorem presentationBound_iff_factorialBound : PresentationBound ↔ FactorialBound := by
  refine ⟨presentationBound_implies_factorialBound, ?_⟩
  intro H δ hd
  obtain ⟨C, N, hC, h⟩ := H δ hd
  refine ⟨C, max N 1, hC, ?_⟩
  intro n hn
  obtain ⟨D, f, hdet, hf, _, _, he⟩ := exact_presentation (by omega : 1 ≤ n)
  refine ⟨rankSize n, diag D, f, ?_, hf.symm.subset, ?_⟩
  · rw [hdet]
    exact Int.ofNat_ne_zero.mpr (J_pos n).ne'
  · rw [he, ← Real.log_le_iff_le_exp (pow_pos (Nat.cast_pos.mpr (J_pos n)) 2),
      Real.log_pow, Nat.cast_ofNat]
    linarith only [h n (by omega)]

/-- No presentation covering the same image can lower the squared
column product below that of the balanced diagonal. -/
theorem column_product_optimal {n r : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin r) (Fin r) ℤ) (hA : A.det ≠ 0)
    (g : Cok A →+ Space n) (hg : Set.range (project n) ⊆ Set.range g) :
    ∃ (D : Fin (rankSize n) → ℕ) (f : Cok (diag D) →+ Space n),
      Set.range f = Set.range (project n) ∧
      (∏ j, ∑ i, (diag D i j : ℝ)^2) ≤ ∏ j, ∑ i, (A i j : ℝ)^2 := by
  obtain ⟨D, f, _, hf, _, _, he⟩ := exact_presentation hn
  exact ⟨D, f, hf, he.trans_le (J_sq_le_column_product A hA g hg)⟩

/-! ## Row dispersion and the two conjugate ranks -/

/-- Replace each positive D i by its next multiple above 8 r B. This keeps
every modular zero and gives strict rank-r dispersion for the diagonal. -/
theorem flat_lifts {r B : ℕ} (hr : 1 ≤ r) (D : Fin r → ℕ)
    (hpos : ∀ i, 0 < D i) (hb : ∀ i, D i ≤ B) :
    ∃ E : Fin r → ℕ, (∀ i, D i ∣ E i ∧ 0 < E i ∧ E i ≤ (8*r+1) * B) ∧
      ((r : ℝ) - 1) * (∑ i, (E i : ℝ)^4) < (∑ i, (E i : ℝ)^2)^2 := by
  let E := fun i => (8*r*B / D i + 1) * D i
  have hB : 0 < B := (hpos ⟨0,hr⟩).trans_le (hb _)
  have hbound (i : Fin r) : 8*r*B < E i ∧ E i ≤ (8*r+1) * B := by
    dsimp [E]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul (8*r) 1, Nat.one_mul]
    have hm := Nat.mod_lt (8*r*B) (hpos i)
    have he := Nat.div_add_mod (8*r*B) (D i)
    rw [Nat.mul_comm (D i)] at he
    have := hb i
    omega
  refine ⟨E, fun i => ⟨dvd_mul_left _ _, (Nat.zero_le _).trans_lt (hbound i).1, (hbound i).2⟩, ?_⟩
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hb' : (0 : ℝ) < B := by exact_mod_cast hB
  have htail : ((r : ℝ) - 1) * ((8*r+1) * (B : ℝ))^2 <
      (r : ℝ) * (8*r*(B : ℝ))^2 := by
    have ht : ((r : ℝ) - 1) * (8*r+1 : ℝ)^2 < (r : ℝ) * (8*r : ℝ)^2 := by
      nlinarith [sq_nonneg (r : ℝ)]
    simpa only [mul_pow, mul_assoc] using mul_lt_mul_of_pos_right ht (pow_pos hb' 2)
  have hlo : (r : ℝ) * (8*r*(B : ℝ))^2 ≤ ∑ i, (E i : ℝ)^2 := by
    have hsum : (∑ _ : Fin r, (8*r*(B : ℝ))^2) ≤ ∑ i, (E i : ℝ)^2 := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) ?_ _
      exact_mod_cast (hbound i).1.le
    simpa using hsum
  have hhi : (∑ i, (E i : ℝ)^4) ≤ ((8*r+1) * (B : ℝ))^2 * ∑ i, (E i : ℝ)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [show (E i : ℝ)^4 = (E i : ℝ)^2 * (E i : ℝ)^2 by ring]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (sq_nonneg _)
    exact_mod_cast (hbound i).2
  have hsumpos : 0 < ∑ i, (E i : ℝ)^2 := lt_of_lt_of_le (by positivity) hlo
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr hr'))
  rw [← mul_assoc, sq (∑ i, (E i : ℝ)^2)]
  exact mul_lt_mul_of_pos_right (htail.trans_le hlo) hsumpos

/-- Distinct columns keep the weighted rows orthogonal, even with padding.
The trace moments are the scalar second and fourth moments of the weights. -/
theorem trace_padded {r L : ℕ} (hr : 1 ≤ r) (e : Fin r ↪ Fin L) (E : Fin r → ℕ)
    (A : Matrix (Fin r) (Fin L) GaussianInt)
    (ha : ∀ i j, A i j = if j = e i then (E i : GaussianInt) else 0)
    (h : ((r : ℝ) - 1) * (∑ i, (E i : ℝ)^4) < (∑ i, (E i : ℝ)^2)^2) :
    let Q := (A.map GaussianInt.toComplex) * (A.map GaussianInt.toComplex).conjTranspose
    ((r - 1 : ℕ) : ℝ) * ((Q * Q).trace).re < ((Q.trace).re)^2 := by
  have hc (i : Fin r) (j : Fin L) :
      A.map GaussianInt.toComplex i j = if j = e i then (E i : ℂ) else 0 := by
    rw [Matrix.map_apply, ha]
    split <;> simp
  have hg : A.map GaussianInt.toComplex * (A.map GaussianInt.toComplex).conjTranspose =
      Matrix.diagonal (fun i => (((E i : ℝ)^2 : ℝ) : ℂ)) := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (e i) (Finset.mem_univ _)]
    · rw [Matrix.conjTranspose_apply, hc, hc]
      by_cases hij : i = j
      · subst j
        simp [pow_two]
      · simp [hij, e.injective.ne hij]
    · intro k _ hk
      rw [hc, if_neg hk, zero_mul]
  dsimp only
  rw [hg, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Matrix.trace_diagonal,
    Complex.re_sum, Complex.re_sum, Nat.cast_sub hr, Nat.cast_one]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re, ← pow_add]
  exact h

/-- Delete rows that vanish. The survivors still generate the entire row space. -/
theorem codim_vanishing {K : Type*} [Field K] {r L : ℕ}
    (A : Matrix (Fin r) (Fin L) K) (s : Finset (Fin r))
    (hs : ∀ i ∈ s, ∀ j, A i j = 0) :
    s.card ≤ r - Module.finrank K (matrixRowSpanSubmodule A) := by
  classical
  let v : ↥(sᶜ) → Fin L → K := fun i => A i.val
  have hspan : matrixRowSpanSubmodule A ≤ Submodule.span K (Set.range v) := by
    rw [matrixRowSpanSubmodule_eq_span_rows, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ s
    · have hz : A i = 0 := funext (hs i hi)
      change A i ∈ Submodule.span K (Set.range v)
      rw [hz]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i, Finset.mem_compl.mpr hi⟩, rfl⟩
  have hrank : Module.finrank K (matrixRowSpanSubmodule A) ≤ r - s.card := by
    refine (Submodule.finrank_mono hspan).trans ((finrank_span_le_card _).trans ?_)
    rw [Set.toFinset_card]
    simpa [Finset.card_compl] using Fintype.card_range_le v
  have hcard : s.card ≤ r := by simpa using Finset.card_le_univ s
  omega

/-- Multiples of the rational prime vanish at both split factors. -/
theorem codim_zero_rows {r L p : ℕ} {α : GaussianInt} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hα : Zsqrtd.norm α = (p : ℤ)) (A : Matrix (Fin r) (Fin L) GaussianInt)
    (s : Finset (Fin r)) (hs : ∀ i ∈ s, ∀ j, (p : GaussianInt) ∣ A i j) :
    s.card ≤ r - cmModAlphaRank hp hp2 hα A ∧
      s.card ≤ r - cmModStarAlphaRank hp hp2 hα A := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h (φ : GaussianInt →+* ZMod p) :
      s.card ≤ r - Module.finrank (ZMod p) (matrixRowSpanSubmodule (A.map φ)) := by
    refine codim_vanishing _ s ?_
    intro i hi j
    obtain ⟨x, hx⟩ := hs i hi j
    rw [Matrix.map_apply, hx, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  exact ⟨h (cmModAlphaRingHom hp hp2 hα), h (cmModStarAlphaRingHom hp hp2 hα)⟩

/-- One row beyond the floor of k r / p absorbs the entire rounding cost. -/
private theorem slope_of_extra_row {k r p a b : ℕ} (hr : 1 ≤ r) (hp : Nat.Prime p)
    (ha : k*r / p + 1 ≤ a) (hb : k*r / p + 1 ≤ b) :
    (k : ℝ) * dworkSecondGhostSlope p ≤ ((a+b : ℕ) : ℝ) / (2 * (r : ℝ)) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hfloor : k*r ≤ (k*r / p + 1) * p := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k*r / p) p]
    have := Nat.mod_lt (k*r) hp.pos
    have := Nat.div_add_mod (k*r) p
    omega
  have hcount : 2 * (k*r) ≤ (a+b) * p := by
    rw [two_mul, Nat.add_mul]
    exact Nat.add_le_add (hfloor.trans (Nat.mul_le_mul_right _ ha))
      (hfloor.trans (Nat.mul_le_mul_right _ hb))
  refine (mul_le_mul_of_nonneg_left (dwork_artinHasse_second_ghost_slope hp.two_le).1.2.le
    (Nat.cast_nonneg k)).trans ?_
  rw [mul_one_div, div_le_div_iff₀ hp' (by positivity),
    show (k : ℝ) * (2 * r) = 2 * ((k : ℝ) * r) by ring]
  exact_mod_cast hcount

/-- The same rationally divisible rows give the requisite credits at both
conjugate places, with zero slope deficit. -/
theorem full_slope {n L : ℕ} (hn : 5 ≤ n) (he : 0 < excess n) (α : ℕ → GaussianInt)
    (hα : ∀ p ∈ (window n hn he).primes, Zsqrtd.norm (α p) = (p : ℤ))
    (A : Matrix (Fin (rankSize n)) (Fin L) GaussianInt)
    (h : ∀ p ∈ shell (n^2), ∃ s : Finset (Fin (rankSize n)),
      s.card = Hadamard.copies n p + 1 ∧ ∀ i ∈ s, ∀ j, (p : GaussianInt) ∣ A i j) :
    let W := window n hn he
    ((W.q ^ Nat.log 5 n : ℕ) : ℝ) *
        (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) - 0 ≤
      ∑ p ∈ W.primes.attach,
        let hp : Nat.Prime p.1 := (W.primes_split_gt p.1 p.2).1
        let hp2 : p.1 ≠ 2 := by have := (W.primes_split_gt p.1 p.2).2.1; omega
        let hnorm : Zsqrtd.norm (α p.1) = (p.1 : ℤ) := hα p.1 p.2
        ((((rankSize n - cmModAlphaRank hp hp2 hnorm A) +
          (rankSize n - cmModStarAlphaRank hp hp2 hnorm A) : ℕ) : ℝ) /
            (2 * (rankSize n : ℝ))) * Real.log (p.1 : ℝ) := by
  let W := window n hn he
  dsimp only
  rw [sub_zero, ← Finset.sum_attach W.primes
    (fun p => dworkSecondGhostSlope p * Real.log (p : ℝ)), Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  obtain ⟨hp, hm, _⟩ := W.primes_split_gt p.1 p.2
  obtain ⟨s, hcard, hs⟩ := h p.1 p.2
  obtain ⟨ha, hb⟩ := codim_zero_rows hp (by omega) (hα _ p.2) A s hs
  rw [hcard] at ha hb
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (slope_of_extra_row ?_ hp ha hb)
    (Real.log_nonneg (by exact_mod_cast hp.pos))
  exact Nat.one_le_pow _ _ (show 1 ≤ n by omega)

/-! ## Base-five digits and the terminal fold -/

/-- Base-five coefficients with the entire remaining quotient kept at position t. -/
def digit (d t j : ℕ) : ℕ :=
  if j = t then d / 5^t else (d / 5^j) % 5

theorem digit_sum (d t : ℕ) :
    (∑ j ∈ Finset.range (t+1), digit d t j * 5^j) = d := by
  have h : (∑ j ∈ range t, (d / 5^j) % 5 * 5^j) + d / 5^t * 5^t = d := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, pow_succ, ← Nat.div_div_eq_div_mul]
      calc
        _ = (∑ j ∈ range t, (d / 5^j) % 5 * 5^j) +
            ((d / 5^t) % 5 + 5 * (d / 5^t / 5)) * 5^t := by ring
        _ = d := by rw [Nat.mod_add_div]; exact ih
  rw [sum_range_succ]
  refine Eq.trans ?_ h
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [digit, if_neg (mem_range.mp hj).ne]
  · rw [digit, if_pos rfl]

theorem digit_energy (d t : ℕ) :
    (∑ j ∈ Finset.range (t+1), (digit d t j)^2) ≤ 16*t + (d / 5^t)^2 := by
  rw [sum_range_succ, show digit d t t = d / 5^t by simp [digit]]
  refine Nat.add_le_add_right ?_ _
  have h := sum_le_card_nsmul (range t) (fun j => (digit d t j)^2) 16 (by
    intro j hj
    dsimp only
    rw [digit, if_neg (mem_range.mp hj).ne]
    exact Nat.pow_le_pow_left (show d / 5^j % 5 ≤ 4 from Nat.le_of_lt_succ
      (Nat.mod_lt _ (by decide : 0 < 5))) 2)
  simpa only [card_range, smul_eq_mul, Nat.mul_comm t 16] using h

/-- Each row has t+1 private channels. Multiplication by the lane powers
followed by a single fold writes the desired integer in its zeroth lane.
Only the seed matrix M depends on the target values E. -/
theorem digit_channels {r t : ℕ} :
    ∃ (h : Fin (r*(t+1)) → ℕ)
      (F : Matrix (Fin (r*(t+1))) (Fin (r*(t+1))) GaussianInt)
      (e : Fin r ↪ Fin (r*(t+1))),
      (∀ j, h j ≤ t) ∧ IsLoewnerSpectralBounded F ((t : ℝ) + 1) ∧
      ∀ E : Fin r → ℕ, ∃ M : Matrix (Fin r) (Fin (r*(t+1))) GaussianInt,
      (∀ i, (∑ j, ‖GaussianInt.toComplex (M i j)‖ ^ 2) ≤
        (16 : ℝ)*t + ((E i / 5^t : ℕ) : ℝ)^2) ∧
      ∀ i j, (M * Matrix.diagonal (fun j => (5 : GaussianInt) ^ (h j)) * F.transpose) i j =
        if j = e i then (E i : GaussianInt) else 0 := by
  let e : Fin r ↪ Fin (r*(t+1)) :=
    ⟨fun i => finProdFinEquiv (i, 0),
      fun _ _ hij => congrArg Prod.fst (finProdFinEquiv.injective hij)⟩
  let h : Fin (r*(t+1)) → ℕ := fun j => (finProdFinEquiv.symm j).2.val
  let F : Matrix (Fin (r*(t+1))) (Fin (r*(t+1))) GaussianInt :=
    Matrix.of fun j k => if j = e (finProdFinEquiv.symm k).1 then 1 else 0
  refine ⟨h, F, e, fun j => Nat.le_of_lt_succ (finProdFinEquiv.symm j).2.isLt, ?_, ?_⟩
  · rw [← one_mul ((t : ℝ) + 1)]
    refine loewnerSpectralBounded_of_schur_l1 F (by norm_num) (by positivity) ?_ ?_
    · intro i
      simp [F, apply_ite]
    · intro j
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
        sum_eq_single_of_mem (finProdFinEquiv.symm j).1 (mem_univ _)]
      · by_cases hj : j = e (finProdFinEquiv.symm j).1
        · simp only [F, Matrix.of_apply, Equiv.symm_apply_apply, if_pos hj]
          simp
        · simp only [F, Matrix.of_apply, Equiv.symm_apply_apply, if_neg hj]
          simp
          positivity
      · intro b _ hb
        have hne : j ≠ e b := by
          intro he
          apply hb
          rw [he]
          simp [e]
        simp only [F, Matrix.of_apply, Equiv.symm_apply_apply, if_neg hne]
        simp
  intro E
  let M : Matrix (Fin r) (Fin (r*(t+1))) GaussianInt :=
    Matrix.of fun i j =>
      if (finProdFinEquiv.symm j).1 = i then (digit (E i) t (h j) : GaussianInt) else 0
  refine ⟨M, ?_, ?_⟩
  · intro i
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
      sum_eq_single_of_mem i (mem_univ _)]
    · simp only [M, Matrix.of_apply, Equiv.symm_apply_apply, if_true, h, map_natCast,
        Complex.norm_natCast]
      rw [Fin.sum_univ_eq_sum_range (fun j => (digit (E i) t j : ℝ)^2)]
      exact_mod_cast digit_energy (E i) t
    · intro b _ hb
      simp only [M, Matrix.of_apply, Equiv.symm_apply_apply, if_neg hb]
      simp
  · intro i j
    rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
      sum_eq_single_of_mem i (mem_univ _)]
    · by_cases hj : j = e i
      · simp only [Matrix.mul_diagonal, M, Matrix.of_apply, Equiv.symm_apply_apply, h,
          if_true, Matrix.transpose_apply, F, hj, mul_one]
        rw [Fin.sum_univ_eq_sum_range (fun l => (digit (E i) t l : GaussianInt) * 5^l)]
        exact_mod_cast digit_sum (E i) t
      · simp only [F, Matrix.transpose_apply, Matrix.of_apply, Equiv.symm_apply_apply, if_neg hj,
          mul_zero, sum_const_zero]
    · intro b _ hb
      simp only [Matrix.mul_diagonal, M, Matrix.of_apply, Equiv.symm_apply_apply, if_neg hb,
        zero_mul, sum_const_zero]

/-! ## Gaussian multipliers, identity padding and a uniform schedule -/

/-- A locked lane carries one, while an active lane carries a Gaussian factor
of norm five. Each of the two steps has the same spectral budget. -/
private theorem lockedScale_bound {L : ℕ} (h : Fin L → ℕ) (t : ℕ)
    (z : GaussianInt) (hz : Zsqrtd.norm z = 5) :
    IsLoewnerSpectralBounded
      (Matrix.diagonal (fun j => if t < h j then z else 1)) 5 := by
  let v (j : Fin L) := if t < h j then z else 1
  have hval (j : Fin L) : ‖GaussianInt.toComplex (v j)‖ ≤ Real.sqrt 5 := by
    apply Real.le_sqrt_of_sq_le
    rw [← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm]
    unfold v
    split
    · rw [hz]; norm_num
    · norm_num
  have hs : Real.sqrt 5 * Real.sqrt 5 = 5 :=
    Real.mul_self_sqrt (by norm_num)
  rw [← hs]
  refine loewnerSpectralBounded_of_schur_l1 (Matrix.diagonal v)
    (by positivity) (by positivity) ?_ ?_
  · intro i
    rw [Finset.sum_eq_single i, Matrix.diagonal_apply_eq]
    · exact hval i
    · intro j _ hji
      simp [Matrix.diagonal_apply_ne _ hji]
    · simp
  · intro i
    rw [Finset.sum_eq_single i, Matrix.diagonal_apply_eq]
    · exact hval i
    · intro j _ hji
      simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
    · simp

private theorem eval_snoc {r L k : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt)
    (g : Fin k → Matrix (Fin L) (Fin L) GaussianInt)
    (F : Matrix (Fin L) (Fin L) GaussianInt) :
    rawShtukaChainEval (k := k + 1) (L := fun _ => L) M (Fin.snoc g F) =
      rawShtukaChainEval (k := k) (L := fun _ => L) M g * F.transpose := by
  simp only [rawShtukaChainEval, Fin.snoc_castSucc, Fin.snoc_last]

private theorem bound_snoc {L k : ℕ} {g : Fin k → Matrix (Fin L) (Fin L) GaussianInt}
    {F : Matrix (Fin L) (Fin L) GaussianInt} (hg : ∀ i, IsLoewnerSpectralBounded (g i) 5)
    (hF : IsLoewnerSpectralBounded F 5) :
    ∀ i : Fin (k + 1), IsLoewnerSpectralBounded
      (Fin.snoc (α := fun _ => Matrix (Fin L) (Fin L) GaussianInt) g F i) 5 := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using hF
  · simpa only [Fin.snoc_castSucc] using hg j

/-- Schedule one pair of conjugate Gaussian scalings per base-five digit
level. The same pair scales every active lane simultaneously. -/
private theorem scale_pairs {r L : ℕ} (t : ℕ)
    (M : Matrix (Fin r) (Fin L) GaussianInt) (h : Fin L → ℕ) (hh : ∀ j, h j ≤ t) :
    ∃ g : Fin (2*t) → Matrix (Fin L) (Fin L) GaussianInt,
      (∀ i, IsLoewnerSpectralBounded (g i) 5) ∧
      rawShtukaChainEval (k := 2*t) (L := fun _ => L) M g =
        M * Matrix.diagonal (fun j => (5 : GaussianInt) ^ (h j)) := by
  induction t generalizing h with
  | zero =>
    rw [Nat.mul_zero]
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    have h0 (j : Fin L) : h j = 0 := Nat.eq_zero_of_le_zero (hh j)
    simp [rawShtukaChainEval, h0]
  | succ t ih =>
    rw [Nat.mul_succ]
    let h' (j : Fin L) := min (h j) t
    obtain ⟨g, hg, he⟩ := ih h' (fun j => min_le_right _ _)
    let z : GaussianInt := ⟨2, 1⟩
    let w : GaussianInt := ⟨2, -1⟩
    have hz : Zsqrtd.norm z = 5 := by decide
    have hw : Zsqrtd.norm w = 5 := by decide
    have hzw : z * w = 5 := by decide
    let A := Matrix.diagonal (fun j => if t < h j then z else 1)
    let B := Matrix.diagonal (fun j => if t < h j then w else 1)
    have hA : IsLoewnerSpectralBounded A 5 := lockedScale_bound h t z hz
    have hB : IsLoewnerSpectralBounded B 5 := lockedScale_bound h t w hw
    refine ⟨Fin.snoc (Fin.snoc g A) B, bound_snoc (bound_snoc hg hA) hB, ?_⟩
    rw [eval_snoc, eval_snoc, he]
    unfold A B
    rw [Matrix.diagonal_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 2
    funext j
    by_cases hj : t < h j
    · have h'j : h' j = t := min_eq_right hj.le
      have hj' : h j = t + 1 := le_antisymm (hh j) hj
      rw [if_pos hj, if_pos hj, hzw, h'j, hj', pow_succ]
    · have h'j : h' j = h j := min_eq_left (le_of_not_gt hj)
      simp [hj, h'j]

/-- Carry out the chosen powers of five by paired norm-five Gaussian steps
and reserve the last step for an arbitrary bounded terminal fold. -/
theorem scale_fold {r L k t : ℕ} (hk : k = 2*t + 1)
    (M : Matrix (Fin r) (Fin L) GaussianInt) (h : Fin L → ℕ) (hh : ∀ j, h j ≤ t)
    (F : Matrix (Fin L) (Fin L) GaussianInt) (Λ : ℝ) (hF : IsLoewnerSpectralBounded F Λ) :
    ∃ (g : Fin k → Matrix (Fin L) (Fin L) GaussianInt) (b : Fin k → ℝ),
      (∀ i, IsLoewnerSpectralBounded (g i) (b i)) ∧
      (∑ i, (1 / 2 : ℝ) * Real.log (b i)) = (t : ℝ) * Real.log 5 + 1 / 2 * Real.log Λ ∧
      rawShtukaChainEval (k := k) (L := fun _ => L) M g =
        M * Matrix.diagonal (fun j => (5 : GaussianInt) ^ (h j)) * F.transpose := by
  subst k
  obtain ⟨g, hg, he⟩ := scale_pairs t M h hh
  refine ⟨Fin.snoc g F, Fin.snoc (fun _ => 5) Λ, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using hF
    · simpa only [Fin.snoc_castSucc] using hg j
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · rw [eval_snoc, he]

/-- Identity steps preserve both the output and the exact sum of log costs. -/
private theorem pad_scale_chain {r L k K : ℕ} (hk : k ≤ K)
    (M : Matrix (Fin r) (Fin L) GaussianInt)
    (g : Fin k → Matrix (Fin L) (Fin L) GaussianInt) (b : Fin k → ℝ)
    (hg : ∀ i, IsLoewnerSpectralBounded (g i) (b i)) :
    ∃ (G : Fin K → Matrix (Fin L) (Fin L) GaussianInt) (B : Fin K → ℝ),
      (∀ i, IsLoewnerSpectralBounded (G i) (B i)) ∧
      (∑ i, (1/2 : ℝ) * Real.log (B i)) = (∑ i, (1/2 : ℝ) * Real.log (b i)) ∧
      rawShtukaChainEval (k := K) (L := fun _ => L) M G =
        rawShtukaChainEval (k := k) (L := fun _ => L) M g := by
  induction K, hk using Nat.le_induction with
  | base => exact ⟨g, b, hg, rfl, rfl⟩
  | succ K _ ih =>
    obtain ⟨G, B, hG, hc, he⟩ := ih
    refine ⟨Fin.snoc G 1, Fin.snoc B 1, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        simpa using loewnerSpectralBounded_of_partialHadamard_rowOrthogonal
          (1 : Matrix (Fin L) (Fin L) GaussianInt) (le_refl 1) (by simp)
      · simpa only [Fin.snoc_castSucc] using hG j
    · rw [Fin.sum_univ_castSucc]
      simpa only [Fin.snoc_castSucc, Fin.snoc_last, Real.log_one, mul_zero, add_zero] using hc
    · rw [eval_snoc, Matrix.transpose_one, Matrix.mul_one, he]

/-- The fold costs at most half a base-five logarithm for every digit
in the exponent of five defining the step count. Unused steps are free. -/
theorem scale_fold_allowance {r L n T : ℕ} (hn : 5 ≤ n)
    (hT : 2*T + Nat.log 5 n ≤ steps n)
    (M : Matrix (Fin r) (Fin L) GaussianInt) (h : Fin L → ℕ) (hh : ∀ j, h j ≤ T)
    (F : Matrix (Fin L) (Fin L) GaussianInt)
    (hF : IsLoewnerSpectralBounded F ((T : ℝ) + 1)) :
    ∃ (g : Fin (steps n) → Matrix (Fin L) (Fin L) GaussianInt) (b : Fin (steps n) → ℝ),
      (∀ i, IsLoewnerSpectralBounded (g i) (b i)) ∧
      (∑ i, (1/2 : ℝ) * Real.log (b i)) ≤ (steps n : ℝ) * (Real.log 5 / 2) ∧
      rawShtukaChainEval (k := steps n) (L := fun _ => L) M g =
        M * Matrix.diagonal (fun j => (5 : GaussianInt) ^ (h j)) * F.transpose := by
  have hu : 1 ≤ Nat.log 5 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  obtain ⟨g, b, hg, hc, he⟩ := scale_fold (t := T) rfl M h hh F _ hF
  obtain ⟨G, B, hG, hcost, hout⟩ := pad_scale_chain
    (by omega : 2*T+1 ≤ steps n) M g b hg
  refine ⟨G, B, hG, ?_, hout.trans he⟩
  rw [hcost, hc]
  have hlog := Real.log_le_log (by positivity : 0 < (T : ℝ) + 1)
    (show (T : ℝ) + 1 ≤ (steps n : ℝ) by exact_mod_cast (show T+1 ≤ steps n by omega))
  rw [steps, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  have hreal : 2 * (T : ℝ) + (Nat.log 5 n : ℝ) ≤ (steps n : ℝ) := by exact_mod_cast hT
  linarith only [hlog, mul_le_mul_of_nonneg_right hreal
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5))]

private theorem pair_levels_fit (u : ℕ) : 2*u+1 ≤ 5^u := by
  induction u with
  | zero => decide
  | succ u ih => rw [pow_succ]; omega

/-- One may reserve only floor(u/2) conjugate pairs to pay for the fold
when the full chain length is 5^u = 2t+1. -/
theorem half_reserve_fits {n t : ℕ} (ht : steps n = 2*t+1) :
    2 * (t - Nat.log 5 n / 2) + Nat.log 5 n ≤ steps n := by
  have hu : 2 * Nat.log 5 n + 1 ≤ steps n := pair_levels_fit _
  omega

/-- A chain with t minus u scaling levels and the fold retains the full
base-five budget after padding to exactly 5^u steps. -/
theorem scale_fold_budget {r L n t : ℕ} (hn : 5 ≤ n) (ht : steps n = 2*t+1)
    (M : Matrix (Fin r) (Fin L) GaussianInt) (h : Fin L → ℕ)
    (hh : ∀ j, h j ≤ t - Nat.log 5 n)
    (F : Matrix (Fin L) (Fin L) GaussianInt)
    (hF : IsLoewnerSpectralBounded F (((t - Nat.log 5 n : ℕ) : ℝ) + 1)) :
    ∃ (g : Fin (steps n) → Matrix (Fin L) (Fin L) GaussianInt) (b : Fin (steps n) → ℝ),
      (∀ i, IsLoewnerSpectralBounded (g i) (b i)) ∧
      (∑ i, (1/2 : ℝ) * Real.log (b i)) ≤ (steps n : ℝ) * (Real.log 5 / 2) ∧
      rawShtukaChainEval (k := steps n) (L := fun _ => L) M g =
        M * Matrix.diagonal (fun j => (5 : GaussianInt) ^ (h j)) * F.transpose := by
  have hT := half_reserve_fits ht
  exact scale_fold_allowance hn (by omega) M h hh F hF

private theorem seed_action {r L k : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt)
    (g : Fin k → Matrix (Fin L) (Fin L) GaussianInt) :
    rawShtukaChainEval (k := k) (L := fun _ => L) M g =
      M * rawShtukaChainEval (r := L) (k := k) (L := fun _ => L) 1 g := by
  induction k with
  | zero => simp [rawShtukaChainEval]
  | succ k ih =>
    simp only [rawShtukaChainEval, ih, Matrix.mul_assoc]

/-- The entire schedule, including the terminal fold and the bounds,
is chosen before any output integers. Only the seed depends on E. -/
theorem universal_chain {r n t : ℕ} (hn : 5 ≤ n) (ht : steps n = 2*t+1) :
    let T := t - Nat.log 5 n
    let L := r*(T+1)
    ∃ (g : Fin (steps n) → Matrix (Fin L) (Fin L) GaussianInt)
      (b : Fin (steps n) → ℝ) (e : Fin r ↪ Fin L),
      (∀ i, IsLoewnerSpectralBounded (g i) (b i)) ∧
      (∑ i, (1/2 : ℝ) * Real.log (b i)) ≤ (steps n : ℝ) * (Real.log 5 / 2) ∧
      ∀ E : Fin r → ℕ, ∃ M : Matrix (Fin r) (Fin L) GaussianInt,
        (∀ i, (∑ j, ‖GaussianInt.toComplex (M i j)‖ ^ 2) ≤
          (16 : ℝ)*T + ((E i / 5^T : ℕ) : ℝ)^2) ∧
        ∀ i j, rawShtukaChainEval (k := steps n) (L := fun _ => L) M g i j =
          if j = e i then (E i : GaussianInt) else 0 := by
  let T := t - Nat.log 5 n
  let L := r * (T+1)
  obtain ⟨h, F, e, hh, hF, hlane⟩ := digit_channels (r := r) (t := T)
  obtain ⟨g, b, hs, hc, hout⟩ := scale_fold_budget hn ht
    (1 : Matrix (Fin L) (Fin L) GaussianInt) h hh F hF
  refine ⟨g, b, e, hs, hc, fun E => ?_⟩
  obtain ⟨M, hm, he⟩ := hlane E
  refine ⟨M, hm, fun i j => ?_⟩
  rw [seed_action, hout, Matrix.one_mul, ← Matrix.mul_assoc]
  exact he i j

/-! ## The seesaw Gram identity -/

private theorem positive_sign {L : ℕ} :
    cmSignDiag (fun _ : Fin L => (1 : ℤˣ)) = 1 := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j
  · subst j
    simp [cmSignDiag]
  · simp [cmSignDiag, h]

/-- Reblock the seed and the entire transfer through the actual seesaw
operator. The lower-left block is the output, and the lower-right block
retains the short-seed Gram matrix. Inserting an invertible middle pair
does not change the output, even if one changes the basis repeatedly. -/
theorem seesaw_chain {r L k : ℕ} (M : Matrix (Fin r) (Fin L) GaussianInt)
    (g : Fin k → Matrix (Fin L) (Fin L) GaussianInt) :
    let X := rawShtukaChainEval (r := L) (k := k) (L := fun _ => L) 1 g
    let Z := cmSeesawReblock (fun _ => 1) (fun _ => 1) X M
    let A := rawShtukaChainEval (k := k) (L := fun _ => L) M g
    (Z * Z.conjTranspose).submatrix Sum.inr Sum.inl = A ∧
    (Z * Z.conjTranspose).submatrix Sum.inr Sum.inr = M * M.conjTranspose ∧
    ∀ U V : Matrix (Fin L) (Fin L) GaussianInt, U * V = 1 → (M * U) * (V * X) = A := by
  intro X Z A
  have h := (cmSeesawReblock_intertwines_and_gram_blocks
    (fun _ => 1) (fun _ => 1) (fun _ => 1) X M).2.1.2
  have ha : A = M * X := seed_action M g
  rw [ha]
  refine ⟨?_, h.1, fun U V huv => ?_⟩
  · simpa only [positive_sign, Matrix.mul_one] using h.2
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc M U, huv, Matrix.mul_one]

/-! ## Seed energy and the sharp arithmetic contribution -/

/-- Seed allowance for an odd number of base-five steps. -/
noncomputable def seedBound (n : ℕ) : ℝ :=
  1000 * (n : ℝ)^12 * Real.exp ((steps n : ℝ) * excess n)

private theorem seed_linear_lower {n : ℕ} (hn : 5 ≤ n) (he : 0 < excess n) :
    1000 * (n : ℝ) ≤ seedBound n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h12 : (n : ℝ) ≤ (n : ℝ)^12 := by
    simpa only [pow_one] using pow_le_pow_right₀ hn1 (show 1 ≤ 12 by decide)
  have hexp : 1 ≤ Real.exp ((steps n : ℝ) * excess n) := Real.one_le_exp (by positivity)
  exact (mul_le_mul_of_nonneg_left h12 (by norm_num : (0 : ℝ) ≤ 1000)).trans
    (le_mul_of_one_le_right (by positivity) hexp)

theorem seed_ge {n : ℕ} (hn : 5 ≤ n) (he : 0 < excess n) : 1 ≤ seedBound n := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  linarith only [seed_linear_lower hn he, hn5]

/-- The integer exponent floor costs at most one copy of log(5n²).
The odd last step contributes another factor at most five. -/
private theorem bound_before_digits {n t B : ℕ} (hn : 5 ≤ n)
    (ht : steps n = 2*t+1)
    (hb : Real.log (B : ℝ) ≤ Real.log (J n : ℝ) / (rankSize n : ℝ) +
      2 * Real.log ((5*n^2 : ℕ) : ℝ)) (hbp : 1 ≤ B) :
    (B : ℝ) ≤ 5^t * 5 * (5 * (n : ℝ)^2)^3 * Real.exp ((steps n : ℝ) * excess n) := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn5]
  have hL : 0 ≤ Real.log (5 * (n : ℝ)^2) := Real.log_nonneg (by nlinarith)
  have hfl : 4 * Real.log (5 * (n : ℝ)^2) / (n : ℝ) ≤ Real.log (5 * (n : ℝ)^2) := by
    rw [div_le_iff₀ hn0, mul_comm _ (n : ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hn5]) hL
  have herr := (abs_le.mp (log_J_error (show 1 ≤ n by omega))).2.trans hfl
  have hb0 : (0 : ℝ) < B := by exact_mod_cast hbp
  have ht' : (steps n : ℝ) = 2 * (t : ℝ) + 1 := by exact_mod_cast ht
  have h5 := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
  rw [← Real.log_le_log_iff hb0 (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by norm_num), Real.log_pow, Real.log_pow]
  unfold excess
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hb
  push_cast
  linarith only [hb, herr, h5, congrArg (fun z : ℝ => z * Real.log 5) ht']

/-- Padding with identity steps shortens the digit expansion. The top
digit grows by a factor of at most 5^(Nat.log 5 n), hence at most n. -/
theorem seed_energy {n t B E : ℕ} (hn : 5 ≤ n) (he : 0 < excess n)
    (ht : steps n = 2*t+1)
    (hb : Real.log (B : ℝ) ≤ Real.log (J n : ℝ) / (rankSize n : ℝ) +
      2 * Real.log ((5*n^2 : ℕ) : ℝ)) (hbp : 1 ≤ B)
    (hE : E ≤ (8 * rankSize n + 1)*B) :
    16 * ((t - Nat.log 5 n : ℕ) : ℝ) + ((E / 5^(t - Nat.log 5 n) : ℕ) : ℝ)^2 ≤ (seedBound n)^2 := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by linarith only [hn5]
  have hcoeff : 8 * (n : ℝ)^3 + 1 ≤ 9 * (n : ℝ)^3 := by
    linarith only [one_le_pow₀ hn1 (n := 3)]
  have he' : (E : ℝ) ≤ (8 * (n : ℝ)^3 + 1) * (B : ℝ) := by
    unfold rankSize at hE
    exact_mod_cast hE
  let s := t - Nat.log 5 n
  have hp : (5 : ℝ)^t ≤ (n : ℝ) * 5^s := by
    have hsteps : (5 : ℝ)^(Nat.log 5 n) ≤ (n : ℝ) := by
      exact_mod_cast (show 5^(Nat.log 5 n) ≤ n from steps_le (by omega))
    calc
      _ ≤ (5 : ℝ)^(Nat.log 5 n + s) := pow_le_pow_right₀ (by norm_num) (by dsimp [s]; omega)
      _ = (5 : ℝ)^(Nat.log 5 n) * 5^s := pow_add _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hsteps (by positivity)
  have hdiv : ((E / 5^s : ℕ) : ℝ) ≤ seedBound n / 2 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 5^s)
    calc
      _ ≤ (E : ℝ) := by exact_mod_cast Nat.div_mul_le_self E (5^s)
      _ ≤ (8 * (n : ℝ)^3 + 1) * (B : ℝ) := he'
      _ ≤ 9 * (n : ℝ)^3 *
          (5^t * 5 * (5 * (n : ℝ)^2)^3 * Real.exp ((steps n : ℝ) * excess n)) :=
        mul_le_mul hcoeff (bound_before_digits hn ht hb hbp) (by positivity) (by positivity)
      _ = 5625 * ((n : ℝ)^9 * Real.exp ((steps n : ℝ) * excess n) * 5^t) := by ring
      _ ≤ (500 * (n : ℝ)^2) * ((n : ℝ)^9 * Real.exp ((steps n : ℝ) * excess n) * 5^t) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hn5]) (by positivity)
      _ ≤ (500 * (n : ℝ)^2) * ((n : ℝ)^9 * Real.exp ((steps n : ℝ) * excess n) *
          ((n : ℝ) * 5^s)) := by gcongr
      _ = seedBound n / 2 * 5^s := by unfold seedBound; ring
  have htn : (s : ℝ) ≤ n := by
    have hstep := steps_le (show 1 ≤ n by omega)
    exact_mod_cast (show s ≤ n by dsimp [s]; omega)
  have hlo := seed_linear_lower hn he
  have hs := seed_ge hn he
  have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
  nlinarith only [hsq, hlo, hs, htn, hn5]

theorem seed_cost {n : ℕ} (hn : 5 ≤ n) (he : 0 < excess n) :
    Real.log (seedBound n) ≤
      (steps n : ℝ) * excess n + 30 * Real.log ((5*n^2 : ℕ) : ℝ) := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn5]
  have hnL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith only [hn5])
  have h5 := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
  have hc := Real.log_le_log (by norm_num : (0 : ℝ) < 1000)
    (show (1000 : ℝ) ≤ 5^5 by norm_num)
  rw [Real.log_pow] at hc
  have he0 : 0 < Real.exp ((steps n : ℝ) * excess n) :=
    zero_lt_one.trans_le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) he.le))
  rw [seedBound, Real.log_mul (by positivity) he0.ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast at hc ⊢
  linarith only [hnL, h5, hc]

/-! ## Witness construction and equivalence -/

private theorem choose_shell_factor (W : ScaleCalibratedCMShtukaWindow) :
    ∃ α : ℕ → GaussianInt, ∀ p ∈ W.primes, Zsqrtd.norm (α p) = (p : ℤ) := by
  have h (p : ℕ) (hp : p ∈ W.primes) : ∃ z : GaussianInt, Zsqrtd.norm z = (p : ℤ) := by
    obtain ⟨hpr, hm, _⟩ := W.primes_split_gt p hp
    haveI : Fact p.Prime := ⟨hpr⟩
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    refine ⟨⟨a,b⟩, ?_⟩
    have hz : (a : ℤ)^2 + (b : ℤ)^2 = p := by exact_mod_cast hab
    simp only [Zsqrtd.norm]
    linarith
  refine ⟨fun p => if hp : p ∈ W.primes then (h p hp).choose else 0, ?_⟩
  intro p hp
  dsimp only
  rw [dif_pos hp]
  exact (h p hp).choose_spec

/-- Additional requirements on an actual pool witness. The two losses
vanish separately and the gross step cost needs no rebate at five. -/
def Tight {n : ℕ} {hn : 5 ≤ n} {he : 0 < excess n}
    (P : CMPaleyZygmundCodimPoolChainWitness (window n hn he) (Nat.log 5 n)) : Prop :=
  P.N_pool = rankSize n ∧ P.r_rank = rankSize n ∧
  P.slopeDeficit = 0 ∧ P.spectralExcess = 0 ∧
  (∀ i, P.L i ≤ rankSize n * steps n) ∧
  (∑ i, (1/2 : ℝ) * Real.log (P.Λ_max i)) ≤ (steps n : ℝ) * (Real.log 5 / 2)

private theorem package_chain {n L : ℕ} (hn : 5 ≤ n) (he : 0 < excess n)
    (hL : L ≤ rankSize n * steps n)
    (M : Matrix (Fin (rankSize n)) (Fin L) GaussianInt)
    (g : Fin (steps n) → Matrix (Fin L) (Fin L) GaussianInt) (b : Fin (steps n) → ℝ)
    (hs : ∀ i, IsLoewnerSpectralBounded (g i) (b i))
    (hc : (∑ i, (1/2 : ℝ) * Real.log (b i)) ≤ (steps n : ℝ) * (Real.log 5 / 2))
    (hm : ∀ i, (∑ j, ‖GaussianInt.toComplex (M i j)‖ ^ 2) ≤ (seedBound n)^2)
    (A : Matrix (Fin (rankSize n)) (Fin L) GaussianInt)
    (ha : rawShtukaChainEval (k := steps n) (L := fun _ => L) M g = A)
    (ht : let Q := (A.map GaussianInt.toComplex) * (A.map GaussianInt.toComplex).conjTranspose
          ((rankSize n - 1 : ℕ) : ℝ) * ((Q * Q).trace).re < ((Q.trace).re)^2)
    (hd : ∀ p ∈ shell (n^2), ∃ s : Finset (Fin (rankSize n)),
      s.card = Hadamard.copies n p + 1 ∧ ∀ i ∈ s, ∀ j, (p : GaussianInt) ∣ A i j) :
    ∃ P : CMPaleyZygmundCodimPoolChainWitness (window n hn he) (Nat.log 5 n),
      Tight P ∧ P.H_seed = seedBound n := by
  subst A
  obtain ⟨α, hα⟩ := choose_shell_factor (window n hn he)
  let P : CMPaleyZygmundCodimPoolChainWitness (window n hn he) (Nat.log 5 n) := {
    N_pool := rankSize n
    r_rank := rankSize n
    r_rank_pos := Nat.one_le_pow _ _ (by omega : 1 ≤ n)
    L := fun _ => L
    M_pool := M
    g := g
    Λ_max := b
    spectral_le := hs
    paley_zygmund_trace_lt := ht
    H_seed := seedBound n
    H_seed_ge_one := seed_ge hn he
    pool_row_l2_le := hm
    α_shell := α
    α_shell_norm := hα
    slopeDeficit := 0
    spectralExcess := 0
    codim_slope_lower := full_slope hn he α hα _ hd
    net_spectral_budget := by
      dsimp only
      rw [add_zero]
      refine (sub_le_self _ ?_).trans ?_
      · apply mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        exact div_nonneg (Real.log_nonneg (by norm_num [window])) (by norm_num)
      · change (∑ i, (1/2 : ℝ) * Real.log (b i)) ≤
          (steps n : ℝ) * (Real.log ((5 : ℕ) : ℝ) / 2)
        simpa only [Nat.cast_ofNat] using hc
  }
  exact ⟨P, ⟨rfl, rfl, rfl, rfl, fun _ => hL, hc⟩, rfl⟩

/-- The canonical positive shell has a genuine rank-n³ chain with both
deficits zero. Its seed height retains the amplified arithmetic excess. -/
theorem tight_pool {n : ℕ} (hn : 5 ≤ n) (he : 0 < excess n) :
    ∃ P : CMPaleyZygmundCodimPoolChainWitness (window n hn he) (Nat.log 5 n),
      Tight P ∧ P.H_seed = seedBound n := by
  have hn1 : 1 ≤ n := by omega
  have hr : 1 ≤ rankSize n := Nat.one_le_pow _ _ hn1
  obtain ⟨t, ht⟩ := (show Odd (steps n) from (show Odd (5 : ℕ) by decide).pow)
  let T := t - Nat.log 5 n
  obtain ⟨g, b, e, hs, hc, hchain⟩ := universal_chain (r := rankSize n) hn ht
  obtain ⟨P⟩ := exists_packing hn1 (by decide : 1 ≤ 1)
  obtain ⟨B, hb, hmax, hsize⟩ := packed_max hn P
  obtain ⟨E, hE, hflat⟩ := flat_lifts hr P.D P.pos hmax
  obtain ⟨M, hM, hprod⟩ := hchain E
  let A := rawShtukaChainEval (k := steps n) (L := fun _ => rankSize n * (T+1)) M g
  have hL : rankSize n * (T+1) ≤ rankSize n * steps n :=
    Nat.mul_le_mul_left _ (by unfold T; omega)
  refine package_chain hn he hL M g b hs hc (fun i =>
    (hM i).trans (seed_energy hn he ht hsize hb (hE i).2.2)) A rfl
    (trace_padded hr e E A hprod hflat) ?_
  intro p hp
  refine ⟨P.slots p, P.count p (shell_sites _ hp), ?_⟩
  intro i hi j
  unfold A
  rw [hprod]
  split
  · exact map_dvd (Nat.castRingHom GaussianInt) ((P.dv p hp i hi).trans (hE i).1)
  · exact dvd_zero _

/-- The one-sided finite optimum for tight witnesses is within a
logarithmic additive cost of the imported margin lower bound. -/
theorem tight_pool_loss {n : ℕ} (hn : 5 ≤ n) (he : 0 < excess n) :
    ∃ P : CMPaleyZygmundCodimPoolChainWitness (window n hn he) (Nat.log 5 n),
      Tight P ∧
      (steps n : ℝ) * excess n ≤ P.netLoss ∧
      P.netLoss = (steps n : ℝ) * excess n + Real.log 1000 + 12 * Real.log (n : ℝ) := by
  obtain ⟨P, ht, hs⟩ := tight_pool hn he
  refine ⟨P, ht, cmPaleyZygmundCodimPoolChain_margin_bound P, ?_⟩
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [CMPaleyZygmundCodimPoolChainWitness.netLoss, ht.2.2.1, ht.2.2.2.1, hs,
    seedBound, Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
  ring

/-- With zero error fields the imported lower bound is paid entirely
by the seed. It applies to arbitrary widths and arbitrary ranks. -/
theorem seed_floor {n : ℕ} {hn : 5 ≤ n} {he : 0 < excess n}
    (P : CMPaleyZygmundCodimPoolChainWitness (window n hn he) (Nat.log 5 n))
    (hd : P.slopeDeficit = 0) (hs : P.spectralExcess = 0) :
    Real.exp ((steps n : ℝ) * excess n) ≤ P.H_seed := by
  have h : (steps n : ℝ) * excess n ≤ P.netLoss :=
    cmPaleyZygmundCodimPoolChain_margin_bound P
  rw [CMPaleyZygmundCodimPoolChainWitness.netLoss, hd, hs, add_zero, add_zero] at h
  exact (Real.le_log_iff_exp_le (zero_lt_one.trans_le P.H_seed_ge_one)).mp h

/-- Compare the height directly to every competing zero-error witness.
No asymptotic prime estimate is needed here. -/
theorem competitive_height {n : ℕ} (hn : 5 ≤ n) (he : 0 < excess n) :
    ∃ P : CMPaleyZygmundCodimPoolChainWitness (window n hn he) (Nat.log 5 n),
      Tight P ∧ ∀ Q : CMPaleyZygmundCodimPoolChainWitness (window n hn he) (Nat.log 5 n),
        Q.slopeDeficit = 0 → Q.spectralExcess = 0 →
        P.H_seed ≤ 1000 * (n : ℝ)^12 * Q.H_seed := by
  obtain ⟨P, ht, hs⟩ := tight_pool hn he
  refine ⟨P, ht, fun Q hd hq => ?_⟩
  rw [hs, seedBound]
  exact mul_le_mul_of_nonneg_left (seed_floor Q hd hq) (by positivity)

/-- Stronger shape and zero-error requirements, with all the loss
charged to the seed. Only windows with strict positive excess are used. -/
def TightPoolBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ n : ℕ, N ≤ n → ∀ (hn : 5 ≤ n) (he : 0 < excess n),
      ∃ P : CMPaleyZygmundCodimPoolChainWitness (window n hn he) (Nat.log 5 n),
        Tight P ∧ Real.log P.H_seed ≤ C * (n : ℝ) ^ δ

theorem tightPoolBound_iff_factorialBound : TightPoolBound ↔ FactorialBound := by
  constructor
  · intro H
    apply poolBound_iff_factorialBound.mp
    intro δ hd
    obtain ⟨C, N, hC, h⟩ := H δ hd
    refine ⟨C, N, hC, fun n hn hn5 he => ?_⟩
    obtain ⟨P, ht, hp⟩ := h n hn hn5 he
    exact ⟨P, by simpa only [CMPaleyZygmundCodimPoolChainWitness.netLoss,
      ht.2.2.1, ht.2.2.2.1, add_zero] using hp⟩
  · intro H δ hd
    obtain ⟨C, N, hC, h⟩ := squareBound_iff_factorialBound.mpr H δ hd
    refine ⟨C + 30 * (4 + 2 * δ⁻¹), N, by positivity, ?_⟩
    intro n hn hn5 he
    obtain ⟨P, ht, hs⟩ := tight_pool hn5 he
    refine ⟨P, ht, ?_⟩
    rw [hs]
    exact (seed_cost hn5 he).trans (by
      linarith only [h n hn, log_overhead (by omega : 1 ≤ n) hd])

theorem tightPoolBound_implies_RH_and_betaGRH (H : TightPoolBound) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH :=
  factorialBound_implies_RH_and_betaGRH (tightPoolBound_iff_factorialBound.mp H)

end F1.ThetaLinkModel.FixedFive.Reblock
