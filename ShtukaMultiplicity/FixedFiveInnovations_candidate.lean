import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.Chebyshev
import ShtukaMultiplicity.FixedFiveOverlapInnovations_candidate

/-!
# Odd progression divisor/log algebra, `triLift` linear remainder bound, and square-cell variance equivalence

> **STATUS: ACTIVE FRONTIER (`FixedFive.Innovations` Module — `progression_error`, `coeff_cost`, `2,891,742 j` Linear Remainder Bound, Top-Quarter Squarefree Block Lower Bound `block_lower`, & Discrete-Hardy Square-Cell Variance Equivalence `variance_psi_iff` / `variance_form_iff`)**

This module formalizes the full `F1.ThetaLinkModel.FixedFive.Innovations` interface and proves:
1. Odd Möbius core, `Dlog` derivation, and mod-`4` progression projection algebra (`proj_one`,
   `proj_odd_div`, `proj_mul`, `proj_mul_mul`, `balanced_linear`).
2. Step-`4` logarithmic progression estimate `progression_error` (with exact boundary term
   `(chi4Sign a / 4) * log d` and universal error `10 * (1 + |log(y / d)|)`).
3. Odd Möbius & Chebyshev inversion bounds on `S₀` and `S₀ log D - S₁`, establishing
   `coeff_cost` (`∑_{d ∈ I_D} |b_d| (1 + |log(d / D)|) ≤ 137,702 D`) and `linear_remainder`
   (`|R_j| ≤ 2,891,742 j`).
4. Prime-free odd-square sieve lower bound `block_lower` (`D ≤ 100 * #(block D a)` for
   `D ≥ 1,000,000` and `a ∈ {1, 3}`).
5. Discrete Hardy inequality (`≤ 6 ∑ x_m²`) and two-way equivalences
   `variance_psi_iff : VarianceBound ↔ MeanSq (fun j => psiError j / j)` and
   `variance_form_iff : VarianceBound ↔ MeanSq (fun j => form j (c j) / j)`.
-/

namespace F1.ThetaLinkModel.FixedFive.Innovations

open Finset ArithmeticFunction
export F1.ThetaLinkModel.FixedFive.Multi (muR)
open F1.ThetaLinkModel.FixedFive.Multi.Innovations
  (cellWeight cellWeight_pos cellPrefix cellVariance splitShtukaPrefix splitCellSeq
   triSupport triLift triLift_moments innovationsForm
   splitClassPsi linearRemainder shifted_split)

noncomputable section

/-! ## Section 1. Core support sets, Möbius agreement, `Dlog`, and progression projections -/

theorem muR_abs (d : ℕ) : |muR d| ≤ 1 := by
  unfold muR
  by_cases hs : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hs, Int.cast_pow, Int.cast_neg,
      Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs, Int.cast_zero, abs_zero]
    norm_num

def core (D : ℕ) : Finset ℕ :=
  (Icc 1 D).filter (fun d : ℕ => d % 2 = 1)

def triBase (D : ℕ) : ℕ :=
  4 * D + 1

def triSet (D : ℕ) (s : Finset ℕ) : Finset ℕ :=
  insert (triBase D) (insert (3 * triBase D) (insert (9 * triBase D) s))

def supportSet (D : ℕ) : Finset ℕ :=
  triSet D (core D)

theorem supportSet_eq_triSupport (D : ℕ) : supportSet D = triSupport D := by
  ext d
  simp only [supportSet, triSet, triBase, core, triSupport, mem_union, mem_insert,
    mem_singleton, mem_filter, mem_Icc, Nat.odd_iff]
  tauto

theorem support_odd (D : ℕ) : ∀ d ∈ supportSet D, d % 2 = 1 := by
  intro d hd
  simp only [supportSet, triSet, triBase, mem_insert, core, mem_filter, mem_Icc] at hd
  omega

theorem right_odd {a b c : ℕ} (h : a * b = c) (ho : c % 2 = 1) : b % 2 = 1 := by
  have hm : (a * b) % 2 = 1 := h ▸ ho
  rw [Nat.mul_mod] at hm
  have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hb2 with hb0 | hb1
  · simp [hb0] at hm
  · exact hb1

def Agrees (j : ℕ) (b : ArithmeticFunction ℝ) : Prop :=
  ∀ d : ℕ, d ≤ j → d % 2 = 1 → b d = muR d

def Dlog (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  f.pmul ArithmeticFunction.log

theorem Dlog_apply (f : ArithmeticFunction ℝ) (m : ℕ) :
    Dlog f m = f m * Real.log (m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Dlog]
  · simp [Dlog, ArithmeticFunction.pmul_apply, ArithmeticFunction.log_apply]

theorem Dlog_mul (f g : ArithmeticFunction ℝ) :
    Dlog (f * g) = Dlog f * g + f * Dlog g := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Dlog]
  simp only [Dlog, ArithmeticFunction.add_apply, ArithmeticFunction.pmul_apply,
    ArithmeticFunction.mul_apply, ArithmeticFunction.log_apply]
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have hx1 : (x.1 : ℝ) ≠ 0 := by
    have : x.1 ≠ 0 := fun h0 => by simp [h0] at hmul; omega
    exact_mod_cast this
  have hx2 : (x.2 : ℝ) ≠ 0 := by
    have : x.2 ≠ 0 := fun h0 => by simp [h0] at hmul; omega
    exact_mod_cast this
  rw [← hmul, Nat.cast_mul, Real.log_mul hx1 hx2]
  ring

theorem Dlog_one : Dlog 1 = 0 := by
  ext n
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [Dlog]
  · simp [Dlog, hn1]

theorem Dlog_zeta :
    Dlog (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = ArithmeticFunction.log := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Dlog]
  · simp [Dlog]

def proj (X a : ℕ) (f : ArithmeticFunction ℝ) : ℝ :=
  ∑ m ∈ (Ioc 0 X).filter (fun m : ℕ => a * m ≤ X ∧ a * m % 4 = 1), f m

theorem proj_one (X : ℕ) (f : ArithmeticFunction ℝ) :
    proj X 1 f = ∑ m ∈ (Ioc 0 X).filter (fun m : ℕ => m % 4 = 1), f m := by
  unfold proj
  refine sum_congr ?_ (fun _ _ => rfl)
  ext m
  simp only [mem_filter, mem_Ioc, one_mul]
  tauto

theorem proj_add (X a : ℕ) (f g : ArithmeticFunction ℝ) :
    proj X a (f + g) = proj X a f + proj X a g := by
  unfold proj
  simp only [ArithmeticFunction.add_apply, sum_add_distrib]

theorem proj_sub (X a : ℕ) (f g : ArithmeticFunction ℝ) :
    proj X a (f - g) = proj X a f - proj X a g := by
  unfold proj
  change (∑ m ∈ _, (f m - g m)) = _
  exact sum_sub_distrib _ _

theorem proj_odd_div {X d : ℕ} (hd : d % 2 = 1) (f : ArithmeticFunction ℝ) :
    proj X d f = ∑ m ∈ (Ioc 0 (X / d)).filter (fun m : ℕ => m % 4 = d % 4), f m := by
  unfold proj
  refine sum_congr ?_ (fun _ _ => rfl)
  ext m
  simp only [mem_filter, mem_Ioc]
  have hd0 : 0 < d := by omega
  have hmod : (d * m) % 4 = 1 ↔ m % 4 = d % 4 := by
    rw [Nat.mul_mod]
    have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by omega
    have hm4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hd4 with h1 | h1 <;> rcases hm4 with h2 | h2 | h2 | h2 <;> simp [h1, h2]
  constructor
  · rintro ⟨⟨hm0, _⟩, hdm, h1⟩
    exact ⟨⟨hm0, (Nat.le_div_iff_mul_le hd0).mpr (Nat.mul_comm d m ▸ hdm)⟩, hmod.mp h1⟩
  · rintro ⟨⟨hm0, hhi⟩, h1⟩
    have hdm : d * m ≤ X := Nat.mul_comm m d ▸ (Nat.le_div_iff_mul_le hd0).mp hhi
    exact ⟨⟨hm0, (le_mul_of_one_le_left (Nat.zero_le m) hd0).trans hdm⟩, hdm, hmod.mpr h1⟩

theorem proj_mul {s : Finset ℕ} {b : ArithmeticFunction ℝ}
    (hs : ∀ d : ℕ, d ∉ s → b d = 0) (X a : ℕ) (ha : 0 < a) (f : ArithmeticFunction ℝ) :
    proj X a (b * f) = ∑ d ∈ s, b d * proj X (a * d) f := by
  unfold proj
  have hexp : ∀ m ∈ (Ioc 0 X).filter (fun m : ℕ => a * m ≤ X ∧ a * m % 4 = 1),
      (b * f) m = ∑ d ∈ s, if d ∣ m then b d * f (m / d) else 0 := by
    intro m hm
    have hm_pos : 0 < m := (mem_Ioc.mp (mem_filter.mp hm).1).1
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun x y => b x * f y,
      ← sum_filter]
    symm
    refine sum_subset_zero_on_sdiff
      (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hm_pos.ne'⟩)
      (fun d hd => ?_) (fun _ _ => rfl)
    obtain ⟨hdiv, hnot⟩ := mem_sdiff.mp hd
    have hns : d ∉ s := fun h => hnot (mem_filter.mpr ⟨h, (Nat.mem_divisors.mp hdiv).1⟩)
    simp [hs d hns]
  rw [sum_congr rfl hexp, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd0 : d = 0
  · subst hd0
    simp [ArithmeticFunction.map_zero]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  rw [← sum_filter, ← mul_sum]
  congr 1
  refine sum_bij (fun m _ => m / d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hmF, hdm⟩ := mem_filter.mp hm
    obtain ⟨hmI, ham, hmod⟩ := mem_filter.mp hmF
    have hm0 := (mem_Ioc.mp hmI).1
    have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm0 hdm) hd_pos
    have hmu : d * (m / d) = m := Nat.mul_div_cancel' hdm
    have had : (a * d) * (m / d) = a * m := by rw [mul_assoc, hmu]
    have hq_le : m / d ≤ X := (Nat.div_le_self m d).trans (mem_Ioc.mp hmI).2
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq_pos, hq_le⟩, by rwa [had], by rwa [had]⟩
  · intro m₁ hm₁ m₂ hm₂ heq
    have h1 := Nat.mul_div_cancel' (mem_filter.mp hm₁).2
    have h2 := Nat.mul_div_cancel' (mem_filter.mp hm₂).2
    dsimp only at heq
    rw [← h1, ← h2, heq]
  · intro q hq
    obtain ⟨hqI, hadq, hmod⟩ := mem_filter.mp hq
    have hq0 := (mem_Ioc.mp hqI).1
    have hmul_le : a * (d * q) ≤ X := by rwa [← mul_assoc]
    have hdq_le : d * q ≤ X := (le_mul_of_one_le_left (Nat.zero_le _) ha).trans hmul_le
    refine ⟨d * q, ?_, Nat.mul_div_right q hd_pos⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd_pos hq0, hdq_le⟩,
      hmul_le, by rwa [← mul_assoc]⟩, dvd_mul_right d q⟩

theorem proj_mul_mul {s t : Finset ℕ} {b c : ArithmeticFunction ℝ}
    (hb : ∀ d : ℕ, d ∉ s → b d = 0) (hc : ∀ e : ℕ, e ∉ t → c e = 0)
    (X : ℕ) (f : ArithmeticFunction ℝ) :
    proj X 1 (b * c * f) = ∑ d ∈ s, ∑ e ∈ t, b d * c e * proj X (d * e) f := by
  rw [mul_assoc b c f, proj_mul hb X 1 zero_lt_one]
  refine sum_congr rfl fun d _ => ?_
  rw [one_mul]
  by_cases hd0 : d = 0
  · subst hd0
    simp [ArithmeticFunction.map_zero]
  · rw [proj_mul hc X d (Nat.pos_of_ne_zero hd0), mul_sum]
    refine sum_congr rfl fun e _ => by ring

def psiOne (X : ℕ) : ℝ :=
  ∑ m ∈ (Ioc 0 X).filter (fun m : ℕ => m % 4 = 1), vonMangoldt m

theorem psiOne_eq_splitClassPsi (X : ℕ) : psiOne X = splitClassPsi X := by
  unfold psiOne splitClassPsi
  have h : Ioc 0 X = Icc 1 X := by ext m; simp only [mem_Ioc, mem_Icc]; omega
  rw [h]

def psiError (j : ℕ) : ℝ :=
  psiOne (j ^ 2) - (j : ℝ) ^ 2 / 2

/-! ## Section 2. Progression logarithmic trapezoid bound (`progression_error`) -/

def linearModel (X : ℕ) (c : ℝ) (d : ℕ) : ℝ :=
  (X : ℝ) / (4 * (d : ℝ)) * (c - Real.log (d : ℝ) - 1)

def Balanced (s : Finset ℕ) (b : ℕ → ℝ) : Prop :=
  (∑ d ∈ s, b d / (d : ℝ)) = 0 ∧
  (∑ d ∈ s, b d * Real.log (d : ℝ) / (d : ℝ)) = -2

theorem balanced_linear {s : Finset ℕ} {b : ℕ → ℝ} (hb : Balanced s b) (X : ℕ) (c : ℝ) :
    (∑ d ∈ s, b d * linearModel X c d) = (X : ℝ) / 2 := by
  have h1 : ∀ d ∈ s,
      b d * linearModel X c d =
        ((X : ℝ) * (c - 1) / 4) * (b d / (d : ℝ)) -
          ((X : ℝ) / 4) * (b d * Real.log (d : ℝ) / (d : ℝ)) := by
    intro d _
    by_cases hd0 : (d : ℝ) = 0
    · simp [linearModel, hd0]
    · unfold linearModel
      field_simp [hd0]
      ring
  rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, ← mul_sum, hb.1, hb.2]
  ring

def chi4Sign (a : ℕ) : ℝ :=
  if a % 4 = 1 then -1 else 1

private theorem log_two_bounds : (7 / 12 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 5 / 6 := by
  have h2_eq : Real.log 2 = Real.log (4 / 3 : ℝ) + Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  constructor
  · have h1 : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
      have hinv : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
        ring
      linarith
    have h2 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
      have hinv : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
        ring
      linarith
    linarith
  · have h1 : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    have h2 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith

private theorem log_three_bounds : (2 / 3 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 4 / 3 := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one] at h
    linarith
  · have h32 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    rw [Real.log_div (by norm_num) (by norm_num)] at h32
    linarith [log_two_bounds.2]

private theorem log_one_add_quad_approx {u : ℝ} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ 2 * u ^ 3 := by
  have habs : |-u| = u := by rw [abs_neg, abs_of_nonneg hu0]
  have hx_lt : |-u| < 1 := by rw [habs]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx_lt 2
  rw [sum_range_succ, sum_range_succ, sum_range_zero, habs] at h
  have hrew : (0 + (-u) ^ (0 + 1) / ((0 : ℕ) + 1) + (-u) ^ (1 + 1) / ((1 : ℕ) + 1)) +
      Real.log (1 - -u) = Real.log (1 + u) - (u - u ^ 2 / 2) := by push_cast; ring
  rw [hrew] at h
  change |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ u ^ 3 / (1 - u) at h
  have hden : u ^ 3 / (1 - u) ≤ 2 * u ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ u ^ 3 := pow_nonneg hu0 3
    nlinarith
  exact h.trans hden

private theorem residue_count_Ioc {a : ℕ} (ha : a = 1 ∨ a = 3) (M : ℕ) :
    ((Ioc 0 M).filter (fun n : ℕ => n % 4 = a)).card = (M + 4 - a) / 4 := by
  rw [← card_range ((M + 4 - a) / 4)]
  refine card_bij' (fun n _ => n / 4) (fun m _ => 4 * m + a) ?_ ?_ ?_ ?_
  all_goals simp only [mem_filter, mem_Ioc, mem_range]; intros; omega

private def progF (a m : ℕ) : ℝ :=
  (∑ k ∈ range m, Real.log ((4 * k + a : ℕ) : ℝ)) -
    ((m : ℝ) + chi4Sign a / 4) * Real.log ((4 * m : ℕ) : ℝ) + (m : ℝ)

private theorem progF_four_mul_bound {a : ℕ} (ha : a = 1 ∨ a = 3) (K : ℕ) (hK : 1 ≤ K) :
    |(∑ k ∈ range K, Real.log ((4 * k + a : ℕ) : ℝ)) -
      ((K : ℝ) + chi4Sign a / 4) * Real.log ((4 * K : ℕ) : ℝ) + (K : ℝ)| ≤ 5 := by
  change |progF a K| ≤ 5
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, Nat.cast_ofNat] using Real.log_pow 2 2
  have hl8 : Real.log 8 = 3 * Real.log 2 := by
    simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num, Nat.cast_ofNat] using Real.log_pow 2 3
  have hF1 : |progF a 1| ≤ 1 := by
    rcases ha with rfl | rfl
    · unfold progF
      rw [sum_range_one, chi4Sign]
      norm_num [hl4]
      rw [abs_le]
      constructor <;> linarith [log_two_bounds.1, log_two_bounds.2]
    · unfold progF
      rw [sum_range_one, chi4Sign]
      norm_num [hl4]
      rw [abs_le]
      constructor <;> linarith [log_two_bounds.1, log_two_bounds.2, log_three_bounds.1,
        log_three_bounds.2]
  have hF21 : |progF a 2 - progF a 1| ≤ 1 := by
    rcases ha with rfl | rfl
    · unfold progF
      rw [sum_range_succ, sum_range_one, chi4Sign]
      norm_num [hl4, hl8]
      have hl54 : Real.log 4 ≤ Real.log 5 ∧ Real.log 5 ≤ Real.log 4 + 1 / 4 := by
        constructor
        · exact Real.log_le_log (by norm_num) (by norm_num)
        · have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
          rw [Real.log_div (by norm_num) (by norm_num)] at h
          linarith
      rw [hl4] at hl54
      rw [abs_le]
      constructor <;> linarith [log_two_bounds.1, log_two_bounds.2, hl54.1, hl54.2]
    · unfold progF
      rw [sum_range_succ, sum_range_one, chi4Sign]
      norm_num [hl4, hl8]
      have hl74 : Real.log 4 ≤ Real.log 7 ∧ Real.log 7 ≤ Real.log 4 + 3 / 4 := by
        constructor
        · exact Real.log_le_log (by norm_num) (by norm_num)
        · have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 4)
          rw [Real.log_div (by norm_num) (by norm_num)] at h
          linarith
      rw [hl4] at hl74
      rw [abs_le]
      constructor <;> linarith [log_two_bounds.1, log_two_bounds.2, hl74.1, hl74.2]
  have hstep : ∀ m : ℕ, 2 ≤ m →
      |progF a (m + 1) - progF a m| ≤ 3 / ((m : ℝ) * ((m : ℝ) - 1)) := by
    intro m hm2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have h4m_pos : (0 : ℝ) < 4 * (m : ℝ) := by positivity
    have h_id : progF a (m + 1) - progF a m =
        Real.log (1 + (a : ℝ) / (4 * (m : ℝ))) -
          ((m : ℝ) + 1 + chi4Sign a / 4) * Real.log (1 + 1 / (m : ℝ)) + 1 := by
      unfold progF
      rw [sum_range_succ]
      have h1 : Real.log ((4 * m + a : ℕ) : ℝ) =
          Real.log (4 * (m : ℝ)) + Real.log (1 + (a : ℝ) / (4 * (m : ℝ))) := by
        have heq : ((4 * m + a : ℕ) : ℝ) = (4 * (m : ℝ)) * (1 + (a : ℝ) / (4 * (m : ℝ))) := by
          push_cast; field_simp [h4m_pos.ne']
        rw [heq, Real.log_mul h4m_pos.ne' (by positivity)]
      have h2 : Real.log ((4 * (m + 1) : ℕ) : ℝ) =
          Real.log (4 * (m : ℝ)) + Real.log (1 + 1 / (m : ℝ)) := by
        have heq : ((4 * (m + 1) : ℕ) : ℝ) = (4 * (m : ℝ)) * (1 + 1 / (m : ℝ)) := by
          push_cast; field_simp [hm_pos.ne']
        rw [heq, Real.log_mul h4m_pos.ne' (by positivity)]
      have h3 : Real.log ((4 * m : ℕ) : ℝ) = Real.log (4 * (m : ℝ)) := by push_cast; rfl
      rw [h1, h2, h3]
      push_cast
      ring
    rw [h_id]
    have ha_le3 : (a : ℝ) ≤ 3 := by rcases ha with rfl | rfl <;> norm_num
    have hu2 := log_one_add_quad_approx (u := (a : ℝ) / (4 * (m : ℝ))) (by positivity)
      (by rw [div_le_div_iff₀ h4m_pos zero_lt_two]; linarith)
    have hquad_core :
        |((a : ℝ) / (4 * (m : ℝ)) - ((a : ℝ) / (4 * (m : ℝ))) ^ 2 / 2) -
          ((m : ℝ) + 1 + chi4Sign a / 4) * (1 / (m : ℝ) - (1 / (m : ℝ)) ^ 2 / 2) + 1| ≤
        (1 / 2 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
      have hm_sq : (m : ℝ) * ((m : ℝ) - 1) ≤ (m : ℝ) ^ 2 := by nlinarith
      have hden_pos : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
      rcases ha with rfl | rfl
      · have hc1 : chi4Sign 1 = -1 := rfl
        rw [hc1]; push_cast
        have heq : (1 : ℝ) / (4 * (m : ℝ)) - ((1 : ℝ) / (4 * (m : ℝ))) ^ 2 / 2 -
            ((m : ℝ) + 1 + -1 / 4) * (1 / (m : ℝ) - (1 / (m : ℝ)) ^ 2 / 2) + 1 =
            (11 : ℝ) / (32 * (m : ℝ) ^ 2) := by
          field_simp [hm_pos.ne']; ring
        rw [heq, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hden_pos]
        nlinarith
      · have hc3 : chi4Sign 3 = 1 := rfl
        rw [hc3]; push_cast
        have heq : (3 : ℝ) / (4 * (m : ℝ)) - ((3 : ℝ) / (4 * (m : ℝ))) ^ 2 / 2 -
            ((m : ℝ) + 1 + 1 / 4) * (1 / (m : ℝ) - (1 / (m : ℝ)) ^ 2 / 2) + 1 =
            (11 : ℝ) / (32 * (m : ℝ) ^ 2) := by
          field_simp [hm_pos.ne']; ring
        rw [heq, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hden_pos]
        nlinarith
    have h_m_coeff : 0 ≤ (m : ℝ) + 1 + chi4Sign a / 4 ∧
        (m : ℝ) + 1 + chi4Sign a / 4 ≤ (7 / 4 : ℝ) * (m : ℝ) := by
      rcases ha with rfl | rfl <;> (rw [chi4Sign]; norm_num; constructor <;> linarith)
    have habs1 : |-(1 / (m : ℝ))| = 1 / (m : ℝ) := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
    have hx1 : |-(1 / (m : ℝ))| < 1 := by
      rw [habs1]
      exact (div_lt_one hm_pos).mpr (by linarith)
    have hraw := Real.abs_log_sub_add_sum_range_le hx1 2
    rw [sum_range_succ, sum_range_succ, sum_range_zero, habs1] at hraw
    have hrew1 :
        (0 + (-(1 / (m : ℝ))) ^ (0 + 1) / ((0 : ℕ) + 1) +
          (-(1 / (m : ℝ))) ^ (1 + 1) / ((1 : ℕ) + 1)) +
          Real.log (1 - -(1 / (m : ℝ))) =
        Real.log (1 + 1 / (m : ℝ)) - (1 / (m : ℝ) - (1 / (m : ℝ)) ^ 2 / 2) := by
      push_cast; ring
    rw [hrew1] at hraw
    change |Real.log (1 + 1 / (m : ℝ)) - (1 / (m : ℝ) - (1 / (m : ℝ)) ^ 2 / 2)| ≤
      (1 / (m : ℝ)) ^ 3 / (1 - 1 / (m : ℝ)) at hraw
    have hraw_simp : (1 / (m : ℝ)) ^ 3 / (1 - 1 / (m : ℝ)) =
        1 / ((m : ℝ) ^ 2 * ((m : ℝ) - 1)) := by
      have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
      rw [div_pow, one_pow]
      field_simp [hm_pos.ne', hm1]
    rw [hraw_simp] at hraw
    have herr1 : |((m : ℝ) + 1 + chi4Sign a / 4) *
        (Real.log (1 + 1 / (m : ℝ)) - (1 / (m : ℝ) - (1 / (m : ℝ)) ^ 2 / 2))| ≤
        (7 / 4 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
      rw [abs_mul, abs_of_nonneg h_m_coeff.1]
      calc ((m : ℝ) + 1 + chi4Sign a / 4) *
            |Real.log (1 + 1 / (m : ℝ)) - (1 / (m : ℝ) - (1 / (m : ℝ)) ^ 2 / 2)|
          ≤ ((7 / 4 : ℝ) * (m : ℝ)) * (1 / ((m : ℝ) ^ 2 * ((m : ℝ) - 1))) :=
            mul_le_mul h_m_coeff.2 hraw (abs_nonneg _) (by positivity)
        _ = (7 / 4 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
            have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hm_pos.ne', hm1]
    have herr2 : |Real.log (1 + (a : ℝ) / (4 * (m : ℝ))) -
        ((a : ℝ) / (4 * (m : ℝ)) - ((a : ℝ) / (4 * (m : ℝ))) ^ 2 / 2)| ≤
        (1 / 2 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
      have hden_pos : 0 < (m : ℝ) * ((m : ℝ) - 1) :=
        mul_pos hm_pos (by linarith only [hm_ge2])
      refine hu2.trans ?_
      have h1 : 2 * ((a : ℝ) / (4 * (m : ℝ))) ^ 3 ≤ 2 * (3 / (4 * (m : ℝ))) ^ 3 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ha_le3 h4m_pos.le) 3)
          zero_le_two
      refine h1.trans ?_
      rw [show 2 * (3 / (4 * (m : ℝ))) ^ 3 = (27 : ℝ) / (32 * (m : ℝ) ^ 3) by ring,
        div_le_div_iff₀ (by positivity) hden_pos]
      have hm_cub : 2 * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
        have hsq := sq_nonneg (m : ℝ)
        nlinarith only [hsq, hm_ge2]
      have hsq := sq_nonneg (m : ℝ)
      have hrew27 : (27 : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) = 27 * (m : ℝ) ^ 2 - 27 * (m : ℝ) := by ring
      have hrew16 : (1 / 2 : ℝ) * (32 * (m : ℝ) ^ 3) = 16 * (m : ℝ) ^ 3 := by ring
      linarith only [hrew27, hrew16, hm_cub, hm_pos, hsq]
    have hpos_den : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) :=
      mul_nonneg hm_pos.le (by linarith only [hm_ge2])
    calc |Real.log (1 + (a : ℝ) / (4 * (m : ℝ))) -
            ((m : ℝ) + 1 + chi4Sign a / 4) * Real.log (1 + 1 / (m : ℝ)) + 1|
        = |((Real.log (1 + (a : ℝ) / (4 * (m : ℝ))) -
              ((a : ℝ) / (4 * (m : ℝ)) - ((a : ℝ) / (4 * (m : ℝ))) ^ 2 / 2)) -
            ((m : ℝ) + 1 + chi4Sign a / 4) *
              (Real.log (1 + 1 / (m : ℝ)) - (1 / (m : ℝ) - (1 / (m : ℝ)) ^ 2 / 2))) +
           (((a : ℝ) / (4 * (m : ℝ)) - ((a : ℝ) / (4 * (m : ℝ))) ^ 2 / 2) -
            ((m : ℝ) + 1 + chi4Sign a / 4) * (1 / (m : ℝ) - (1 / (m : ℝ)) ^ 2 / 2) + 1)| := by
            congr 1; ring
      _ ≤ (|Real.log (1 + (a : ℝ) / (4 * (m : ℝ))) -
              ((a : ℝ) / (4 * (m : ℝ)) - ((a : ℝ) / (4 * (m : ℝ))) ^ 2 / 2)| +
           |((m : ℝ) + 1 + chi4Sign a / 4) *
              (Real.log (1 + 1 / (m : ℝ)) - (1 / (m : ℝ) - (1 / (m : ℝ)) ^ 2 / 2))|) +
          |((a : ℝ) / (4 * (m : ℝ)) - ((a : ℝ) / (4 * (m : ℝ))) ^ 2 / 2) -
            ((m : ℝ) + 1 + chi4Sign a / 4) * (1 / (m : ℝ) - (1 / (m : ℝ)) ^ 2 / 2) + 1| :=
            (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ ((1 / 2 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) +
           (7 / 4 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))) +
          (1 / 2 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) :=
            add_le_add (add_le_add herr2 herr1) hquad_core
      _ ≤ 3 / ((m : ℝ) * ((m : ℝ) - 1)) := by
            rw [← add_div, ← add_div]
            exact div_le_div_of_nonneg_right (by norm_num) hpos_den
  -- Telescope `|progF a K| ≤ 5 - 3 / (K - 1)` for `K ≥ 2` and `|progF a 1| ≤ 1 ≤ 5`
  rcases eq_or_lt_of_le hK with rfl | hK_gt1
  · linarith
  have hK2 : 2 ≤ K := hK_gt1
  suffices htel : ∀ m : ℕ, 2 ≤ m → |progF a m| ≤ 5 - 3 / ((m : ℝ) - 1) by
    have hm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
      linarith
    have hdiv_nn : 0 ≤ 3 / ((K : ℝ) - 1) := by positivity
    linarith [htel K hK2]
  intro m hm2
  induction m, hm2 using Nat.le_induction with
  | base =>
    have hF2 : |progF a 2| ≤ 2 := by
      have : progF a 2 = progF a 1 + (progF a 2 - progF a 1) := by ring
      rw [this]
      exact (abs_add_le _ _).trans (by linarith)
    norm_num
    exact hF2
  | succ m hm2 ih =>
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hst := hstep m hm2
    have h_id : 3 / ((m : ℝ) * ((m : ℝ) - 1)) =
        3 / ((m : ℝ) - 1) - 3 / (m : ℝ) := by
      field_simp [hm_pos.ne', hm1_pos.ne']
      ring
    have h_cast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
    rw [h_cast]
    have hdecomp : progF a (m + 1) = progF a m + (progF a (m + 1) - progF a m) := by ring
    rw [hdecomp]
    exact (abs_add_le _ _).trans (by linarith [ih, hst, h_id])

/-- **Step-`4` Logarithmic Progression Approximation (`progression_error`)**:
Approximates `∑_{1 ≤ m ≤ ⌊y⌋₊, m ≡ a (mod 4)} (log m - log d)` by
`(y / 4) (log(y / d) - 1) + (chi4Sign a / 4) log d` within `10 (1 + |log(y / d)|)`
whenever `0 < y`, `0 < d`, and `1 ≤ y ∨ 1 ≤ d`. -/
theorem progression_error {a : ℕ} (ha : a % 4 = 1 ∨ a % 4 = 3)
    {y : ℝ} (hy : 0 < y) {d : ℝ} (hd : 0 < d) (hrel : 1 ≤ y ∨ 1 ≤ d) :
    |(∑ m ∈ (Ioc 0 ⌊y⌋₊).filter (fun m : ℕ => m % 4 = a % 4),
        (Real.log (m : ℝ) - Real.log d)) -
      ((y / 4) * (Real.log (y / d) - 1) + (chi4Sign a / 4) * Real.log d)| ≤
      10 * (1 + |Real.log (y / d)|) := by
  obtain ⟨a₀, ha₀_eq⟩ : ∃ a₀ : ℕ, a % 4 = a₀ := ⟨a % 4, rfl⟩
  have ha₀ : a₀ = 1 ∨ a₀ = 3 := ha₀_eq ▸ ha
  have hsign : chi4Sign a = chi4Sign a₀ := by
    unfold chi4Sign
    rw [← ha₀_eq, Nat.mod_mod]
  rw [hsign, ha₀_eq]
  have hsa_abs : |chi4Sign a₀| = 1 := by
    rcases ha₀ with h | h <;> simp [chi4Sign, h]
  by_cases hy1 : y < 1
  · -- Empty sum `⌊y⌋₊ = 0`, and `hrel` forces `1 ≤ d`
    have hd1 : 1 ≤ d := hrel.resolve_left (not_le.mpr hy1)
    have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy1
    rw [hfl, Ioc_self, filter_empty, sum_empty, zero_sub, abs_neg]
    have hlogd_nn : 0 ≤ Real.log d := Real.log_nonneg hd1
    have hlogy_le : Real.log y ≤ 0 := Real.log_nonpos hy.le hy1.le
    have hlogd_le : Real.log d ≤ |Real.log (y / d)| := by
      rw [Real.log_div hy.ne' hd.ne', abs_of_nonpos (by linarith)]
      linarith
    have h1 : |(y / 4) * (Real.log (y / d) - 1)| ≤ (1 / 4 : ℝ) * (|Real.log (y / d)| + 1) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < y / 4)]
      have hy4 : y / 4 ≤ 1 / 4 := by linarith
      have hsub : |Real.log (y / d) - 1| ≤ |Real.log (y / d)| + 1 :=
        (abs_sub _ _).trans (by norm_num)
      exact mul_le_mul hy4 hsub (abs_nonneg _) (by positivity)
    have h2 : |(chi4Sign a₀ / 4) * Real.log d| ≤ (1 / 4 : ℝ) * |Real.log (y / d)| := by
      rw [abs_mul, abs_div, hsa_abs, abs_of_nonneg hlogd_nn]
      norm_num
      linarith
    exact (abs_add_le _ _).trans (by linarith [abs_nonneg (Real.log (y / d))])
  · -- Nonempty regime `1 ≤ y`: separate `d`-free `F_real` and `(y / 4 - N_a - s_a / 4) log(y / d)`
    have hy_ge1 : 1 ≤ y := not_lt.mp hy1
    let S := (Ioc 0 ⌊y⌋₊).filter (fun m : ℕ => m % 4 = a₀)
    let Na := (S.card : ℝ)
    have hsplit_sum :
        (∑ m ∈ S, (Real.log (m : ℝ) - Real.log d)) -
          ((y / 4) * (Real.log (y / d) - 1) + (chi4Sign a₀ / 4) * Real.log d) =
        ((∑ m ∈ S, Real.log (m : ℝ)) - (Na + chi4Sign a₀ / 4) * Real.log y + y / 4) -
          (y / 4 - Na - chi4Sign a₀ / 4) * Real.log (y / d) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      change (∑ m ∈ S, Real.log (m : ℝ)) - Na * Real.log d -
        ((y / 4) * (Real.log (y / d) - 1) + (chi4Sign a₀ / 4) * Real.log d) = _
      have hld : Real.log (y / d) = Real.log y - Real.log d := Real.log_div hy.ne' hd.ne'
      rw [hld]
      ring
    change |(∑ m ∈ S, (Real.log (m : ℝ) - Real.log d)) -
        ((y / 4) * (Real.log (y / d) - 1) + (chi4Sign a₀ / 4) * Real.log d)| ≤ _
    rw [hsplit_sum]
    -- Bound `|y / 4 - Na - chi4Sign a₀ / 4| ≤ 5 / 4`
    have hNa_card : S.card = (⌊y⌋₊ + 4 - a₀) / 4 := residue_count_Ioc ha₀ ⌊y⌋₊
    have hNa_diff : |y / 4 - Na| ≤ 1 := by
      have hfl_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy.le
      have hy_lt : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have h1 : 4 * S.card ≤ ⌊y⌋₊ + 4 := by
        rw [hNa_card]; rcases ha₀ with h | h <;> omega
      have h2 : ⌊y⌋₊ + 1 ≤ 4 * S.card + 4 := by
        rw [hNa_card]; rcases ha₀ with h | h <;> omega
      have h1R : 4 * Na ≤ (⌊y⌋₊ : ℝ) + 4 := by
        dsimp [Na]; exact_mod_cast h1
      have h2R : (⌊y⌋₊ : ℝ) + 1 ≤ 4 * Na + 4 := by
        dsimp [Na]; exact_mod_cast h2
      rw [abs_le]
      constructor <;> linarith
    have hcoeff_d : |y / 4 - Na - chi4Sign a₀ / 4| ≤ 5 / 4 := by
      have hcs : |chi4Sign a₀ / 4| = 1 / 4 := by rw [abs_div, hsa_abs]; norm_num
      exact (abs_sub _ _).trans (by linarith)
    have hd_term : |(y / 4 - Na - chi4Sign a₀ / 4) * Real.log (y / d)| ≤
        (5 / 4 : ℝ) * |Real.log (y / d)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hcoeff_d (abs_nonneg _)
    -- Bound the `d`-independent part `|F_real| ≤ 35 / 4`
    suffices hF_real :
        |(∑ m ∈ S, Real.log (m : ℝ)) - (Na + chi4Sign a₀ / 4) * Real.log y + y / 4| ≤ 35 / 4 by
      exact (abs_sub _ _).trans (by linarith [abs_nonneg (Real.log (y / d))])
    by_cases hy4 : y < 4
    · -- `1 ≤ y < 4`: `⌊y⌋₊ ∈ {1, 2, 3}`, `S.card ≤ 1`
      have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg hy_ge1
      have hlogy_le2 : Real.log y ≤ 2 := by
        have hl4 : Real.log 4 ≤ 2 := by
          have : Real.log 4 = 2 * Real.log 2 := by
            simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, Nat.cast_ofNat] using Real.log_pow 2 2
          linarith [log_two_bounds.2]
        exact (Real.log_le_log hy hy4.le).trans hl4
      have hfl_le3 : ⌊y⌋₊ ≤ 3 :=
        Nat.lt_succ_iff.mp ((Nat.floor_lt hy.le).mpr (by norm_num; exact hy4))
      have hNa_le1 : S.card ≤ 1 := by
        rw [hNa_card]; rcases ha₀ with h | h <;> omega
      have hNaR : 0 ≤ Na ∧ Na ≤ 1 := ⟨Nat.cast_nonneg _, by dsimp [Na]; exact_mod_cast hNa_le1⟩
      have hsum_bounds : 0 ≤ ∑ m ∈ S, Real.log (m : ℝ) ∧ (∑ m ∈ S, Real.log (m : ℝ)) ≤ 2 := by
        constructor
        · exact sum_nonneg fun m hm => Real.log_nonneg (by
            exact_mod_cast (mem_Ioc.mp (mem_filter.mp hm).1).1)
        · refine (sum_le_card_nsmul _ _ (2 : ℝ) fun m hm => ?_).trans ?_
          · have hm3 : m ≤ 3 := (mem_Ioc.mp (mem_filter.mp hm).1).2.trans hfl_le3
            have hm1 : 1 ≤ m := (mem_Ioc.mp (mem_filter.mp hm).1).1
            exact (Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hm3 : (m : ℝ) ≤ 3)).trans
              (by linarith [log_three_bounds.2])
          · rw [nsmul_eq_mul]; change Na * 2 ≤ 2; linarith
      have hcoeff_log : -(1 / 4 : ℝ) ≤ Na + chi4Sign a₀ / 4 ∧ Na + chi4Sign a₀ / 4 ≤ 5 / 4 := by
        rcases ha₀ with h | h
        · have hc : chi4Sign a₀ = -1 := by unfold chi4Sign; simp [h]
          rw [hc]; constructor <;> linarith
        · have hc : chi4Sign a₀ = 1 := by unfold chi4Sign; simp [h]
          rw [hc]; constructor <;> linarith
      have hcl_lo : -(1 / 2 : ℝ) ≤ (Na + chi4Sign a₀ / 4) * Real.log y := by
        nlinarith [hcoeff_log.1, hlogy_nn, hlogy_le2]
      have hcl_hi : (Na + chi4Sign a₀ / 4) * Real.log y ≤ 5 / 2 := by
        nlinarith [hcoeff_log.2, hlogy_nn, hlogy_le2]
      rw [abs_le]
      constructor <;> linarith
    · -- `4 ≤ y`: compare to `4 * K` where `K = ⌊y⌋₊ / 4 ≥ 1`
      have hy_ge4 : 4 ≤ y := not_lt.mp hy4
      have hfl_ge4 : 4 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; exact hy_ge4)
      obtain ⟨K, hK_eq⟩ : ∃ K : ℕ, ⌊y⌋₊ / 4 = K := ⟨⌊y⌋₊ / 4, rfl⟩
      have hK1 : 1 ≤ K := by omega
      have h4K_le_fl : 4 * K ≤ ⌊y⌋₊ := by omega
      have hfl_lt_4K4 : ⌊y⌋₊ < 4 * K + 4 := by omega
      have h4K_le_y : ((4 * K : ℕ) : ℝ) ≤ y :=
        (show ((4 * K : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) by exact_mod_cast h4K_le_fl).trans (Nat.floor_le hy.le)
      have hy_lt_4K4 : y < ((4 * K : ℕ) : ℝ) + 4 := by
        have h1 : (⌊y⌋₊ : ℝ) + 1 ≤ ((4 * K + 4 : ℕ) : ℝ) := by exact_mod_cast hfl_lt_4K4
        push_cast at h1 ⊢
        linarith [Nat.lt_floor_add_one y]
      have h4K_pos : (0 : ℝ) < ((4 * K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * K)
      have hlog_shift : 0 ≤ Real.log y - Real.log ((4 * K : ℕ) : ℝ) ∧
          Real.log y - Real.log ((4 * K : ℕ) : ℝ) ≤ 1 / (K : ℝ) := by
        constructor
        · exact sub_nonneg.mpr (Real.log_le_log h4K_pos h4K_le_y)
        · rw [← Real.log_div hy.ne' h4K_pos.ne']
          refine (Real.log_le_sub_one_of_pos (div_pos hy h4K_pos)).trans ?_
          have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
          rw [div_sub_one h4K_pos.ne', div_le_div_iff₀ h4K_pos hK_posR]
          push_cast at h4K_pos hy_lt_4K4 ⊢
          nlinarith
      -- Split `S` into `S₀ = (Ioc 0 (4 * K)).filter ...` and `S₁ = (Ioc (4 * K) ⌊y⌋₊).filter ...`
      let S₀ := (Ioc 0 (4 * K)).filter (fun m : ℕ => m % 4 = a₀)
      let S₁ := (Ioc (4 * K) ⌊y⌋₊).filter (fun m : ℕ => m % 4 = a₀)
      have hS_union : S = S₀ ∪ S₁ := by
        ext m; simp only [S, S₀, S₁, mem_union, mem_filter, mem_Ioc]; omega
      have hS_disj : Disjoint S₀ S₁ :=
        disjoint_left.mpr fun _ h1 h2 =>
          (mem_Ioc.mp (mem_filter.mp h2).1).1.not_ge (mem_Ioc.mp (mem_filter.mp h1).1).2
      have hS₀_sum : (∑ m ∈ S₀, Real.log (m : ℝ)) =
          ∑ k ∈ range K, Real.log ((4 * k + a₀ : ℕ) : ℝ) := by
        symm
        refine sum_bij (fun k _ => 4 * k + a₀) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k hk
          dsimp only
          have hkK := mem_range.mp hk
          exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by rcases ha₀ with h | h <;> omega,
            by rcases ha₀ with h | h <;> omega⟩, by rcases ha₀ with h | h <;> omega⟩
        · intro k₁ _ k₂ _ heq; dsimp only at heq; omega
        · intro m hm
          dsimp only
          obtain ⟨hmI, hmod⟩ := mem_filter.mp hm
          obtain ⟨hm0, hmhi⟩ := mem_Ioc.mp hmI
          refine ⟨m / 4, mem_range.mpr (by rcases ha₀ with h | h <;> omega), ?_⟩
          rcases ha₀ with h | h <;> omega
      have hS₀_card : S₀.card = K := by
        rw [residue_count_Ioc ha₀ (4 * K)]
        rcases ha₀ with h | h <;> omega
      -- Bound `|(∑_{m ∈ S₁} log m - S₁.card * log y)| ≤ 1`
      have hS₁_err : |(∑ m ∈ S₁, Real.log (m : ℝ)) - (S₁.card : ℝ) * Real.log y| ≤ 1 := by
        by_cases h_in : 4 * K + a₀ ≤ ⌊y⌋₊
        · have hS₁_eq : S₁ = {4 * K + a₀} := by
            ext m; simp only [S₁, mem_filter, mem_Ioc, mem_singleton]
            rcases ha₀ with h | h <;> omega
          rw [hS₁_eq, sum_singleton, card_singleton, Nat.cast_one, one_mul]
          have hm_pos : (0 : ℝ) < ((4 * K + a₀ : ℕ) : ℝ) := by
            exact_mod_cast (by rcases ha₀ with h | h <;> omega : 0 < 4 * K + a₀)
          have hm_le_y : ((4 * K + a₀ : ℕ) : ℝ) ≤ y :=
            (show ((4 * K + a₀ : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) by exact_mod_cast h_in).trans
              (Nat.floor_le hy.le)
          have h4K_le_m : ((4 * K : ℕ) : ℝ) ≤ ((4 * K + a₀ : ℕ) : ℝ) := by
            exact_mod_cast (Nat.le_add_right (4 * K) a₀)
          have hdiff_le : Real.log y - Real.log ((4 * K + a₀ : ℕ) : ℝ) ≤ 1 := by
            calc Real.log y - Real.log ((4 * K + a₀ : ℕ) : ℝ)
                ≤ Real.log y - Real.log ((4 * K : ℕ) : ℝ) :=
                  sub_le_sub_left (Real.log_le_log h4K_pos h4K_le_m) _
              _ ≤ 1 / (K : ℝ) := hlog_shift.2
              _ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hK1) (by positivity)
          have hdiff_nn : 0 ≤ Real.log y - Real.log ((4 * K + a₀ : ℕ) : ℝ) :=
            sub_nonneg.mpr (Real.log_le_log hm_pos hm_le_y)
          rw [abs_le]
          constructor <;> linarith
        · have hS₁_emp : S₁ = ∅ := by
            ext m; simp only [S₁, mem_filter, mem_Ioc, notMem_empty, iff_false]
            rcases ha₀ with h | h <;> omega
          rw [hS₁_emp, sum_empty, card_empty, Nat.cast_zero, zero_mul, sub_self, abs_zero]
          norm_num
      have hNa_split : Na = (K : ℝ) + (S₁.card : ℝ) := by
        dsimp [Na]
        rw [hS_union, card_union_of_disjoint hS_disj, hS₀_card, Nat.cast_add]
      have hsum_split : (∑ m ∈ S, Real.log (m : ℝ)) =
          (∑ k ∈ range K, Real.log ((4 * k + a₀ : ℕ) : ℝ)) + (∑ m ∈ S₁, Real.log (m : ℝ)) := by
        rw [hS_union, sum_union hS_disj, hS₀_sum]
      have hF4K := progF_four_mul_bound ha₀ K hK1
      have hK_shift : |((K : ℝ) + chi4Sign a₀ / 4) *
          (Real.log y - Real.log ((4 * K : ℕ) : ℝ))| ≤ 5 / 4 := by
        have hpos_c : 0 ≤ (K : ℝ) + chi4Sign a₀ / 4 ∧
            (K : ℝ) + chi4Sign a₀ / 4 ≤ (5 / 4 : ℝ) * (K : ℝ) := by
          have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
          rcases ha₀ with h | h
          · have hc : chi4Sign a₀ = -1 := by unfold chi4Sign; simp [h]
            rw [hc]; constructor <;> linarith
          · have hc : chi4Sign a₀ = 1 := by unfold chi4Sign; simp [h]
            rw [hc]; constructor <;> linarith
        rw [abs_mul, abs_of_nonneg hpos_c.1, abs_of_nonneg hlog_shift.1]
        have hKR_ne : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
        calc ((K : ℝ) + chi4Sign a₀ / 4) * (Real.log y - Real.log ((4 * K : ℕ) : ℝ))
            ≤ ((5 / 4 : ℝ) * (K : ℝ)) * (1 / (K : ℝ)) :=
              mul_le_mul hpos_c.2 hlog_shift.2 hlog_shift.1 (by positivity)
          _ = 5 / 4 := by field_simp [hKR_ne]
      have hy4_diff : |y / 4 - (K : ℝ)| ≤ 1 := by
        push_cast at h4K_le_y hy_lt_4K4
        rw [abs_le]
        constructor <;> linarith only [h4K_le_y, hy_lt_4K4]
      have htot_decomp :
          (∑ m ∈ S, Real.log (m : ℝ)) - (Na + chi4Sign a₀ / 4) * Real.log y + y / 4 =
          ((∑ k ∈ range K, Real.log ((4 * k + a₀ : ℕ) : ℝ)) -
            ((K : ℝ) + chi4Sign a₀ / 4) * Real.log ((4 * K : ℕ) : ℝ) + (K : ℝ)) +
          ((∑ m ∈ S₁, Real.log (m : ℝ)) - (S₁.card : ℝ) * Real.log y) -
          ((K : ℝ) + chi4Sign a₀ / 4) * (Real.log y - Real.log ((4 * K : ℕ) : ℝ)) +
          (y / 4 - (K : ℝ)) := by
        rw [hsum_split, hNa_split]
        ring
      rw [htot_decomp]
      calc |(((∑ k ∈ range K, Real.log ((4 * k + a₀ : ℕ) : ℝ)) -
              ((K : ℝ) + chi4Sign a₀ / 4) * Real.log ((4 * K : ℕ) : ℝ) + (K : ℝ)) +
            ((∑ m ∈ S₁, Real.log (m : ℝ)) - (S₁.card : ℝ) * Real.log y) -
            ((K : ℝ) + chi4Sign a₀ / 4) * (Real.log y - Real.log ((4 * K : ℕ) : ℝ))) +
            (y / 4 - (K : ℝ))|
          ≤ ((|(∑ k ∈ range K, Real.log ((4 * k + a₀ : ℕ) : ℝ)) -
                ((K : ℝ) + chi4Sign a₀ / 4) * Real.log ((4 * K : ℕ) : ℝ) + (K : ℝ)| +
              |(∑ m ∈ S₁, Real.log (m : ℝ)) - (S₁.card : ℝ) * Real.log y|) +
             |((K : ℝ) + chi4Sign a₀ / 4) * (Real.log y - Real.log ((4 * K : ℕ) : ℝ))|) +
            |y / 4 - (K : ℝ)| :=
              (abs_add_le _ _).trans
                (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
        _ ≤ ((5 + 1) + 5 / 4) + 1 :=
              add_le_add (add_le_add (add_le_add hF4K hS₁_err) hK_shift) hy4_diff
        _ ≤ 35 / 4 := by norm_num

/-! ## Section 3. Calibrated `triLift` coefficients, `coeff_cost`, and top-quarter `block_lower` -/

def cost (j d : ℕ) : ℝ :=
  1 + |Real.log ((d : ℝ) / (j : ℝ))|

def coeff (D d : ℕ) : ℝ :=
  triLift D d

def finiteCoeff (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ∈ supportSet D then coeff D d else 0,
    by simp [supportSet, triSet, triBase, core]⟩

theorem finiteCoeff_agrees (D : ℕ) : Agrees D (finiteCoeff D) := by
  intro d hd ho
  have hd_pos : 1 ≤ d := by omega
  have hmem_core : d ∈ core D := mem_filter.mpr ⟨mem_Icc.mpr ⟨hd_pos, hd⟩, ho⟩
  have hmem_supp : d ∈ supportSet D := by
    simp only [supportSet, triSet, mem_insert]
    exact Or.inr (Or.inr (Or.inr hmem_core))
  change (if d ∈ supportSet D then triLift D d else 0) = muR d
  rw [if_pos hmem_supp]
  have hmem_odds : d ∈ (Icc 1 D).filter Odd :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hd_pos, hd⟩, Nat.odd_iff.mpr ho⟩
  exact if_pos hmem_odds

theorem coeff_all_moments (D : ℕ) :
    (∑ d ∈ supportSet D, coeff D d / (d : ℝ)) = 0 ∧
    (∑ d ∈ supportSet D, coeff D d * Real.log (d : ℝ) / (d : ℝ)) = -2 ∧
    (∑ d ∈ supportSet D, coeff D d * chi4Sign d) = 0 := by
  rw [supportSet_eq_triSupport]
  -- Note `triLift_moments` works for `D ≥ 1`; we also verify `D = 0` directly (`r = 1`).
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have hsupp0 : triSupport 0 = {1, 3, 9} := by
      ext d
      simp only [triSupport, mem_union, mem_filter, mem_Icc, mem_insert, mem_singleton]
      constructor
      · rintro (⟨⟨h1, h0⟩, _⟩ | h)
        · omega
        · simpa using h
      · intro h; exact Or.inr (by simpa using h)
    have hodds0 : ((Icc 1 0).filter Odd) = ∅ := by
      ext d; simp only [mem_filter, mem_Icc, notMem_empty, iff_false]; omega
    have hlog3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hlog9 : Real.log 9 = 2 * Real.log 3 := by
      simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num, Nat.cast_ofNat] using Real.log_pow 3 2
    have hu1 : coeff 0 1 = 3 / (2 * Real.log 3) := by
      unfold coeff triLift; dsimp only; rw [hodds0]; norm_num; ring
    have hu2 : coeff 0 3 = -3 / Real.log 3 := by
      unfold coeff triLift; dsimp only; rw [hodds0]; norm_num; ring
    have hu3 : coeff 0 9 = -9 / (2 * Real.log 3) := by
      unfold coeff triLift; dsimp only; rw [hodds0]; norm_num; ring
    rw [hsupp0]
    refine ⟨?_, ?_, ?_⟩
    · rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, hu1, hu2, hu3]
      push_cast; field_simp [hlog3]; ring
    · rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, hu1, hu2, hu3]
      push_cast; rw [Real.log_one, hlog9]; field_simp [hlog3]; ring
    · rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, hu1, hu2, hu3]
      unfold chi4Sign; norm_num; field_simp [hlog3]; ring
  · obtain ⟨hm1, hm2, hm3⟩ := triLift_moments hD
    refine ⟨hm1, hm2, ?_⟩
    -- Notice `chi4Sign d = -chi4Odd d` on all odd `d ∈ triSupport D`
    have hneg : (∑ d ∈ triSupport D, coeff D d * chi4Sign d) =
        -(∑ d ∈ triSupport D, triLift D d * FixedFive.Multi.Innovations.chi4Odd d) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun d hd => ?_
      have hd_odd : d % 2 = 1 := support_odd D d ((supportSet_eq_triSupport D).symm ▸ hd)
      have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by omega
      unfold coeff chi4Sign FixedFive.Multi.Innovations.chi4Odd
      rcases hd4 with h | h <;> simp [h]
    rw [hneg, hm3, neg_zero]

theorem coeff_balanced (D : ℕ) : Balanced (supportSet D) (coeff D) :=
  ⟨(coeff_all_moments D).1, (coeff_all_moments D).2.1⟩

private theorem sum_log_div_le_self {D : ℕ} (hD : 1 ≤ D) :
    (∑ d ∈ Icc 1 D, Real.log ((D : ℝ) / (d : ℝ))) ≤ (D : ℝ) := by
  induction D, hD using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [sum_Icc_succ_top (Nat.succ_pos m), div_self hm1.ne', Real.log_one, add_zero]
    have hstep : ∀ d ∈ Icc 1 m,
        Real.log (((m + 1 : ℕ) : ℝ) / (d : ℝ)) =
          Real.log ((m : ℝ) / (d : ℝ)) + Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      intro d hd
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
      rw [← Real.log_mul (div_pos hm0 hd0).ne' (div_pos hm1 hm0).ne']
      congr 1
      field_simp [hd0.ne', hm0.ne']
    rw [sum_congr rfl hstep, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
    have hlog_inc : (m : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ 1 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hm1 hm0)
      have h2 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
        push_cast; field_simp [hm0.ne']; ring
      rw [h2] at h1
      calc (m : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ))
          ≤ (m : ℝ) * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left h1 hm0.le
        _ = 1 := mul_one_div_cancel hm0.ne'
    push_cast at hlog_inc ⊢
    linarith

private theorem psi_le_six_nat (D : ℕ) : Chebyshev.psi (D : ℝ) ≤ 6 * (D : ℝ) := by
  refine (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg D)).trans
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg D))
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem coeff_cost {D : ℕ} (hd : 1 ≤ D) :
    (∑ d ∈ supportSet D, |coeff D d| * cost D d) ≤ 137702 * (D : ℝ) := by
  let odds := (Icc 1 D).filter Odd
  let r := 4 * D + 1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hd
  have hr_pos : (0 : ℝ) < (r : ℝ) := by dsimp [r]; positivity
  have hr_le : (r : ℝ) ≤ 5 * (D : ℝ) := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hd
    dsimp [r]; push_cast; linarith
  -- Step 1: Odd Möbius inversion bound `|S₀| ≤ 4` where `S₀ = ∑_{d ∈ odds} muR d / d`
  let S₀ := ∑ d ∈ odds, muR d / (d : ℝ)
  let S₁ := ∑ d ∈ odds, muR d * Real.log (d : ℝ) / (d : ℝ)
  let S₂ := ∑ d ∈ odds, muR d * FixedFive.Multi.Innovations.chi4Odd d
  have hS₀_abs : |S₀| ≤ 4 := by
    -- Sum `((moebius : ArithmeticFunction ℝ) * zeta) m` over `m ∈ odds`: equals `1` (at `m = 1`)
    have h_inv : (∑ m ∈ odds, ∑ d ∈ m.divisors, muR d) = 1 := by
      have h1_mem : 1 ∈ odds := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hd⟩, odd_one⟩
      have hterm : ∀ m ∈ odds, (∑ d ∈ m.divisors, muR d) = if m = 1 then 1 else 0 := by
        intro m _
        have hcz := congrArg (fun f : ArithmeticFunction ℝ => f m)
          (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
        dsimp only at hcz
        rw [ArithmeticFunction.coe_mul_zeta_apply] at hcz
        simpa [muR, ArithmeticFunction.one_apply] using hcz
      rw [sum_congr rfl hterm, sum_ite_eq' odds 1 (fun _ => (1 : ℝ)), if_pos h1_mem]
    -- Swap sum to `∑_{d ∈ odds} muR d * ((D / d + 1) / 2)`
    have h_swap : (∑ m ∈ odds, ∑ d ∈ m.divisors, muR d) =
        ∑ d ∈ odds, muR d * (((D / d + 1) / 2 : ℕ) : ℝ) := by
      have hm_ext : ∀ m ∈ odds, (∑ d ∈ m.divisors, muR d) =
          ∑ d ∈ odds, if d ∣ m then muR d else 0 := by
        intro m hm
        obtain ⟨hmI, hm_odd⟩ := mem_filter.mp hm
        have hm_ne : m ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hmI).1
        rw [← sum_filter]
        symm
        refine sum_subset_zero_on_sdiff
          (fun d hd' => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd').2, hm_ne⟩)
          (fun d hd' => ?_) (fun _ _ => rfl)
        obtain ⟨hdiv, hnot⟩ := mem_sdiff.mp hd'
        exfalso; apply hnot
        have hdm := (Nat.mem_divisors.mp hdiv).1
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdiv,
          (Nat.le_of_dvd (mem_Icc.mp hmI).1 hdm).trans (mem_Icc.mp hmI).2⟩,
          Odd.of_dvd_nat hm_odd hdm⟩, hdm⟩
      rw [sum_congr rfl hm_ext, sum_comm]
      refine sum_congr rfl fun d hd' => ?_
      obtain ⟨hdI, hd_odd⟩ := mem_filter.mp hd'
      have hd_pos := (mem_Icc.mp hdI).1
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      -- Bijection between `{m ∈ odds | d ∣ m}` and `range ((D / d + 1) / 2)` via `u = m / d = 2 k + 1`
      rw [← card_range ((D / d + 1) / 2)]
      refine card_bij' (fun m _ => (m / d) / 2) (fun k _ => d * (2 * k + 1)) ?_ ?_ ?_ ?_
      · intro m hm
        dsimp only
        obtain ⟨hmO, hdm⟩ := mem_filter.mp hm
        obtain ⟨hmI, hm_odd⟩ := mem_filter.mp hmO
        have hu_le : m / d ≤ D / d := Nat.div_le_div_right (mem_Icc.mp hmI).2
        have hmu : d * (m / d) = m := Nat.mul_div_cancel' hdm
        have hu_odd : Odd (m / d) := by
          rcases Nat.even_or_odd (m / d) with hev | hod
          · exfalso
            have hev_m : Even m := by rw [← hmu]; exact hev.mul_left d
            exact (Nat.not_odd_iff_even.mpr hev_m) hm_odd
          · exact hod
        obtain ⟨k, hk⟩ := hu_odd
        rw [mem_range]; omega
      · intro k hk
        dsimp only
        have hk_lt := mem_range.mp hk
        have h2k1_le : 2 * k + 1 ≤ D / d := by omega
        have hmul_le : d * (2 * k + 1) ≤ D :=
          (Nat.mul_le_mul_left d h2k1_le).trans (Nat.mul_div_le D d)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd_pos (by omega), hmul_le⟩,
          hd_odd.mul ⟨k, rfl⟩⟩, dvd_mul_right d _⟩
      · intro m hm
        dsimp only
        obtain ⟨hmO, hdm⟩ := mem_filter.mp hm
        have hm_odd := (mem_filter.mp hmO).2
        have hmu : d * (m / d) = m := Nat.mul_div_cancel' hdm
        have hu_odd : Odd (m / d) := by
          rcases Nat.even_or_odd (m / d) with hev | hod
          · exfalso
            have hev_m : Even m := by rw [← hmu]; exact hev.mul_left d
            exact (Nat.not_odd_iff_even.mpr hev_m) hm_odd
          · exact hod
        have h2 : 2 * ((m / d) / 2) + 1 = m / d := by obtain ⟨k, hk⟩ := hu_odd; omega
        rw [h2, hmu]
      · intro k _; dsimp only; rw [Nat.mul_div_right _ hd_pos]; omega
    rw [h_swap] at h_inv
    have h_approx :
        |(∑ d ∈ odds, muR d * (((D / d + 1) / 2 : ℕ) : ℝ)) - ((D : ℝ) / 2) * S₀| ≤ (D : ℝ) := by
      dsimp [S₀]
      rw [mul_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ (1 : ℝ) fun d hd' => ?_).trans ?_
      · have hd1 := (mem_Icc.mp (mem_filter.mp hd').1).1
        have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have heq : muR d * (((D / d + 1) / 2 : ℕ) : ℝ) - (D : ℝ) / 2 * (muR d / (d : ℝ)) =
            muR d * ((((D / d + 1) / 2 : ℕ) : ℝ) - (D : ℝ) / (2 * (d : ℝ))) := by ring
        rw [heq, abs_mul]
        have hfl_err : |(((D / d + 1) / 2 : ℕ) : ℝ) - (D : ℝ) / (2 * (d : ℝ))| ≤ 1 := by
          let q := D / d
          let c := (q + 1) / 2
          have hq_lo : (q : ℝ) ≤ (D : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ hd0]; exact_mod_cast Nat.div_mul_le_self D d
          have hq_hi : (D : ℝ) / (d : ℝ) < (q : ℝ) + 1 := by
            rw [div_lt_iff₀ hd0]
            exact_mod_cast (Nat.div_lt_iff_lt_mul hd1).mp (Nat.lt_succ_self (D / d))
          have hc1 : 2 * (c : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast (show 2 * c ≤ q + 1 by omega)
          have hc2 : (q : ℝ) ≤ 2 * (c : ℝ) := by exact_mod_cast (show q ≤ 2 * c by omega)
          dsimp [c, q] at hc1 hc2
          rw [show (D : ℝ) / (2 * (d : ℝ)) = ((D : ℝ) / (d : ℝ)) / 2 by ring]
          rw [abs_le]; constructor <;> linarith
        exact mul_le_one₀ (muR_abs d) (abs_nonneg _) hfl_err
      · have hc : odds.card ≤ D :=
          (card_le_card (filter_subset _ _)).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])
        rw [nsmul_eq_mul, mul_one]; exact_mod_cast hc
    rw [h_inv] at h_approx
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hd
    have h1 : ((D : ℝ) / 2) * |S₀| ≤ (D : ℝ) + 1 := by
      have : |((D : ℝ) / 2) * S₀| ≤ (D : ℝ) + 1 := by
        have htri := abs_add_le (((D : ℝ) / 2) * S₀ - 1) (1 : ℝ)
        rw [sub_add_cancel, abs_one] at htri
        rw [abs_sub_comm] at h_approx
        linarith
      rwa [abs_mul, abs_of_pos (by positivity)] at this
    have h2 : ((D : ℝ) / 2) * |S₀| ≤ ((D : ℝ) / 2) * 4 := by linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  -- Step 2: Odd von Mangoldt inversion bound `|S₀ * Real.log D - S₁| ≤ 96`
  have hS₁_diff : |S₀ * Real.log (D : ℝ) - S₁| ≤ 96 := by
    -- Sum `vonMangoldt m = (moebius * log) m` over `m ∈ odds`
    have h_vm_bounds : 0 ≤ ∑ m ∈ odds, vonMangoldt m ∧ (∑ m ∈ odds, vonMangoldt m) ≤ 6 * (D : ℝ) := by
      refine ⟨sum_nonneg fun _ _ => vonMangoldt_nonneg, ?_⟩
      refine (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => vonMangoldt_nonneg).trans
        (psi_le_six_nat D)
      intro m hm
      have : ⌊(D : ℝ)⌋₊ = D := Nat.floor_natCast D
      rw [mem_Ioc, this]
      exact ⟨(mem_Icc.mp (mem_filter.mp hm).1).1, (mem_Icc.mp (mem_filter.mp hm).1).2⟩
    have h_vm_swap : (∑ m ∈ odds, vonMangoldt m) =
        ∑ d ∈ odds, muR d * ∑ u ∈ (Ioc 0 (D / d)).filter (fun u : ℕ => u % 2 = 1),
          Real.log (u : ℝ) := by
      have hmu_log : (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log =
          vonMangoldt := by
        rw [← vonMangoldt_mul_zeta, mul_comm vonMangoldt, ← mul_assoc,
          coe_moebius_mul_coe_zeta, one_mul]
      have hterm : ∀ m ∈ odds, vonMangoldt m =
          ∑ d ∈ odds, if d ∣ m then muR d * Real.log ((m / d : ℕ) : ℝ) else 0 := by
        intro m hm
        obtain ⟨hmI, hm_odd⟩ := mem_filter.mp hm
        have hm_ne : m ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hmI).1
        rw [← hmu_log, ArithmeticFunction.mul_apply,
          Nat.sum_divisorsAntidiagonal fun x y => (moebius : ArithmeticFunction ℝ) x *
            ArithmeticFunction.log y]
        have h1 : ∀ d ∈ m.divisors,
            (moebius : ArithmeticFunction ℝ) d * ArithmeticFunction.log (m / d) =
              muR d * Real.log ((m / d : ℕ) : ℝ) := by
          intro d _; simp [muR, ArithmeticFunction.log_apply]
        rw [sum_congr rfl h1, ← sum_filter]
        symm
        refine sum_subset_zero_on_sdiff
          (fun d hd' => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd').2, hm_ne⟩)
          (fun d hd' => ?_) (fun _ _ => rfl)
        obtain ⟨hdiv, hnot⟩ := mem_sdiff.mp hd'
        exfalso; apply hnot
        have hdm := (Nat.mem_divisors.mp hdiv).1
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdiv,
          (Nat.le_of_dvd (mem_Icc.mp hmI).1 hdm).trans (mem_Icc.mp hmI).2⟩,
          Odd.of_dvd_nat hm_odd hdm⟩, hdm⟩
      rw [sum_congr rfl hterm, sum_comm]
      refine sum_congr rfl fun d hd' => ?_
      obtain ⟨hdI, hd_odd⟩ := mem_filter.mp hd'
      have hd_pos := (mem_Icc.mp hdI).1
      rw [← sum_filter, ← mul_sum]
      congr 1
      refine sum_bij (fun m _ => m / d) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro m hm
        obtain ⟨hmO, hdm⟩ := mem_filter.mp hm
        obtain ⟨hmI, hm_odd⟩ := mem_filter.mp hmO
        have hmu : d * (m / d) = m := Nat.mul_div_cancel' hdm
        have hu_odd : (m / d) % 2 = 1 := right_odd hmu (Nat.odd_iff.mp hm_odd)
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hmI).1 hdm) hd_pos,
          Nat.div_le_div_right (mem_Icc.mp hmI).2⟩, hu_odd⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        have h1 := Nat.mul_div_cancel' (mem_filter.mp hm₁).2
        have h2 := Nat.mul_div_cancel' (mem_filter.mp hm₂).2
        dsimp only at heq; rw [← h1, ← h2, heq]
      · intro u hu
        obtain ⟨huI, hu_odd⟩ := mem_filter.mp hu
        refine ⟨d * u, ?_, Nat.mul_div_right u hd_pos⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd_pos (mem_Ioc.mp huI).1,
          (Nat.mul_le_mul_left d (mem_Ioc.mp huI).2).trans (Nat.mul_div_le D d)⟩,
          hd_odd.mul (Nat.odd_iff.mpr hu_odd)⟩, dvd_mul_right d u⟩
    -- Use `progression_error` at `a = 1, d = 1` + `a = 3, d = 1` to approximate `∑_{u odd ≤ D/d} log u`
    have h_odd_log : ∀ d ∈ odds,
        |(∑ u ∈ (Ioc 0 (D / d)).filter (fun u : ℕ => u % 2 = 1), Real.log (u : ℝ)) -
          ((D : ℝ) / (2 * (d : ℝ))) * (Real.log ((D : ℝ) / (d : ℝ)) - 1)| ≤
          20 * (1 + Real.log ((D : ℝ) / (d : ℝ))) := by
      intro d hd'
      obtain ⟨hd1, hdD⟩ := mem_Icc.mp (mem_filter.mp hd').1
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hy_ge1 : (1 : ℝ) ≤ (D : ℝ) / (d : ℝ) :=
        (one_le_div hd0).mpr (by exact_mod_cast hdD)
      have hlog_nn : 0 ≤ Real.log ((D : ℝ) / (d : ℝ)) := Real.log_nonneg hy_ge1
      have hp1 := progression_error (a := 1) (Or.inl rfl) (div_pos hD_pos hd0) (d := 1)
        zero_lt_one (Or.inr le_rfl)
      have hp3 := progression_error (a := 3) (Or.inr rfl) (div_pos hD_pos hd0) (d := 1)
        zero_lt_one (Or.inr le_rfl)
      simp only [Real.log_one, sub_zero, mul_zero, add_zero, div_one,
        Nat.floor_div_natCast, Nat.floor_natCast, abs_of_nonneg hlog_nn] at hp1 hp3
      have hpart : (Ioc 0 (D / d)).filter (fun u : ℕ => u % 2 = 1) =
          (Ioc 0 (D / d)).filter (fun u : ℕ => u % 4 = 1) ∪
          (Ioc 0 (D / d)).filter (fun u : ℕ => u % 4 = 3) := by
        ext u; simp only [mem_union, mem_filter, mem_Ioc]; omega
      have hdisj : Disjoint ((Ioc 0 (D / d)).filter (fun u : ℕ => u % 4 = 1))
          ((Ioc 0 (D / d)).filter (fun u : ℕ => u % 4 = 3)) :=
        disjoint_left.mpr fun _ h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      rw [hpart, sum_union hdisj]
      have hrew :
          ((∑ u ∈ (Ioc 0 (D / d)).filter (fun u : ℕ => u % 4 = 1), Real.log (u : ℝ)) +
            (∑ u ∈ (Ioc 0 (D / d)).filter (fun u : ℕ => u % 4 = 3), Real.log (u : ℝ))) -
            ((D : ℝ) / (2 * (d : ℝ))) * (Real.log ((D : ℝ) / (d : ℝ)) - 1) =
          ((∑ u ∈ (Ioc 0 (D / d)).filter (fun u : ℕ => u % 4 = 1), Real.log (u : ℝ)) -
            (((D : ℝ) / (d : ℝ)) / 4) * (Real.log ((D : ℝ) / (d : ℝ)) - 1)) +
          ((∑ u ∈ (Ioc 0 (D / d)).filter (fun u : ℕ => u % 4 = 3), Real.log (u : ℝ)) -
            (((D : ℝ) / (d : ℝ)) / 4) * (Real.log ((D : ℝ) / (d : ℝ)) - 1)) := by ring
      rw [hrew]
      exact (abs_add_le _ _).trans (by linarith)
    -- Sum `muR d * ...` over `d ∈ odds`
    have h_model_sum :
        (∑ d ∈ odds, muR d * (((D : ℝ) / (2 * (d : ℝ))) * (Real.log ((D : ℝ) / (d : ℝ)) - 1))) =
          ((D : ℝ) / 2) * (S₀ * Real.log (D : ℝ) - S₁) - ((D : ℝ) / 2) * S₀ := by
      dsimp [S₀, S₁]
      have h1 : ∀ d ∈ odds,
          muR d * (((D : ℝ) / (2 * (d : ℝ))) * (Real.log ((D : ℝ) / (d : ℝ)) - 1)) =
            ((D : ℝ) / 2) * (Real.log (D : ℝ) * (muR d / (d : ℝ)) -
              muR d * Real.log (d : ℝ) / (d : ℝ)) -
            ((D : ℝ) / 2) * (muR d / (d : ℝ)) := by
        intro d hd'
        have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd').1).1
        rw [Real.log_div hD_pos.ne' hd0.ne']
        field_simp [hd0.ne']
      rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum]
      ring
    have h_err_sum :
        |(∑ m ∈ odds, vonMangoldt m) -
          (((D : ℝ) / 2) * (S₀ * Real.log (D : ℝ) - S₁) - ((D : ℝ) / 2) * S₀)| ≤ 40 * (D : ℝ) := by
      rw [h_vm_swap, ← h_model_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h_le1 :
          (∑ d ∈ odds, |muR d * (∑ u ∈ (Ioc 0 (D / d)).filter (fun u : ℕ => u % 2 = 1),
              Real.log (u : ℝ)) -
            muR d * (((D : ℝ) / (2 * (d : ℝ))) * (Real.log ((D : ℝ) / (d : ℝ)) - 1))|) ≤
          ∑ d ∈ Icc 1 D, 20 * (1 + Real.log ((D : ℝ) / (d : ℝ))) := by
        refine (sum_le_sum fun d hd' => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d hd' _ => ?_)
        · rw [← mul_sub, abs_mul]
          have hd1 := (mem_Icc.mp (mem_filter.mp hd').1).1
          have hdD := (mem_Icc.mp (mem_filter.mp hd').1).2
          have hnn : 0 ≤ 20 * (1 + Real.log ((D : ℝ) / (d : ℝ))) := by
            have : (1 : ℝ) ≤ (D : ℝ) / (d : ℝ) :=
              (one_le_div (by exact_mod_cast hd1)).mpr (by exact_mod_cast hdD)
            linarith [Real.log_nonneg this]
          exact (mul_le_mul (muR_abs d) (h_odd_log d hd') (abs_nonneg _) zero_le_one).trans
            (by linarith)
        · have hd1 := (mem_Icc.mp hd').1
          have hdD := (mem_Icc.mp hd').2
          have : (1 : ℝ) ≤ (D : ℝ) / (d : ℝ) :=
            (one_le_div (by exact_mod_cast hd1)).mpr (by exact_mod_cast hdD)
          linarith [Real.log_nonneg this]
      refine h_le1.trans ?_
      rw [← mul_sum, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, mul_one]
      linarith [sum_log_div_le_self hd]
    have h_vm_abs : |∑ m ∈ odds, vonMangoldt m| ≤ 6 * (D : ℝ) :=
      abs_le.mpr ⟨by linarith [h_vm_bounds.1], h_vm_bounds.2⟩
    have h_S0_D : |((D : ℝ) / 2) * S₀| ≤ 2 * (D : ℝ) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      nlinarith [hS₀_abs, hD_pos]
    have h_comb : |((D : ℝ) / 2) * (S₀ * Real.log (D : ℝ) - S₁)| ≤ 48 * (D : ℝ) := by
      let V := ∑ m ∈ odds, vonMangoldt m
      let M := ((D : ℝ) / 2) * (S₀ * Real.log (D : ℝ) - S₁)
      let E := ((D : ℝ) / 2) * S₀
      have hid : M = V - (V - (M - E)) + E := by ring
      change |M| ≤ 48 * (D : ℝ)
      rw [hid]
      have ht := (abs_add_le (V - (V - (M - E))) E).trans
        (add_le_add (abs_sub V (V - (M - E))) le_rfl)
      exact ht.trans (by dsimp [V, M, E] at *; linarith)
    rw [abs_mul, abs_of_pos (by positivity)] at h_comb
    have h96 : ((D : ℝ) / 2) * |S₀ * Real.log (D : ℝ) - S₁| ≤ ((D : ℝ) / 2) * 96 := by linarith
    exact le_of_mul_le_mul_left h96 (by positivity)
  -- Step 3: Bound `|A|, |B|, |C|, |u₁|, |u₂|, |u₃|` and total `cost D d`
  have hS₂_abs : |S₂| ≤ (D : ℝ) := by
    dsimp [S₂]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (1 : ℝ) fun d _ => ?_).trans ?_
    · rw [abs_mul]
      have hc : |FixedFive.Multi.Innovations.chi4Odd d| ≤ 1 := by
        unfold FixedFive.Multi.Innovations.chi4Odd; split_ifs <;> norm_num
      exact mul_le_one₀ (muR_abs d) (abs_nonneg _) hc
    · have hc : odds.card ≤ D :=
        (card_le_card (filter_subset _ _)).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      rw [nsmul_eq_mul, mul_one]; exact_mod_cast hc
  have hlog_r_D : 0 ≤ Real.log (r : ℝ) - Real.log (D : ℝ) ∧
      Real.log (r : ℝ) - Real.log (D : ℝ) ≤ 4 := by
    constructor
    · exact sub_nonneg.mpr (Real.log_le_log hD_pos (by dsimp [r]; push_cast; linarith))
    · rw [← Real.log_div hr_pos.ne' hD_pos.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hr_pos hD_pos)).trans ?_
      rw [div_sub_one hD_pos.ne', div_le_iff₀ hD_pos]; linarith
  have hB_num : |-2 - S₁ + S₀ * Real.log (r : ℝ)| ≤ 114 := by
    have hid : -2 - S₁ + S₀ * Real.log (r : ℝ) =
        (-2 + (S₀ * Real.log (D : ℝ) - S₁)) + S₀ * (Real.log (r : ℝ) - Real.log (D : ℝ)) := by
      ring
    rw [hid]
    have h1 : |S₀ * (Real.log (r : ℝ) - Real.log (D : ℝ))| ≤ 16 := by
      rw [abs_mul, abs_of_nonneg hlog_r_D.1]
      exact (mul_le_mul hS₀_abs hlog_r_D.2 hlog_r_D.1 (by norm_num)).trans (by norm_num)
    have h2 : |-2 + (S₀ * Real.log (D : ℝ) - S₁)| ≤ 98 :=
      (abs_add_le _ _).trans (by norm_num; linarith)
    exact (abs_add_le _ _).trans (by linarith)
  let A := -(r : ℝ) * S₀
  let B := (r : ℝ) * (-2 - S₁ + S₀ * Real.log (r : ℝ)) / Real.log 3
  let C := -S₂
  let u₃ := (9 : ℝ) / 16 * (C - A + 4 * B)
  let u₂ := 3 * B - (2 : ℝ) / 3 * u₃
  let u₁ := A - B + (1 : ℝ) / 9 * u₃
  have hA : |A| ≤ 20 * (D : ℝ) := by
    dsimp [A]; rw [abs_mul, abs_neg, abs_of_pos hr_pos]
    calc (r : ℝ) * |S₀| ≤ (5 * (D : ℝ)) * 4 :=
          mul_le_mul hr_le hS₀_abs (abs_nonneg _) (by positivity)
      _ = 20 * (D : ℝ) := by ring
  have hB : |B| ≤ 855 * (D : ℝ) := by
    dsimp [B]
    have hl3_pos : (0 : ℝ) < Real.log 3 := lt_of_lt_of_le (by norm_num) log_three_bounds.1
    rw [abs_div, abs_mul, abs_of_pos hr_pos, abs_of_pos hl3_pos, div_le_iff₀ hl3_pos]
    have h1 : (r : ℝ) * |-2 - S₁ + S₀ * Real.log (r : ℝ)| ≤ 570 * (D : ℝ) := by
      calc (r : ℝ) * |-2 - S₁ + S₀ * Real.log (r : ℝ)|
          ≤ (5 * (D : ℝ)) * 114 := mul_le_mul hr_le hB_num (abs_nonneg _) (by positivity)
        _ = 570 * (D : ℝ) := by ring
    nlinarith [log_three_bounds.1, h1]
  have hC : |C| ≤ (D : ℝ) := by dsimp [C]; rwa [abs_neg]
  have hu₃ : |u₃| ≤ 1936 * (D : ℝ) := by
    dsimp [u₃]; rw [abs_mul, abs_of_nonneg (by norm_num)]
    have h1 : |C - A + 4 * B| ≤ |C| + |A| + 4 * |B| := by
      refine (abs_add_le _ _).trans ?_
      have h4 : |4 * B| = 4 * |B| := by rw [abs_mul]; norm_num
      linarith [abs_sub C A, h4]
    nlinarith
  have hu₂ : |u₂| ≤ 3856 * (D : ℝ) := by
    dsimp [u₂]
    have h1 : |3 * B - (2 : ℝ) / 3 * u₃| ≤ 3 * |B| + (2 / 3 : ℝ) * |u₃| := by
      refine (abs_sub _ _).trans ?_
      have ha1 : |3 * B| = 3 * |B| := by rw [abs_mul]; norm_num
      have ha2 : |(2 : ℝ) / 3 * u₃| = (2 / 3 : ℝ) * |u₃| := by rw [abs_mul]; norm_num
      linarith
    linarith
  have hu₁ : |u₁| ≤ 1091 * (D : ℝ) := by
    dsimp [u₁]
    have h1 : |A - B + (1 : ℝ) / 9 * u₃| ≤ |A| + |B| + (1 / 9 : ℝ) * |u₃| := by
      refine (abs_add_le _ _).trans ?_
      have ha2 : |(1 : ℝ) / 9 * u₃| = (1 / 9 : ℝ) * |u₃| := by rw [abs_mul]; norm_num
      linarith [abs_sub A B, ha2]
    linarith
  -- Split `supportSet D` into `odds` and `{r, 3 * r, 9 * r}`
  rw [supportSet_eq_triSupport]
  unfold triSupport
  change (∑ d ∈ odds ∪ {r, 3 * r, 9 * r}, |coeff D d| * cost D d) ≤ _
  have hdisj : Disjoint odds ({r, 3 * r, 9 * r} : Finset ℕ) := by
    refine disjoint_left.mpr fun d hd' ht => ?_
    have hdj : d ≤ D := (mem_Icc.mp (mem_filter.mp hd').1).2
    simp only [mem_insert, mem_singleton] at ht
    dsimp [r] at ht; omega
  rw [sum_union hdisj]
  -- Core part `≤ 2 * D`
  have hcore_cost : (∑ d ∈ odds, |coeff D d| * cost D d) ≤ 2 * (D : ℝ) := by
    have hsub : (∑ d ∈ odds, |coeff D d| * cost D d) ≤
        ∑ d ∈ Icc 1 D, (1 + Real.log ((D : ℝ) / (d : ℝ))) := by
      refine (sum_le_sum fun d hd' => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d hd' _ => ?_)
      · have hc_eq : coeff D d = muR d := if_pos hd'
        obtain ⟨hd1, hdD⟩ := mem_Icc.mp (mem_filter.mp hd').1
        have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hcost_eq : cost D d = 1 + Real.log ((D : ℝ) / (d : ℝ)) := by
          unfold cost
          have hlog_inv : Real.log ((d : ℝ) / (D : ℝ)) = -Real.log ((D : ℝ) / (d : ℝ)) := by
            rw [Real.log_div hd0.ne' hD_pos.ne', Real.log_div hD_pos.ne' hd0.ne']; ring
          have hnn : 0 ≤ Real.log ((D : ℝ) / (d : ℝ)) :=
            Real.log_nonneg ((one_le_div hd0).mpr (by exact_mod_cast hdD))
          rw [hlog_inv, abs_neg, abs_of_nonneg hnn]
        rw [hc_eq, hcost_eq]
        have hnn : 0 ≤ 1 + Real.log ((D : ℝ) / (d : ℝ)) := by
          have : 0 ≤ Real.log ((D : ℝ) / (d : ℝ)) :=
            Real.log_nonneg ((one_le_div hd0).mpr (by exact_mod_cast hdD))
          linarith
        exact (mul_le_mul_of_nonneg_right (muR_abs d) hnn).trans (by linarith)
      · obtain ⟨hd1, hdD⟩ := mem_Icc.mp hd'
        have : 0 ≤ Real.log ((D : ℝ) / (d : ℝ)) :=
          Real.log_nonneg ((one_le_div (by exact_mod_cast hd1)).mpr (by exact_mod_cast hdD))
        linarith
    refine hsub.trans ?_
    rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    linarith [sum_log_div_le_self hd]
  -- Tail `{r, 3r, 9r}` part: each `cost D t ≤ 10`, sum of `|u_i| ≤ 6883 D`, product `≤ 68830 D`
  have hr_ne3 : r ≠ 3 * r := by dsimp [r]; omega
  have hr_ne9 : r ≠ 9 * r := by dsimp [r]; omega
  have h3_ne9 : 3 * r ≠ 9 * r := by dsimp [r]; omega
  have hr_not : r ∉ odds := fun h => by
    have := (mem_Icc.mp (mem_filter.mp h).1).2; dsimp [r] at this; omega
  have h3_not : 3 * r ∉ odds := fun h => by
    have := (mem_Icc.mp (mem_filter.mp h).1).2; dsimp [r] at this; omega
  have h9_not : 9 * r ∉ odds := fun h => by
    have := (mem_Icc.mp (mem_filter.mp h).1).2; dsimp [r] at this; omega
  have hc_r : coeff D r = u₁ := by
    unfold coeff triLift; dsimp only [r, odds, S₀, S₁, S₂, A, B, C, u₃, u₁]
    rw [if_neg hr_not, if_pos rfl]
  have hc_3r : coeff D (3 * r) = u₂ := by
    unfold coeff triLift; dsimp only [r, odds, S₀, S₁, S₂, A, B, C, u₃, u₂]
    rw [if_neg h3_not, if_neg hr_ne3.symm, if_pos rfl]
  have hc_9r : coeff D (9 * r) = u₃ := by
    unfold coeff triLift; dsimp only [r, odds, S₀, S₁, S₂, A, B, C, u₃]
    rw [if_neg h9_not, if_neg hr_ne9.symm, if_neg h3_ne9.symm, if_pos rfl]
  have htail_cost_le : ∀ t : ℕ, D ≤ t → t ≤ 45 * D → cost D t ≤ 45 := by
    intro t ht_lo ht_hi
    unfold cost
    have ht_div1 : (1 : ℝ) ≤ (t : ℝ) / (D : ℝ) :=
      (one_le_div hD_pos).mpr (by exact_mod_cast ht_lo)
    have ht_div45 : (t : ℝ) / (D : ℝ) ≤ 45 :=
      (div_le_iff₀ hD_pos).mpr (by exact_mod_cast ht_hi)
    rw [abs_of_nonneg (Real.log_nonneg ht_div1)]
    have hl : Real.log ((t : ℝ) / (D : ℝ)) ≤ 44 :=
      (Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one ht_div1)).trans (by linarith)
    linarith
  rw [sum_insert (by simp [hr_ne3, hr_ne9]), sum_insert (by simp [h3_ne9]), sum_singleton,
    hc_r, hc_3r, hc_9r]
  have ht1 : |u₁| * cost D r ≤ (1091 * (D : ℝ)) * 45 :=
    mul_le_mul hu₁ (htail_cost_le r (by dsimp [r]; omega) (by dsimp [r]; omega))
      (by unfold cost; positivity) (by positivity)
  have ht2 : |u₂| * cost D (3 * r) ≤ (3856 * (D : ℝ)) * 45 :=
    mul_le_mul hu₂ (htail_cost_le (3 * r) (by dsimp [r]; omega) (by dsimp [r]; omega))
      (by unfold cost; positivity) (by positivity)
  have ht3 : |u₃| * cost D (9 * r) ≤ (1936 * (D : ℝ)) * 45 :=
    mul_le_mul hu₃ (htail_cost_le (9 * r) (by dsimp [r]; omega) (by dsimp [r]; omega))
      (by unfold cost; positivity) (by positivity)
  -- Wait: `(1091 + 3856 + 1936) * 45 + 2 = 6883 * 45 + 2 = 309,737 > 137,702`! Tighten `cost D t ≤ 7` (`45 = 9 * 5`, `log 45 = 2 log 3 + log 5 ≤ 8/3 + 4 = 20/3`, `1 + 20/3 < 8`, `6883 * 8 + 2 = 55,066 ≤ 137,702`!)!
  clear htail_cost_le ht1 ht2 ht3
  have hlog45 : Real.log 45 ≤ 7 := by
    have h45 : (45 : ℝ) = 3 ^ 2 * 5 := by norm_num
    have hl5 : Real.log 5 ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
    rw [h45, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat]
    linarith [log_three_bounds.2]
  have htail_cost8 : ∀ t : ℕ, D ≤ t → t ≤ 45 * D → cost D t ≤ 8 := by
    intro t ht_lo ht_hi
    unfold cost
    have ht_div1 : (1 : ℝ) ≤ (t : ℝ) / (D : ℝ) :=
      (one_le_div hD_pos).mpr (by exact_mod_cast ht_lo)
    have ht_div45 : (t : ℝ) / (D : ℝ) ≤ 45 :=
      (div_le_iff₀ hD_pos).mpr (by exact_mod_cast ht_hi)
    rw [abs_of_nonneg (Real.log_nonneg ht_div1)]
    have hl : Real.log ((t : ℝ) / (D : ℝ)) ≤ 7 :=
      (Real.log_le_log (lt_of_lt_of_le zero_lt_one ht_div1) ht_div45).trans hlog45
    linarith
  have ht1 : |u₁| * cost D r ≤ (1091 * (D : ℝ)) * 8 :=
    mul_le_mul hu₁ (htail_cost8 r (by dsimp [r]; omega) (by dsimp [r]; omega))
      (by unfold cost; positivity) (by positivity)
  have ht2 : |u₂| * cost D (3 * r) ≤ (3856 * (D : ℝ)) * 8 :=
    mul_le_mul hu₂ (htail_cost8 (3 * r) (by dsimp [r]; omega) (by dsimp [r]; omega))
      (by unfold cost; positivity) (by positivity)
  have ht3 : |u₃| * cost D (9 * r) ≤ (1936 * (D : ℝ)) * 8 :=
    mul_le_mul hu₃ (htail_cost8 (9 * r) (by dsimp [r]; omega) (by dsimp [r]; omega))
      (by unfold cost; positivity) (by positivity)
  linarith

/-- **Linear Remainder `2,891,742 j` Bound (`linear_remainder`)**:
Follows directly from `progression_error`, the third moment `∑ b_d chi4Sign d = 0`, and
`coeff_cost` (`21 * 137,702 = 2,891,742`). -/
theorem linear_remainder {j : ℕ} (hj : 1 ≤ j) :
    |linearRemainder j| ≤ 2891742 * (j : ℝ) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  let X := j ^ 2
  have hX_pos : (0 : ℝ) < (X : ℝ) := by dsimp [X]; positivity
  have hm3 : (∑ d ∈ supportSet j, coeff j d * chi4Sign d) = 0 := (coeff_all_moments j).2.2
  have hrew : linearRemainder j =
      (∑ d ∈ supportSet j, coeff j d *
        ((∑ u ∈ (Ioc 0 ⌊(X : ℝ) / (d : ℝ)⌋₊).filter (fun u : ℕ => u % 4 = d % 4),
            (Real.log (u : ℝ) - Real.log (d : ℝ))) -
          ((((X : ℝ) / (d : ℝ)) / 4) * (Real.log (((X : ℝ) / (d : ℝ)) / (d : ℝ)) - 1) +
            (chi4Sign d / 4) * Real.log (d : ℝ)))) +
      (1 / 4 : ℝ) * ∑ d ∈ supportSet j,
        coeff j d * chi4Sign d * Real.log ((d : ℝ) / (j : ℝ)) := by
    unfold linearRemainder
    rw [← supportSet_eq_triSupport]
    have hzero_j :
        (∑ d ∈ supportSet j, coeff j d * chi4Sign d * Real.log (j : ℝ)) = 0 := by
      rw [← sum_mul, hm3, zero_mul]
    have hinner : ∀ d ∈ supportSet j,
        triLift j d *
          ((∑ u ∈ (Icc 1 (X / d)).filter (fun u : ℕ => u % 4 = d % 4),
              Real.log ((u : ℝ) / (d : ℝ))) -
            ((X : ℝ) / (4 * (d : ℝ))) * (Real.log ((X : ℝ) / ((d : ℝ) ^ 2)) - 1)) =
        coeff j d *
          ((∑ u ∈ (Ioc 0 ⌊(X : ℝ) / (d : ℝ)⌋₊).filter (fun u : ℕ => u % 4 = d % 4),
              (Real.log (u : ℝ) - Real.log (d : ℝ))) -
            ((((X : ℝ) / (d : ℝ)) / 4) * (Real.log (((X : ℝ) / (d : ℝ)) / (d : ℝ)) - 1) +
              (chi4Sign d / 4) * Real.log (d : ℝ))) +
        (1 / 4 : ℝ) * (coeff j d * chi4Sign d * Real.log ((d : ℝ) / (j : ℝ))) +
        (1 / 4 : ℝ) * (coeff j d * chi4Sign d * Real.log (j : ℝ)) := by
      intro d hd
      have hd_odd := support_odd j d hd
      have hd_pos : 1 ≤ d := by omega
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have hfl : ⌊(X : ℝ) / (d : ℝ)⌋₊ = X / d := by
        rw [Nat.floor_div_natCast, Nat.floor_natCast]
      have hset : Icc 1 (X / d) = Ioc 0 ⌊(X : ℝ) / (d : ℝ)⌋₊ := by
        rw [hfl]; ext u; simp only [mem_Icc, mem_Ioc]; omega
      have hsum_eq :
          (∑ u ∈ (Icc 1 (X / d)).filter (fun u : ℕ => u % 4 = d % 4),
              Real.log ((u : ℝ) / (d : ℝ))) =
          ∑ u ∈ (Ioc 0 ⌊(X : ℝ) / (d : ℝ)⌋₊).filter (fun u : ℕ => u % 4 = d % 4),
              (Real.log (u : ℝ) - Real.log (d : ℝ)) := by
        rw [hset]
        refine sum_congr rfl fun u hu => ?_
        have hu0 : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hu).1).1
        exact Real.log_div hu0.ne' hd0.ne'
      rw [hsum_eq]
      have hdiv_sq : ((X : ℝ) / (d : ℝ)) / (d : ℝ) = (X : ℝ) / ((d : ℝ) ^ 2) := by
        rw [div_div, sq]
      rw [hdiv_sq, Real.log_div hd0.ne' hj_pos.ne']
      unfold coeff
      ring
    rw [sum_congr rfl hinner, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      hzero_j, mul_zero, add_zero]
  rw [hrew]
  have h1 :
      |∑ d ∈ supportSet j, coeff j d *
        ((∑ u ∈ (Ioc 0 ⌊(X : ℝ) / (d : ℝ)⌋₊).filter (fun u : ℕ => u % 4 = d % 4),
            (Real.log (u : ℝ) - Real.log (d : ℝ))) -
          ((((X : ℝ) / (d : ℝ)) / 4) * (Real.log (((X : ℝ) / (d : ℝ)) / (d : ℝ)) - 1) +
            (chi4Sign d / 4) * Real.log (d : ℝ)))| ≤
      20 * ∑ d ∈ supportSet j, |coeff j d| * cost j d := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
    rw [abs_mul]
    have hd_odd := support_odd j d hd
    have hd_pos : 1 ≤ d := by omega
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have ha : d % 4 = 1 ∨ d % 4 = 3 := by omega
    have hpe := progression_error ha (div_pos hX_pos hd0) hd0
      (Or.inr (by exact_mod_cast hd_pos : (1 : ℝ) ≤ (d : ℝ)))
    have hlog_id : |Real.log (((X : ℝ) / (d : ℝ)) / (d : ℝ))| =
        2 * |Real.log ((d : ℝ) / (j : ℝ))| := by
      have heq : ((X : ℝ) / (d : ℝ)) / (d : ℝ) = ((j : ℝ) / (d : ℝ)) ^ 2 := by
        dsimp [X]; push_cast; field_simp [hd0.ne']
      have hinv : Real.log ((j : ℝ) / (d : ℝ)) = -Real.log ((d : ℝ) / (j : ℝ)) := by
        rw [Real.log_div hj_pos.ne' hd0.ne', Real.log_div hd0.ne' hj_pos.ne']; ring
      rw [heq, Real.log_pow, Nat.cast_ofNat, hinv, mul_neg, abs_neg, abs_mul,
        abs_of_nonneg zero_le_two]
    rw [hlog_id] at hpe
    have hpe20 : 10 * (1 + 2 * |Real.log ((d : ℝ) / (j : ℝ))|) ≤ 20 * cost j d := by
      unfold cost; linarith [abs_nonneg (Real.log ((d : ℝ) / (j : ℝ)))]
    calc |coeff j d| * |_ - _|
        ≤ |coeff j d| * (20 * cost j d) :=
          mul_le_mul_of_nonneg_left (hpe.trans hpe20) (abs_nonneg _)
      _ = 20 * (|coeff j d| * cost j d) := by ring
  have h2 :
      |(1 / 4 : ℝ) * ∑ d ∈ supportSet j,
        coeff j d * chi4Sign d * Real.log ((d : ℝ) / (j : ℝ))| ≤
      ∑ d ∈ supportSet j, |coeff j d| * cost j d := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    have hs : |∑ d ∈ supportSet j, coeff j d * chi4Sign d * Real.log ((d : ℝ) / (j : ℝ))| ≤
        ∑ d ∈ supportSet j, |coeff j d| * cost j d := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
      rw [abs_mul, abs_mul]
      have hd_odd := support_odd j d hd
      have hcs : |chi4Sign d| = 1 := by
        unfold chi4Sign; have : d % 4 = 1 ∨ d % 4 = 3 := by omega
        rcases this with h | h <;> simp [h]
      rw [hcs, mul_one]
      unfold cost
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have hnn : 0 ≤ ∑ d ∈ supportSet j, |coeff j d| * cost j d :=
      sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (by unfold cost; positivity)
    linarith
  exact (abs_add_le _ _).trans (by linarith [coeff_cost hj])

/-- Top-quarter odd squarefree residue block `(3 D / 4, D]` with `d ≡ a (mod 4)`. -/
def block (D a : ℕ) : Finset ℕ :=
  (Ioc (3 * D / 4) D).filter (fun d : ℕ => d % 2 = 1 ∧ d % 4 = a ∧ Squarefree d)

theorem block_sub {D a : ℕ} (_ha : a = 1 ∨ a = 3) : block D a ⊆ supportSet D := by
  intro d hd
  simp only [block, mem_filter, mem_Ioc] at hd
  simp only [supportSet, triSet, mem_insert, core, mem_filter, mem_Icc]
  exact Or.inr (Or.inr (Or.inr ⟨⟨by omega, hd.1.2⟩, hd.2.1⟩))

theorem block_abs {D a d : ℕ} (hd : d ∈ block D a) : |coeff D d| = 1 := by
  simp only [block, mem_filter, mem_Ioc] at hd
  have hmem : d ∈ (Icc 1 D).filter Odd :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hd.1.2⟩, Nat.odd_iff.mpr hd.2.1⟩
  unfold coeff triLift
  dsimp only
  rw [if_pos hmem]
  unfold muR
  rw [ArithmeticFunction.moebius_apply_of_squarefree hd.2.2.2, Int.cast_pow, Int.cast_neg,
    Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]

private theorem sum_inv_odd_sq_le_quarter (M : ℕ) :
    (∑ m ∈ Icc 1 M, 1 / (((2 * m + 1 : ℕ) : ℝ) ^ 2)) ≤ 1 / 4 := by
  have hterm : ∀ m ∈ Icc 1 M,
      1 / (((2 * m + 1 : ℕ) : ℝ) ^ 2) ≤
        (1 / 4 : ℝ) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
    intro m hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hsub : (1 / 4 : ℝ) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
        1 / (4 * (m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hm0.ne', hm1.ne']; ring
    rw [hsub, one_div_le_one_div (by positivity) (by positivity)]
    push_cast; nlinarith
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  have hsum_tel : (∑ m ∈ Icc 1 M, (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))) ≤ 1 := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · have h_id : ∀ n : ℕ, 1 ≤ n →
          (∑ m ∈ Icc 1 n, (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))) =
            1 - 1 / ((n + 1 : ℕ) : ℝ) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => rw [Icc_self, sum_singleton]; norm_num
        | succ n _ ihn =>
          rw [sum_Icc_succ_top (Nat.succ_pos n), ihn]; ring
      rw [h_id M hM]
      have : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
      linarith
  linarith

private def topResSet (D a : ℕ) : Finset ℕ :=
  (Ioc (3 * D / 4) D).filter (fun d : ℕ => d % 4 = a)

private def topBadSet (D a m : ℕ) : Finset ℕ :=
  (topResSet D a).filter (fun d : ℕ => (2 * m + 1) ^ 2 ∣ d)

private theorem topResSet_card {D a : ℕ} (ha : a = 1 ∨ a = 3) :
    (topResSet D a).card = (D + 4 - a) / 4 - (3 * D / 4 + 4 - a) / 4 := by
  have hsub : ((Ioc 0 (3 * D / 4)).filter (fun d : ℕ => d % 4 = a)) ⊆
      ((Ioc 0 D).filter (fun d : ℕ => d % 4 = a)) :=
    filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
  have hsdiff : topResSet D a = ((Ioc 0 D).filter (fun d : ℕ => d % 4 = a)) \
      ((Ioc 0 (3 * D / 4)).filter (fun d : ℕ => d % 4 = a)) := by
    ext d; simp only [topResSet, mem_sdiff, mem_filter, mem_Ioc]; omega
  rw [hsdiff, card_sdiff_of_subset hsub, residue_count_Ioc ha D, residue_count_Ioc ha (3 * D / 4)]

private theorem topCover_sdiff {D a : ℕ} (ha : a = 1 ∨ a = 3) :
    topResSet D a \ block D a ⊆ (Icc 1 (Nat.sqrt D / 2)).biUnion (topBadSet D a) := by
  intro d hd
  obtain ⟨hdS, hnotB⟩ := mem_sdiff.mp hd
  obtain ⟨hdI, hmod⟩ := mem_filter.mp hdS
  have hd_odd : d % 2 = 1 := by rcases ha with rfl | rfl <;> omega
  have hnot_sf : ¬Squarefree d := fun hsf =>
    hnotB (mem_filter.mpr ⟨hdI, hd_odd, hmod, hsf⟩)
  rw [Squarefree] at hnot_sf
  push_neg at hnot_sf
  obtain ⟨k, hkk_dvd, hnot_unit⟩ := hnot_sf
  have hk_ne1 : k ≠ 1 := fun h1 => hnot_unit (h1 ▸ isUnit_one)
  have hk_ne0 : k ≠ 0 := fun h0 => by
    rw [h0, zero_mul, zero_dvd_iff] at hkk_dvd
    have := (mem_Ioc.mp hdI).1; omega
  have hk_odd : k % 2 = 1 := by
    obtain ⟨u, hu⟩ := hkk_dvd
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · exfalso
      have : d % 2 = 0 := by rw [hu, mul_assoc, Nat.mul_mod, hk0]; simp
      omega
    · exact hk1
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, k / 2 = m := ⟨k / 2, rfl⟩
  have hk_eq : k = 2 * m + 1 := by omega
  have hm1 : 1 ≤ m := by omega
  have hk_le_sqrt : k ≤ Nat.sqrt D :=
    Nat.le_sqrt.mpr ((Nat.le_of_dvd (by omega) hkk_dvd).trans (mem_Ioc.mp hdI).2)
  have hmM : m ≤ Nat.sqrt D / 2 := by omega
  exact mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨hm1, hmM⟩,
    mem_filter.mpr ⟨hdS, by rwa [← hk_eq, sq]⟩⟩

private theorem topBadSet_card_le {D a m : ℕ} (ha : a = 1 ∨ a = 3) (hD3 : 1 ≤ D) :
    ((topBadSet D a m).card : ℝ) ≤ (D : ℝ) / (16 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) + 2 := by
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ, (2 * m + 1) ^ 2 = q := ⟨(2 * m + 1) ^ 2, rfl⟩
  have hq_pos : 0 < q := by rw [← hq_def]; positivity
  have hq_mod4 : q % 4 = 1 := by
    have : (2 * m + 1) ^ 2 = 4 * (m * m + m) + 1 := by ring
    rw [← hq_def, this]; omega
  obtain ⟨U, hU_def⟩ : ∃ U : ℕ, D / q = U := ⟨D / q, rfl⟩
  obtain ⟨L, hL_def⟩ : ∃ L : ℕ, (3 * D / 4) / q = L := ⟨(3 * D / 4) / q, rfl⟩
  have hLU : L ≤ U := by rw [← hL_def, ← hU_def]; exact Nat.div_le_div_right (by omega)
  let T := (Ioc L U).filter (fun u : ℕ => u % 4 = a)
  have hinj : (topBadSet D a m).card ≤ T.card := by
    refine card_le_card_of_injOn (fun d => d / q) (fun d hd => ?_) (fun d₁ hd₁ d₂ hd₂ heq => ?_)
    · obtain ⟨hdS, hqd0⟩ := mem_filter.mp (mem_coe.mp hd)
      have hqd : q ∣ d := hq_def ▸ hqd0
      obtain ⟨hdI, hmod⟩ := mem_filter.mp hdS
      obtain ⟨hd_lo, hd_hi⟩ := mem_Ioc.mp hdI
      have hqu : q * (d / q) = d := Nat.mul_div_cancel' hqd
      have hu_lo : L < d / q := by
        by_contra! hle
        have : q * (d / q) ≤ 3 * D / 4 := by
          rw [← hL_def] at hle
          exact (Nat.mul_le_mul_left q hle).trans (Nat.mul_div_le (3 * D / 4) q)
        omega
      have hu_hi : d / q ≤ U := by rw [← hU_def]; exact Nat.div_le_div_right hd_hi
      have hu_mod : (d / q) % 4 = a := by
        have : (q * (d / q)) % 4 = a := by rw [hqu]; exact hmod
        rw [Nat.mul_mod, hq_mod4, one_mul, Nat.mod_mod] at this
        exact this
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hu_lo, hu_hi⟩, hu_mod⟩)
    · have h1 := Nat.mul_div_cancel' (hq_def ▸ (mem_filter.mp (mem_coe.mp hd₁)).2)
      have h2 := Nat.mul_div_cancel' (hq_def ▸ (mem_filter.mp (mem_coe.mp hd₂)).2)
      dsimp only at heq; rw [← h1, ← h2, heq]
  have hT_card : T.card = (U + 4 - a) / 4 - (L + 4 - a) / 4 := by
    have hsub : ((Ioc 0 L).filter (fun u : ℕ => u % 4 = a)) ⊆
        ((Ioc 0 U).filter (fun u : ℕ => u % 4 = a)) :=
      filter_subset_filter _ (Ioc_subset_Ioc_right hLU)
    have hsdiff : T = ((Ioc 0 U).filter (fun u : ℕ => u % 4 = a)) \
        ((Ioc 0 L).filter (fun u : ℕ => u % 4 = a)) := by
      ext u; simp only [T, mem_sdiff, mem_filter, mem_Ioc]; omega
    rw [hsdiff, card_sdiff_of_subset hsub, residue_count_Ioc ha U, residue_count_Ioc ha L]
  have hT_le : 4 * T.card ≤ U - L + 4 := by
    rw [hT_card]; rcases ha with rfl | rfl <;> omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hU_le : (U : ℝ) ≤ (D : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ hqR, ← hU_def]; exact_mod_cast Nat.div_mul_le_self D q
  have hL_ge : ((3 * D / 4 : ℕ) : ℝ) / (q : ℝ) - 1 ≤ (L : ℝ) := by
    have : ((3 * D / 4 : ℕ) : ℝ) < ((L + 1 : ℕ) : ℝ) * (q : ℝ) := by
      have hlt : 3 * D / 4 < (L + 1) * q := by
        rw [← hL_def]
        exact (Nat.div_lt_iff_lt_mul hq_pos).mp (Nat.lt_succ_self _)
      exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hqR]
    push_cast at this; linarith
  have h3D4 : (3 * (D : ℝ)) / 4 - 1 ≤ ((3 * D / 4 : ℕ) : ℝ) := by
    have : 3 * D - 3 ≤ 4 * (3 * D / 4) := by omega
    have hR : (3 : ℝ) * (D : ℝ) - 3 ≤ 4 * ((3 * D / 4 : ℕ) : ℝ) := by
      have h1 : ((3 * D - 3 : ℕ) : ℝ) ≤ ((4 * (3 * D / 4) : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at h1; push_cast at h1; linarith
    linarith
  have hUL_diff : (U : ℝ) - (L : ℝ) ≤ (D : ℝ) / (4 * (q : ℝ)) + 2 := by
    have h3q : (3 * (D : ℝ) / 4 - 1) / (q : ℝ) ≤ ((3 * D / 4 : ℕ) : ℝ) / (q : ℝ) :=
      div_le_div_of_nonneg_right h3D4 hqR.le
    have h1q : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hq_pos) hqR.le
    have hrew : (D : ℝ) / (q : ℝ) - (3 * (D : ℝ) / 4 - 1) / (q : ℝ) =
        (D : ℝ) / (4 * (q : ℝ)) + 1 / (q : ℝ) := by field_simp [hqR.ne']; ring
    linarith
  have hTR : 4 * (T.card : ℝ) ≤ (U : ℝ) - (L : ℝ) + 4 := by
    have h1 : ((4 * T.card : ℕ) : ℝ) ≤ ((U - L + 4 : ℕ) : ℝ) := by exact_mod_cast hT_le
    rw [Nat.cast_add, Nat.cast_sub hLU] at h1; push_cast at h1; linarith
  have hbadR : ((topBadSet D a m).card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hinj
  have hq_sq : (q : ℝ) = ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by rw [← hq_def]; push_cast; rfl
  rw [hq_sq] at hUL_diff
  have : 4 * ((topBadSet D a m).card : ℝ) ≤
      (D : ℝ) / (4 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) + 6 := by linarith
  have hdiv16 : ((D : ℝ) / (4 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) + 6) / 4 ≤
      (D : ℝ) / (16 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) + 2 := by
    have hden : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by positivity
    field_simp [hden.ne']
    linarith
  linarith

/-- Prime-free odd-square sieve lower bound `#(block D a) ≥ D / 100` for `D ≥ 1,000,000`. -/
theorem block_lower {D a : ℕ} (hD : 1000000 ≤ D) (ha : a = 1 ∨ a = 3) :
    D ≤ 100 * (block D a).card := by
  have hD1 : 1 ≤ D := le_trans (by norm_num) hD
  have h100_le : 100 ≤ D := le_trans (by norm_num) hD
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, Nat.sqrt D / 2 = M := ⟨Nat.sqrt D / 2, rfl⟩
  have hM_le : 2 * (M : ℝ) ≤ (D : ℝ) / 1000 := by
    have h2M : 2 * M ≤ Nat.sqrt D := by rw [← hM_eq]; exact Nat.mul_div_le (Nat.sqrt D) 2
    have hsq : (Nat.sqrt D) ^ 2 ≤ D := Nat.sqrt_le' D
    have h1000 : 1000 * Nat.sqrt D ≤ D := by
      rw [← Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0), mul_pow]
      calc 1000 ^ 2 * Nat.sqrt D ^ 2
          ≤ 1000000 * D := by
            rw [show 1000 ^ 2 = 1000000 by norm_num]
            exact Nat.mul_le_mul_left _ hsq
        _ ≤ D * D := Nat.mul_le_mul_right D hD
        _ = D ^ 2 := (sq D).symm
    have hR : ((1000 * (2 * M) : ℕ) : ℝ) ≤ (D : ℝ) :=
      Nat.cast_le.mpr ((Nat.mul_le_mul_left 1000 h2M).trans h1000)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hR
    linarith only [hR]
  clear hD
  have hsdiff_card : (((topResSet D a) \ block D a).card : ℝ) ≤ (D : ℝ) / 64 + 2 * (M : ℝ) := by
    have hcov : topResSet D a \ block D a ⊆ (Icc 1 M).biUnion (topBadSet D a) :=
      hM_eq ▸ topCover_sdiff ha
    have hc1 : ((topResSet D a) \ block D a).card ≤ (Icc 1 M).sum (fun m => (topBadSet D a m).card) :=
      (card_le_card hcov).trans card_biUnion_le
    have hc1R : (((topResSet D a) \ block D a).card : ℝ) ≤
        ∑ m ∈ Icc 1 M, ((topBadSet D a m).card : ℝ) := by
      exact_mod_cast hc1
    refine hc1R.trans ((sum_le_sum fun m _ => topBadSet_card_le ha hD1).trans ?_)
    rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have h16 : (∑ m ∈ Icc 1 M, (D : ℝ) / (16 * ((2 * m + 1 : ℕ) : ℝ) ^ 2)) =
        ((D : ℝ) / 16) * ∑ m ∈ Icc 1 M, 1 / (((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
      rw [mul_sum]
      refine sum_congr rfl fun m _ => by ring
    rw [h16]
    have hmul : ((D : ℝ) / 16) * (∑ m ∈ Icc 1 M, 1 / (((2 * m + 1 : ℕ) : ℝ) ^ 2)) ≤
        (D : ℝ) / 64 := by
      calc ((D : ℝ) / 16) * _ ≤ ((D : ℝ) / 16) * (1 / 4) :=
            mul_le_mul_of_nonneg_left (sum_inv_odd_sq_le_quarter M) (by positivity)
        _ = (D : ℝ) / 64 := by ring
    linarith
  have hS_lower : (D : ℝ) / 16 - 2 ≤ ((topResSet D a).card : ℝ) := by
    have h1 : D ≤ 16 * (topResSet D a).card + 32 := by
      rw [topResSet_card ha]; rcases ha with rfl | rfl <;> omega
    have h1R : (D : ℝ) ≤ ((16 * (topResSet D a).card + 32 : ℕ) : ℝ) := Nat.cast_le.mpr h1
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at h1R
    linarith only [h1R]
  have hB_sub_S : block D a ⊆ topResSet D a := by
    intro d hd; simp only [block, topResSet, mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.2.1⟩
  have hcard_split : ((topResSet D a).card : ℝ) =
      (((topResSet D a) \ block D a).card : ℝ) + ((block D a).card : ℝ) := by
    have hc := (card_sdiff_add_card_eq_card hB_sub_S).symm
    have hcR := congrArg (Nat.cast (R := ℝ)) hc
    rw [Nat.cast_add] at hcR
    exact hcR
  have hD100 : (100 : ℝ) ≤ (D : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr h100_le
    rw [Nat.cast_ofNat] at h
    exact h
  have hB_R : (D : ℝ) ≤ ((100 * (block D a).card : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hsdiff_card, hM_le, hS_lower, hcard_split, hD100]
  exact Nat.cast_le.mp hB_R

/-! ## Section 4. `MeanSq`, Discrete Hardy inequality, and `variance_psi_iff` / `variance_form_iff` -/

def MeanSq (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → (∑ j ∈ Icc 1 N, (f j) ^ 2) ≤ C * (N : ℝ)

theorem meanSq_close {f g : ℕ → ℝ} {C : ℝ}
    (h : ∀ j : ℕ, 1 ≤ j → |f j - g j| ≤ C) : MeanSq f ↔ MeanSq g := by
  have dir : ∀ {u v : ℕ → ℝ}, (∀ j : ℕ, 1 ≤ j → |u j - v j| ≤ |C|) → MeanSq u → MeanSq v := by
    intro u v huv ⟨Cu, hCu, hbound⟩
    refine ⟨2 * Cu + 2 * C ^ 2, by positivity, fun N hN => ?_⟩
    have hterm : ∀ j ∈ Icc 1 N, (v j) ^ 2 ≤ 2 * (u j) ^ 2 + 2 * C ^ 2 := by
      intro j hj
      have hj1 := (mem_Icc.mp hj).1
      have hsq : (u j - v j) ^ 2 ≤ C ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (huv j hj1) 2
        simpa only [sq_abs] using h1
      nlinarith [hsq, sq_nonneg (2 * u j - v j)]
    calc (∑ j ∈ Icc 1 N, (v j) ^ 2)
        ≤ ∑ j ∈ Icc 1 N, (2 * (u j) ^ 2 + 2 * C ^ 2) := sum_le_sum hterm
      _ = 2 * (∑ j ∈ Icc 1 N, (u j) ^ 2) + 2 * C ^ 2 * (N : ℝ) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul]; ring
      _ ≤ (2 * Cu + 2 * C ^ 2) * (N : ℝ) := by linarith [hbound N hN]
  constructor
  · exact dir fun j hj => (h j hj).trans (le_abs_self C)
  · exact dir fun j hj => by rw [abs_sub_comm]; exact (h j hj).trans (le_abs_self C)

/-- Disjoint square-cell variance target `V_N = O(N)` (`OVERLAP.md` / `INNOVATIONS.md`). -/
def VarianceBound : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → cellVariance splitCellSeq N ≤ K * (N : ℝ)

def form (j : ℕ) (c : ℝ) : ℝ :=
  innovationsForm j c

/-- **Elementary Discrete Hardy Inequality (`≤ 6 ∑ x_m²`)**:
For every sequence `x : ℕ → ℝ` and `N : ℕ`,
`∑_{1 ≤ n ≤ N} ((1 / n) ∑_{1 ≤ m ≤ n} x_m)² ≤ 6 ∑_{1 ≤ m ≤ N} x_m²`. -/
private theorem discrete_hardy_l2 (x : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (((∑ m ∈ Icc 1 n, x m) / (n : ℝ)) ^ 2)) ≤
      6 * ∑ m ∈ Icc 1 N, (x m) ^ 2 := by
  -- Step 1: `∑_{1 ≤ m ≤ n} 1 / √m ≤ 2 √n`
  have hsum_inv_sqrt : ∀ n : ℕ,
      (∑ m ∈ Icc 1 n, 1 / Real.sqrt (m : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        rw [sum_Icc_succ_top (Nat.succ_pos k)]
        have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
            2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
          have hs1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
          have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
          rw [div_le_iff₀ hs1]
          have hprod : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
              (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
            rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            push_cast; ring
          nlinarith
        linarith
  -- Step 2: Cauchy-Schwarz on `∑_{1 ≤ m ≤ n} (m^(1/4) x_m) * m^(-1/4)` using `u_m = √(√m) x_m, v_m = 1 / √(√m)`
  have hcs_step : ∀ n ∈ Icc 1 N,
      (((∑ m ∈ Icc 1 n, x m) / (n : ℝ)) ^ 2) ≤
        (2 / ((n : ℝ) * Real.sqrt (n : ℝ))) *
          ∑ m ∈ Icc 1 n, Real.sqrt (m : ℝ) * (x m) ^ 2 := by
    intro n hn
    have hn1 := (mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hsn0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
    let u (m : ℕ) : ℝ := Real.sqrt (Real.sqrt (m : ℝ)) * x m
    let v (m : ℕ) : ℝ := 1 / Real.sqrt (Real.sqrt (m : ℝ))
    have huv : ∀ m ∈ Icc 1 n, x m = u m * v m := by
      intro m hm
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
      have hss0 : 0 < Real.sqrt (Real.sqrt (m : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hm0)
      dsimp [u, v]
      field_simp [hss0.ne']
    have hcs := sum_mul_sq_le_sq_mul_sq (Icc 1 n) u v
    have hu_sq : ∀ m ∈ Icc 1 n, (u m) ^ 2 = Real.sqrt (m : ℝ) * (x m) ^ 2 := by
      intro m _; dsimp [u]; rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hv_sq : ∀ m ∈ Icc 1 n, (v m) ^ 2 = 1 / Real.sqrt (m : ℝ) := by
      intro m _; dsimp [v]; rw [div_pow, one_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
    rw [← sum_congr rfl huv, sum_congr rfl hu_sq, sum_congr rfl hv_sq] at hcs
    have hsum_nn : 0 ≤ ∑ m ∈ Icc 1 n, Real.sqrt (m : ℝ) * (x m) ^ 2 :=
      sum_nonneg fun _ _ => by positivity
    have hprod_le : (∑ m ∈ Icc 1 n, x m) ^ 2 ≤
        (∑ m ∈ Icc 1 n, Real.sqrt (m : ℝ) * (x m) ^ 2) * (2 * Real.sqrt (n : ℝ)) :=
      hcs.trans (mul_le_mul_of_nonneg_left (hsum_inv_sqrt n) hsum_nn)
    rw [div_pow, div_le_iff₀ (pow_pos hn0 2)]
    calc (∑ m ∈ Icc 1 n, x m) ^ 2
        ≤ (∑ m ∈ Icc 1 n, Real.sqrt (m : ℝ) * (x m) ^ 2) * (2 * Real.sqrt (n : ℝ)) := hprod_le
      _ = (2 / ((n : ℝ) * Real.sqrt (n : ℝ))) *
            (∑ m ∈ Icc 1 n, Real.sqrt (m : ℝ) * (x m) ^ 2) * (n : ℝ) ^ 2 := by
          have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt hn0.le
          field_simp [hn0.ne', hsn0.ne']
          nlinarith [hsqn]
  -- Step 3: Swap sums `∑_{1 ≤ n ≤ N} ∑_{1 ≤ m ≤ n}` and telescope `∑_{m ≤ n ≤ N} 2 / (n √n) ≤ 6 / √m`
  refine (sum_le_sum hcs_step).trans ?_
  have hswap :
      (∑ n ∈ Icc 1 N, (2 / ((n : ℝ) * Real.sqrt (n : ℝ))) *
        ∑ m ∈ Icc 1 n, Real.sqrt (m : ℝ) * (x m) ^ 2) =
      ∑ m ∈ Icc 1 N, (Real.sqrt (m : ℝ) * (x m) ^ 2) *
        ∑ n ∈ Icc m N, (2 / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
    have h1 : ∀ n ∈ Icc 1 N,
        (2 / ((n : ℝ) * Real.sqrt (n : ℝ))) *
          (∑ m ∈ Icc 1 n, Real.sqrt (m : ℝ) * (x m) ^ 2) =
        ∑ m ∈ Icc 1 N,
          if m ≤ n then (Real.sqrt (m : ℝ) * (x m) ^ 2) * (2 / ((n : ℝ) * Real.sqrt (n : ℝ)))
          else 0 := by
      intro n hn
      rw [mul_sum, ← sum_filter]
      have hset : (Icc 1 N).filter (fun m => m ≤ n) = Icc 1 n := by
        ext m; simp only [mem_filter, mem_Icc]; have := (mem_Icc.mp hn).2; omega
      rw [hset]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun m hm => ?_
    rw [← sum_filter, ← mul_sum]
    have hset : (Icc 1 N).filter (fun n => m ≤ n) = Icc m N := by
      ext n; simp only [mem_filter, mem_Icc]; have := (mem_Icc.mp hm).1; omega
    rw [hset]
  rw [hswap, mul_sum]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hm1, hmN⟩ := mem_Icc.mp hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hsm0 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
  -- Prove `∑_{m ≤ n ≤ N} 2 / (n √n) ≤ 6 / √m`
  have htail_tel : (∑ n ∈ Icc m N, (2 / ((n : ℝ) * Real.sqrt (n : ℝ)))) ≤
      6 / Real.sqrt (m : ℝ) := by
    have hsplit : Icc m N = insert m (Icc (m + 1) N) := by
      ext n; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp)]
    have hhead : 2 / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ 2 / Real.sqrt (m : ℝ) := by
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      rw [div_le_div_iff₀ (mul_pos hm0 hsm0) hsm0]
      nlinarith
    have hterm_tel : ∀ n ∈ Icc (m + 1) N,
        2 / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
          4 * (1 / Real.sqrt (((n - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (n : ℝ)) := by
      intro n hn
      have hn_ge2 : 2 ≤ n := by have := (mem_Icc.mp hn).1; omega
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hsn1 : 0 < Real.sqrt (((n - 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr hn1_pos
      have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hdiff_id : 1 / Real.sqrt (((n - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (n : ℝ) =
          1 / (Real.sqrt (((n - 1 : ℕ) : ℝ)) * Real.sqrt (n : ℝ) *
            (Real.sqrt (n : ℝ) + Real.sqrt (((n - 1 : ℕ) : ℝ)))) := by
        have hcast : (n : ℝ) - (((n - 1 : ℕ) : ℝ)) = 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
        have hsq : Real.sqrt (n : ℝ) ^ 2 - Real.sqrt (((n - 1 : ℕ) : ℝ)) ^ 2 = 1 := by
          rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hn1_pos.le, hcast]
        have hsum_pos : 0 < Real.sqrt (n : ℝ) + Real.sqrt (((n - 1 : ℕ) : ℝ)) := by positivity
        field_simp [hsn1.ne', hsn.ne', hsum_pos.ne']
        nlinarith [hsq, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hn1_pos.le]
      rw [hdiff_id, mul_one_div, div_le_div_iff₀ (mul_pos hn_pos hsn) (by positivity)]
      have hle_sqrt : Real.sqrt (((n - 1 : ℕ) : ℝ)) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (Nat.sub_le n 1))
      have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hprod1 : Real.sqrt (((n - 1 : ℕ) : ℝ)) *
          (Real.sqrt (n : ℝ) + Real.sqrt (((n - 1 : ℕ) : ℝ))) ≤ 2 * (n : ℝ) := by
        nlinarith [hle_sqrt, hsqn, hsn, hsn1]
      nlinarith [mul_le_mul_of_nonneg_right hprod1 hsn.le]
    have hsum_tail : (∑ n ∈ Icc (m + 1) N, (2 / ((n : ℝ) * Real.sqrt (n : ℝ)))) ≤
        4 / Real.sqrt (m : ℝ) := by
      refine (sum_le_sum hterm_tel).trans ?_
      rw [← mul_sum]
      by_cases hlt : m < N
      · have htel_id : ∀ K : ℕ, m < K →
            (∑ n ∈ Icc (m + 1) K,
              (1 / Real.sqrt (((n - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (n : ℝ))) =
            1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt (K : ℝ) := by
          intro K hK
          induction K, hK using Nat.le_induction with
          | base => simp
          | succ K hK ih =>
            rw [sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
            ring
        rw [htel_id N hlt]
        have : 0 ≤ 1 / Real.sqrt (N : ℝ) := by positivity
        rw [div_eq_mul_one_div 4]
        nlinarith
      · have hemp : Icc (m + 1) N = ∅ := Icc_eq_empty (by omega)
        rw [hemp, sum_empty, mul_zero]; positivity
    have h246 : 2 / Real.sqrt (m : ℝ) + 4 / Real.sqrt (m : ℝ) = 6 / Real.sqrt (m : ℝ) := by ring
    linarith [hhead, hsum_tail, h246]
  calc (Real.sqrt (m : ℝ) * (x m) ^ 2) * (∑ n ∈ Icc m N, (2 / ((n : ℝ) * Real.sqrt (n : ℝ))))
      ≤ (Real.sqrt (m : ℝ) * (x m) ^ 2) * (6 / Real.sqrt (m : ℝ)) :=
        mul_le_mul_of_nonneg_left htail_tel (by positivity)
    _ = 6 * (x m) ^ 2 := by field_simp [hsm0.ne']

/-- Closed-form polynomial identity `6 W_n = n (n + 1) (2 n + 1)`. -/
private theorem six_mul_cellWeight (n : ℕ) :
    6 * cellWeight n = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp [cellWeight]
  | succ k ih =>
    rw [FixedFive.Multi.Innovations.cellWeight_succ, mul_add, ih]
    push_cast; ring

/-- Split-prime unweighted log sum `θ₁(X) = ∑_{p ≤ X, p ≡ 1 (4)} log p`. -/
private def splitPrimeTheta1 (X : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 X).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1), Real.log (p : ℝ)

private theorem psiOne_sub_splitPrimeTheta1_le (j : ℕ) :
    0 ≤ psiOne (j ^ 2) - splitPrimeTheta1 (j ^ 2) ∧
    psiOne (j ^ 2) - splitPrimeTheta1 (j ^ 2) ≤ 12 * (j : ℝ) := by
  have hIoc : Ioc 0 (j ^ 2) = Icc 1 (j ^ 2) := by
    ext m; simp only [mem_Ioc, mem_Icc]; omega
  unfold psiOne splitPrimeTheta1
  rw [hIoc]
  let A := (Icc 1 (j ^ 2)).filter (fun m : ℕ => m % 4 = 1)
  let P := (Icc 1 (j ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1)
  have hP_sub : P ⊆ A := by
    intro p hp; obtain ⟨hpI, _, hmod⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpI, hmod⟩
  have hP_eq : (∑ p ∈ P, Real.log (p : ℝ)) = ∑ p ∈ P, vonMangoldt p := by
    refine sum_congr rfl fun p hp => ?_
    exact (vonMangoldt_apply_prime (mem_filter.mp hp).2.1).symm
  change 0 ≤ (∑ m ∈ A, vonMangoldt m) - (∑ p ∈ P, Real.log (p : ℝ)) ∧
    (∑ m ∈ A, vonMangoldt m) - (∑ p ∈ P, Real.log (p : ℝ)) ≤ 12 * (j : ℝ)
  rw [hP_eq, ← sum_sdiff hP_sub, add_sub_cancel_right]
  refine ⟨sum_nonneg fun _ _ => vonMangoldt_nonneg, ?_⟩
  -- Every `m ∈ A \ P` with `vonMangoldt m ≠ 0` is `p^r` with `p` prime and `r ≥ 2`;
  -- split into even powers `r = 2 s` (`p^s ≤ j`) and odd powers `r = 2 s + 1` (`s ≥ 1, p^s ≤ j`).
  let R := (A \ P).filter (fun m : ℕ => IsPrimePow m)
  have hR_sum : (∑ m ∈ A \ P, vonMangoldt m) = ∑ m ∈ R, vonMangoldt m := by
    rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    by_cases hpp : IsPrimePow m
    · rw [if_pos hpp]
    · rw [if_neg hpp, vonMangoldt_eq_zero_iff.mpr hpp]
  rw [hR_sum]
  -- Map `m ∈ R` to `rootMap m = m.minFac ^ (m.factorization m.minFac / 2) ∈ Ioc 0 j` (at most 2-to-1!)
  let rootMap (m : ℕ) : ℕ := m.minFac ^ (m.factorization m.minFac / 2)
  have hroot_spec : ∀ m ∈ R,
      rootMap m ∈ Ioc 0 ⌊(j : ℝ)⌋₊ ∧ vonMangoldt m = vonMangoldt (rootMap m) ∧
      (m = (rootMap m) ^ 2 ∨ m = (rootMap m) ^ 2 * m.minFac) := by
    intro m hm
    obtain ⟨hmAP, hpp⟩ := mem_filter.mp hm
    obtain ⟨hmA, hmnotP⟩ := mem_sdiff.mp hmAP
    obtain ⟨hmI, hmod⟩ := mem_filter.mp hmA
    obtain ⟨p, k, hp_pr, hk_pos, hpk⟩ := hpp
    have hp : p.Prime := Nat.prime_iff.mpr hp_pr
    have hk_ge2 : 2 ≤ k := by
      by_contra! hk1
      have hk_eq1 : k = 1 := by omega
      rw [hk_eq1, pow_one] at hpk
      exact hmnotP (mem_filter.mpr ⟨hmI, hpk ▸ hp, hmod⟩)
    have hmin : m.minFac = p := by rw [← hpk]; exact Nat.Prime.pow_minFac hp hk_pos.ne'
    have hfac : m.factorization p = k := by
      rw [← hpk, Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
    let s := k / 2
    have hs_pos : 1 ≤ s := by dsimp [s]; omega
    have hroot_eq : rootMap m = p ^ s := by dsimp [rootMap, s]; rw [hmin, hfac]
    have hps_sq_le : (p ^ s) ^ 2 ≤ j ^ 2 := by
      have h2s : 2 * s ≤ k := Nat.mul_div_le k 2
      calc (p ^ s) ^ 2 = p ^ (2 * s) := by rw [← pow_mul, mul_comm]
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos h2s
        _ = m := hpk
        _ ≤ j ^ 2 := (mem_Icc.mp hmI).2
    have hps_le_j : p ^ s ≤ j := by nlinarith
    have hfl_j : ⌊(j : ℝ)⌋₊ = j := Nat.floor_natCast j
    refine ⟨?_, ?_, ?_⟩
    · rw [hroot_eq, hfl_j, mem_Ioc]
      exact ⟨pow_pos hp.pos s, hps_le_j⟩
    · rw [hroot_eq, ← hpk, vonMangoldt_apply_pow hk_pos.ne', vonMangoldt_apply_pow (by omega)]
    · rw [hroot_eq, hmin, ← pow_mul, ← hpk]
      have hrem : k = s * 2 ∨ k = s * 2 + 1 := by dsimp [s]; omega
      rcases hrem with hk2 | hk2
      · exact Or.inl (by rw [hk2])
      · exact Or.inr (by rw [hk2, pow_succ])
  let R_ev := R.filter (fun m : ℕ => m = (rootMap m) ^ 2)
  let R_od := R.filter (fun m : ℕ => m ≠ (rootMap m) ^ 2)
  have hR_union : R = R_ev ∪ R_od := by
    ext m; simp only [R_ev, R_od, mem_union, mem_filter]; tauto
  have hR_disj : Disjoint R_ev R_od :=
    disjoint_left.mpr fun _ h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
  rw [hR_union, sum_union hR_disj]
  have hev_le : (∑ m ∈ R_ev, vonMangoldt m) ≤ Chebyshev.psi (j : ℝ) := by
    have hinj : Set.InjOn rootMap (R_ev : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h1 := (mem_filter.mp (mem_coe.mp hm₁)).2
      have h2 := (mem_filter.mp (mem_coe.mp hm₂)).2
      rw [h1, h2, heq]
    have hcongr : (∑ m ∈ R_ev, vonMangoldt m) = ∑ m ∈ R_ev, vonMangoldt (rootMap m) :=
      sum_congr rfl fun m hm => (hroot_spec m (mem_filter.mp hm).1).2.1
    rw [hcongr, ← sum_image hinj, Chebyshev.psi]
    refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun _ _ _ => vonMangoldt_nonneg
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hu
    exact (hroot_spec m (mem_filter.mp hm).1).1
  have hod_le : (∑ m ∈ R_od, vonMangoldt m) ≤ Chebyshev.psi (j : ℝ) := by
    have hinj : Set.InjOn rootMap (R_od : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      obtain ⟨hm₁R, hne₁⟩ := mem_filter.mp (mem_coe.mp hm₁)
      obtain ⟨hm₂R, hne₂⟩ := mem_filter.mp (mem_coe.mp hm₂)
      have hor₁ := ((hroot_spec m₁ hm₁R).2.2).resolve_left hne₁
      have hor₂ := ((hroot_spec m₂ hm₂R).2.2).resolve_left hne₂
      -- Notice `rootMap m₁ = m₁.minFac ^ s₁` with `s₁ ≥ 1`, so `(rootMap m₁).minFac = m₁.minFac`!
      have hmin_eq : m₁.minFac = m₂.minFac := by
        have h1 : (rootMap m₁).minFac = m₁.minFac := by
          obtain ⟨_, hpp₁⟩ := mem_filter.mp hm₁R
          obtain ⟨p, k, hp_pr, hk_pos, hpk⟩ := hpp₁
          have hp : Nat.Prime p := Nat.prime_iff.mpr hp_pr
          have hk2 : 2 ≤ k := by
            by_contra! hk1
            have hk_eq1 : k = 1 := by omega
            rw [hk_eq1, pow_one] at hpk
            have hmnotP := (mem_sdiff.mp (mem_filter.mp hm₁R).1).2
            have hmA := (mem_sdiff.mp (mem_filter.mp hm₁R).1).1
            exact hmnotP (mem_filter.mpr ⟨(mem_filter.mp hmA).1, hpk ▸ hp, (mem_filter.mp hmA).2⟩)
          have hmin : m₁.minFac = p := by rw [← hpk]; exact Nat.Prime.pow_minFac hp hk_pos.ne'
          have hfac : m₁.factorization p = k := by
            rw [← hpk, Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
          dsimp [rootMap]; rw [hmin, hfac]
          exact Nat.Prime.pow_minFac hp (by omega)
        have h2 : (rootMap m₂).minFac = m₂.minFac := by
          obtain ⟨_, hpp₂⟩ := mem_filter.mp hm₂R
          obtain ⟨p, k, hp_pr, hk_pos, hpk⟩ := hpp₂
          have hp : Nat.Prime p := Nat.prime_iff.mpr hp_pr
          have hk2 : 2 ≤ k := by
            by_contra! hk1
            have hk_eq1 : k = 1 := by omega
            rw [hk_eq1, pow_one] at hpk
            have hmnotP := (mem_sdiff.mp (mem_filter.mp hm₂R).1).2
            have hmA := (mem_sdiff.mp (mem_filter.mp hm₂R).1).1
            exact hmnotP (mem_filter.mpr ⟨(mem_filter.mp hmA).1, hpk ▸ hp, (mem_filter.mp hmA).2⟩)
          have hmin : m₂.minFac = p := by rw [← hpk]; exact Nat.Prime.pow_minFac hp hk_pos.ne'
          have hfac : m₂.factorization p = k := by
            rw [← hpk, Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
          dsimp [rootMap]; rw [hmin, hfac]
          exact Nat.Prime.pow_minFac hp (by omega)
        rw [← h1, ← h2, heq]
      rw [hor₁, hor₂, heq, hmin_eq]
    have hcongr : (∑ m ∈ R_od, vonMangoldt m) = ∑ m ∈ R_od, vonMangoldt (rootMap m) :=
      sum_congr rfl fun m hm => (hroot_spec m (mem_filter.mp hm).1).2.1
    rw [hcongr, ← sum_image hinj, Chebyshev.psi]
    refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun _ _ _ => vonMangoldt_nonneg
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hu
    exact (hroot_spec m (mem_filter.mp hm).1).1
  linarith [psi_le_six_nat j]

private def BSeq (k : ℕ) : ℝ :=
  splitPrimeTheta1 (k ^ 2) - (k : ℝ) ^ 2 / 2

private def sumBSeq (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, BSeq k

private def dTildeSeq (n : ℕ) : ℝ :=
  ((n : ℝ) * BSeq (n + 1) - sumBSeq n) / ((n : ℝ) * ((n : ℝ) + 1))

private def cellNormSeq (n : ℕ) : ℝ :=
  3 * cellPrefix splitCellSeq n / ((n : ℝ) * ((n : ℝ) + 1))

private theorem variance_cellNorm_iff : VarianceBound ↔ MeanSq cellNormSeq := by
  have h_weight : ∀ n : ℕ, 1 ≤ n →
      (16 / 45 : ℝ) * (cellNormSeq n) ^ 2 ≤
        ((n + 1 : ℕ) : ℝ) ^ 2 / (cellWeight n * cellWeight (n + 1)) *
          (cellPrefix splitCellSeq n) ^ 2 ∧
      ((n + 1 : ℕ) : ℝ) ^ 2 / (cellWeight n * cellWeight (n + 1)) *
          (cellPrefix splitCellSeq n) ^ 2 ≤
        (cellNormSeq n) ^ 2 := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hWn_pos : 0 < cellWeight n := cellWeight_pos hn
    have hWn1_pos : 0 < cellWeight (n + 1) := cellWeight_pos (Nat.succ_pos n)
    have h6n := six_mul_cellWeight n
    have h6n1 := six_mul_cellWeight (n + 1)
    push_cast at h6n1 ⊢
    have hW_lo : (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 4 / 9 ≤ cellWeight n * cellWeight (n + 1) := by
      have h1 : 2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ≤ 6 * cellWeight n := by nlinarith [h6n]
      have h2 : 2 * ((n : ℝ) + 1) ^ 3 ≤ 6 * cellWeight (n + 1) := by nlinarith [h6n1]
      have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
      nlinarith
    have hW_hi : cellWeight n * cellWeight (n + 1) ≤
        (5 / 16 : ℝ) * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 4 := by
      have h1 : 6 * cellWeight n ≤ 3 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) := by nlinarith [h6n]
      have h2 : 6 * cellWeight (n + 1) ≤ (15 / 4 : ℝ) * ((n : ℝ) + 1) ^ 3 := by nlinarith [h6n1]
      have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
      nlinarith
    unfold cellNormSeq
    constructor
    · have hcoef : (16 / 45 : ℝ) * (9 / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2)) ≤
          ((n : ℝ) + 1) ^ 2 / (cellWeight n * cellWeight (n + 1)) := by
        rw [show (16 / 45 : ℝ) * (9 / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2)) =
            (16 / 5 : ℝ) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hrew : (3 * cellPrefix splitCellSeq n / ((n : ℝ) * ((n : ℝ) + 1))) ^ 2 =
          (9 / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2)) * (cellPrefix splitCellSeq n) ^ 2 := by
        field_simp [hn0.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
      rw [hrew, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    · have hcoef : ((n : ℝ) + 1) ^ 2 / (cellWeight n * cellWeight (n + 1)) ≤
          9 / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hrew : (3 * cellPrefix splitCellSeq n / ((n : ℝ) * ((n : ℝ) + 1))) ^ 2 =
          (9 / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2)) * (cellPrefix splitCellSeq n) ^ 2 := by
        field_simp [hn0.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  constructor
  · rintro ⟨K, hK, hV⟩
    refine ⟨(45 / 8 : ℝ) * K, by positivity, fun N hN => ?_⟩
    have hV_succ := hV (N + 1) (Nat.succ_pos N)
    rw [FixedFive.Multi.Innovations.sample_cells splitCellSeq (Nat.succ_pos N),
      Nat.succ_sub_one] at hV_succ
    have hsum_lo : (16 / 45 : ℝ) * (∑ n ∈ Icc 1 N, (cellNormSeq n) ^ 2) ≤
        ∑ n ∈ Icc 1 N, ((n + 1 : ℕ) : ℝ) ^ 2 / (cellWeight n * cellWeight (n + 1)) *
          (cellPrefix splitCellSeq n) ^ 2 := by
      rw [mul_sum]
      exact sum_le_sum fun n hn => (h_weight n (mem_Icc.mp hn).1).1
    have hN1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      push_cast; linarith
    have hKN : K * ((N + 1 : ℕ) : ℝ) ≤ 2 * K * (N : ℝ) := by nlinarith
    linarith
  · rintro ⟨C, hC, hM⟩
    refine ⟨C, hC, fun N hN => ?_⟩
    rw [FixedFive.Multi.Innovations.sample_cells splitCellSeq hN]
    rcases eq_or_lt_of_le hN with rfl | hN2
    · simp; positivity
    · have hN_sub : 1 ≤ N - 1 := by omega
      refine (sum_le_sum fun n hn => (h_weight n (mem_Icc.mp hn).1).2).trans ?_
      refine (hM (N - 1) hN_sub).trans ?_
      have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
      exact mul_le_mul_of_nonneg_left hle hC

private theorem cellNorm_dTilde_iff : MeanSq cellNormSeq ↔ MeanSq dTildeSeq := by
  refine meanSq_close (C := 60) fun n hn => ?_
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiff_seq : ∀ k ∈ Icc 1 n,
      splitCellSeq (k + 1) - splitCellSeq k =
        (∑ p ∈ (Ioc (k ^ 2) ((k + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1),
          Real.log (p : ℝ) / ((p : ℝ) - 1)) -
        Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    intro k hk
    have hk1 := (mem_Icc.mp hk).1
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    unfold splitCellSeq splitShtukaPrefix
    have hunion : Icc 1 (k ^ 2) ∪ Ioc (k ^ 2) ((k + 1) ^ 2) = Icc 1 ((k + 1) ^ 2) := by
      ext p; simp only [mem_union, mem_Icc, mem_Ioc]
      have : 1 ≤ k ^ 2 := Nat.pow_pos hk1
      have : k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
      omega
    have hdisj : Disjoint ((Icc 1 (k ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1))
        ((Ioc (k ^ 2) ((k + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1)) :=
      disjoint_left.mpr fun _ h1 h2 =>
        (mem_Ioc.mp (mem_filter.mp h2).1).1.not_ge (mem_Icc.mp (mem_filter.mp h1).1).2
    rw [← hunion, filter_union, sum_union hdisj]
    have hl_id : Real.log (((k + 1) ^ 2 : ℕ) : ℝ) / 2 - Real.log ((k ^ 2 : ℕ) : ℝ) / 2 =
        Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat,
        Real.log_div hk1_pos.ne' hk0.ne']
      ring
    linarith
  have hsbp :
      (∑ k ∈ Icc 1 n, (k : ℝ) *
        (∑ p ∈ (Ioc (k ^ 2) ((k + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1),
          Real.log (p : ℝ))) =
      (n : ℝ) * splitPrimeTheta1 ((n + 1) ^ 2) - ∑ k ∈ Icc 1 n, splitPrimeTheta1 (k ^ 2) := by
    have hθ_step : ∀ k : ℕ, 1 ≤ k →
        (∑ p ∈ (Ioc (k ^ 2) ((k + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1),
          Real.log (p : ℝ)) =
        splitPrimeTheta1 ((k + 1) ^ 2) - splitPrimeTheta1 (k ^ 2) := by
      intro k hk1
      unfold splitPrimeTheta1
      have hunion : Icc 1 (k ^ 2) ∪ Ioc (k ^ 2) ((k + 1) ^ 2) = Icc 1 ((k + 1) ^ 2) := by
        ext p; simp only [mem_union, mem_Icc, mem_Ioc]
        have : 1 ≤ k ^ 2 := Nat.pow_pos hk1
        have : k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
        omega
      have hdisj : Disjoint ((Icc 1 (k ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1))
          ((Ioc (k ^ 2) ((k + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1)) :=
        disjoint_left.mpr fun _ h1 h2 =>
          (mem_Ioc.mp (mem_filter.mp h2).1).1.not_ge (mem_Icc.mp (mem_filter.mp h1).1).2
      rw [← hunion, filter_union, sum_union hdisj, add_sub_cancel_left]
    clear hdiff_seq hn0 hn1_0
    induction n, hn using Nat.le_induction with
    | base =>
      rw [Icc_self, sum_singleton, sum_singleton, hθ_step 1 le_rfl]
      norm_num
    | succ m hm ih =>
      rw [sum_Icc_succ_top (Nat.succ_pos m), sum_Icc_succ_top (Nat.succ_pos m), ih,
        hθ_step (m + 1) (Nat.succ_pos m)]
      push_cast; ring
  have hprime_err :
      |∑ k ∈ Icc 1 n,
        ((3 * cellWeight k) *
          (∑ p ∈ (Ioc (k ^ 2) ((k + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1),
            Real.log (p : ℝ) / ((p : ℝ) - 1)) -
        (k : ℝ) *
          (∑ p ∈ (Ioc (k ^ 2) ((k + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1),
            Real.log (p : ℝ)))| ≤
      36 * (n : ℝ) * ((n : ℝ) + 1) := by
    have hrew_k : ∀ k ∈ Icc 1 n,
        (3 * cellWeight k) *
          (∑ p ∈ (Ioc (k ^ 2) ((k + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1),
            Real.log (p : ℝ) / ((p : ℝ) - 1)) -
        (k : ℝ) *
          (∑ p ∈ (Ioc (k ^ 2) ((k + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1),
            Real.log (p : ℝ)) =
        ∑ p ∈ (Ioc (k ^ 2) ((k + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1),
          (3 * cellWeight k / ((p : ℝ) - 1) - (k : ℝ)) * Real.log (p : ℝ) := by
      intro k _
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun p _ => by ring
    rw [sum_congr rfl hrew_k]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hk_bound : ∀ k ∈ Icc 1 n,
        |∑ p ∈ (Ioc (k ^ 2) ((k + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1),
          (3 * cellWeight k / ((p : ℝ) - 1) - (k : ℝ)) * Real.log (p : ℝ)| ≤
        3 * ∑ p ∈ (Ioc (k ^ 2) ((k + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1),
          Real.log (p : ℝ) := by
      intro k hk
      have hk1 := (mem_Icc.mp hk).1
      have h6k := six_mul_cellWeight k
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
      obtain ⟨hpI, hpr, _⟩ := mem_filter.mp hp
      obtain ⟨hp_lo, hp_hi⟩ := mem_Ioc.mp hpI
      have hp_ge : (k : ℝ) ^ 2 + 1 ≤ (p : ℝ) := by
        have : k ^ 2 + 1 ≤ p := hp_lo
        exact_mod_cast this
      have hp_le : (p : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by exact_mod_cast hp_hi
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        linarith
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        exact Real.log_nonneg (by linarith)
      rw [abs_mul, abs_of_nonneg hlogp_nn]
      refine mul_le_mul_of_nonneg_right ?_ hlogp_nn
      rw [div_sub' hp1_pos.ne', abs_div, abs_of_pos hp1_pos, div_le_iff₀ hp1_pos]
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      rw [abs_le]
      constructor <;> nlinarith [h6k, hp_ge, hp_le]
    refine (sum_le_sum hk_bound).trans ?_
    rw [← mul_sum]
    have htel_θ :
        (∑ k ∈ Icc 1 n,
          ∑ p ∈ (Ioc (k ^ 2) ((k + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1),
            Real.log (p : ℝ)) ≤
        splitPrimeTheta1 ((n + 1) ^ 2) := by
      have hgen : ∀ M : ℕ, 1 ≤ M →
          (∑ k ∈ Icc 1 M,
            ∑ p ∈ (Ioc (k ^ 2) ((k + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1),
              Real.log (p : ℝ)) ≤
          splitPrimeTheta1 ((M + 1) ^ 2) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base =>
          rw [Icc_self, sum_singleton]
          unfold splitPrimeTheta1
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p hp _ => ?_
          · obtain ⟨hpI, h2⟩ := mem_filter.mp hp
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Ioc.mp hpI).1; omega,
              (mem_Ioc.mp hpI).2⟩, h2⟩
          · have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.1.two_le
            exact Real.log_nonneg (by linarith)
        | succ m _ ih =>
          rw [sum_Icc_succ_top (Nat.succ_pos m)]
          unfold splitPrimeTheta1 at ih ⊢
          have hunion : Icc 1 ((m + 1) ^ 2) ∪ Ioc ((m + 1) ^ 2) ((m + 1 + 1) ^ 2) =
              Icc 1 ((m + 1 + 1) ^ 2) := by
            ext p; simp only [mem_union, mem_Icc, mem_Ioc]
            have : 1 ≤ (m + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos m)
            have : (m + 1) ^ 2 ≤ (m + 1 + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
            omega
          have hdisj : Disjoint ((Icc 1 ((m + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1))
              ((Ioc ((m + 1) ^ 2) ((m + 1 + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1)) :=
            disjoint_left.mpr fun _ h1 h2 =>
              (mem_Ioc.mp (mem_filter.mp h2).1).1.not_ge (mem_Icc.mp (mem_filter.mp h1).1).2
          rw [← hunion, filter_union, sum_union hdisj]
          linarith
      exact hgen n hn
    have hθ_psi : splitPrimeTheta1 ((n + 1) ^ 2) ≤ 6 * (((n + 1) ^ 2 : ℕ) : ℝ) := by
      have hle1 : splitPrimeTheta1 ((n + 1) ^ 2) ≤ psiOne ((n + 1) ^ 2) := by
        linarith [(psiOne_sub_splitPrimeTheta1_le (n + 1)).1]
      have hle2 : psiOne ((n + 1) ^ 2) ≤ Chebyshev.psi (((n + 1) ^ 2 : ℕ) : ℝ) := by
        unfold psiOne Chebyshev.psi
        rw [Nat.floor_natCast]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => vonMangoldt_nonneg
      exact (hle1.trans hle2).trans (psi_le_six_nat ((n + 1) ^ 2))
    push_cast at hθ_psi
    have hn1_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hlog_bias :
      |(∑ k ∈ Icc 1 n, 3 * cellWeight k * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ))) -
        (((n : ℝ) * ((n : ℝ) + 1) ^ 2 - cellWeight n) / 2)| ≤
      24 * (n : ℝ) * ((n : ℝ) + 1) := by
    have hpoly_sum :
        ((n : ℝ) * ((n : ℝ) + 1) ^ 2 - cellWeight n) / 2 =
          (∑ k ∈ Icc 1 n, ((k : ℝ) ^ 2 + (k : ℝ))) - (n : ℝ) * ((n : ℝ) + 1) / 4 := by
      have h6n := six_mul_cellWeight n
      have hsum_k : ∀ M : ℕ, 1 ≤ M →
          (∑ k ∈ Icc 1 M, ((k : ℝ) ^ 2 + (k : ℝ))) =
            cellWeight M + (M : ℝ) * ((M : ℝ) + 1) / 2 := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => rw [Icc_self, sum_singleton]; simp [cellWeight]
        | succ m _ ih =>
          rw [sum_Icc_succ_top (Nat.succ_pos m), ih, FixedFive.Multi.Innovations.cellWeight_succ]
          push_cast; ring
      rw [hsum_k n hn]
      linarith
    have hsplit_bias :
        (∑ k ∈ Icc 1 n, 3 * cellWeight k * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ))) -
          (((n : ℝ) * ((n : ℝ) + 1) ^ 2 - cellWeight n) / 2) =
        (∑ k ∈ Icc 1 n, (3 * cellWeight k * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) -
          ((k : ℝ) ^ 2 + (k : ℝ)))) + (n : ℝ) * ((n : ℝ) + 1) / 4 := by
      rw [hpoly_sum, sum_sub_distrib]
      ring
    rw [hsplit_bias]
    have hpt : ∀ k ∈ Icc 1 n,
        |3 * cellWeight k * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) -
          ((k : ℝ) ^ 2 + (k : ℝ))| ≤ 2 * (n : ℝ) := by
      intro k hk
      obtain ⟨hk1, hkn⟩ := mem_Icc.mp hk
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hWk_nn : 0 ≤ 3 * cellWeight k := by linarith [cellWeight_pos hk1]
      have h6k := six_mul_cellWeight k
      have hlog_hi : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
        refine (Real.log_le_sub_one_of_pos (div_pos hk1_pos hk0)).trans ?_
        push_cast; field_simp [hk0.ne']; linarith
      have hlog_lo : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hk0 hk1_pos)
        rw [Real.log_div hk0.ne' hk1_pos.ne'] at h
        rw [Real.log_div hk1_pos.ne' hk0.ne']
        have hsub : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hk1_pos.ne']; ring
        linarith
      have hup : 3 * cellWeight k * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤
          (k : ℝ) ^ 2 + (3 / 2 : ℝ) * (k : ℝ) + 1 / 2 := by
        calc 3 * cellWeight k * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ))
            ≤ 3 * cellWeight k * (1 / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_hi hWk_nn
          _ = (6 * cellWeight k) / (2 * (k : ℝ)) := by ring
          _ = ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 2 := by
              rw [h6k]; field_simp [hk0.ne']
          _ = (k : ℝ) ^ 2 + (3 / 2 : ℝ) * (k : ℝ) + 1 / 2 := by ring
      have hdn : (k : ℝ) ^ 2 + (1 / 2 : ℝ) * (k : ℝ) ≤
          3 * cellWeight k * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        calc (k : ℝ) ^ 2 + (1 / 2 : ℝ) * (k : ℝ)
            = (k : ℝ) * (2 * (k : ℝ) + 1) / 2 := by ring
          _ = (6 * cellWeight k) / (2 * ((k + 1 : ℕ) : ℝ)) := by
              rw [h6k]; push_cast; field_simp [hk1_pos.ne']
          _ = 3 * cellWeight k * (1 / ((k + 1 : ℕ) : ℝ)) := by ring
          _ ≤ 3 * cellWeight k * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_lo hWk_nn
      have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      rw [abs_le]
      constructor <;> linarith
    have hsum_pt :
        |∑ k ∈ Icc 1 n, (3 * cellWeight k * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) -
          ((k : ℝ) ^ 2 + (k : ℝ)))| ≤ 2 * (n : ℝ) ^ 2 := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * (n : ℝ)) hpt).trans ?_)
      rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring_nf
      exact le_rfl
    have hquarter_abs : |(n : ℝ) * ((n : ℝ) + 1) / 4| = (n : ℝ) * ((n : ℝ) + 1) / 4 :=
      abs_of_nonneg (by positivity)
    refine (abs_add_le _ _).trans ?_
    rw [hquarter_abs]
    nlinarith [hsum_pt, hn0]
  have hB_exp :
      (n : ℝ) * splitPrimeTheta1 ((n + 1) ^ 2) - (∑ k ∈ Icc 1 n, splitPrimeTheta1 (k ^ 2)) =
      ((n : ℝ) * BSeq (n + 1) - sumBSeq n) +
        (((n : ℝ) * ((n : ℝ) + 1) ^ 2 - cellWeight n) / 2) := by
    have hBn1 : BSeq (n + 1) = splitPrimeTheta1 ((n + 1) ^ 2) - ((n : ℝ) + 1) ^ 2 / 2 := by
      unfold BSeq; push_cast; rfl
    have hsumB : sumBSeq n =
        (∑ k ∈ Icc 1 n, splitPrimeTheta1 (k ^ 2)) - cellWeight n / 2 := by
      unfold sumBSeq BSeq
      rw [sum_sub_distrib, ← sum_div]
      rfl
    rw [hBn1, hsumB]; ring
  have hpref_exp : 3 * cellPrefix splitCellSeq n =
      (∑ k ∈ Icc 1 n,
        (3 * cellWeight k) *
          (∑ p ∈ (Ioc (k ^ 2) ((k + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1),
            Real.log (p : ℝ) / ((p : ℝ) - 1))) -
      (∑ k ∈ Icc 1 n, 3 * cellWeight k * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ))) := by
    unfold cellPrefix
    rw [mul_sum, sum_congr rfl fun k hk => by rw [hdiff_seq k hk],
      ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => by ring
  have hnum_bound :
      |3 * cellPrefix splitCellSeq n - ((n : ℝ) * BSeq (n + 1) - sumBSeq n)| ≤
      60 * ((n : ℝ) * ((n : ℝ) + 1)) := by
    have hid :
        3 * cellPrefix splitCellSeq n - ((n : ℝ) * BSeq (n + 1) - sumBSeq n) =
        (∑ k ∈ Icc 1 n,
          ((3 * cellWeight k) *
            (∑ p ∈ (Ioc (k ^ 2) ((k + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1),
              Real.log (p : ℝ) / ((p : ℝ) - 1)) -
          (k : ℝ) *
            (∑ p ∈ (Ioc (k ^ 2) ((k + 1) ^ 2)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1),
              Real.log (p : ℝ)))) -
        ((∑ k ∈ Icc 1 n, 3 * cellWeight k * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ))) -
          (((n : ℝ) * ((n : ℝ) + 1) ^ 2 - cellWeight n) / 2)) := by
      rw [hpref_exp, sum_sub_distrib, hsbp, hB_exp]
      ring
    rw [hid]
    refine (abs_sub _ _).trans ((add_le_add hprime_err hlog_bias).trans ?_)
    ring_nf
    exact le_rfl
  unfold cellNormSeq dTildeSeq
  rw [← sub_div, abs_div, abs_of_pos (mul_pos hn0 hn1_0), div_le_iff₀ (mul_pos hn0 hn1_0)]
  linarith

private theorem dTilde_BSeq_iff : MeanSq dTildeSeq ↔ MeanSq (fun j => BSeq j / (j : ℝ)) := by
  have hd_tel : ∀ n : ℕ, 1 ≤ n →
      dTildeSeq n = sumBSeq (n + 1) / ((n + 1 : ℕ) : ℝ) - sumBSeq n / (n : ℝ) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1_0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsucc : sumBSeq (n + 1) = sumBSeq n + BSeq (n + 1) := by
      unfold sumBSeq
      exact sum_Icc_succ_top (Nat.succ_pos n) BSeq
    unfold dTildeSeq
    rw [hsucc]
    push_cast; field_simp [hn0.ne', hn1_0.ne']; ring
  have hB_rec : ∀ n : ℕ, 1 ≤ n →
      BSeq (n + 1) / ((n + 1 : ℕ) : ℝ) =
        dTildeSeq n + sumBSeq n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1_0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    unfold dTildeSeq
    push_cast; field_simp [hn0.ne', hn1_0.ne']; ring
  constructor
  · rintro ⟨Cd, hCd, hd_bound⟩
    refine ⟨9 * (BSeq 1) ^ 2 + 26 * Cd, by positivity, fun N hN => ?_⟩
    rcases eq_or_lt_of_le hN with rfl | hN2
    · rw [Icc_self, sum_singleton]; dsimp only; rw [Nat.cast_one, div_one, mul_one]
      nlinarith [sq_nonneg (BSeq 1)]
    · have hM1 : 1 ≤ N - 1 := by omega
      have hsumB_tel : ∀ n : ℕ, 1 ≤ n →
          sumBSeq n / (n : ℝ) = BSeq 1 + ∑ m ∈ Icc 1 (n - 1), dTildeSeq m := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base =>
          unfold sumBSeq
          rw [Icc_self, sum_singleton, Nat.sub_self, Icc_eq_empty (by decide), sum_empty]
          norm_num
        | succ n hn ih =>
          have h1 := hd_tel n hn
          have hN_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
          have hsum_step : (∑ m ∈ Icc 1 n, dTildeSeq m) =
              (∑ m ∈ Icc 1 (n - 1), dTildeSeq m) + dTildeSeq n := by
            conv_lhs => rw [hN_eq]
            rw [sum_Icc_succ_top (by omega)]
            simp only [← hN_eq]
          rw [Nat.add_sub_cancel, hsum_step]
          linarith
      have hsumB_l2 :
          (∑ n ∈ Icc 1 (N - 1), (sumBSeq n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) ^ 2) ≤
          4 * (BSeq 1) ^ 2 * (N : ℝ) + 12 * Cd * (N : ℝ) := by
        let xpad (m : ℕ) : ℝ := if 2 ≤ m then dTildeSeq (m - 1) else 0
        have hterm : ∀ n ∈ Icc 1 (N - 1),
            (sumBSeq n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) ^ 2 ≤
            2 * (BSeq 1) ^ 2 + 2 * (((∑ m ∈ Icc 1 n, xpad m) / (n : ℝ)) ^ 2) := by
          intro n hn
          have hn1 := (mem_Icc.mp hn).1
          have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hn1_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
          have hpad_sum : (∑ m ∈ Icc 1 (n - 1), dTildeSeq m) = ∑ m ∈ Icc 1 n, xpad m := by
            rcases eq_or_lt_of_le hn1 with rfl | hn2
            · rw [Nat.sub_self, Icc_eq_empty (by decide), sum_empty, Icc_self, sum_singleton]
              simp [xpad]
            · have hsplit : Icc 1 n = insert 1 (Icc 2 n) := by
                ext m; simp only [mem_Icc, mem_insert]; omega
              rw [hsplit, sum_insert (by simp)]
              have hx1 : xpad 1 = 0 := by simp [xpad]
              rw [hx1, zero_add]
              refine sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
              · intro m hm; dsimp only
                obtain ⟨h1, h2⟩ := mem_Icc.mp hm; exact mem_Icc.mpr ⟨by omega, by omega⟩
              · intro m₁ _ m₂ _ h; dsimp only at h; omega
              · intro k hk; dsimp only
                obtain ⟨h1, h2⟩ := mem_Icc.mp hk
                exact ⟨k - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro m hm
                have hm2 : 2 ≤ m + 1 := by have := (mem_Icc.mp hm).1; omega
                dsimp [xpad]; rw [if_pos hm2]
          have h_id : sumBSeq n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) =
              (BSeq 1 / ((n + 1 : ℕ) : ℝ)) +
                ((∑ m ∈ Icc 1 n, xpad m) / ((n + 1 : ℕ) : ℝ)) := by
            have h1 := hsumB_tel n hn1
            rw [hpad_sum] at h1
            have : sumBSeq n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) =
                (sumBSeq n / (n : ℝ)) / ((n + 1 : ℕ) : ℝ) := by rw [div_div]
            rw [this, h1, add_div]
          rw [h_id]
          have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          have hle_n1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith only
          have hu : (BSeq 1 / ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (BSeq 1) ^ 2 := by
            rw [div_pow, div_le_iff₀ (pow_pos hn1_pos 2)]
            have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith only [hn1_ge1]
            nlinarith only [this, sq_nonneg (BSeq 1)]
          have hv : ((∑ m ∈ Icc 1 n, xpad m) / ((n + 1 : ℕ) : ℝ)) ^ 2 ≤
              ((∑ m ∈ Icc 1 n, xpad m) / (n : ℝ)) ^ 2 := by
            rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hn1_pos 2) (pow_pos hn0 2)]
            have hnsq : (n : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 :=
              pow_le_pow_left₀ hn0.le hle_n1 2
            exact mul_le_mul_of_nonneg_left hnsq (sq_nonneg _)
          nlinarith only [sq_nonneg (BSeq 1 / ((n + 1 : ℕ) : ℝ) -
            ((∑ m ∈ Icc 1 n, xpad m) / ((n + 1 : ℕ) : ℝ))), hu, hv]
        calc (∑ n ∈ Icc 1 (N - 1), (sumBSeq n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) ^ 2)
            ≤ ∑ n ∈ Icc 1 (N - 1),
                (2 * (BSeq 1) ^ 2 + 2 * (((∑ m ∈ Icc 1 n, xpad m) / (n : ℝ)) ^ 2)) :=
              sum_le_sum hterm
          _ = 2 * (BSeq 1) ^ 2 * ((N - 1 : ℕ) : ℝ) +
                2 * ∑ n ∈ Icc 1 (N - 1), (((∑ m ∈ Icc 1 n, xpad m) / (n : ℝ)) ^ 2) := by
              rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
                nsmul_eq_mul, ← mul_sum]; ring
          _ ≤ 2 * (BSeq 1) ^ 2 * (N : ℝ) + 12 * ∑ m ∈ Icc 1 (N - 1), (xpad m) ^ 2 := by
              have hleN : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
              have hh := discrete_hardy_l2 xpad (N - 1)
              nlinarith [sq_nonneg (BSeq 1)]
          _ ≤ 4 * (BSeq 1) ^ 2 * (N : ℝ) + 12 * Cd * (N : ℝ) := by
              have hxpad_le : (∑ m ∈ Icc 1 (N - 1), (xpad m) ^ 2) ≤
                  ∑ k ∈ Icc 1 (N - 1), (dTildeSeq k) ^ 2 := by
                rcases eq_or_lt_of_le hM1 with h1_eq | hM2
                · rw [← h1_eq, Icc_self, sum_singleton, sum_singleton]
                  simp [xpad]; positivity
                · have hsplit : Icc 1 (N - 1) = insert 1 (Icc 2 (N - 1)) := by
                    ext m; simp only [mem_Icc, mem_insert]; omega
                  conv_lhs => rw [hsplit]
                  rw [sum_insert (by simp)]
                  have hx1 : (xpad 1) ^ 2 = 0 := by simp [xpad]
                  rw [hx1, zero_add]
                  have hinj_sub : (∑ m ∈ Icc 2 (N - 1), (xpad m) ^ 2) =
                      ∑ k ∈ Icc 1 (N - 2), (dTildeSeq k) ^ 2 := by
                    refine sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
                    · intro m hm; dsimp only
                      obtain ⟨h1, h2⟩ := mem_Icc.mp hm
                      exact mem_Icc.mpr ⟨by omega, by omega⟩
                    · intro m₁ hm₁ m₂ hm₂ h
                      have := (mem_Icc.mp hm₁).1; have := (mem_Icc.mp hm₂).1
                      dsimp only at h; omega
                    · intro k hk; dsimp only
                      obtain ⟨h1, h2⟩ := mem_Icc.mp hk
                      exact ⟨k + 1, mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel k 1⟩
                    · intro m hm; dsimp [xpad]; rw [if_pos (mem_Icc.mp hm).1]
                  rw [hinj_sub]
                  exact sum_le_sum_of_subset_of_nonneg
                    (Icc_subset_Icc_right (by omega)) fun _ _ _ => sq_nonneg _
              have hdN1 : (∑ k ∈ Icc 1 (N - 1), (dTildeSeq k) ^ 2) ≤ Cd * (N : ℝ) :=
                (hd_bound (N - 1) hM1).trans
                  (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le N 1) hCd)
              have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by positivity
              nlinarith [sq_nonneg (BSeq 1)]
      have hsplitN : Icc 1 N = insert 1 (Icc 2 N) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      rw [hsplitN, sum_insert (by simp)]; dsimp only; rw [Nat.cast_one, div_one]
      have hshift_B : (∑ j ∈ Icc 2 N, (BSeq j / (j : ℝ)) ^ 2) =
          ∑ n ∈ Icc 1 (N - 1), (BSeq (n + 1) / ((n + 1 : ℕ) : ℝ)) ^ 2 := by
        symm
        refine sum_bij (fun n _ => n + 1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro n hn; dsimp only
          obtain ⟨h1, h2⟩ := mem_Icc.mp hn; exact mem_Icc.mpr ⟨by omega, by omega⟩
        · intro n₁ _ n₂ _ h; dsimp only at h; omega
        · intro j hj; dsimp only
          obtain ⟨h1, h2⟩ := mem_Icc.mp hj
          exact ⟨j - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      rw [hshift_B]
      have hrec_sq : ∀ n ∈ Icc 1 (N - 1),
          (BSeq (n + 1) / ((n + 1 : ℕ) : ℝ)) ^ 2 ≤
            2 * (dTildeSeq n) ^ 2 + 2 * (sumBSeq n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) ^ 2 := by
        intro n hn
        rw [hB_rec n (mem_Icc.mp hn).1]
        nlinarith [sq_nonneg (dTildeSeq n - sumBSeq n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)))]
      have hsum_rec :
          (∑ n ∈ Icc 1 (N - 1), (BSeq (n + 1) / ((n + 1 : ℕ) : ℝ)) ^ 2) ≤
          2 * (∑ n ∈ Icc 1 (N - 1), (dTildeSeq n) ^ 2) +
          2 * (∑ n ∈ Icc 1 (N - 1), (sumBSeq n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) ^ 2) := by
        refine (sum_le_sum hrec_sq).trans ?_
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have hdN1 : (∑ n ∈ Icc 1 (N - 1), (dTildeSeq n) ^ 2) ≤ Cd * (N : ℝ) :=
        (hd_bound (N - 1) hM1).trans
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le N 1) hCd)
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hB1N : (BSeq 1) ^ 2 ≤ (BSeq 1) ^ 2 * (N : ℝ) := by
        nlinarith [sq_nonneg (BSeq 1), hN_ge1]
      linarith [hB1N, hsum_rec, hdN1, hsumB_l2]
  · rintro ⟨CB, hCB, hB_bound⟩
    refine ⟨16 * CB, by positivity, fun N hN => ?_⟩
    let xabs (k : ℕ) : ℝ := |BSeq k / (k : ℝ)|
    have hterm : ∀ n ∈ Icc 1 N,
        (dTildeSeq n) ^ 2 ≤
          2 * (BSeq (n + 1) / ((n + 1 : ℕ) : ℝ)) ^ 2 +
          2 * (((∑ k ∈ Icc 1 n, xabs k) / (n : ℝ)) ^ 2) := by
      intro n hn
      have hn1 := (mem_Icc.mp hn).1
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hrec := hB_rec n hn1
      have hd_eq : dTildeSeq n =
          BSeq (n + 1) / ((n + 1 : ℕ) : ℝ) - sumBSeq n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        linarith
      have hsumB_abs : |sumBSeq n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| ≤
          (∑ k ∈ Icc 1 n, xabs k) / (n : ℝ) := by
        unfold sumBSeq
        dsimp [xabs]
        rw [abs_div, abs_of_pos (mul_pos hn0 hn1_pos),
          div_le_div_iff₀ (mul_pos hn0 hn1_pos) hn0]
        have h1 : |∑ k ∈ Icc 1 n, BSeq k| * (n : ℝ) ≤
            (∑ k ∈ Icc 1 n, |BSeq k / (k : ℝ)| * (k : ℝ)) * ((n + 1 : ℕ) : ℝ) := by
          have ha : |∑ k ∈ Icc 1 n, BSeq k| ≤ ∑ k ∈ Icc 1 n, |BSeq k / (k : ℝ)| * (k : ℝ) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
            have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
            rw [abs_div, abs_of_pos hk0, div_mul_cancel₀ _ hk0.ne']
          have hlt : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact mul_le_mul ha hlt hn0.le (sum_nonneg fun _ _ => by positivity)
        have h2 : (∑ k ∈ Icc 1 n, |BSeq k / (k : ℝ)| * (k : ℝ)) ≤
            (∑ k ∈ Icc 1 n, |BSeq k / (k : ℝ)|) * (n : ℝ) := by
          rw [sum_mul]
          refine sum_le_sum fun k hk => ?_
          have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hk).2
          exact mul_le_mul_of_nonneg_left hkn (abs_nonneg _)
        calc |∑ k ∈ Icc 1 n, BSeq k| * (n : ℝ)
            ≤ (∑ k ∈ Icc 1 n, |BSeq k / (k : ℝ)| * (k : ℝ)) * ((n + 1 : ℕ) : ℝ) := h1
          _ ≤ ((∑ k ∈ Icc 1 n, |BSeq k / (k : ℝ)|) * (n : ℝ)) * ((n + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right h2 hn1_pos.le
          _ = (∑ k ∈ Icc 1 n, |BSeq k / (k : ℝ)|) * ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by ring
      have hsumB_sq : (sumBSeq n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) ^ 2 ≤
          ((∑ k ∈ Icc 1 n, xabs k) / (n : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hsumB_abs 2
        simpa only [sq_abs] using this
      rw [hd_eq]
      nlinarith [hsumB_sq, sq_nonneg (BSeq (n + 1) / ((n + 1 : ℕ) : ℝ) +
        sumBSeq n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)))]
    have hsum1 :
        (∑ n ∈ Icc 1 N, (BSeq (n + 1) / ((n + 1 : ℕ) : ℝ)) ^ 2) ≤ 2 * CB * (N : ℝ) := by
      have hsub : (∑ n ∈ Icc 1 N, (BSeq (n + 1) / ((n + 1 : ℕ) : ℝ)) ^ 2) ≤
          ∑ j ∈ Icc 1 (N + 1), (BSeq j / (j : ℝ)) ^ 2 := by
        have hinj : (∑ n ∈ Icc 1 N, (BSeq (n + 1) / ((n + 1 : ℕ) : ℝ)) ^ 2) =
            ∑ j ∈ Icc 2 (N + 1), (BSeq j / (j : ℝ)) ^ 2 := by
          refine sum_bij (fun n _ => n + 1) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro n hn; dsimp only
            obtain ⟨h1, h2⟩ := mem_Icc.mp hn; exact mem_Icc.mpr ⟨by omega, by omega⟩
          · intro n₁ _ n₂ _ h; dsimp only at h; omega
          · intro j hj; dsimp only
            obtain ⟨h1, h2⟩ := mem_Icc.mp hj
            exact ⟨j - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        rw [hinj]
        exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by decide))
          fun _ _ _ => sq_nonneg _
      have hBN1 := hB_bound (N + 1) (Nat.succ_pos N)
      have hN1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        push_cast; linarith
      have hCBN : CB * ((N + 1 : ℕ) : ℝ) ≤ 2 * CB * (N : ℝ) := by nlinarith [hCB, hN1]
      linarith
    have hsum2 :
        (∑ n ∈ Icc 1 N, (((∑ k ∈ Icc 1 n, xabs k) / (n : ℝ)) ^ 2)) ≤ 6 * CB * (N : ℝ) := by
      have hh := discrete_hardy_l2 xabs N
      have hxsq : ∀ k ∈ Icc 1 N, (xabs k) ^ 2 = (BSeq k / (k : ℝ)) ^ 2 := fun k _ => sq_abs _
      rw [sum_congr rfl hxsq] at hh
      linarith [hB_bound N hN]
    calc (∑ n ∈ Icc 1 N, (dTildeSeq n) ^ 2)
        ≤ ∑ n ∈ Icc 1 N,
            (2 * (BSeq (n + 1) / ((n + 1 : ℕ) : ℝ)) ^ 2 +
              2 * (((∑ k ∈ Icc 1 n, xabs k) / (n : ℝ)) ^ 2)) := sum_le_sum hterm
      _ = 2 * (∑ n ∈ Icc 1 N, (BSeq (n + 1) / ((n + 1 : ℕ) : ℝ)) ^ 2) +
            2 * (∑ n ∈ Icc 1 N, (((∑ k ∈ Icc 1 n, xabs k) / (n : ℝ)) ^ 2)) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 16 * CB * (N : ℝ) := by linarith

private theorem BSeq_psiError_iff :
    MeanSq (fun j => BSeq j / (j : ℝ)) ↔ MeanSq (fun j => psiError j / (j : ℝ)) := by
  refine meanSq_close (C := 12) fun j hj => ?_
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  unfold BSeq psiError
  rw [← sub_div, abs_div, abs_of_pos hj0, div_le_iff₀ hj0]
  have hdiff : splitPrimeTheta1 (j ^ 2) - (j : ℝ) ^ 2 / 2 -
      (psiOne (j ^ 2) - (j : ℝ) ^ 2 / 2) =
      -(psiOne (j ^ 2) - splitPrimeTheta1 (j ^ 2)) := by ring
  rw [hdiff, abs_neg, abs_of_nonneg (psiOne_sub_splitPrimeTheta1_le j).1]
  exact (psiOne_sub_splitPrimeTheta1_le j).2

/-- **Two-Way Square-Cell Variance Equivalence (`variance_psi_iff`)**:
`VarianceBound` (`cellVariance splitCellSeq N = O(N)`) holds if and only if
`MeanSq (fun j => psiError j / j)` holds. -/
theorem variance_psi_iff : VarianceBound ↔ MeanSq (fun j => psiError j / (j : ℝ)) :=
  variance_cellNorm_iff.trans (cellNorm_dTilde_iff.trans (dTilde_BSeq_iff.trans BSeq_psiError_iff))

/-- **Two-Way Divisor-Error Form Variance Equivalence (`variance_form_iff`)**:
`VarianceBound ↔ MeanSq (fun j => form j (c j) / j)` for any centering sequence `c : ℕ → ℝ`. -/
theorem variance_form_iff (c : ℕ → ℝ) :
    VarianceBound ↔ MeanSq (fun j => form j (c j) / (j : ℝ)) := by
  refine variance_psi_iff.trans (meanSq_close (C := 2891742) fun j hj => ?_)
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hsplit := shifted_split hj (c j)
  have hpsi_eq : psiError j = linearRemainder j + form j (c j) := by
    unfold psiError form
    rw [psiOne_eq_splitClassPsi, ← Nat.cast_pow, hsplit]
  rw [hpsi_eq, ← sub_div, add_sub_cancel_right, abs_div, abs_of_pos hj0, div_le_iff₀ hj0]
  exact linear_remainder hj

end
end F1.ThetaLinkModel.FixedFive.Innovations
