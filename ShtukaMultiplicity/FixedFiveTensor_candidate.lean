import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Squarefree
import ShtukaMultiplicity.FixedFiveInnovations_candidate

/-!
# A signed two-scale divisor matrix on the odd Möbius core

This is a separate extension of FixedFiveInnovations. The final criterion
is a mean square of a signed quadratic form. The uniform bound remains open.

* `order_binomial` gives finite convolution identities at arbitrary order.
* `remainLog_quotient` and `doubleLog_valuation_sum` give the gcd and nested
  valuation descriptions of the two logarithmic layers.
* `weightedAtom_divisor_sum` permits any local weight including log p/(p-1).
* `mixed_eq` factors the dependence on both extensions through two scalars.
* `cube_gap_energy` and `variance_fourth_iff` give two compressed tests.
* `absCorr_lower` quantifies an entrywise obstruction before elimination.
* `schur_eq` eliminates the auxiliary coordinates.
* `joined_fourth` exactly recovers the centered prime-power sum.
* `joined_block` identifies the surviving arithmetic in the last quarter.
* `corner_budget`, `width_ge` and `variance_trimmed_iff` remove a growing corner.

The last two criteria use only the odd core through the fourth root of X.
A smaller index set by itself gives no bound on the cost of computing entries.
-/

/-! ## Two independent short inverses -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- Divisor sum of the coefficient vector. -/
def g (b : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  b * (zeta : ArithmeticFunction ℝ)

/-- Number of ordered decompositions of an integer as a product. -/
def tau : ArithmeticFunction ℝ :=
  (zeta : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ)

theorem g_on_prefix {j m : ℕ} {b : ArithmeticFunction ℝ}
    (hb : Agrees j b) (ho : m%2 = 1) (hm : m ≤ j) :
    g b m = (1 : ArithmeticFunction ℝ) m := by
  have he : g b m = ((moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ)) m := by
    rw [g,coe_mul_zeta_apply,coe_mul_zeta_apply]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨hd,hm0⟩ := Nat.mem_divisors.mp hd
    have hdm := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd
    obtain ⟨k,hk⟩ := hd
    exact hb _ (hdm.trans hm) (right_odd ((Nat.mul_comm k d).trans hk.symm) ho)
  simpa only [coe_moebius_mul_coe_zeta] using he

/-- The product of two independent errors vanishes on this hyperbola. -/
theorem defect_pair {j k m : ℕ} {b c : ArithmeticFunction ℝ}
    (hb : Agrees j b) (hc : Agrees k c) (ho : m%2 = 1)
    (hm : m < (j+1)*(k+1)) :
    ((1 - g b) * (1 - g c)) m = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun x hx => ?_
  have hp := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases h : x.1 ≤ j
  · apply mul_eq_zero_of_left
    exact sub_eq_zero.mpr (g_on_prefix hb (right_odd ((Nat.mul_comm _ _).trans hp) ho) h).symm
  have h₂ : x.2 ≤ k := by
    by_contra! h₂
    exact (not_le_of_gt hm) ((Nat.mul_le_mul (Nat.lt_of_not_ge h) h₂).trans_eq hp)
  apply mul_eq_zero_of_right
  exact sub_eq_zero.mpr (g_on_prefix hc (right_odd hp ho) h₂).symm

theorem fold_pair {j k m : ℕ} {b c : ArithmeticFunction ℝ}
    (hb : Agrees j b) (hc : Agrees k c) (ho : m%2 = 1)
    (hm : m < (j+1)*(k+1)) :
    (g b * g c) m = g b m + g c m - (1 : ArithmeticFunction ℝ) m := by
  have he := defect_pair hb hc ho hm
  rw [show (1 - g b) * (1 - g c) =
      g b * g c - (g b + g c - 1) by ring] at he
  exact sub_eq_zero.mp he

theorem g_square {j m : ℕ} {b : ArithmeticFunction ℝ}
    (hb : Agrees j b) (ho : m%2 = 1) (hm : m ≤ j^2) :
    (g b * g b) m = g b m + g b m - (1 : ArithmeticFunction ℝ) m :=
  fold_pair hb hb ho (by nlinarith)

theorem g_product (b c : ArithmeticFunction ℝ) : g b * g c = b*c*tau := by
  unfold tau g
  ring

/-- Convolution by an arbitrary extra factor preserves the exact fold. -/
theorem fold_mul {j m : ℕ} {b : ArithmeticFunction ℝ}
    (hb : Agrees j b) (ho : m%2 = 1) (hm : m ≤ j^2) (v : ArithmeticFunction ℝ) :
    (b*b*tau*v) m = (g b*v) m + (g b*v) m - v m := by
  have he : (b*b*tau*v) m = ((g b + g b - 1)*v) m := by
    rw [← g_product,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hp,h₀⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx' : x.1 ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) ⟨x.2,hp.symm⟩
    rw [g_square hb (right_odd ((Nat.mul_comm _ _).trans hp) ho) (hx'.trans hm)]
    rfl
  rw [he,sub_mul,add_mul,one_mul]
  rfl

theorem fold_Dlog {j m : ℕ} {b : ArithmeticFunction ℝ}
    (hb : Agrees j b) (ho : m%2 = 1) (hm : m ≤ j^2) :
    (Dlog (g b) * g b) m = Dlog (g b) m := by
  have he : Dlog (g b*g b) m = (Dlog (g b) + Dlog (g b) - Dlog 1) m := by
    change Dlog (g b*g b) m = Dlog (g b) m + Dlog (g b) m - Dlog 1 m
    rw [Dlog_apply,g_square hb ho hm,Dlog_apply,Dlog_apply]
    ring
  rw [Dlog_mul,mul_comm (g b) (Dlog (g b)),Dlog_one,sub_zero,
    ArithmeticFunction.add_apply,ArithmeticFunction.add_apply] at he
  linarith only [he]

/-- Moving a logarithmic derivative through the tensor square leaves a
linear term and a quadratic term with the derivative on the cofactor. -/
theorem fold_derivative {j m : ℕ} {b : ArithmeticFunction ℝ}
    (hb : Agrees j b) (ho : m%2 = 1) (hm : m ≤ j^2) :
    (Dlog b*b*tau) m = Dlog (g b) m - (b*b*tau*vonMangoldt) m := by
  have he : Dlog (g b)*g b = Dlog b*b*tau + b*b*tau*vonMangoldt := by
    rw [g,Dlog_mul,Dlog_zeta,← vonMangoldt_mul_zeta,tau]
    ring
  have h := fold_Dlog hb ho hm
  rw [he,ArithmeticFunction.add_apply] at h
  exact eq_sub_of_add_eq h

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

theorem proj_fold_mul {j X : ℕ} {b : ArithmeticFunction ℝ}
    (hb : Agrees j b) (hx : X ≤ j^2) (v : ArithmeticFunction ℝ) :
    proj X 1 (b*b*tau*v) = 2 * proj X 1 (g b*v) - proj X 1 v := by
  rw [proj_one,proj_one,proj_one,two_mul,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hm,ho⟩ := mem_filter.mp hm
  exact fold_mul hb (by omega) ((mem_Ioc.mp hm).2.trans hx) v

theorem proj_fold_derivative {j X : ℕ} {b : ArithmeticFunction ℝ}
    (hb : Agrees j b) (hx : X ≤ j^2) :
    proj X 1 (Dlog b*b*tau) =
      proj X 1 (Dlog (g b)) - proj X 1 (b*b*tau*vonMangoldt) := by
  rw [proj_one,proj_one,proj_one,← sum_sub_distrib]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hm,ho⟩ := mem_filter.mp hm
  exact fold_derivative hb (by omega) ((mem_Ioc.mp hm).2.trans hx)

/-- If the cofactor is supported above the cutoff, the lower divisor
can only sample the part of g where it is exactly the identity. -/
theorem fold_high {j m : ℕ} {b v : ArithmeticFunction ℝ}
    (hb : Agrees j b) (ho : m%2 = 1) (hm : m ≤ j^2)
    (hv : ∀ n : ℕ, n ≤ j → v n = 0) :
    (b*b*tau*v) m = v m := by
  have he : (g b*v) m = ((1 : ArithmeticFunction ℝ)*v) m := by
    rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
    refine sum_congr rfl fun x hx => ?_
    have hp := (Nat.mem_divisorsAntidiagonal.mp hx).1
    by_cases hd : x.2 ≤ j
    · rw [hv _ hd,mul_zero,mul_zero]
    have hle : x.1 ≤ j := by
      by_contra! hne
      have hhh : j*j < m := (Nat.mul_lt_mul_of_lt_of_lt hne (lt_of_not_ge hd)).trans_eq hp
      nlinarith
    rw [g_on_prefix hb (right_odd ((Nat.mul_comm _ _).trans hp) ho) hle]
  rw [one_mul] at he
  rw [fold_mul hb ho hm,he,add_sub_cancel_right]

theorem proj_fold_high {j X : ℕ} {b v : ArithmeticFunction ℝ}
    (hb : Agrees j b) (hx : X ≤ j^2)
    (hv : ∀ n : ℕ, n ≤ j → v n = 0) :
    proj X 1 (b*b*tau*v) = proj X 1 v := by
  rw [proj_one,proj_one]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hm,ho⟩ := mem_filter.mp hm
  exact fold_high hb (by omega) ((mem_Ioc.mp hm).2.trans hx) hv

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- The coefficient sum on an entire row is zero when its first
possible cofactor is already too large for the ambient interval. -/
theorem proj_tail_support (X H a : ℕ) (v : ArithmeticFunction ℝ)
    (hv : ∀ n : ℕ, n ≤ H → v n = 0) (ha : X < a*(H+1)) :
    proj X a (tau*v) = 0 := by
  unfold proj
  refine sum_eq_zero fun m hm => ?_
  have h := (mem_filter.mp hm).2.1
  have hle : m ≤ H := by
    by_contra! hh
    exact (not_le_of_gt ha) ((Nat.mul_le_mul_left a hh).trans h)
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun x hx => ?_
  obtain ⟨hp,h₀⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have hd : x.2 ∣ m := ⟨x.1,hp.symm.trans (Nat.mul_comm _ _)⟩
  rw [hv _ ((Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) hd).trans hle),mul_zero]

theorem tail_triangle {s : Finset ℕ} {b : ArithmeticFunction ℝ}
    (hs : ∀ d : ℕ, d ∉ s → b d = 0) (X H : ℕ) (v : ArithmeticFunction ℝ)
    (hv : ∀ n : ℕ, n ≤ H → v n = 0) :
    proj X 1 (b*b*tau*v) =
      ∑ d ∈ s, ∑ e ∈ s with d*e*(H+1) ≤ X,
        b d * b e * proj X (d*e) (tau*v) := by
  rw [mul_assoc (b*b) tau v,proj_mul_mul hs hs]
  refine sum_congr rfl fun d _ => ?_
  symm
  refine sum_subset (filter_subset _ _) fun e he h => ?_
  have hh : X < d*e*(H+1) := lt_of_not_ge (fun hl => h (mem_filter.mpr ⟨he,hl⟩))
  rw [proj_tail_support X H (d*e) v hv hh,mul_zero]

theorem triangle_high {j X : ℕ} {s : Finset ℕ} {b v : ArithmeticFunction ℝ}
    (hs : ∀ d : ℕ, d ∉ s → b d = 0) (hb : Agrees j b) (hx : X ≤ j^2)
    (hv : ∀ n : ℕ, n ≤ j → v n = 0) :
    (∑ d ∈ s, ∑ e ∈ s with d*e*(j+1) ≤ X,
      b d * b e * proj X (d*e) (tau*v)) = proj X 1 v := by
  rw [← tail_triangle hs X j v hv,proj_fold_high hb hx hv]

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- With the extra factor supported above H, the two Möbius ranges can
both be shortened. They need only cover products below the hyperbola
remaining after removing the third factor. -/
theorem fold_pair_cut {D E H m : ℕ} {b c : ArithmeticFunction ℝ}
    (hb : Agrees D b) (hc : Agrees E c) (ho : m%2 = 1)
    (hm : m < (D+1)*(E+1)*(H+1)) (v : ArithmeticFunction ℝ)
    (hv : ∀ n : ℕ, n ≤ H → v n = 0) :
    (b*c*tau*v) m = (g b*v) m + (g c*v) m - v m := by
  have he : (b*c*tau*v) m = ((g b + g c - 1)*v) m := by
    rw [← g_product,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
    refine sum_congr rfl fun x hx => ?_
    have hp := (Nat.mem_divisorsAntidiagonal.mp hx).1
    by_cases h : x.2 ≤ H
    · rw [hv _ h,mul_zero,mul_zero]
    have hlt : x.1 < (D+1)*(E+1) := by
      by_contra! hh
      exact (not_le_of_gt hm) ((Nat.mul_le_mul hh (lt_of_not_ge h)).trans_eq hp)
    rw [fold_pair hb hc (right_odd ((Nat.mul_comm _ _).trans hp) ho) hlt]
    rfl
  rw [he,sub_mul,add_mul,one_mul]
  rfl

theorem proj_fold_cut {D H X : ℕ} {b : ArithmeticFunction ℝ}
    (hb : Agrees D b) (hx : X < (D+1)^2*(H+1)) (v : ArithmeticFunction ℝ)
    (hv : ∀ n : ℕ, n ≤ H → v n = 0) :
    proj X 1 (b*b*tau*v) = 2*proj X 1 (g b*v) - proj X 1 v := by
  rw [sq] at hx
  rw [proj_one,proj_one,proj_one,two_mul,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hm,ho⟩ := mem_filter.mp hm
  exact fold_pair_cut hb hb (by omega) ((mem_Ioc.mp hm).2.trans_lt hx) v hv

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## Higher convolution orders -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

private def cutoffZero (M : ℕ) (u : ArithmeticFunction ℝ) : Prop :=
  ∀ n : ℕ, n%2 = 1 → n < M → u n = 0

private theorem cutoffZero_mul {M N : ℕ} {u v : ArithmeticFunction ℝ}
    (hu : cutoffZero M u) (hv : cutoffZero N v) : cutoffZero (M*N) (u*v) := by
  intro n ho hn
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun x hx => ?_
  have hp := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases h : x.1 < M
  · rw [hu _ (right_odd ((Nat.mul_comm _ _).trans hp) ho) h,zero_mul]
  have h₂ : x.2 < N := by
    by_contra! h₂
    exact (not_le_of_gt hn) ((Nat.mul_le_mul (le_of_not_gt h) h₂).trans_eq hp)
  rw [hv _ (right_odd hp ho) h₂,mul_zero]

private theorem cutoffZero_pow {M : ℕ} {u : ArithmeticFunction ℝ} (k : ℕ)
    (hu : cutoffZero M u) : cutoffZero (M^k) (u^k) := by
  induction k with
  | zero => intro n ho hn; rw [pow_zero] at hn; omega
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact cutoffZero_mul ih hu

private theorem cutoffZero_defect {D : ℕ} {b : ArithmeticFunction ℝ}
    (hb : Agrees D b) : cutoffZero (D+1) (1-g b) := by
  intro n ho hn
  exact sub_eq_zero.mpr (g_on_prefix hb ho (by omega)).symm

/-- k ordinary factors and one independently perturbed factor. The
additional cofactor v may vanish on any prescribed initial interval. -/
theorem order_zero {D E H X : ℕ} {b c v : ArithmeticFunction ℝ} (k : ℕ)
    (hb : Agrees D b) (hc : Agrees E c)
    (hv : ∀ n : ℕ, n ≤ H → v n = 0)
    (hx : X < (D+1)^k*(E+1)*(H+1)) :
    proj X 1 ((1-g b)^k*(1-g c)*v) = 0 := by
  have hz : cutoffZero (H+1) v := fun n _ hn => hv n (by omega)
  have h := cutoffZero_mul
    (cutoffZero_mul (cutoffZero_pow k (cutoffZero_defect hb)) (cutoffZero_defect hc)) hz
  rw [proj_one]
  refine sum_eq_zero fun n hn => ?_
  obtain ⟨hn,ho⟩ := mem_filter.mp hn
  exact h n (by omega) ((mem_Ioc.mp hn).2.trans_lt hx)

private def orderProjection (X : ℕ) : ArithmeticFunction ℝ →+ ℝ where
  toFun := proj X 1
  map_zero' := by simp [proj]
  map_add' := proj_add X 1

private theorem proj_negative_power (X n : ℕ) (w : ArithmeticFunction ℝ) :
    orderProjection X ((-1)^n*w) = (-1)^n * orderProjection X w := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hneg (x : ArithmeticFunction ℝ) : (-1)*x = -x := by ring
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc,hneg,neg_one_mul,map_neg,ih]

/-- Exact binomial identity for the projected signed products.
Order k+1 entails a k-fold repetition of b and one free choice of c. -/
theorem order_binomial {D E H X : ℕ} {b c v : ArithmeticFunction ℝ} (k : ℕ)
    (hb : Agrees D b) (hc : Agrees E c)
    (hv : ∀ n : ℕ, n ≤ H → v n = 0)
    (hx : X < (D+1)^k*(E+1)*(H+1)) :
    (∑ i ∈ range (k+1), (-1:ℝ)^i * (k.choose i:ℝ) *
      (proj X 1 ((g b)^i*v) - proj X 1 ((g b)^i*g c*v))) = 0 := by
  have he := order_zero k hb hc hv hx
  change orderProjection X ((1-g b)^k*(1-g c)*v) = 0 at he
  rw [show 1-g b = (-g b)+1 by ring,add_pow,sum_mul,sum_mul,map_sum] at he
  refine Eq.trans (sum_congr rfl (fun i _ => ?_)) he
  rw [show (-g b)^i * 1^(k-i) * (k.choose i:ArithmeticFunction ℝ) * (1-g c) * v =
      (k.choose i) • ((-1)^i * ((g b)^i*v - (g b)^i*g c*v)) by
        rw [one_pow,nsmul_eq_mul]; ring]
  rw [map_nsmul,proj_negative_power,map_sub,nsmul_eq_mul]
  change _ = (k.choose i:ℝ) * ((-1:ℝ)^i * (proj X 1 ((g b)^i*v) -
    proj X 1 ((g b)^i*g c*v)))
  ring

/-- The cofactor cutoff in the second-order fold is independent of
either inverse cutoff. -/
theorem order_two {D E H X : ℕ} {b c v : ArithmeticFunction ℝ}
    (hb : Agrees D b) (hc : Agrees E c)
    (hv : ∀ n : ℕ, n ≤ H → v n = 0)
    (hx : X < (D+1)*(E+1)*(H+1)) :
    proj X 1 v = proj X 1 (g b*v) + proj X 1 (g c*v) - proj X 1 (g b*g c*v) := by
  have h := order_binomial 1 hb hc hv (by simpa using hx)
  norm_num [sum_range_succ] at h
  linarith only [h]

theorem order_three {D H X : ℕ} {b c v : ArithmeticFunction ℝ}
    (hb : Agrees D b) (hc : Agrees D c)
    (hv : ∀ n : ℕ, n ≤ H → v n = 0)
    (hx : X < (D+1)^3*(H+1)) :
    proj X 1 v =
      2*proj X 1 (g b*v) + proj X 1 (g c*v) -
      proj X 1 ((g b)^2*v) - 2*proj X 1 (g b*g c*v) +
      proj X 1 ((g b)^2*g c*v) := by
  have h := order_binomial 2 hb hc hv (by rw [← pow_succ]; exact hx)
  norm_num [sum_range_succ,Nat.choose] at h
  linarith only [h]

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## Cutting off the lower prime powers -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- The prime-power contribution through D. -/
def low (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ D then vonMangoldt n else 0, by simp⟩

def high (D : ℕ) : ArithmeticFunction ℝ := vonMangoldt - low D

theorem low_apply (D n : ℕ) : low D n = if n ≤ D then vonMangoldt n else 0 := rfl

theorem high_zero (D n : ℕ) (hn : n ≤ D) : high D n = 0 := by
  change vonMangoldt n - low D n = 0
  rw [low_apply,if_pos hn,sub_self]

theorem low_support (D n : ℕ) (hn : n ∉ Icc 1 D) : low D n = 0 := by
  rw [low_apply]
  rw [mem_Icc] at hn
  by_cases h : n = 0
  · simp [h]
  exact if_neg (by omega)

def remainLog (D : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.log - (zeta : ArithmeticFunction ℝ) * low D

theorem remainLog_eq (D : ℕ) : remainLog D = (zeta : ArithmeticFunction ℝ) * high D := by
  rw [high,mul_sub,zeta_mul_vonMangoldt]
  rfl

theorem remainLog_apply (D n : ℕ) :
    remainLog D n = ∑ m ∈ n.divisors with D < m, vonMangoldt m := by
  rw [remainLog_eq,coe_zeta_mul_apply,sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : D < m
  · rw [if_pos h]
    change vonMangoldt m - low D m = _
    rw [low_apply,if_neg (not_le.mpr h),sub_zero]
  rw [if_neg h,high_zero D m (not_lt.mp h)]

theorem remainLog_zero (D n : ℕ) (hn : n ≤ D) : remainLog D n = 0 := by
  rw [remainLog_eq,coe_zeta_mul_apply]
  refine sum_eq_zero fun m hm => high_zero _ _ ?_
  obtain ⟨hd,h₀⟩ := Nat.mem_divisors.mp hm
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) hd).trans hn

private theorem psi6 (D : ℕ) : Chebyshev.psi D ≤ 6*(D:ℝ) := by
  refine (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg D)).trans
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg D))
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  push_cast
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem low_mass {D : ℕ} (hd : 1 ≤ D) : (∑ d ∈ Icc 1 D, |low D d|) ≤ 6*(D:ℝ) := by
  by_cases h : D = 0
  · exact False.elim (not_le_of_gt (show D < 1 by omega) hd)
  refine le_trans ?_ (psi6 D)
  rw [Chebyshev.psi,Nat.floor_natCast]
  have he : Ioc 0 D = Icc 1 D := by ext n; rw [mem_Ioc,mem_Icc]; omega
  rw [he]
  refine le_of_eq (sum_congr rfl fun n hn => ?_)
  rw [low_apply,if_pos (mem_Icc.mp hn).2,abs_of_nonneg vonMangoldt_nonneg]

theorem psiOne6 (D : ℕ) : psiOne D ≤ 6*(D:ℝ) := by
  refine le_trans ?_ (psi6 D)
  rw [psiOne,Chebyshev.psi,Nat.floor_natCast]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg)

theorem psiOne_nonneg (D : ℕ) : 0 ≤ psiOne D :=
  sum_nonneg (fun _ _ => vonMangoldt_nonneg)

theorem proj_low_eq {D X : ℕ} (h : D ≤ X) : proj X 1 (low D) = psiOne D := by
  rw [proj_one,psiOne]
  let s := fun t => (Ioc 0 t).filter (fun m : ℕ => m%4 = 1)
  have hs : s D ⊆ s X := filter_subset_filter _ (Ioc_subset_Ioc_right h)
  change (∑ m ∈ s X, low D m) = ∑ m ∈ s D, vonMangoldt m
  have he : (∑ m ∈ s D, low D m) = ∑ m ∈ s X, low D m := by
    refine sum_subset hs fun m hm he => ?_
    apply low_support
    intro hmem
    have hpos := (mem_Ioc.mp (mem_filter.mp hm).1).1
    exact he (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos,(mem_Icc.mp hmem).2⟩,(mem_filter.mp hm).2⟩)
  rw [← he]
  refine sum_congr rfl fun m hm => ?_
  exact if_pos (mem_Ioc.mp (mem_filter.mp hm).1).2

theorem proj_high_eq {D X : ℕ} (h : D ≤ X) :
    proj X 1 (high D) = psiOne X - psiOne D := by
  rw [high,proj_sub,proj_low_eq h,proj_one]
  rfl

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## GCD and divisor descriptions -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- The least common multiple of the integers through D. -/
def initialLCM (D : ℕ) : ℕ := (Icc 1 D).lcm _root_.id

theorem initialLCM_pos (D : ℕ) : 0 < initialLCM D := by
  refine Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr ?_)
  intro d hd
  exact (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hd).1)

private theorem primePow_lcm_either {p a b : ℕ} (hp : IsPrimePow p) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : p ∣ Nat.lcm a b) : p ∣ a ∨ p ∣ b := by
  have hle := (Nat.factorization_le_iff_dvd hp.ne_zero (Nat.lcm_ne_zero ha hb)).mpr h
  rw [Nat.factorization_lcm ha hb] at hle
  have he : p.factorization p.minFac ≤ a.factorization p.minFac ⊔ b.factorization p.minFac :=
    hle p.minFac
  have step (n : ℕ) (hn : p.factorization p.minFac ≤ n.factorization p.minFac) : p ∣ n := by
    have hpow : p.minFac ^ p.factorization p.minFac ∣ n :=
      (pow_dvd_pow p.minFac hn).trans (Nat.ordProj_dvd n p.minFac)
    rwa [hp.minFac_pow_factorization_eq] at hpow
  exact (le_max_iff.mp he).imp (step a) (step b)

/-- A prime power belongs to the divisor lattice of the LCM precisely
when its numerical value lies in the initial interval. -/
theorem primePow_dvd_initialLCM {p : ℕ} (hp : IsPrimePow p) (D : ℕ) :
    p ∣ initialLCM D ↔ p ≤ D := by
  constructor
  · induction D with
    | zero =>
      intro h
      rw [initialLCM,show Icc 1 0 = (∅ : Finset ℕ) by decide,lcm_empty] at h
      exact False.elim (hp.ne_one (Nat.dvd_one.mp h))
    | succ D ih =>
      intro h
      have he : initialLCM (D+1) = Nat.lcm (D+1) (initialLCM D) := by
        rw [initialLCM,show Icc 1 (D+1) = insert (D+1) (Icc 1 D) by
          ext i; rw [mem_Icc,mem_insert,mem_Icc]; omega,lcm_insert]
        rfl
      rw [he] at h
      rcases primePow_lcm_either hp (Nat.succ_ne_zero D) (initialLCM_pos D).ne' h with h|h
      · exact Nat.le_of_dvd (Nat.succ_pos D) h
      · exact Nat.le_succ_of_le (ih h)
  · intro h
    exact Finset.dvd_lcm (f := _root_.id) (mem_Icc.mpr ⟨hp.one_lt.le,h⟩)

theorem low_log_gcd (D : ℕ) {n : ℕ} (hn : 0 < n) :
    ((zeta : ArithmeticFunction ℝ)*low D) n = Real.log (Nat.gcd n (initialLCM D)) := by
  rw [coe_zeta_mul_apply,← vonMangoldt_sum,
    ← Nat.divisors_filter_dvd_of_dvd hn.ne' (Nat.gcd_dvd_left n (initialLCM D)),sum_filter]
  refine sum_congr rfl fun d hd => ?_
  simp only [low_apply,Nat.dvd_gcd_iff,and_iff_right (Nat.mem_divisors.mp hd).1]
  by_cases h : IsPrimePow d
  · simp only [primePow_dvd_initialLCM h D]
  · simp only [vonMangoldt_eq_zero_iff.mpr h,ite_self]

/-- No prime enumeration is needed in the folded logarithm. -/
theorem remainLog_gcd (D : ℕ) {n : ℕ} (hn : 0 < n) :
    remainLog D n = Real.log n - Real.log (Nat.gcd n (initialLCM D)) := by
  change ArithmeticFunction.log n - ((zeta : ArithmeticFunction ℝ)*low D) n = _
  rw [ArithmeticFunction.log_apply,low_log_gcd D hn]

theorem remainLog_quotient (D : ℕ) {n : ℕ} (hn : 0 < n) :
    remainLog D n = Real.log (↑(n / Nat.gcd n (initialLCM D) : ℕ) : ℝ) := by
  have hg : (↑(Nat.gcd n (initialLCM D)):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left _ hn).ne'
  rw [remainLog_gcd D hn,Nat.cast_div (Nat.gcd_dvd_left _ _) hg,
    Real.log_div (Nat.cast_ne_zero.mpr hn.ne') hg]

theorem doubleLog_apply (D n : ℕ) :
    (tau * high D) n = ∑ m ∈ n.divisors, remainLog D m := by
  rw [tau,mul_assoc,← remainLog_eq,coe_zeta_mul_apply]

theorem doubleLog_gcd (D n : ℕ) :
    (tau * high D) n = ∑ m ∈ n.divisors,
      Real.log (m:ℝ) - ∑ m ∈ n.divisors, Real.log (Nat.gcd m (initialLCM D)) := by
  rw [doubleLog_apply,← sum_sub_distrib]
  exact sum_congr rfl fun _ hm => remainLog_gcd D (Nat.pos_of_mem_divisors hm)

theorem doubleLog_vanish (D : ℕ) {n : ℕ} (h : n ∣ initialLCM D) :
    (tau * high D) n = 0 := by
  rw [doubleLog_apply]
  refine sum_eq_zero fun m hm => ?_
  have hd := (Nat.mem_divisors.mp hm).1.trans h
  rw [remainLog_gcd D (Nat.pos_of_mem_divisors hm),Nat.gcd_eq_left hd,sub_self]

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

theorem remainLog_nonneg (D n : ℕ) : 0 ≤ remainLog D n := by
  rw [remainLog_apply]
  exact sum_nonneg fun _ _ => vonMangoldt_nonneg

theorem remainLog_eq_zero_iff (D : ℕ) {n : ℕ} (hn : 0 < n) :
    remainLog D n = 0 ↔ n ∣ initialLCM D := by
  rw [remainLog_gcd D hn,sub_eq_zero]
  constructor
  · intro he
    by_contra h
    have hne : Nat.gcd n (initialLCM D) ≠ n := by
      intro heq
      exact h (heq ▸ Nat.gcd_dvd_right n (initialLCM D))
    have hg := lt_of_le_of_ne (Nat.gcd_le_left _ hn) hne
    have hl := Real.log_lt_log (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hn))
      (Nat.cast_lt.mpr hg)
    exact hl.ne he.symm
  · intro h
    rw [Nat.gcd_eq_left h]

theorem doubleLog_quotient (D n : ℕ) :
    (tau * high D) n = ∑ m ∈ n.divisors,
      Real.log (↑(m / Nat.gcd m (initialLCM D) : ℕ) : ℝ) := by
  rw [doubleLog_apply]
  exact sum_congr rfl fun _ hm => remainLog_quotient D (Nat.pos_of_mem_divisors hm)

theorem doubleLog_ge (D n : ℕ) :
    remainLog D n ≤ (tau * high D) n := by
  by_cases h : n = 0
  · simp [h]
  rw [doubleLog_apply]
  exact single_le_sum (fun d _ => remainLog_nonneg D d)
    (Nat.mem_divisors.mpr ⟨dvd_refl n,h⟩)

theorem doubleLog_nonneg (D n : ℕ) : 0 ≤ (tau * high D) n :=
  (remainLog_nonneg D n).trans (doubleLog_ge D n)

theorem doubleLog_eq_zero_iff (D : ℕ) {n : ℕ} (hn : 0 < n) :
    (tau * high D) n = 0 ↔ n ∣ initialLCM D := by
  refine ⟨fun h => ?_,doubleLog_vanish D⟩
  exact (remainLog_eq_zero_iff D hn).mp
    (le_antisymm ((doubleLog_ge D n).trans_eq h) (remainLog_nonneg D n))

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- The excess over the LCM threshold is superadditive under products. -/
theorem remainLog_mul_ge (D : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    remainLog D a + remainLog D b ≤ remainLog D (a*b) := by
  let c := initialLCM D
  have h : Nat.gcd (a*b) c ∣ Nat.gcd a c * Nat.gcd b c := by
    rw [Nat.gcd_comm (a*b),Nat.gcd_comm a,Nat.gcd_comm b]
    exact gcd_mul_dvd_mul_gcd c a b
  have hp (m : ℕ) : 0 < Nat.gcd m c := Nat.gcd_pos_of_pos_right m (initialLCM_pos D)
  have hh := Real.log_le_log (Nat.cast_pos.mpr (hp (a*b)))
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos (hp a) (hp b)) h))
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr (hp a).ne')
    (Nat.cast_ne_zero.mpr (hp b).ne')] at hh
  rw [remainLog_gcd D ha,remainLog_gcd D hb,remainLog_gcd D (Nat.mul_pos ha hb),
    Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr hb.ne')]
  dsimp [c] at hh
  linarith only [hh]

/-- Pairing complementary divisors saves a factor of two on every row. -/
theorem doubleLog_twice_le (D n : ℕ) :
    2*(tau * high D) n ≤ tau n * remainLog D n := by
  rw [doubleLog_apply,two_mul]
  nth_rw 1 [
    ← Nat.sum_divisorsAntidiagonal (fun i _ => remainLog D i)]
  rw [
    ← Nat.sum_divisorsAntidiagonal' (fun _ j => remainLog D j),← sum_add_distrib,
    tau,ArithmeticFunction.mul_apply,sum_mul]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have hp : x.1*x.2 ≠ 0 := he ▸ hn
  have ha := Nat.ne_zero_of_mul_ne_zero_left hp
  have hb := Nat.ne_zero_of_mul_ne_zero_right hp
  rw [natCoe_apply,natCoe_apply,zeta_apply_ne ha,zeta_apply_ne hb,Nat.cast_one,one_mul,one_mul,
    ← he]
  exact remainLog_mul_ge D (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## Local multiplicities and the nesting correction -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- Number of p-adic levels of p^k strictly above the cutoff D. -/
def excessLevels (D p k : ℕ) : ℕ := k - (initialLCM D).factorization p

theorem excessLevels_zero_iff {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (D : ℕ) :
    excessLevels D p k = 0 ↔ p^k ≤ D := by
  rw [excessLevels,Nat.sub_eq_zero_iff_le,
    ← hp.pow_dvd_iff_le_factorization (initialLCM_pos D).ne',
    primePow_dvd_initialLCM (show IsPrimePow (p^k) from ⟨p,k,hp.prime,hk,rfl⟩)]

theorem remainLog_prime_pow {p : ℕ} (hp : p.Prime) (D k : ℕ) :
    remainLog D (p^k) = (excessLevels D p k : ℝ) * Real.log p := by
  let a := (initialLCM D).factorization p
  have he : Nat.gcd (p^k) (initialLCM D) = p ^ min k a := by
    obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow hp).mp
      (Nat.gcd_dvd_left (p^k) (initialLCM D))
    apply Nat.dvd_antisymm
    · rw [he]
      have h : p^j ∣ initialLCM D := he ▸ Nat.gcd_dvd_right (p^k) (initialLCM D)
      exact pow_dvd_pow _ (le_min hj ((hp.pow_dvd_iff_le_factorization
        (initialLCM_pos D).ne').mp h))
    · exact Nat.dvd_gcd (pow_dvd_pow _ (min_le_left _ _))
        ((hp.pow_dvd_iff_le_factorization (initialLCM_pos D).ne').mpr (min_le_right _ _))
  rw [remainLog_gcd D (pow_pos hp.pos k),he,Nat.cast_pow,Nat.cast_pow,
    Real.log_pow,Real.log_pow,← sub_mul,← Nat.cast_sub (min_le_left k a)]
  have h : k - min k a = excessLevels D p k := by
    change k - min k a = k - a
    omega
  rw [h]

/-- A second divisor sum changes the p-adic multiplicity into a triangular number. -/
theorem doubleLog_prime_pow {p : ℕ} (hp : p.Prime) (D k : ℕ) :
    2*(tau * high D) (p^k) =
      (excessLevels D p k : ℝ) * ((excessLevels D p k : ℝ) + 1) * Real.log p := by
  rw [doubleLog_apply,Nat.sum_divisors_prime_pow hp]
  simp_rw [remainLog_prime_pow hp]
  induction k with
  | zero => simp [excessLevels]
  | succ k ih =>
    rw [sum_range_succ,mul_add,ih]
    by_cases h : k < (initialLCM D).factorization p
    · have he : excessLevels D p (k+1) = 0 := Nat.sub_eq_zero_of_le h
      have hh : excessLevels D p k = 0 := Nat.sub_eq_zero_of_le h.le
      simp [he,hh]
    · have he : excessLevels D p (k+1) = excessLevels D p k + 1 := by
        unfold excessLevels
        omega
      rw [he,Nat.cast_add,Nat.cast_one]
      ring

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

theorem remainLog_coprime (D : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) :
    remainLog D (a*b) = remainLog D a + remainLog D b := by
  let c := initialLCM D
  have he : Nat.gcd (a*b) c = Nat.gcd a c * Nat.gcd b c := by
    rw [Nat.gcd_comm (a*b),hab.gcd_mul c,Nat.gcd_comm c a,Nat.gcd_comm c b]
  have hp (m : ℕ) : 0 < Nat.gcd m c := Nat.gcd_pos_of_pos_right m (initialLCM_pos D)
  rw [remainLog_gcd D ha,remainLog_gcd D hb,remainLog_gcd D (Nat.mul_pos ha hb),
    he,Nat.cast_mul,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr ha.ne')
    (Nat.cast_ne_zero.mpr hb.ne'),Real.log_mul (Nat.cast_ne_zero.mpr (hp a).ne')
    (Nat.cast_ne_zero.mpr (hp b).ne')]
  dsimp [c]
  ring

theorem tau_card (n : ℕ) : tau n = (n.divisors.card : ℝ) := by
  rw [tau,coe_zeta_mul_apply]
  calc
    _ = ∑ _d ∈ n.divisors, (1:ℝ) := by
      refine sum_congr rfl fun d hd => ?_
      rw [natCoe_apply,zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne',Nat.cast_one]
    _ = _ := by simp

theorem tau_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    tau (p^k) = (k:ℝ)+1 := by
  rw [tau_card,Nat.divisors_prime_pow hp,card_map,card_range,Nat.cast_add,Nat.cast_one]

theorem tau_coprime {a b : ℕ} (hab : a.Coprime b) : tau (a*b) = tau a * tau b := by
  have hz : IsMultiplicative (zeta : ArithmeticFunction ℝ) :=
    isMultiplicative_zeta.natCast
  exact (hz.mul hz).map_mul_of_coprime hab

/-- Decompose complementary divisor choices at coprime factors. -/
theorem doubleLog_coprime (D : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) :
    (tau * high D) (a*b) =
      (tau * high D) a * tau b + tau a * (tau * high D) b := by
  rw [doubleLog_apply,doubleLog_apply,doubleLog_apply,tau_card,tau_card]
  calc
    _ = ∑ xy ∈ a.divisors ×ˢ b.divisors, (remainLog D xy.1 + remainLog D xy.2) := by
      symm
      refine sum_bij' (fun xy _ => xy.1 * xy.2) (fun d _ => (Nat.gcd d a,Nat.gcd d b))
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨x,y⟩ h
        obtain ⟨hx,hy⟩ := mem_product.mp h
        exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp hx).1
          (Nat.mem_divisors.mp hy).1,(Nat.mul_pos ha hb).ne'⟩
      · intro d _
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a,ha.ne'⟩,
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b,hb.ne'⟩⟩
      · rintro ⟨x,y⟩ h
        obtain ⟨hx,hy⟩ := mem_product.mp h
        have hc := (Nat.mem_divisors.mp hx).1
        have hd := (Nat.mem_divisors.mp hy).1
        change (Nat.gcd (x*y) a,Nat.gcd (x*y) b) = (x,y)
        rw [Nat.gcd_comm (x*y) a,Nat.gcd_comm (x*y) b,
          (hab.symm.of_dvd_left hd).gcd_mul_right_cancel_right x,
          (hab.of_dvd_left hc).gcd_mul_left_cancel_right y,
          Nat.gcd_eq_right hc,Nat.gcd_eq_right hd]
      · intro d hd
        exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).mpr (Nat.mem_divisors.mp hd).1
      · rintro ⟨x,y⟩ h
        obtain ⟨hx,hy⟩ := mem_product.mp h
        exact (remainLog_coprime D (Nat.pos_of_mem_divisors hx) (Nat.pos_of_mem_divisors hy)
          ((hab.of_dvd_left (Nat.mem_divisors.mp hx).1).of_dvd_right
            (Nat.mem_divisors.mp hy).1)).symm
    _ = _ := by
      rw [sum_product]
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      ring

theorem remainLog_valuation_sum (D n : ℕ) :
    remainLog D n = ∑ p ∈ n.primeFactors,
      (excessLevels D p (n.factorization p) : ℝ) * Real.log p := by
  change remainLog D n = n.factorization.sum
    (fun p k => (excessLevels D p k : ℝ) * Real.log p)
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  · simp
  · intro p k hp
    rw [hp.factorization_pow,Finsupp.sum_single_index (by simp [excessLevels]),
      remainLog_prime_pow hp]
  · intro a b ha hb hab ia ib
    rw [remainLog_coprime D (by omega) (by omega) hab,ia,ib,
      Nat.factorization_mul_of_coprime hab,
      Finsupp.sum_add_index_of_disjoint hab.disjoint_primeFactors]

/-- On each prime the average doubled layer counts ordered pairs of nested
levels, normalized by the number of possible local divisors. -/
theorem doubleLog_valuation_sum (D n : ℕ) :
    2*(tau*high D) n = tau n * ∑ p ∈ n.primeFactors,
      ((excessLevels D p (n.factorization p) : ℝ) *
        ((excessLevels D p (n.factorization p) : ℝ)+1) * Real.log p /
        ((n.factorization p : ℝ)+1)) := by
  change 2*(tau*high D) n = tau n * n.factorization.sum
    (fun p k => (excessLevels D p k : ℝ) * ((excessLevels D p k : ℝ)+1) *
      Real.log p / ((k:ℝ)+1))
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  · simp
  · intro p k hp
    rw [hp.factorization_pow,Finsupp.sum_single_index (by simp [excessLevels]),
      doubleLog_prime_pow hp,tau_prime_pow hp,mul_div_cancel₀ _ (by positivity)]
  · intro a b ha hb hab ia ib
    rw [doubleLog_coprime D (by omega) (by omega) hab,
      Nat.factorization_mul_of_coprime hab,
      Finsupp.sum_add_index_of_disjoint hab.disjoint_primeFactors,tau_coprime hab]
    rw [mul_add,← mul_assoc 2,mul_left_comm 2 (tau a),ia,ib]
    ring

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- The correction counts pairs of levels on opposite sides of the cutoff. -/
def levelCorrection (D p k : ℕ) : ℝ :=
  (excessLevels D p k : ℝ) * ((initialLCM D).factorization p : ℝ) *
    Real.log p / ((k:ℝ)+1)

theorem levelCorrection_nonneg (D k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ levelCorrection D p k := by
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  unfold levelCorrection
  positivity

theorem levelCorrection_zero_iff {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (D : ℕ) :
    levelCorrection D p k = 0 ↔ p ^ k ≤ D ∨ D < p := by
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hh : ((k:ℝ)+1) ≠ 0 := by positivity
  have hc : (initialLCM D).factorization p = 0 ↔ D < p := by
    rw [← Nat.not_le,← primePow_dvd_initialLCM hp.isPrimePow D]
    exact ⟨fun h hd => (hp.factorization_pos_of_dvd (initialLCM_pos D).ne' hd).ne' h,
      Nat.factorization_eq_zero_of_not_dvd⟩
  simp only [levelCorrection,div_eq_zero_iff,mul_eq_zero,Nat.cast_eq_zero,
    hl.ne',hh,or_false,excessLevels_zero_iff hp hk D,hc]

private theorem level_sub (D p k : ℕ) :
    (excessLevels D p k : ℝ) * Real.log p -
    (excessLevels D p k : ℝ) * ((excessLevels D p k : ℝ)+1) * Real.log p /
      ((k:ℝ)+1) = levelCorrection D p k := by
  by_cases h : (initialLCM D).factorization p ≤ k
  · unfold levelCorrection excessLevels
    rw [Nat.cast_sub h]
    field_simp
    ring
  · have he : excessLevels D p k = 0 := Nat.sub_eq_zero_of_le (not_le.mp h).le
    simp [levelCorrection,he]

theorem doubleLog_correction (D n : ℕ) :
    tau n * remainLog D n - 2*(tau * high D) n =
      tau n * ∑ p ∈ n.primeFactors, levelCorrection D p (n.factorization p) := by
  rw [doubleLog_valuation_sum,remainLog_valuation_sum,← mul_sub,← sum_sub_distrib]
  exact congrArg (tau n * ·) (sum_congr rfl fun _ _ => level_sub _ _ _)

/-- Equality in the paired divisor bound fails precisely when some prime
starts below the cutoff and has a power dividing n beyond the cutoff. -/
theorem doubleLog_eq_iff (D : ℕ) {n : ℕ} (hn : 0 < n) :
    2*(tau * high D) n = tau n * remainLog D n ↔
      ∀ p ∈ n.primeFactors, p ^ n.factorization p ≤ D ∨ D < p := by
  have ht : 0 < tau n := by
    rw [tau_card]
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl n,hn.ne'⟩⟩)
  rw [eq_comm,← sub_eq_zero,doubleLog_correction,mul_eq_zero,or_iff_right ht.ne',
    sum_eq_zero_iff_of_nonneg (fun p hp =>
      levelCorrection_nonneg D _ (Nat.prime_of_mem_primeFactors hp))]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  obtain ⟨hpr,hd,hne⟩ := Nat.mem_primeFactors.mp hp
  exact levelCorrection_zero_iff hpr (hpr.factorization_pos_of_dvd hne hd) D

theorem doubleLog_squarefree (D : ℕ) {n : ℕ} (hn : Squarefree n) :
    2*(tau * high D) n = tau n * remainLog D n := by
  refine (doubleLog_eq_iff D (Nat.pos_of_ne_zero hn.ne_zero)).mpr fun p hp => ?_
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_eq_one_of_squarefree hn hpr hd,pow_one]
  exact le_or_gt p D

theorem doubleLog_rough (D : ℕ) {n : ℕ} (hn : 0 < n)
    (h : ∀ p ∈ n.primeFactors, D < p) :
    2*(tau * high D) n = tau n * remainLog D n :=
  (doubleLog_eq_iff D hn).mpr fun p hp => Or.inr (h p hp)

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## Arbitrary local weights -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- Each accepted level of the prime p receives the local weight f(p). -/
def weightedAtom (f : ℕ → ℝ) (D n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, (excessLevels D p (n.factorization p) : ℝ) * f p

theorem weightedAtom_log (D n : ℕ) :
    weightedAtom (fun p => Real.log p) D n = remainLog D n :=
  (remainLog_valuation_sum D n).symm

theorem weightedAtom_coprime (f : ℕ → ℝ) (D : ℕ) {a b : ℕ} (hab : a.Coprime b) :
    weightedAtom f D (a*b) = weightedAtom f D a + weightedAtom f D b := by
  let w := fun p k => (excessLevels D p k : ℝ) * f p
  change (a*b).factorization.sum w = a.factorization.sum w + b.factorization.sum w
  rw [Nat.factorization_mul_of_coprime hab,
    Finsupp.sum_add_index_of_disjoint hab.disjoint_primeFactors]

theorem weightedAtom_prime_pow (f : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (D k : ℕ) :
    weightedAtom f D (p^k) = (excessLevels D p k : ℝ) * f p := by
  change (p^k).factorization.sum (fun q i => (excessLevels D q i : ℝ) * f q) = _
  rw [hp.factorization_pow,Finsupp.sum_single_index (by simp [excessLevels])]

private theorem weightedDivisors_prime_pow (f : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (D k : ℕ) :
    2*(∑ a ∈ (p^k).divisors, weightedAtom f D a) =
      (excessLevels D p k : ℝ) * ((excessLevels D p k : ℝ) + 1) * f p := by
  rw [Nat.sum_divisors_prime_pow hp]
  simp_rw [weightedAtom_prime_pow f hp]
  induction k with
  | zero => simp [excessLevels]
  | succ k ih =>
    rw [sum_range_succ,mul_add,ih]
    by_cases h : k < (initialLCM D).factorization p
    · have he : excessLevels D p (k+1) = 0 := Nat.sub_eq_zero_of_le h
      have hh : excessLevels D p k = 0 := Nat.sub_eq_zero_of_le h.le
      simp [he,hh]
    · have he : excessLevels D p (k+1) = excessLevels D p k + 1 := by
        unfold excessLevels
        omega
      rw [he,Nat.cast_add,Nat.cast_one]
      ring

private theorem weightedDivisors_coprime (f : ℕ → ℝ) (D : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) :
    (∑ t ∈ (a*b).divisors, weightedAtom f D t) =
      (∑ t ∈ a.divisors, weightedAtom f D t) * tau b +
        tau a * (∑ t ∈ b.divisors, weightedAtom f D t) := by
  rw [tau_card,tau_card]
  calc
    _ = ∑ xy ∈ a.divisors ×ˢ b.divisors, (weightedAtom f D xy.1 + weightedAtom f D xy.2) := by
      symm
      refine sum_bij' (fun xy _ => xy.1 * xy.2) (fun d _ => (Nat.gcd d a,Nat.gcd d b))
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨x,y⟩ h
        obtain ⟨hx,hy⟩ := mem_product.mp h
        exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp hx).1
          (Nat.mem_divisors.mp hy).1,(Nat.mul_pos ha hb).ne'⟩
      · intro d _
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a,ha.ne'⟩,
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b,hb.ne'⟩⟩
      · rintro ⟨x,y⟩ h
        obtain ⟨hx,hy⟩ := mem_product.mp h
        have hc := (Nat.mem_divisors.mp hx).1
        have hd := (Nat.mem_divisors.mp hy).1
        change (Nat.gcd (x*y) a,Nat.gcd (x*y) b) = (x,y)
        rw [Nat.gcd_comm (x*y) a,Nat.gcd_comm (x*y) b,
          (hab.symm.of_dvd_left hd).gcd_mul_right_cancel_right x,
          (hab.of_dvd_left hc).gcd_mul_left_cancel_right y,
          Nat.gcd_eq_right hc,Nat.gcd_eq_right hd]
      · intro d hd
        exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).mpr (Nat.mem_divisors.mp hd).1
      · rintro ⟨x,y⟩ h
        obtain ⟨hx,hy⟩ := mem_product.mp h
        exact (weightedAtom_coprime f D
          ((hab.of_dvd_left (Nat.mem_divisors.mp hx).1).of_dvd_right
            (Nat.mem_divisors.mp hy).1)).symm
    _ = _ := by
      rw [sum_product]
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      ring

/-- Averaging over divisors counts nested p-adic levels. This holds for
arbitrary local weights, even signed ones. -/
theorem weightedAtom_divisor_sum (f : ℕ → ℝ) (D n : ℕ) :
    (∑ a ∈ n.divisors, weightedAtom f D a) = tau n / 2 * ∑ p ∈ n.primeFactors,
      ((excessLevels D p (n.factorization p) : ℝ) *
        ((excessLevels D p (n.factorization p) : ℝ)+1) * f p /
        ((n.factorization p : ℝ)+1)) := by
  rw [div_mul_eq_mul_div,eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm _ (2:ℝ)]
  change 2*(∑ a ∈ n.divisors, weightedAtom f D a) = tau n * n.factorization.sum
    (fun p k => (excessLevels D p k : ℝ) * ((excessLevels D p k : ℝ)+1) *
      f p / ((k:ℝ)+1))
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  · simp
  · intro p k hp
    rw [hp.factorization_pow,Finsupp.sum_single_index (by simp [excessLevels]),
      weightedDivisors_prime_pow f hp,tau_prime_pow hp,mul_div_cancel₀ _ (by positivity)]
  · intro a b ha hb hab ia ib
    rw [weightedDivisors_coprime f D (by omega) (by omega) hab,
      Nat.factorization_mul_of_coprime hab,
      Finsupp.sum_add_index_of_disjoint hab.disjoint_primeFactors,tau_coprime hab]
    rw [mul_add,← mul_assoc 2,mul_left_comm 2 (tau a),ia,ib]
    ring

theorem excessLevels_zero_cut (p k : ℕ) : excessLevels 0 p k = k := by
  rw [excessLevels,initialLCM,show Icc 1 0 = (∅ : Finset ℕ) by decide,lcm_empty]
  simp

theorem weightedAtom_zero_cut (f : ℕ → ℝ) (n : ℕ) :
    weightedAtom f 0 n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * f p := by
  simp only [weightedAtom,excessLevels_zero_cut]

theorem weightedAtom_divisor_sum_zero_cut (f : ℕ → ℝ) (n : ℕ) :
    (∑ a ∈ n.divisors, weightedAtom f 0 a) = tau n / 2 * weightedAtom f 0 n := by
  rw [weightedAtom_divisor_sum,weightedAtom_zero_cut]
  refine congrArg (tau n / 2 * ·) (sum_congr rfl fun p _ => ?_)
  simp only [excessLevels_zero_cut]
  field_simp

/-- Logarithmic weight of one level of the normalized determinant. -/
def determinantWeight (p : ℕ) : ℝ := Real.log p / ((p:ℝ)-1)

theorem weightedAtom_determinant (n : ℕ) :
    weightedAtom determinantWeight 0 n = ∑ p ∈ n.primeFactors,
      (n.factorization p : ℝ) * Real.log p / ((p:ℝ)-1) := by
  rw [weightedAtom_zero_cut]
  exact sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm

theorem determinant_divisor_sum (n : ℕ) :
    (∑ a ∈ n.divisors, weightedAtom determinantWeight 0 a) =
      tau n / 2 * ∑ p ∈ n.primeFactors,
        (n.factorization p : ℝ) * Real.log p / ((p:ℝ)-1) := by
  rw [weightedAtom_divisor_sum_zero_cut,weightedAtom_determinant]

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## Cutoffs at the cube and fourth roots -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset
noncomputable section

/-- Integer cube root, computed with a finite upper bound. -/
def cube (X : ℕ) : ℕ := Nat.findGreatest (fun n => n^3 ≤ X) X

private theorem cube_self_le (n : ℕ) : n ≤ n^3 := by
  nlinarith [Nat.mul_le_mul_left n (show n ≤ n^2 by nlinarith)]

theorem cube_spec (X : ℕ) : cube X ^ 3 ≤ X ∧ X < (cube X + 1)^3 := by
  constructor
  · exact Nat.findGreatest_spec (P := fun n => n^3 ≤ X) (Nat.zero_le X) (by simp)
  · by_contra! h
    exact Nat.findGreatest_is_greatest (P := fun n => n^3 ≤ X)
      (Nat.lt_succ_self (cube X)) ((cube_self_le _).trans h) h

theorem cube_pos {X : ℕ} (hx : 1 ≤ X) : 1 ≤ cube X :=
  Nat.le_findGreatest (P := fun n => n^3 ≤ X) hx (by simpa using hx)

theorem cube_sq_le (j : ℕ) : cube (j^2) ≤ j := by
  let n := cube (j^2)
  have hnn : n^2 ≤ n^3 := by
    nlinarith [Nat.mul_le_mul_left n (show n ≤ n^2 by nlinarith)]
  have hn : n^2 ≤ j^2 := hnn.trans (cube_spec _).1
  change n ≤ j
  nlinarith

theorem cube_small {j M : ℕ} (h : cube (j^2) < M) : j ≤ M^3 :=
  (show j ≤ j^2 by nlinarith).trans
    ((cube_spec (j^2)).2.le.trans (Nat.pow_le_pow_left h 3))

theorem cube_real_le (j : ℕ) : (cube (j^2):ℝ) ≤ (j:ℝ) ^ (2/3:ℝ) := by
  have hc : (cube (j^2):ℝ)^3 ≤ (j:ℝ)^2 := by exact_mod_cast (cube_spec (j^2)).1
  have hp : ((j:ℝ) ^ (2/3:ℝ))^3 = (j:ℝ)^2 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg j)]
    norm_num
  by_contra! h
  have ht := pow_lt_pow_left₀ h (by positivity) (by decide : (3:ℕ) ≠ 0)
  linarith only [ht,hp,hc]
private theorem cube_thirds_step {x y : ℝ} (hx : 0 ≤ x) (hy : y = x+1) :
    (y ^ (2/3:ℝ) / y)^2 ≤ 3 * (y ^ (1/3:ℝ) - x ^ (1/3:ℝ)) := by
  let a := x ^ (1/3:ℝ)
  let b := y ^ (1/3:ℝ)
  have hy0 : 0 < y := by linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hab : a ≤ b := Real.rpow_le_rpow hx (by linarith) (by norm_num)
  have hax : a^3 = x := by
    unfold a
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have hby : b^3 = y := by
    unfold b
    rw [← Real.rpow_mul_natCast hy0.le]
    norm_num
  have h2 : y ^ (2/3:ℝ) = b^2 := by
    unfold b
    rw [← Real.rpow_mul_natCast hy0.le]
    norm_num
  have h3 : 1 ≤ (b-a) * (3*b^2) := by
    have h : b^2+b*a+a^2 ≤ 3*b^2 := by nlinarith
    calc
      1 = (b-a)*(b^2+b*a+a^2) := by nlinarith only [hax,hby,hy]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab)
  change _ ≤ 3 * (b-a)
  rw [h2,← hby]
  field_simp
  linarith only [h3]

theorem cube_energy {N : ℕ} (hn : 1 ≤ N) :
    (∑ j ∈ Icc 1 N, ((cube (j^2):ℝ)/j)^2) ≤ 3*(N:ℝ)^(1/3:ℝ) := by
  induction N, hn using Nat.le_induction with
  | base =>
    have hc : cube (1^2) = 1 := le_antisymm (cube_sq_le 1) (cube_pos (by norm_num))
    rw [Icc_self,sum_singleton,hc]
    norm_num
  | succ n _ ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hstep := cube_thirds_step (Nat.cast_nonneg n)
      (show (↑(n+1:ℕ):ℝ) = (n:ℝ)+1 by simp)
    have hdiv := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (cube_real_le (n+1)) (Nat.cast_nonneg (n+1))) 2
    linarith only [hstep,hdiv,ih]

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-- Two cutoffs that straddle the limit on a threefold product. -/
def Valid (X D H : ℕ) : Prop :=
  1 ≤ D ∧ D ≤ H ∧ D^2*H ≤ X ∧ X < (D+1)^2*(H+1)

theorem Valid.left {X D H : ℕ} (h : Valid X D H) : H ≤ X :=
  (Nat.le_mul_of_pos_left _ (Nat.pow_pos h.1)).trans h.2.2.1

theorem Valid.size {X D H : ℕ} (h : Valid X D H) : X < (H+1)^3 := by
  rw [show (H+1)^3 = (H+1)^2*(H+1) by ring]
  exact h.2.2.2.trans_le (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.succ_le_succ h.2.1) 2))

theorem Valid.below {X D H : ℕ} (h : Valid X D H) : D ≤ cube X :=
  Nat.le_findGreatest (P := fun n => n^3 ≤ X) (h.2.1.trans h.left) (by
    change D^3 ≤ X
    rw [pow_succ]
    exact (Nat.mul_le_mul_left _ h.2.1).trans h.2.2.1)

theorem Valid.above {X D H : ℕ} (h : Valid X D H) : cube X ≤ H := by
  by_contra! he
  exact (not_le.mpr h.size) ((Nat.pow_le_pow_left he 3).trans (cube_spec X).1)

theorem valid_cube {X : ℕ} (hx : 1 ≤ X) : Valid X (cube X) (cube X) := by
  refine ⟨cube_pos hx,le_rfl,?_,?_⟩
  · simpa only [pow_succ] using (cube_spec X).1
  · simpa only [pow_succ] using (cube_spec X).2

theorem valid_fourth_full {X : ℕ} (hx : 1 ≤ X) :
    Valid X (Nat.sqrt (Nat.sqrt X)) (Nat.sqrt X) := by
  have hp : 1 ≤ X.sqrt := Nat.le_sqrt.mpr hx
  refine ⟨Nat.le_sqrt.mpr hp,Nat.sqrt_le_self _,?_,?_⟩
  · rw [sq]
    exact (Nat.mul_le_mul_right _ (Nat.sqrt_le _)).trans (Nat.sqrt_le _)
  · rw [sq]
    exact (Nat.lt_succ_sqrt _).trans_le (Nat.mul_le_mul_right _ (Nat.lt_succ_sqrt _))

theorem valid_fourth {j : ℕ} (hj : 1 ≤ j) : Valid (j^2) (Nat.sqrt j) j := by
  have h := valid_fourth_full (X := j^2) (Nat.one_le_pow 2 j hj)
  rw [Nat.sqrt_eq'] at h
  exact h

end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## Progression discrepancies -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- Error in the undifferentiated progression sum of logarithms. -/
def Lerr (X d : ℕ) : ℝ :=
  proj X d ArithmeticFunction.log - linearModel X (Real.log X) d

theorem Lerr_bound {X d : ℕ} (hX : 1 ≤ X) (hd : d%2=1) :
    |Lerr X d| ≤ 10 * (1 + |Real.log ((X:ℝ)/d)|) := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ha : d%4 = 1 ∨ d%4 = 3 := by omega
  have h := progression_error ha (div_pos hx hd0) (d := 1) zero_lt_one (Or.inr le_rfl)
  have hm : ((X:ℝ)/d)/4 * (Real.log ((X:ℝ)/d) - 1) =
      linearModel X (Real.log X) d := by
    rw [Real.log_div hx.ne' hd0.ne',linearModel]
    ring
  simp only [Real.log_one,sub_zero,mul_zero,add_zero,div_one,
    Nat.floor_div_natCast,Nat.floor_natCast,hm] at h
  rw [Lerr,proj_odd_div hd]
  simpa only [log_apply] using h

theorem Lerr_cube {D X d : ℕ} (hD : 1 ≤ D) (hx : D^3 ≤ X) (hx' : X < (D+1)^3)
    (hd : d%2=1) (hu : d ≤ 45*D) :
    |Lerr X d| ≤ 600 * (D:ℝ) := by
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hX : 1 ≤ X := (Nat.one_le_pow 3 D hD).trans hx
  have hX' : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd1 : (d:ℝ) ≤ 45*D := by exact_mod_cast hu
  have hx1 : (X:ℝ) ≤ ((D:ℝ)+1)^3 := by exact_mod_cast hx'.le
  have hlogX : Real.log X ≤ 3*(D:ℝ) := by
    refine (Real.log_le_log (zero_lt_one.trans_le hX') hx1).trans ?_
    rw [Real.log_pow]
    push_cast
    linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < (D:ℝ)+1)]
  have hlogd : Real.log d ≤ 45*(D:ℝ) :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hd')).trans (by linarith only [hd1])
  refine (Lerr_bound hX hd).trans ?_
  rw [Real.log_div (zero_lt_one.trans_le hX').ne' (zero_lt_one.trans_le hd').ne']
  have hh : |Real.log X - Real.log d| ≤ 45*(D:ℝ) := by
    rw [abs_le]
    constructor <;> linarith only [hlogX,hlogd,Real.log_nonneg hX',Real.log_nonneg hd',hD']
  linarith only [hh,hD']

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- The exact discrepancy of a residue count at an odd multiplier. -/
def delta (X d : ℕ) : ℝ :=
  proj X d (zeta : ArithmeticFunction ℝ) - (X:ℝ)/(4*d)

private theorem residue_count {a : ℕ} (ha : a = 1 ∨ a = 3) (M : ℕ) :
    ((Ioc 0 M).filter (fun n => n%4 = a)).card = (M+4-a)/4 := by
  rw [← card_range ((M+4-a)/4)]
  refine card_bij' (fun n _ => n/4) (fun m _ => 4*m+a) ?_ ?_ ?_ ?_
  all_goals simp only [mem_filter,mem_Ioc,mem_range]; intros; omega

theorem proj_zeta_count (X : ℕ) {d : ℕ} (hd : d%2 = 1) :
    proj X d (zeta : ArithmeticFunction ℝ) = (↑((X/d+4-d%4)/4:ℕ):ℝ) := by
  rw [proj_odd_div hd]
  have ha : d%4 = 1 ∨ d%4 = 3 := by omega
  calc
    _ = ∑ _m ∈ Ioc 0 (X/d) with _m%4 = d%4, (1:ℝ) := by
      refine sum_congr rfl fun m hm => ?_
      rw [natCoe_apply,zeta_apply_ne (mem_Ioc.mp (mem_filter.mp hm).1).1.ne',Nat.cast_one]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one,residue_count ha]

theorem delta_le (X : ℕ) {d : ℕ} (hd : d%2 = 1) : |delta X d| ≤ 1 := by
  have hd0 : 0 < d := by omega
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd0
  let M : ℕ := X/d
  let K : ℕ := (M+4-d%4)/4
  have hl : (M:ℝ) ≤ (X:ℝ)/d := by
    rw [le_div_iff₀ hd']
    exact_mod_cast Nat.div_mul_le_self X d
  have hu : (X:ℝ)/d < (M:ℝ)+1 := by
    rw [div_lt_iff₀ hd']
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd0).mp (Nat.lt_succ_self (X/d))
  have hM : 0 ≤ M := Nat.zero_le M
  have h₁ : 4*(K:ℝ) ≤ M+4 := by exact_mod_cast (show 4*K ≤ M+4 by omega)
  have h₂ : (M:ℝ)+1 ≤ 4*K+4 := by exact_mod_cast (show M+1 ≤ 4*K+4 by omega)
  rw [delta, proj_zeta_count X hd, show (X:ℝ)/(4*d) = (X:ℝ)/d/4 by ring]
  change |(K:ℝ) - (X:ℝ)/d/4| ≤ 1
  rw [abs_le]
  constructor <;> linarith only [hl,hu,h₁,h₂]

theorem delta_gap {j : ℕ} (hj : 1 ≤ j) :
    1/45 ≤ |delta (j^2) (triBase j) - delta (j^2) (triBase j+4)| := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h₁ : triBase j % 2 = 1 := by unfold triBase; omega
  have h₂ : (triBase j+4) % 2 = 1 := by omega
  let x := (j:ℝ)^2 / ((4*j+1)*(4*j+5))
  have hl : 1/45 ≤ x := by
    unfold x
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hu : x ≤ 1/16 := by
    unfold x
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have he : ((j^2:ℕ):ℝ)/(4*(triBase j:ℝ)) -
      ((j^2:ℕ):ℝ)/(4*((triBase j+4:ℕ):ℝ)) = x := by
    unfold x triBase
    push_cast
    rw [show 4*(j:ℝ)+1+4 = 4*j+5 by ring]
    field_simp
    ring
  rw [delta,delta,sub_sub_sub_comm,he,proj_zeta_count _ h₁,proj_zeta_count _ h₂]
  suffices ∀ a b : ℕ, 1/45 ≤ |(a:ℝ)-b-x| from this _ _
  intro a b
  by_cases hab : a ≤ b
  · exact le_trans (by linarith only [hl,(Nat.cast_le (α := ℝ)).mpr hab] :
      (1:ℝ)/45 ≤ -((a:ℝ)-b-x)) (neg_le_abs _)
  · have hba : (b:ℝ)+1 ≤ a := by exact_mod_cast (show b+1 ≤ a by omega)
    exact le_trans (by linarith only [hu,hba] :
      (1:ℝ)/45 ≤ (a:ℝ)-b-x) (le_abs_self _)

theorem projected_delta {s : Finset ℕ} {b : ℕ → ℝ} (h : Balanced s b) (X a : ℕ) :
    (∑ d ∈ s, b d * proj X (a*d) (zeta : ArithmeticFunction ℝ)) =
      ∑ d ∈ s, b d * delta X (a*d) := by
  have hm (d : ℕ) : b d * ((X:ℝ)/(4*↑(a*d:ℕ))) =
      (X:ℝ)/(4*a) * (b d / d) := by
    simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
    ring
  simp only [delta,mul_sub,hm,sum_sub_distrib,← mul_sum,h.1,mul_zero,sub_zero]

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

theorem proj_even (X : ℕ) {a : ℕ} (ha : a%2 = 0) (f : ArithmeticFunction ℝ) :
    proj X a f = 0 := by
  unfold proj
  refine sum_eq_zero fun m hm => False.elim ?_
  have h₁ := (mem_filter.mp hm).2.2
  have h₂ : a*m%2 = 0 := by rw [Nat.mul_mod,ha]; simp
  omega

theorem sum_delta_bound {s : Finset ℕ} {b : ℕ → ℝ} (ho : ∀ d ∈ s, d%2=1)
    (X : ℕ) {a : ℕ} (ha : a%2=1) :
    |∑ d ∈ s, b d * delta X (a*d)| ≤ ∑ d ∈ s, |b d| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  rw [abs_mul]
  have h : (a*d)%2 = 1 := by rw [Nat.mul_mod,ha,ho _ hd]
  exact mul_le_of_le_one_right (abs_nonneg _) (delta_le X h)

theorem proj_g_bound {s : Finset ℕ} {b : ArithmeticFunction ℝ}
    (hs : ∀ d, d ∉ s → b d = 0) (ho : ∀ d ∈ s, d%2=1) (hb : Balanced s b)
    (X : ℕ) {a : ℕ} (ha : 0 < a) :
    |proj X a (b * (zeta : ArithmeticFunction ℝ))| ≤ ∑ d ∈ s, |b d| := by
  by_cases h : a%2=1
  · rw [proj_mul hs X a ha,projected_delta hb]
    exact sum_delta_bound ho X h
  · rw [proj_even X (by omega : a%2=0),abs_zero]
    exact sum_nonneg (fun _ _ => abs_nonneg _)

theorem sum_abs_le_cost (s : Finset ℕ) (b : ℕ → ℝ) (j : ℕ) :
    ∑ d ∈ s, |b d| ≤ ∑ d ∈ s, |b d| * cost j d := by
  refine sum_le_sum fun d _ => ?_
  exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## Calibrated support -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

theorem support_cap_pos {D : ℕ} (hD : 1 ≤ D) (d : ℕ) (hd : d ∈ supportSet D) :
    d ≤ 45*D := by
  simp only [supportSet,triSet,triBase,mem_insert,core,mem_filter,mem_Icc] at hd
  omega

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## The matrix and its linear estimate -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- The single and iterated divisor layers at the two matrix indices. -/
def line (X H d : ℕ) : ℝ := proj X d (remainLog H)
def pair (X H d e : ℕ) : ℝ := proj X (d*e) (tau * high H)

/-- Take a rank-one matrix minus the pair kernel before applying the signs. -/
def centered (X H d e : ℕ) : ℝ :=
  2/(X:ℝ) * line X H d * line X H e - pair X H d e

theorem centered_symm (X H d e : ℕ) : centered X H d e = centered X H e d := by
  rw [centered,centered,pair,pair,Nat.mul_comm d e]
  ring

def projection (X D H : ℕ) : ℝ :=
  ∑ d ∈ supportSet D, coeff D d * line X H d

def corr (X D H : ℕ) : ℝ :=
  ∑ d ∈ supportSet D, ∑ e ∈ supportSet D,
    coeff D d * coeff D e * centered X H d e

def mass (D : ℕ) : ℝ := ∑ d ∈ supportSet D, |coeff D d|

theorem mass_bound {D : ℕ} (hd : 1 ≤ D) : mass D ≤ 137702 * (D:ℝ) :=
  (sum_abs_le_cost _ _ D).trans (coeff_cost hd)

theorem mass_pos (D : ℕ) : 0 ≤ mass D := sum_nonneg fun _ _ => abs_nonneg _

theorem finite_supported (D d : ℕ) (h : d ∉ supportSet D) : finiteCoeff D d = 0 :=
  if_neg h

theorem finite_on (D d : ℕ) (h : d ∈ supportSet D) : finiteCoeff D d = coeff D d :=
  if_pos h

theorem finite_balance (D : ℕ) : Balanced (supportSet D) (finiteCoeff D) := by
  obtain ⟨hu,hv⟩ := coeff_balanced D
  constructor
  · rw [← hu]
    exact sum_congr rfl fun d hd => by rw [finite_on D d hd]
  · rw [← hv]
    exact sum_congr rfl fun d hd => by rw [finite_on D d hd]

theorem projection_expand (X D H : ℕ) :
    proj X 1 (g (finiteCoeff D) * high H) = projection X D H := by
  rw [g,mul_assoc,← remainLog_eq,proj_mul (finite_supported D) X 1 zero_lt_one]
  refine sum_congr rfl fun d hd => ?_
  rw [one_mul,finite_on D d hd,line]

theorem low_correlation {X D H : ℕ} (h : Valid X D H) :
    |proj X 1 (g (finiteCoeff D) * low H)| ≤ 6*(H:ℝ)*mass D := by
  rw [mul_comm,proj_mul (low_support H) X 1 zero_lt_one]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (∑ d ∈ supportSet D, |finiteCoeff D d|) = mass D :=
    sum_congr rfl fun d hd => by rw [finite_on D d hd]
  calc
    _ ≤ ∑ a ∈ Icc 1 H, |low H a| * mass D := by
      refine sum_le_sum fun a ha => ?_
      rw [abs_mul,one_mul,← he]
      exact mul_le_mul_of_nonneg_left (proj_g_bound (finite_supported D) (support_odd D)
        (finite_balance D) X (mem_Icc.mp ha).1) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (low_mass (h.1.trans h.2.1)) (mass_pos D)

/-- The old calibrated inverse is used on a shorter interval. No new
moment equations need to be solved. -/
theorem projection_error {X D H : ℕ} (h : Valid X D H) :
    |projection X D H - (X:ℝ)/2| ≤ 606*(H:ℝ)*mass D := by
  have hep : proj X 1 (g (finiteCoeff D) * vonMangoldt) - (X:ℝ)/2 =
      ∑ d ∈ supportSet D, coeff D d * Lerr X d := by
    rw [g,mul_assoc,zeta_mul_vonMangoldt,proj_mul (finite_supported D) X 1 zero_lt_one]
    have he := balanced_linear (coeff_balanced D) X (Real.log X)
    rw [← he,← sum_sub_distrib]
    refine sum_congr rfl fun d hd => ?_
    rw [one_mul,finite_on D d hd,Lerr,mul_sub]
  have hem : |proj X 1 (g (finiteCoeff D) * vonMangoldt) - (X:ℝ)/2| ≤
      600*(H:ℝ)*mass D := by
    rw [hep]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mass,mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [abs_mul,mul_comm (600 * (H:ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hx := cube_spec X
    have hc := h.1.trans h.below
    have he := Lerr_cube hc hx.1 hx.2 (support_odd D d hd)
      ((support_cap_pos h.1 d hd).trans (Nat.mul_le_mul_left 45 h.below))
    exact he.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.above) (by norm_num))
  rw [← projection_expand,high,mul_sub,proj_sub,sub_right_comm]
  refine (abs_sub _ _).trans ?_
  linarith only [hem,low_correlation h]

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## A lower estimate for the pivot -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- The floor-weighted low prime-power mass counts log(H!). -/
theorem low_floor (H : ℕ) :
    (∑ a ∈ Icc 1 H, low H a * ((H/a:ℕ):ℝ)) = ∑ n ∈ Icc 1 H, Real.log n := by
  calc
    _ = ∑ a ∈ Icc 1 H, ∑ _m ∈ Icc 1 (H/a), vonMangoldt a := by
      refine sum_congr rfl fun a ha => ?_
      rw [low_apply,if_pos (mem_Icc.mp ha).2,sum_const,Nat.card_Icc,Nat.add_sub_cancel,
        nsmul_eq_mul,mul_comm]
    _ = ∑ n ∈ Icc 1 H, ∑ a ∈ n.divisors, vonMangoldt a := by
      rw [sum_sigma' (σ := fun _ : ℕ => ℕ),sum_sigma' (σ := fun _ : ℕ => ℕ)]
      refine sum_bij' (fun x _ => ⟨x.1*x.2,x.1⟩) (fun y _ => ⟨y.2,y.1/y.2⟩)
        ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨a,m⟩ h
        simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at h ⊢
        obtain ⟨⟨ha,_⟩,hm,hle⟩ := h
        have hpos := Nat.mul_pos ha hm
        have hu := (Nat.le_div_iff_mul_le ha).mp hle
        rw [Nat.mul_comm m a] at hu
        exact ⟨⟨hpos,hu⟩,dvd_mul_right a m,hpos.ne'⟩
      · rintro ⟨n,a⟩ h
        simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at h ⊢
        obtain ⟨⟨hn,hle⟩,ha,_⟩ := h
        have hle' := Nat.le_of_dvd hn ha
        have ha' : 0 < a := Nat.pos_of_dvd_of_pos ha hn
        exact ⟨⟨ha',hle'.trans hle⟩,Nat.div_pos hle' ha',Nat.div_le_div_right hle⟩
      · rintro ⟨a,m⟩ h
        have ha := (mem_Icc.mp (mem_sigma.mp h).1).1
        simp only [Nat.mul_div_cancel_left m (show 0 < a from ha)]
      · rintro ⟨n,a⟩ h
        have ha := (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
        simp only [Nat.mul_div_cancel' (show a ∣ n from ha)]
    _ = _ := sum_congr rfl (fun _ _ => vonMangoldt_sum)

theorem low_reciprocal {H : ℕ} (hH : 1 ≤ H) :
    (∑ a ∈ Icc 1 H, low H a / (a:ℝ)) ≤ Real.log H + 6 := by
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  apply le_of_mul_le_mul_left _ hH'
  rw [mul_sum]
  calc
    _ ≤ ∑ a ∈ Icc 1 H, (low H a * (↑(H/a:ℕ):ℝ) + |low H a|) := by
      refine sum_le_sum fun a ha => ?_
      have ha₀ : 0 < a := (mem_Icc.mp ha).1
      have ha' : 0 < (a:ℝ) := by exact_mod_cast ha₀
      have hu : (H:ℝ)/a ≤ (↑(H/a:ℕ):ℝ)+1 := by
        refine le_of_lt ((div_lt_iff₀ ha').mpr ?_)
        exact_mod_cast (Nat.div_lt_iff_lt_mul ha₀).mp (Nat.lt_succ_self (H/a))
      have h₀ : 0 ≤ low H a := by
        rw [low_apply,if_pos (mem_Icc.mp ha).2]
        exact vonMangoldt_nonneg
      rw [abs_of_nonneg h₀]
      rw [show (H:ℝ) * (low H a / a) = low H a * ((H:ℝ)/a) by ring]
      linarith only [mul_le_mul_of_nonneg_left hu h₀]
    _ ≤ _ := by
      rw [sum_add_distrib,low_floor]
      have hlog : (∑ n ∈ Icc 1 H, Real.log n) ≤ (H:ℝ)*Real.log H := by
        calc
          _ ≤ ∑ _n ∈ Icc 1 H, Real.log H := by
            refine sum_le_sum fun n hn => Real.log_le_log ?_ (Nat.cast_le.mpr (mem_Icc.mp hn).2)
            exact_mod_cast (mem_Icc.mp hn).1
          _ = _ := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      linarith only [hlog,low_mass hH]

private theorem proj_zeta_upper (X t : ℕ) :
    proj X t (zeta : ArithmeticFunction ℝ) ≤ (X:ℝ)/(4*t) + 1 := by
  by_cases ht : t%2 = 1
  · have he := (abs_le.mp (delta_le X ht)).2
    unfold delta at he
    linarith
  · rw [proj_even X (show t%2 = 0 by omega)]
    positivity

theorem low_line_bound {H : ℕ} (hH : 1 ≤ H) (X : ℕ) {d : ℕ} (hd : d%2=1) :
    proj X d ((zeta : ArithmeticFunction ℝ)*low H) ≤
      (X:ℝ)/(4*d)*(Real.log H + 6) + 6*H := by
  rw [mul_comm,proj_mul (low_support H) _ _ (by omega)]
  calc
    _ ≤ ∑ a ∈ Icc 1 H, ((X:ℝ)/(4*d)*(low H a/a) + |low H a|) := by
      refine sum_le_sum fun a ha => ?_
      have h₀ : 0 ≤ low H a := by
        rw [low_apply,if_pos (mem_Icc.mp ha).2]
        exact vonMangoldt_nonneg
      refine (mul_le_mul_of_nonneg_left (proj_zeta_upper X (d*a)) h₀).trans_eq ?_
      rw [abs_of_nonneg h₀,Nat.cast_mul]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (low_reciprocal hH) (by positivity))
        (low_mass hH)

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
noncomputable section

/-- In the short divisor range the surviving logarithmic row is large.
The error is paid for by the separation of the two cutoffs. -/
theorem line_lower_wide {X D H d : ℕ} (h : Valid X D H) (hd : d%2=1) (hdD : d ≤ 5*D)
    (hlog : 32 ≤ Real.log D) : (X:ℝ)/(8*d)*Real.log D ≤ line X H d := by
  have hD := h.1
  have hH := hD.trans h.2.1
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hx : (D:ℝ)^2 * H ≤ X := by exact_mod_cast h.2.2.1
  have hd' : (d:ℝ) ≤ 5*D := by exact_mod_cast hdD
  have hbig : (32768:ℝ) ≤ D := by
    by_contra! hh
    have hl := Real.log_le_log (zero_lt_one.trans_le hD') hh.le
    rw [show (32768:ℝ) = 2^(15:ℕ) by norm_num,Real.log_pow] at hl
    push_cast at hl
    linarith only [hl,hlog,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hf : 4096*(H:ℝ) ≤ (X:ℝ)/d := by
    rw [le_div_iff₀ hd₀,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (show 4096*(d:ℝ) ≤ (D:ℝ)^2 by nlinarith) (by positivity)).trans hx
  have hL : Real.log D - 4 ≤ Real.log X - Real.log d - Real.log H := by
    have h₁ := Real.log_le_log (by positivity) hx
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at h₁
    push_cast at h₁
    have h₂ := Real.log_le_log hd₀ hd'
    rw [Real.log_mul (by norm_num : (5:ℝ) ≠ 0) (by positivity)] at h₂
    linarith only [h₁,h₂,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]
  have hlogproj : |Lerr X d| ≤ 600*(H:ℝ) := by
    have hh := cube_spec X
    exact (Lerr_cube (hD.trans h.below) hh.1 hh.2 hd
      (show d ≤ 45*cube X by have := h.below; omega)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.above) (by norm_num))
  have hlogproj' := (abs_le.mp hlogproj).1
  unfold Lerr linearModel at hlogproj'
  rw [line,remainLog,proj_sub]
  have hn : 0 ≤ (X:ℝ)/(4*d) := by positivity
  have hfy : 4096*(H:ℝ) ≤ 4 * ((X:ℝ)/(4*d)) := by
    rw [show 4 * ((X:ℝ)/(4*d)) = (X:ℝ)/d by ring]
    exact hf
  rw [show (X:ℝ)/(8*d) = ((X:ℝ)/(4*d))/2 by ring]
  linarith only [hlogproj',low_line_bound hH X hd,hfy,
    mul_le_mul_of_nonneg_left hL hn, mul_le_mul_of_nonneg_left hlog hn, hn]

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## Bounds on the pair entries -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

theorem proj_high_upper {X H a : ℕ} (ha : 0 < a) :
    proj X a (high H) ≤ 6*((X/a : ℕ) : ℝ) := by
  have hv : (∑ d ∈ Icc 1 (X/a), |low (X/a) d|) ≤ 6*((X/a : ℕ) : ℝ) := by
    by_cases h : X/a = 0
    · simp [h]
    exact low_mass (Nat.one_le_iff_ne_zero.mpr h)
  unfold proj
  refine le_trans ?_ hv
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f := fun n => |low (X/a) n|) (s := (Ioc 0 X).filter (fun m => a*m ≤ X ∧ a*m%4 = 1))
    (fun m hm => ?_) (fun _ _ _ => abs_nonneg _))
  · refine sum_le_sum fun m hm => ?_
    have h := (mem_filter.mp hm).2.1
    rw [low_apply,if_pos ((Nat.le_div_iff_mul_le ha).mpr ((Nat.mul_comm m a).trans_le h)),
      abs_of_nonneg vonMangoldt_nonneg]
    change vonMangoldt m - low H m ≤ vonMangoldt m
    rw [low_apply]
    split <;> exact sub_le_self _ (by first | exact vonMangoldt_nonneg | exact le_rfl)
  · obtain ⟨hm,h,_⟩ := mem_filter.mp hm
    exact mem_Icc.mpr ⟨(mem_Ioc.mp hm).1,
      (Nat.le_div_iff_mul_le ha).mpr ((Nat.mul_comm m a).trans_le h)⟩

private theorem tau_count (t : ℕ) : 0 ≤ tau t ∧ tau t ≤ t := by
  have ht : tau t = (t.divisors.card : ℝ) := by
    rw [tau,coe_zeta_mul_apply]
    calc
      _ = ∑ _d ∈ t.divisors, (1:ℝ) := by
        refine sum_congr rfl fun d hd => ?_
        rw [natCoe_apply,zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne',Nat.cast_one]
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]
  rw [ht]
  refine ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ?_⟩
  have hs : t.divisors ⊆ Ioc 0 t := by
    intro d hd
    obtain ⟨h,h₀⟩ := Nat.mem_divisors.mp hd
    exact mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) h⟩
  simpa using card_le_card hs

/-- For a large product of the row indices, the cofactor multiplying the
high von Mangoldt factor lies below nine. -/
theorem pair_small_cofactor {X H d e : ℕ} (ha : 0 < d*e)
    (hx : X < d*e*9*(H+1)) :
    pair X H d e = ∑ t ∈ Icc 1 8, tau t * proj X (d*e*t) (high H) := by
  let b : ArithmeticFunction ℝ := ⟨fun n => if n ∈ Icc 1 8 then tau n else 0, by simp⟩
  have hb (n : ℕ) : b n = if n ∈ Icc 1 8 then tau n else 0 := rfl
  have hs (n : ℕ) (hn : n ∉ Icc 1 8) : b n = 0 := by rw [hb,if_neg hn]
  calc
    pair X H d e = proj X (d*e) (b * high H) := by
      unfold pair proj
      refine sum_congr rfl fun m hm => ?_
      rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
      refine sum_congr rfl fun x hx' => ?_
      rw [hb]
      split
      · rfl
      next hn =>
        obtain ⟨hp,h₀⟩ := Nat.mem_divisorsAntidiagonal.mp hx'
        have ht : x.1 ≠ 0 := Nat.ne_zero_of_mul_ne_zero_left (hp ▸ h₀)
        rw [mem_Icc] at hn
        have hv : x.2 ≤ H := by
          by_contra! hv
          have hh := Nat.mul_le_mul (Nat.mul_le_mul_left (d*e)
            (show 9 ≤ x.1 by omega)) hv
          rw [Nat.mul_assoc (d*e) x.1, hp] at hh
          exact (not_le_of_gt hx) (hh.trans (mem_filter.mp hm).2.1)
        rw [high_zero H x.2 hv,mul_zero,mul_zero]
    _ = _ := by
      rw [proj_mul hs X _ ha]
      refine sum_congr rfl fun t ht => ?_
      rw [hb,if_pos ht]

theorem pair_upper_half {X D H d e : ℕ} (h : Valid X D H) (hd : D ≤ 2*d) (he : D ≤ 2*e) :
    pair X H d e ≤ 864*(H:ℝ) := by
  have hh := h.1.trans h.2.1
  have hD := h.1
  have ha : 0 < d*e := Nat.mul_pos (by omega) (by omega)
  have hx : X < d*e*9*(H+1) := by
    refine h.2.2.2.trans_le (Nat.mul_le_mul_right _ ?_)
    rw [sq,show d*e*9 = 3*d*(3*e) by ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hx' : X ≤ d*e*(18*H) := by
    refine hx.le.trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [pair_small_cofactor ha hx]
  calc
    _ ≤ ∑ _t ∈ Icc 1 8, 108*(H:ℝ) := by
      refine sum_le_sum fun t ht => ?_
      have ht' : 0 < t := (mem_Icc.mp ht).1
      have hle : t * (X / (d*e*t)) ≤ 18*H := by
        apply Nat.le_of_mul_le_mul_left _ ha
        rw [← Nat.mul_assoc]
        exact (Nat.mul_div_le X (d*e*t)).trans hx'
      have hr : (t:ℝ) * ((X / (d*e*t) : ℕ) : ℝ) ≤ 18*(H:ℝ) := by exact_mod_cast hle
      refine (mul_le_mul_of_nonneg_left (proj_high_upper (Nat.mul_pos ha ht'))
        (tau_count t).1).trans ?_
      refine (mul_le_mul_of_nonneg_right (tau_count t).2 (by positivity)).trans ?_
      linarith only [hr]
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc]; norm_num; ring

theorem pair_upper {X D H d e : ℕ} (h : Valid X D H) (hd : 3*D ≤ 4*d) (he : 3*D ≤ 4*e) :
    pair X H d e ≤ 1000*(H:ℝ) :=
  (pair_upper_half h (d := d) (e := e) (by omega) (by omega)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg H))

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- Below the second multiple of the threshold the divisor weight
in the pair has no non-unit contribution. -/
theorem pair_single {X H d e : ℕ} (ha : 0 < d*e)
    (hx : X < d*e*2*(H+1)) :
    pair X H d e = proj X (d*e) (high H) := by
  have h9 : X < d*e*9*(H+1) :=
    hx.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide)))
  rw [pair_small_cofactor ha h9, sum_eq_single_of_mem 1 (by simp)]
  · simp [tau]
  · intro t ht ht'
    have hp : 2 ≤ t := by rw [mem_Icc] at ht; omega
    have hz : proj X (d*e*t) (high H) = 0 := by
      unfold proj
      refine sum_eq_zero fun m hm => high_zero H m ?_
      by_contra! hh
      exact (not_le_of_gt hx) ((Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hp) hh).trans (mem_filter.mp hm).2.1)
    rw [hz,mul_zero]

theorem pair_block_cut {X D H d e : ℕ} (h : Valid X D H)
    (hD : 17 ≤ D) (hd : 3*D ≤ 4*d) (he : 3*D ≤ 4*e) :
    X < d*e*2*(H+1) := by
  refine h.2.2.2.trans_le (Nat.mul_le_mul_right _ ?_)
  have hh := Nat.pow_le_pow_left (show 17*(D+1) ≤ 18*D by omega) 2
  have hp := Nat.mul_le_mul hd he
  nlinarith only [hh,hp,Nat.zero_le (d*e)]

theorem pair_block_eq {X D H d e : ℕ} (h : Valid X D H)
    (hD : 17 ≤ D) (hd : 3*D ≤ 4*d) (he : 3*D ≤ 4*e) :
    pair X H d e = proj X (d*e) (high H) :=
  pair_single (Nat.mul_pos (by omega) (by omega)) (pair_block_cut h hD hd he)

theorem pair_upper_ratio {X D H d e : ℕ} (h : Valid X D H)
    (hD : 17 ≤ D) (hd : 3*D ≤ 4*d) (he : 3*D ≤ 4*e) :
    pair X H d e ≤ 6*(X:ℝ)/(d*e) := by
  have ha : 0 < d*e := Nat.mul_pos (by omega) (by omega)
  rw [pair_block_eq h hD hd he]
  refine (proj_high_upper ha).trans ?_
  apply (le_div_iff₀ (show 0 < (d:ℝ)*e by exact_mod_cast ha)).mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_mul_le_self X (d*e)) (by norm_num)

theorem pair_upper_sharp {X D H d e : ℕ} (h : Valid X D H)
    (hD : 17 ≤ D) (hd : 3*D ≤ 4*d) (he : 3*D ≤ 4*e) :
    pair X H d e ≤ 36*(H:ℝ) := by
  have ha : 0 < d*e := Nat.mul_pos (by omega) (by omega)
  have hh := h.1.trans h.2.1
  have hx := pair_block_cut h hD hd he
  rw [Nat.mul_assoc, Nat.mul_comm (d*e), ← Nat.div_lt_iff_lt_mul ha] at hx
  rw [pair_block_eq h hD hd he]
  refine (proj_high_upper ha).trans ?_
  have hr : ((X/(d*e) : ℕ):ℝ) ≤ 6*(H:ℝ) := by
    exact_mod_cast (show X/(d*e) ≤ 6*H by omega)
  linarith only [hr]

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## Factorization of the centered bilinear form -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- Bilinear evaluation on two independent Dirichlet inverses. -/
def mixed (X H : ℕ) (b c : ArithmeticFunction ℝ) : ℝ :=
  2/(X:ℝ)*proj X 1 (g b * high H)*proj X 1 (g c * high H) -
    proj X 1 (b*c*tau*high H)

/-- All dependence on the two extensions past the Möbius cutoffs
factors through a single real coordinate on each side. -/
theorem mixed_eq {X D E H : ℕ} {b c : ArithmeticFunction ℝ}
    (hb : Agrees D b) (hc : Agrees E c) (hp : 1 ≤ X) (hh : H ≤ X)
    (hx : X < (D+1)*(E+1)*(H+1)) :
    mixed X H b c = psiOne X - (X:ℝ)/2 - psiOne H +
      2/(X:ℝ)*(proj X 1 (g b * high H) - (X:ℝ)/2)*
        (proj X 1 (g c * high H) - (X:ℝ)/2) := by
  have he := order_two hb hc (high_zero H) hx
  rw [g_product,proj_high_eq hh] at he
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hp
  unfold mixed
  rw [show proj X 1 (b*c*tau*high H) =
      proj X 1 (g b * high H) + proj X 1 (g c * high H) - (psiOne X - psiOne H)
      by linarith only [he]]
  field_simp
  ring

/-- A matrix identity for arbitrary finitely supported inputs. -/
theorem mixed_sum {s t : Finset ℕ} {b c : ArithmeticFunction ℝ}
    (hb : ∀ d : ℕ, d ∉ s → b d = 0) (hc : ∀ e : ℕ, e ∉ t → c e = 0)
    (X H : ℕ) :
    mixed X H b c =
      ∑ d ∈ s, ∑ e ∈ t, b d * c e * centered X H d e := by
  rw [mixed,g,g,mul_assoc b,mul_assoc c,← remainLog_eq,
    proj_mul hb X 1 zero_lt_one,proj_mul hc X 1 zero_lt_one,
    mul_assoc (b*c),proj_mul_mul hb hc,Finset.mul_sum s,Finset.sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [one_mul,one_mul,centered,line,line,pair]
  ring

theorem corr_mixed (X D H : ℕ) :
    corr X D H = mixed X H (finiteCoeff D) (finiteCoeff D) := by
  rw [mixed_sum (finite_supported D) (finite_supported D)]
  refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
  rw [finite_on D d hd,finite_on D e he]

theorem Valid.pos {X D H : ℕ} (h : Valid X D H) : 1 ≤ X :=
  h.1.trans (h.2.1.trans h.left)

/-- Completing the square retains both signs before the final average. -/
theorem corr_eq {X D H : ℕ} (h : Valid X D H) :
    corr X D H = psiOne X - (X:ℝ)/2 - psiOne H +
      2/(X:ℝ)*(projection X D H - (X:ℝ)/2)^2 := by
  have hx := h.2.2.2
  rw [sq] at hx
  rw [corr_mixed,mixed_eq (finiteCoeff_agrees D) (finiteCoeff_agrees D) h.pos h.left hx,
      projection_expand,sq,mul_assoc]

theorem corr_floor {X D H : ℕ} (h : Valid X D H) :
    psiOne X - (X:ℝ)/2 - psiOne H ≤ corr X D H := by
  rw [corr_eq h]
  exact le_add_of_nonneg_right (by positivity)

def loss : ℝ := 6 + 2*(606*137702)^2

theorem loss_pos : 0 < loss := by norm_num [loss]

theorem correction_bound {X D H : ℕ} (h : Valid X D H) :
    2/(X:ℝ)*(projection X D H - (X:ℝ)/2)^2 ≤ 2*(606*137702)^2*(H:ℝ) := by
  have he : |projection X D H - (X:ℝ)/2| ≤ 606*137702*(D:ℝ)*H :=
    (projection_error h).trans ((mul_le_mul_of_nonneg_left (mass_bound h.1)
      (by positivity : 0 ≤ 606*(H:ℝ))).trans_eq (by ring))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hsq
  have hds : (D:ℝ)^2*H ≤ X := by exact_mod_cast h.2.2.1
  have hx : 0 < (X:ℝ) := by exact_mod_cast h.pos
  rw [div_mul_eq_mul_div,div_le_iff₀ hx]
  linarith only [hsq,mul_le_mul_of_nonneg_right hds (Nat.cast_nonneg H : 0 ≤ (H:ℝ))]

theorem corr_error {X D H : ℕ} (h : Valid X D H) :
    |corr X D H - (psiOne X - (X:ℝ)/2)| ≤ loss*(H:ℝ) := by
  rw [abs_le,loss]
  constructor
  · linarith only [corr_floor h,psiOne6 H,Nat.cast_nonneg H (α := ℝ)]
  · linarith only [corr_eq h,correction_bound h,psiOne_nonneg H,Nat.cast_nonneg H (α := ℝ)]

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## Compressed mean-square criteria -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset
noncomputable section

def cubeScore (j : ℕ) : ℝ :=
  corr (j^2) (cube (j^2)) (cube (j^2)) / (j:ℝ)

def fourthScore (j : ℕ) : ℝ :=
  corr (j^2) (Nat.sqrt j) j / (j:ℝ)

theorem normalized_gap {j D H : ℕ} (h : Valid (j^2) D H) :
    |corr (j^2) D H / (j:ℝ) - psiError j / (j:ℝ)| ≤ loss * ((H:ℝ)/j) := by
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ (j:ℝ)),← mul_div_assoc,psiError,
    ← Nat.cast_pow]
  exact div_le_div_of_nonneg_right (corr_error h) (by positivity)

theorem cube_gap {j : ℕ} (hj : 1 ≤ j) :
    |cubeScore j - psiError j / (j:ℝ)| ≤ loss * ((cube (j^2):ℝ)/j) :=
  normalized_gap (valid_cube (Nat.one_le_pow 2 j hj))

theorem fourth_gap {j : ℕ} (hj : 1 ≤ j) :
    |fourthScore j - psiError j / (j:ℝ)| ≤ loss := by
  have h := normalized_gap (valid_fourth hj)
  rwa [div_self (by exact_mod_cast (Nat.ne_of_gt hj) : (j:ℝ) ≠ 0),mul_one] at h

/-- The normalized cubic error has sublinear squared mass. -/
theorem cube_gap_energy {N : ℕ} (hN : 1 ≤ N) :
    (∑ j ∈ Icc 1 N, (cubeScore j - psiError j / (j:ℝ))^2) ≤
      3*loss^2*(N:ℝ)^(1/3:ℝ) := by
  calc
    _ ≤ ∑ j ∈ Icc 1 N, loss^2*((cube (j^2):ℝ)/j)^2 := by
      refine sum_le_sum fun j hj => ?_
      have he := pow_le_pow_left₀ (abs_nonneg _) (cube_gap (mem_Icc.mp hj).1) 2
      rwa [sq_abs,mul_pow] at he
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (cube_energy hN)
        (sq_nonneg loss)).trans_eq (by ring)

theorem variance_cube_iff : VarianceBound ↔ MeanSq cubeScore := by
  refine variance_psi_iff.trans (meanSq_close (C := loss) fun j hj => ?_)
  rw [abs_sub_comm]
  exact (cube_gap hj).trans (mul_le_of_le_one_right loss_pos.le
    ((div_le_one (show (0:ℝ) < j by exact_mod_cast hj)).mpr
      (Nat.cast_le.mpr (cube_sq_le j))))

theorem variance_fourth_iff : VarianceBound ↔ MeanSq fourthScore := by
  refine variance_psi_iff.trans (meanSq_close (C := loss) fun j hj => ?_)
  rw [abs_sub_comm]
  exact fourth_gap hj

theorem form_fourth_iff (c : ℕ → ℝ) :
    MeanSq (fun j => form j (c j) / (j:ℝ)) ↔ MeanSq fourthScore :=
  (variance_form_iff c).symm.trans variance_fourth_iff

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## Why entrywise absolute values lose cancellation -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset
noncomputable section

/-- Absolute entrywise cost of the centered pairing. -/
def absCorr (X D H : ℕ) : ℝ :=
  ∑ d ∈ supportSet D, ∑ e ∈ supportSet D,
    |coeff D d * coeff D e * centered X H d e|

private theorem tensor_large_of_log {D : ℕ} (hD : 1 ≤ D) (hlog : 64 ≤ Real.log D) :
    1000000 ≤ D := by
  by_contra! hn
  have hpos : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hl := Real.log_le_log hpos (show (D:ℝ) ≤ 2^20 by exact_mod_cast (show D ≤ 2^20 by omega))
  rw [Real.log_pow] at hl
  push_cast at hl
  linarith only [hlog,hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

private theorem line_block_lower {X D H d : ℕ} (h : Valid X D H)
    (hlog : 64 ≤ Real.log D) (hd : d ∈ block D 1) :
    (X:ℝ)/(8*D)*Real.log D ≤ line X H d := by
  simp only [block,mem_filter,mem_Ioc] at hd
  refine le_trans ?_ (line_lower_wide h (by omega) (by omega) (by linarith))
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hL : 0 ≤ Real.log D := by linarith only [hlog]
  gcongr
  exact hd.1.2

/-- On the top block the rank-one term exceeds the entire positive arithmetic term. -/
theorem centered_block_lower {X D H d e : ℕ} (h : Valid X D H)
    (hlog : 64 ≤ Real.log D) (hd : d ∈ block D 1) (he : e ∈ block D 1) :
    (X:ℝ)/(64*(D:ℝ)^2)*(Real.log D)^2 ≤ centered X H d e := by
  have hD := tensor_large_of_log h.1 hlog
  have hD₀ : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hX₀ : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X from h.1.trans (h.2.1.trans h.left))
  have hL : 0 ≤ Real.log D := by linarith only [hlog]
  have hd' := line_block_lower h hlog hd
  have he' := line_block_lower h hlog he
  let u := (X:ℝ)/(8*D)*Real.log D
  let w := (X:ℝ)/(64*(D:ℝ)^2)*(Real.log D)^2
  have hu₀ : 0 ≤ u := by unfold u; positivity
  have hmain : 2*w ≤ 2/(X:ℝ)*line X H d*line X H e := by
    rw [show 2*w = 2/(X:ℝ)*u*u by unfold u w; field_simp; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd' (by positivity)) he' hu₀
      (mul_nonneg (by positivity) (hu₀.trans hd'))
  have hpair : pair X H d e ≤ w := by
    simp only [block,mem_filter,mem_Ioc] at hd he
    have hp := pair_upper_sharp (d:=d) (e:=e) h (by omega) (by omega) (by omega)
    have hH : (D:ℝ)^2*H ≤ X := by exact_mod_cast h.2.2.1
    have hHdiv : (H:ℝ) ≤ (X:ℝ)/(D:ℝ)^2 :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [hH])
    have hl2 : (4096:ℝ) ≤ (Real.log D)^2 := by nlinarith only [hlog]
    unfold w
    rw [show (X:ℝ)/(64*(D:ℝ)^2)=(X:ℝ)/(D:ℝ)^2/64 by ring]
    linarith only [hp,hHdiv,mul_le_mul_of_nonneg_left hl2
      (by positivity : 0 ≤ (X:ℝ)/(D:ℝ)^2),Nat.cast_nonneg (α := ℝ) H]
  change w ≤ _
  rw [centered]
  linarith only [hmain,hpair]

/-- Taking absolute values before summation necessarily costs two logarithms. -/
theorem absCorr_lower {X D H : ℕ} (h : Valid X D H) (hlog : 64 ≤ Real.log D) :
    (X:ℝ)*(Real.log D)^2/640000 ≤ absCorr X D H := by
  have hD := tensor_large_of_log h.1 hlog
  have hD₀ : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have ha : (1:ℕ) = 1 ∨ 1 = 3 := Or.inl rfl
  have hc : (D:ℝ)/100 ≤ (block D 1).card := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<100),mul_comm]
    exact_mod_cast block_lower hD ha
  let w := (X:ℝ)/(64*(D:ℝ)^2)*(Real.log D)^2
  have hw : 0 ≤ w := by unfold w; positivity
  calc
    _ = (D:ℝ)/100*((D:ℝ)/100)*w := by unfold w; field_simp; ring
    _ ≤ ((block D 1).card:ℝ)*((block D 1).card:ℝ)*w := by gcongr
    _ = ∑ _d ∈ block D 1, ∑ _e ∈ block D 1, w := by
      simp only [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ ∑ d ∈ block D 1, ∑ e ∈ block D 1,
        |coeff D d * coeff D e * centered X H d e| := by
      refine sum_le_sum fun d hd => sum_le_sum fun e he => ?_
      rw [abs_mul,abs_mul,block_abs hd,block_abs he,one_mul,one_mul]
      exact (centered_block_lower h hlog hd he).trans (le_abs_self _)
    _ ≤ absCorr X D H := by
      unfold absCorr
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (block_sub ha) (fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _))
      exact sum_le_sum fun _ _ =>
        sum_le_sum_of_subset_of_nonneg (block_sub ha) (fun _ _ _ => abs_nonneg _)

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## Returning to the unmodified Möbius core -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- Core coefficients only. No correction indices are present. -/
def oddMu (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ∈ core D then muR d else 0, by simp [core]⟩

theorem oddMu_agrees (D : ℕ) : Agrees D (oddMu D) := by
  intro d hd ho
  have hd' : d ∈ core D := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hd⟩,ho⟩
  exact if_pos hd'

theorem oddMu_out (D d : ℕ) (hd : d ∉ core D) : oddMu D d = 0 := if_neg hd

theorem oddMu_on (D d : ℕ) (hd : d ∈ core D) : oddMu D d = muR d := if_pos hd

def muSum (D : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ d ∈ core D, muR d * v d

def muForm (D : ℕ) (M : ℕ → ℕ → ℝ) : ℝ :=
  ∑ d ∈ core D, ∑ e ∈ core D, muR d * muR e * M d e

theorem muForm_sub (D : ℕ) (M N : ℕ → ℕ → ℝ) :
    muForm D (fun d e => M d e - N d e) = muForm D M - muForm D N := by
  simp only [muForm,mul_sub,sum_sub_distrib]

theorem muForm_add (D : ℕ) (M N : ℕ → ℕ → ℝ) :
    muForm D (fun d e => M d e + N d e) = muForm D M + muForm D N := by
  simp only [muForm,mul_add,sum_add_distrib]

theorem muForm_outer (D : ℕ) (a : ℝ) (v w : ℕ → ℝ) :
    muForm D (fun d e => a * v d * w e) = a * muSum D v * muSum D w := by
  rw [muSum,muSum,Finset.mul_sum (core D) _ a,Finset.sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  ring

theorem core_fold_cut {X D H : ℕ} (hh : H ≤ X) (hx : X < (D+1)^2*(H+1)) :
    muForm D (pair X H) = 2*muSum D (line X H) - (psiOne X - psiOne H) := by
  have he := proj_fold_cut (oddMu_agrees D) hx (high H) (high_zero H)
  rw [g,mul_assoc (oddMu D) (zeta : ArithmeticFunction ℝ),← remainLog_eq,
    proj_mul (oddMu_out D) X 1 zero_lt_one,proj_high_eq hh,
    mul_assoc (oddMu D * oddMu D) tau (high H),
    proj_mul_mul (oddMu_out D) (oddMu_out D)] at he
  have hid : (∑ d ∈ core D, oddMu D d * proj X (1*d) (remainLog H)) =
      muSum D (line X H) :=
    sum_congr rfl fun d hd => by rw [one_mul,oddMu_on D d hd,line]
  rw [hid] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun d hd => sum_congr rfl fun e he' => ?_
  rw [oddMu_on D d hd,oddMu_on D e he',pair]

theorem core_fold {X D H : ℕ} (h : Valid X D H) :
    muForm D (pair X H) = 2*muSum D (line X H) - (psiOne X - psiOne H) :=
  core_fold_cut h.left h.2.2.2

/-- Any vector of signed mass one distributes the linear and constant
terms over the odd core. Different choices give the same signed form. -/
def reduced (X H : ℕ) (w : ℕ → ℝ) (d e : ℕ) : ℝ :=
  line X H d * w e + w d * line X H e - (X:ℝ)/2*w d*w e - pair X H d e

theorem reduced_exact {X D H : ℕ} (h : Valid X D H) {w : ℕ → ℝ}
    (hw : muSum D w = 1) :
    muForm D (reduced X H w) = psiOne X - (X:ℝ)/2 - psiOne H := by
  unfold reduced
  rw [muForm_sub,muForm_sub,muForm_add,muForm_outer,core_fold h]
  have ho (a b : ℕ → ℝ) : muForm D (fun d e => a d * b e) = muSum D a * muSum D b := by
    simpa only [one_mul] using muForm_outer D 1 a b
  rw [ho,ho,hw]
  ring

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## A normalized pivot row -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- Once the row index imposes the cofactor cutoff, the Möbius sum
over the odd core cancels one zeta factor of the pair exactly. -/
theorem pivot_sum_cut {X D H r : ℕ} (hr : 0 < r) (hx : X < r*(D+1)*(H+1)) :
    (∑ d ∈ core D, muR d * pair X H r d) = line X H r := by
  let b := oddMu D
  have hs := oddMu_out D
  have hon := oddMu_on D
  have hb := oddMu_agrees D
  calc
    _ = proj X r (b * (tau * high H)) := by
      rw [proj_mul (b := b) hs X r hr]
      refine sum_congr rfl fun d hd => ?_
      rw [show b d = muR d from hon d hd,pair]
    _ = proj X r (g b * remainLog H) := by
      rw [g,remainLog_eq,tau,mul_assoc,mul_assoc]
    _ = proj X r ((1 : ArithmeticFunction ℝ) * remainLog H) := by
      unfold proj
      refine sum_congr rfl fun m hm => ?_
      obtain ⟨_,hm,ho⟩ := mem_filter.mp hm
      have hodd : m%2 = 1 := right_odd (show r*m = r*m from rfl) (by omega)
      rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
      refine sum_congr rfl fun x hx' => ?_
      have hp := (Nat.mem_divisorsAntidiagonal.mp hx').1
      by_cases h : x.2 ≤ H
      · rw [remainLog_zero H _ h,mul_zero,mul_zero]
      have hle : x.1 ≤ D := by
        by_contra! hn
        have hu := Nat.mul_le_mul (Nat.mul_le_mul_left r hn) (Nat.lt_of_not_ge h)
        rw [Nat.mul_assoc r x.1, hp] at hu
        exact (not_le_of_gt hx) (hu.trans hm)
      rw [g_on_prefix (b := b) hb (right_odd ((Nat.mul_comm _ _).trans hp) hodd) hle]
    _ = _ := by rw [one_mul,line]

theorem pivot_sum {X D H r : ℕ} (h : Valid X D H) (hr : D < r) :
    (∑ d ∈ core D, muR d * pair X H r d) = line X H r := by
  refine pivot_sum_cut (by omega) (h.2.2.2.trans_le ?_)
  rw [sq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## Eliminating the pivot -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset
noncomputable section

/-- Choose the first tail row. A zero pivot at small scales uses the
unit vector at 1, whose signed mass is also one. -/
def pivotWeight (X D H d : ℕ) : ℝ :=
  if line X H (triBase D) = 0 then (if d = 1 then 1 else 0)
  else pair X H (triBase D) d / line X H (triBase D)

theorem pivotWeight_mass {X D H : ℕ} (h : Valid X D H) :
    muSum D (pivotWeight X D H) = 1 := by
  by_cases hp : line X H (triBase D) = 0
  · have h1 : 1 ∈ core D := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,h.1⟩,rfl⟩
    simp [muSum,pivotWeight,hp,h1,muR]
  simp only [muSum,pivotWeight,if_neg hp,← mul_div_assoc,← sum_div]
  rw [pivot_sum h (show D < triBase D by unfold triBase; omega),div_self hp]

theorem pivot_pos {X D H : ℕ} (h : Valid X D H) (hl : 32 ≤ Real.log D) :
    0 < line X H (triBase D) := by
  have hd := h.1
  have hx := h.pos
  have ht : 0 < triBase D := by unfold triBase; omega
  have hp : 0 < Real.log D := by linarith
  refine lt_of_lt_of_le ?_ (line_lower_wide h
    (show triBase D % 2 = 1 by unfold triBase; omega)
    (by unfold triBase; omega) hl)
  positivity

theorem pair_pivot_zero {X D H d : ℕ} (h : Valid X D H) (hd : D ≤ 2*d) :
    pair X H (triBase D) d = 0 := by
  apply proj_tail_support X H _ (high H) (high_zero H)
  refine h.2.2.2.trans_le (Nat.mul_le_mul_right _ ?_)
  have h1 := h.1
  unfold triBase
  by_cases hD : D = 1
  · subst D
    omega
  have h2 : 2 ≤ D := by omega
  nlinarith only [Nat.mul_le_mul_left (4*D+1) hd, Nat.mul_le_mul h2 h2,
    Nat.mul_le_mul_left D h2,h2]

theorem pivotWeight_zero {X D H d : ℕ} (h : Valid X D H) (hD : 3 ≤ D) (hd : D ≤ 2*d) :
    pivotWeight X D H d = 0 := by
  simp [pivotWeight,show d ≠ 1 by omega,pair_pivot_zero h hd]

def schur (X D H : ℕ) := reduced X H (pivotWeight X D H)

/-- The Schur complement for a nonzero pivot. -/
theorem schur_eq {X D H : ℕ} (h : Valid X D H) (hp : line X H (triBase D) ≠ 0)
    (d e : ℕ) : schur X D H d e =
    centered X H d e - centered X H d (triBase D)*centered X H (triBase D) e /
      centered X H (triBase D) (triBase D) := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast h.pos
  rw [centered_symm X H d (triBase D)]
  simp only [schur,reduced,pivotWeight,if_neg hp,centered,
    pair_pivot_zero h (show D ≤ 2*triBase D by unfold triBase; omega),sub_zero]
  field_simp
  ring

theorem schur_exact {X D H : ℕ} (h : Valid X D H) :
    muForm D (schur X D H) = psiOne X - (X:ℝ)/2 - psiOne H :=
  reduced_exact h (pivotWeight_mass h)

theorem schur_corner {X D H d e : ℕ} (h : Valid X D H) (hD : 3 ≤ D)
    (hd : D ≤ 2*d) (he : D ≤ 2*e) :
    schur X D H d e = -pair X H d e := by
  simp [schur,reduced,pivotWeight_zero h hD hd,pivotWeight_zero h hD he]

theorem schur_block {X D H d e : ℕ} (h : Valid X D H) (hD : 17 ≤ D)
    (hd : 3*D ≤ 4*d) (he : 3*D ≤ 4*e) :
    schur X D H d e = -proj X (d*e) (high H) := by
  rw [schur_corner h (by omega) (by omega) (by omega),pair_block_eq h hD hd he]

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## Exact restoration of the lower interval -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- The lower interval fits into the same core if H < (D+1)^2.
Only ordinary logarithms and their divisor sums enter this term. -/
def lowerMatrix (H : ℕ) (w : ℕ → ℝ) (d e : ℕ) : ℝ :=
  line H 0 d * w e + w d * line H 0 e - pair H 0 d e

theorem lower_exact {D H : ℕ} (hh : H < (D+1)^2) {w : ℕ → ℝ} (hw : muSum D w = 1) :
    muForm D (lowerMatrix H w) = psiOne H := by
  have h := core_fold_cut (Nat.zero_le H) (show H < (D+1)^2*(0+1) by simpa)
  have hz : psiOne 0 = 0 := by simp [psiOne]
  have ho (a b : ℕ → ℝ) : muForm D (fun d e => a d * b e) = muSum D a * muSum D b := by
    simpa only [one_mul] using muForm_outer D 1 a b
  unfold lowerMatrix
  rw [muForm_sub,muForm_add,ho,ho,h,hw,hz]
  ring

/-- Two scales, one odd Möbius vector. -/
def joined (X D H d e : ℕ) : ℝ :=
  schur X D H d e + lowerMatrix H (pivotWeight X D H) d e

theorem joined_exact {X D H : ℕ} (h : Valid X D H) (hh : H < (D+1)^2) :
    muForm D (joined X D H) = psiOne X - (X:ℝ)/2 := by
  unfold joined
  rw [muForm_add,schur_exact h,lower_exact hh (pivotWeight_mass h)]
  ring

theorem joined_symm (X D H d e : ℕ) : joined X D H d e = joined X D H e d := by
  unfold joined schur reduced lowerMatrix pair
  rw [Nat.mul_comm d e]
  ring

theorem joined_cube {X : ℕ} (hx : 1 ≤ X) :
    muForm (cube X) (joined X (cube X) (cube X)) = psiOne X - (X:ℝ)/2 :=
  joined_exact (valid_cube hx) (by nlinarith)

theorem joined_fourth {j : ℕ} (hj : 1 ≤ j) :
    muForm (Nat.sqrt j) (joined (j^2) (Nat.sqrt j) j) = psiError j := by
  rw [joined_exact (valid_fourth hj) (by rw [sq]; exact Nat.lt_succ_sqrt j),
    psiError,Nat.cast_pow]

def joinedScore (j : ℕ) : ℝ :=
  muForm (Nat.sqrt j) (joined (j^2) (Nat.sqrt j) j) / (j:ℝ)

theorem joinedScore_eq (j : ℕ) : joinedScore j = psiError j / (j:ℝ) := by
  by_cases hj : j = 0
  · simp [joinedScore,hj]
  rw [joinedScore,joined_fourth (by omega)]

theorem variance_joined_iff : VarianceBound ↔ MeanSq joinedScore := by
  rw [show joinedScore = fun j => psiError j / (j:ℝ) from funext joinedScore_eq]
  exact variance_psi_iff

theorem form_joined_iff (c : ℕ → ℝ) :
    MeanSq (fun j => form j (c j) / (j:ℝ)) ↔ MeanSq joinedScore :=
  (variance_form_iff c).symm.trans variance_joined_iff

private theorem lower_pair_zero {D H d e : ℕ} (hh : H < (D+1)^2) (hD : 17 ≤ D)
    (hd : 3*D ≤ 4*d) (he : 3*D ≤ 4*e) :
    pair H 0 d e = 0 := by
  have hx : H < d*e*2*(0+1) := by
    have ha := Nat.pow_le_pow_left (show 17*(D+1) ≤ 18*D by omega) 2
    have hb := Nat.mul_le_mul hd he
    nlinarith only [ha,hb,hh,Nat.zero_le (d*e)]
  rw [pair_single (Nat.mul_pos (by omega) (by omega)) hx]
  unfold proj
  refine sum_eq_zero fun m hm => ?_
  obtain ⟨hm,hm',_⟩ := mem_filter.mp hm
  have h1 : m = 1 := by
    have hp := (mem_Ioc.mp hm).1
    by_contra! hn
    have hu := (Nat.mul_le_mul_left (d*e) (show 2 ≤ m by omega)).trans hm'
    omega
  change vonMangoldt m - low 0 m = 0
  simp [low_apply,h1]

/-- On the last quarter of each axis there is only one cofactor
layer left. This identity includes the entire lower interval. -/
theorem joined_block {X D H d e : ℕ} (h : Valid X D H) (hh : H < (D+1)^2)
    (hD : 17 ≤ D) (hd : 3*D ≤ 4*d) (he : 3*D ≤ 4*e) :
    joined X D H d e = -proj X (d*e) (high H) := by
  rw [joined,schur_block h hD hd he,lowerMatrix,
    pivotWeight_zero h (by omega) (show D ≤ 2*d by omega),
    pivotWeight_zero h (by omega) (show D ≤ 2*e by omega),lower_pair_zero hh hD hd he]
  ring

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## Controlling the last cofactor interval -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset ArithmeticFunction
noncomputable section

/-- The length of the cofactor interval controls the projected high sum. -/
theorem proj_high_interval {X H a : ℕ} (ha : 0 < a) (hX : 1 ≤ X) (hle : a*H ≤ X) :
    |proj X a (high H)| ≤ ((X:ℝ)/a - H) * Real.log X := by
  have hl : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have hcut : H ≤ X/a := (Nat.le_div_iff_mul_le ha).mpr
    ((Nat.mul_comm H a).trans_le hle)
  let s := (Ioc 0 X).filter (fun m : ℕ => a*m ≤ X ∧ a*m%4 = 1)
  have he : proj X a (high H) = ∑ m ∈ s with H < m, vonMangoldt m := by
    rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : H < m
    · rw [if_pos hm]
      change vonMangoldt m - low H m = _
      rw [low_apply,if_neg (not_le.mpr hm),sub_zero]
    rw [if_neg hm,high_zero H _ (le_of_not_gt hm)]
  rw [he,abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
  calc
    _ ≤ ∑ _m ∈ s with H < _m, Real.log X := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hp,hu⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hm).1).1
      exact vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hu))
    _ ≤ ∑ _m ∈ Ioc H (X/a), Real.log X := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hl)
      intro m hm
      obtain ⟨hs,hgt⟩ := mem_filter.mp hm
      exact mem_Ioc.mpr ⟨hgt,(Nat.le_div_iff_mul_le ha).mpr
        ((Nat.mul_comm m a).trans_le (mem_filter.mp hs).2.1)⟩
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub hcut]
      exact mul_le_mul_of_nonneg_right (sub_le_sub Nat.cast_div_le le_rfl) hl

theorem corner_entry {X D H d e : ℕ} (h : Valid X D H) (hh : H < (D+1)^2)
    (hD : 17 ≤ D) (hd : 3*D ≤ 4*d) (he : 3*D ≤ 4*e) (hd' : d ≤ D) (he' : e ≤ D) :
    |joined X D H d e| ≤ ((X:ℝ)/(d*e) - H) * Real.log X := by
  have ha : 0 < d*e := Nat.mul_pos (by omega) (by omega)
  have hle : d*e*H ≤ X := by
    refine le_trans ?_ h.2.2.1
    rw [sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hd' he')
  rw [joined_block h hh hD hd he,abs_neg,← Nat.cast_mul]
  exact proj_high_interval ha ((h.1.trans h.2.1).trans h.left) hle

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-- On the last t rows and columns, the possible cofactor interval above H
has length at most 32Ht/D. -/
theorem corner_width {X D H d e t : ℕ} (h : Valid X D H) (hD : 17 ≤ D)
    (ht₀ : 1 ≤ t) (ht : 4*t ≤ D) (hd : D < d+t) (he : D < e+t) :
    (X:ℝ)/((d:ℝ)*e) - H ≤ 32*(H:ℝ)*t/D := by
  have hde : (D+1)^2 ≤ d*e+4*D*t := by
    let a := D+1-t
    have ha : a+t = D+1 := by unfold a; omega
    have hb : a*a ≤ d*e := Nat.mul_le_mul (by unfold a; omega) (by unfold a; omega)
    rw [← ha]
    nlinarith only [hb,Nat.mul_le_mul_right t (show 2*a+t ≤ 4*D by omega)]
  have hs : (D+1)^2 ≤ 4*D*t*H := by
    have hh : D ≤ t*H := h.2.1.trans (Nat.le_mul_of_pos_left _ ht₀)
    nlinarith only [Nat.mul_le_mul_left D hh,
      Nat.pow_le_pow_left (show D+1 ≤ 2*D by omega) 2]
  have hx : X ≤ d*e*H + 8*D*t*H := by
    nlinarith only [h.2.2.2,Nat.mul_le_mul_right H hde,hs]
  have hx' : (X:ℝ) ≤ (d:ℝ)*e*H + 8*D*t*H := by exact_mod_cast hx
  have hde' : (D:ℝ)^2 ≤ 4*d*e := by
    exact_mod_cast (show D^2 ≤ 4*d*e by
      nlinarith only [Nat.mul_le_mul (show D ≤ 2*d by omega) (show D ≤ 2*e by omega)])
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have he' : 0 < (e:ℝ) := by exact_mod_cast (show 0 < e by omega)
  have hD' : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hx' hD'.le,
    mul_le_mul_of_nonneg_right hde' (by positivity : 0 ≤ (H:ℝ)*t)]

end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## Width of the removable corner -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset
noncomputable section

/-- Odd core indices in the interval (D-t,D]. -/
def edge (D t : ℕ) := (core D).filter (fun d => D < d+t)

theorem edge_size (D t : ℕ) : (edge D t).card ≤ t := by
  have h : edge D t ⊆ Ioc (D-t) D := by
    intro d hd
    simp only [edge,core,mem_filter,mem_Icc,mem_Ioc] at hd ⊢
    omega
  apply (card_le_card h).trans
  rw [Nat.card_Ioc]
  omega

def corner (X D H t : ℕ) : ℝ :=
  ∑ d ∈ edge D t, ∑ e ∈ edge D t, muR d * muR e * joined X D H d e

def cornerCost (X D H t : ℕ) : ℝ :=
  ∑ d ∈ edge D t, ∑ e ∈ edge D t, |muR d * muR e * joined X D H d e|

theorem corner_abs (X D H t : ℕ) : |corner X D H t| ≤ cornerCost X D H t :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)

/-- Largest width at most D/4 whose elementary cost fits in 512 H. -/
def width (X D : ℕ) : ℕ :=
  Nat.findGreatest (fun t => (t:ℝ)^3*Real.log X ≤ 16*D) (D/4)

theorem width_cut (X D : ℕ) : 4*width X D ≤ D := by
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mp (Nat.findGreatest_le (D/4))

theorem width_log (X D : ℕ) :
    (width X D:ℝ)^3*Real.log X ≤ 16*D := by
  exact Nat.findGreatest_spec (P := fun t => (t:ℝ)^3*Real.log X ≤ 16*D)
    (Nat.zero_le (D/4)) (by simp)

/-- A lower bound for the part removed, valid even with the logarithmic cost. -/
theorem width_ge {X D H : ℕ} (h : Valid X D H) (hh : H < (D+1)^2)
    (hd : 17 ≤ D) : Nat.sqrt (Nat.sqrt D) ≤ width X D := by
  let t := Nat.sqrt (Nat.sqrt D)
  have hts : t^4 ≤ D := by
    rw [show 4 = 2*2 from rfl, pow_mul,sq,sq]
    exact (Nat.mul_le_mul (Nat.sqrt_le _) (Nat.sqrt_le _)).trans (Nat.sqrt_le _)
  have htu : D < (t+1)^4 := by
    have h1 := Nat.lt_succ_sqrt D
    have h2 : Nat.sqrt D < (t+1)*(t+1) := Nat.lt_succ_sqrt _
    rw [show 4 = 2*2 from rfl, pow_mul,sq,sq]
    exact h1.trans_le (Nat.mul_le_mul h2 h2)
  have ht : t ≤ D/4 := by
    by_cases hx : 4 ≤ t
    · have hs : t*t ≤ D := (Nat.sqrt_le _).trans (Nat.sqrt_le_self _)
      have := Nat.mul_le_mul_right t hx
      omega
    · omega
  refine Nat.le_findGreatest (P := fun t => (t:ℝ)^3*Real.log X ≤ 16*D) ht ?_
  have hX : X ≤ ((t+1)^4)^4 := by
    have hL := h.2.2.2
    apply hL.le.trans
    rw [show ((t+1)^4)^4 = ((t+1)^4)^2*((t+1)^4)^2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left htu 2) (Nat.le_trans hh
      (Nat.pow_le_pow_left htu 2))
  have hlog : Real.log X ≤ 16*t := by
    have hp : (0:ℝ) < X := by exact_mod_cast h.pos
    have hu := Real.log_le_log hp (Nat.cast_le.mpr hX)
    push_cast at hu
    rw [Real.log_pow,Real.log_pow] at hu
    push_cast at hu
    linarith only [hu,Real.log_le_sub_one_of_pos (show (0:ℝ) < t+1 by positivity)]
  have hts' : (t:ℝ)^4 ≤ D := by exact_mod_cast hts
  linarith only [hts',mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ (t:ℝ)^3 by positivity)]

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor

/-! ## Removing the corner in mean square -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
open Finset
noncomputable section

theorem corner_cost_le {X D H t : ℕ} (h : Valid X D H) (hh : H < (D+1)^2)
    (hd : 17 ≤ D) (ht : 4*t ≤ D) :
    cornerCost X D H t ≤ 32*(H:ℝ)*t^3*Real.log X/D := by
  have hl : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast h.pos)
  have hc : ((edge D t).card:ℝ) ≤ t := by exact_mod_cast edge_size D t
  calc
    _ ≤ ∑ _d ∈ edge D t, ∑ _e ∈ edge D t, 32*(H:ℝ)*t/D*Real.log X := by
      refine sum_le_sum fun d h1 => sum_le_sum fun e h2 => ?_
      simp only [edge,core,mem_filter,mem_Icc] at h1 h2
      have he := corner_entry h hh hd (show 3*D ≤ 4*d by omega)
        (show 3*D ≤ 4*e by omega) (by omega) (by omega)
      rw [abs_mul,abs_mul]
      refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) ?_
      · exact (mul_le_mul (muR_abs d) (muR_abs e) (abs_nonneg _) zero_le_one).trans
          (by norm_num)
      exact he.trans (mul_le_mul_of_nonneg_right
        (corner_width h hd (by omega) ht h1.2 h2.2) hl)
    _ ≤ (t:ℝ)*(t*(32*(H:ℝ)*t/D*Real.log X)) := by
      simp only [sum_const,nsmul_eq_mul]
      gcongr
    _ = _ := by ring

theorem corner_budget {X D H : ℕ} (h : Valid X D H) (hh : H < (D+1)^2)
    (hd : 17 ≤ D) :
    cornerCost X D H (width X D) ≤ 512*(H:ℝ) := by
  apply (corner_cost_le h hh hd (width_cut X D)).trans
  rw [div_le_iff₀ (show (0:ℝ) < D by exact_mod_cast h.1)]
  linarith only [mul_le_mul_of_nonneg_left (width_log X D) (Nat.cast_nonneg H : (0:ℝ) ≤ H)]

/-- Delete the entire corner only from the scales on which the
single-cofactor identity has been proved. -/
def trimmed (X D H d e : ℕ) : ℝ :=
  if 17 ≤ D ∧ d ∈ edge D (width X D) ∧ e ∈ edge D (width X D) then 0
  else joined X D H d e

theorem trimmed_diff {X D H : ℕ} (hd : 17 ≤ D) :
    muForm D (joined X D H) - muForm D (trimmed X D H) =
      corner X D H (width X D) := by
  simp only [muForm,trimmed,hd,true_and,← sum_sub_distrib,corner,edge,sum_filter]
  refine sum_congr rfl fun d hp => ?_
  by_cases h : D < d + width X D
  · rw [if_pos h]
    refine sum_congr rfl fun e he => ?_
    by_cases h' : D < e + width X D
    · simp [h,h',hp,he]
    · simp [h,h',hp,he]
  · rw [if_neg h]
    exact sum_eq_zero fun e _ => by simp [h]

theorem trimmed_error {X D H : ℕ} (h : Valid X D H) (hh : H < (D+1)^2) :
    |muForm D (trimmed X D H) - (psiOne X - (X:ℝ)/2)| ≤ 512*(H:ℝ) := by
  rw [← joined_exact h hh,abs_sub_comm]
  by_cases hd : 17 ≤ D
  · rw [trimmed_diff hd]
    exact (corner_abs _ _ _ _).trans (corner_budget h hh hd)
  have he : trimmed X D H = joined X D H := by
    funext d e
    simp [trimmed,hd]
  rw [he,sub_self,abs_zero]
  positivity

def trimmedScore (j : ℕ) : ℝ :=
  muForm (Nat.sqrt j) (trimmed (j^2) (Nat.sqrt j) j) / (j:ℝ)

theorem variance_trimmed_iff : VarianceBound ↔ MeanSq trimmedScore := by
  refine variance_psi_iff.trans (meanSq_close (C := 512) fun j hj => ?_)
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  rw [abs_sub_comm,trimmedScore,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,psiError,
    ← Nat.cast_pow]
  exact trimmed_error (valid_fourth hj) (by rw [sq]; exact Nat.lt_succ_sqrt j)

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor


/-! ## Direct conditional implications to `RiemannHypothesis ∧ IntrinsicBetaCompletedRH` -/

namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor
noncomputable section

/-- **End-to-End Two-Scale Möbius Matrix Bridge (`joined_meanSq_implies_RH_and_betaGRH`)**:
A uniform `O(N)` mean-square bound on the two-scale Schur-complement Möbius quadratic form
`joinedScore j = μᵀ J(j², ⌊√j⌋, j) μ / j` implies `RiemannHypothesis ∧ IntrinsicBetaCompletedRH`. -/
theorem joined_meanSq_implies_RH_and_betaGRH (h : MeanSq joinedScore) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH :=
  F1.ThetaLinkModel.FixedFive.Multi.Innovations.cells_imply_RH_and_betaGRH
    (variance_joined_iff.mpr h)

/-- **End-to-End Trimmed Fourth-Root Möbius Bridge (`trimmed_meanSq_implies_RH_and_betaGRH`)**:
A uniform `O(N)` mean-square bound on the corner-trimmed fourth-root Möbius quadratic form
`trimmedScore j = μᵀ J_trim(j², ⌊√j⌋, j) μ / j` implies
`RiemannHypothesis ∧ IntrinsicBetaCompletedRH`. -/
theorem trimmed_meanSq_implies_RH_and_betaGRH (h : MeanSq trimmedScore) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH :=
  F1.ThetaLinkModel.FixedFive.Multi.Innovations.cells_imply_RH_and_betaGRH
    (variance_trimmed_iff.mpr h)

end
end F1.ThetaLinkModel.FixedFive.Innovations.Tensor
