import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Wilson
import Mathlib.FieldTheory.Finite.Basic
import F1.ThetaLinkModel.GaussianTwistedLink_candidate

/-!
# Multi-quadratic `ℤ[√-d]` character Dwork jump across every prime and sign-balancing

This module generalizes the Gaussian (`d = 1`, `ℤ[i]`) twisted Dwork `+1` valuation jump
to arbitrary imaginary quadratic orders `ℤ[√-d]` (`Zsqrtd (-d)`) and half-integer maximal
orders `ℤ[(1 + √-(4k - 1)) / 2]`, and links their split/inert Galois conjugacy classes to
the relative Dedekind–Hurwitz log-derivative streams:

1. **Generalized `ℤ[√-d]` twisted Dwork jump at odd primes**:
   For every odd prime `p` and every integer `d` with `(d : ZMod p) ≠ 0`:
   - If `legendreSym p (-d) = 1` (split prime in `ℚ(√-d)`), every `z ∈ ℤ[√-d]` satisfies
     `(p : ℤ[√-d]) ∣ z^p + (p - 1)! * z`.
   - If `legendreSym p (-d) = -1` (inert prime in `ℚ(√-d)`), every `z ∈ ℤ[√-d]` satisfies
     `(p : ℤ[√-d]) ∣ (star z)^p + (p - 1)! * z`, whereas untwisted `z^p + (p - 1)! * z`
     fails divisibility by `p` at `z = √-d`.

2. **Half-integer quadratic order `ℤ[ω_k]` (`ω_k^2 - ω_k + k = 0`, `d = 4k - 1`) at `p = 2`**:
   Whereas `p = 2` ramifies in `ℤ[i]`, moving to `d = 4k - 1` makes `p = 2` unramified:
   - When `Even k` (`d ≡ 7 (mod 8)`, e.g. `d = 7`, `ℚ(√-7)`), `p = 2` splits and
     `(2 : HalfQuadInt k) ∣ z^2 + 1! * z` for all `z`.
   - When `Odd k` (`d ≡ 3 (mod 8)`, e.g. `d = 3`, `ℚ(√-3)`), `p = 2` is inert and
     `(2 : HalfQuadInt k) ∣ (halfQuadConj z)^2 + 1! * z` for all `z`, while untwisted
     `ω_k^2 + 1! * ω_k` is not divisible by `2`.

3. **All-primes split and inert realizability**:
   Every prime `p` (both `p = 2` and every odd prime `p`) admits positive integers `d`
   realizing both the unramified-split and unramified-inert degree-`p` Dwork `+1` jump.

4. **Galois conjugacy-class projectors and resolution of the inert-prime sign deficit**:
   In the untwisted Gaussian Dedekind log-derivative stream `(1 + χ_4(p)) Λ(p)`, every inert
   prime `p ≡ 3 (mod 4)` vanishes while the relative beta stream `χ_4(p) Λ(p) = -log p < 0`
   is negative. Including both Galois conjugacy classes (`C_+ = {1}` with indicator `(1 + χ) / 2`
   and `C_- = {conj}` with indicator `(1 - χ) / 2`) reconstructs both `Λ` (sum) and `χ Λ`
   (difference), keeps inert primes strictly positive (`log p > 0`) on the twisted channel, and
   balances real-zero residues (`r_+ + r_- = 0`, with `r_- = +m_K / 2 > 0` whenever `ord_ζ = 0`
   and `ord_L = m_K > 0`).
-/

namespace F1.ThetaLinkModel
noncomputable section

/-!
## 1. Generalized `ℤ[√-d]` twisted Dwork `+1` jump for odd primes
-/

/-- The canonical generator `√(-d)` inside `Zsqrtd (-d)`. -/
def quadGen (d : ℤ) : Zsqrtd (-d) := ⟨0, 1⟩

theorem quadGen_sq (d : ℤ) : (quadGen d) ^ 2 = -(d : Zsqrtd (-d)) := by
  rw [sq]
  ext <;> simp [quadGen]

theorem zsqrtd_decompose (d : ℤ) (z : Zsqrtd (-d)) :
    z = (z.re : Zsqrtd (-d)) + (z.im : Zsqrtd (-d)) * quadGen d := by
  ext <;> simp [quadGen]

theorem zsqrtd_star_decompose (d : ℤ) (z : Zsqrtd (-d)) :
    star z = (z.re : Zsqrtd (-d)) - (z.im : Zsqrtd (-d)) * quadGen d := by
  ext <;> simp [quadGen]

/-- Euler's criterion in divisibility form: `p ∣ (-d)^(p / 2) - legendreSym p (-d)`. -/
theorem int_prime_dvd_pow_half_sub_legendreSym (p : ℕ) [Fact p.Prime] (d : ℤ) :
    (p : ℤ) ∣ (-d) ^ (p / 2) - legendreSym p (-d) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow,
    legendreSym.eq_pow p (-d), sub_self]

/-- At any odd prime `p` with `legendreSym p (-d) = 1` (split in `ℚ(√-d)`), Frobenius on
`ℤ[√-d]` fixes every element modulo `p`: `(p : ℤ[√-d]) ∣ z^p - z`. -/
theorem quad_split_frob_sub_self (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hleg : legendreSym p (-d) = 1) (z : Zsqrtd (-d)) :
    (p : Zsqrtd (-d)) ∣ z ^ p - z := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out
    (z.re : Zsqrtd (-d)) ((z.im : Zsqrtd (-d)) * quadGen d)
  obtain ⟨ca, hca⟩ := int_prime_dvd_pow_sub p z.re
  obtain ⟨cb, hcb⟩ := int_prime_dvd_pow_sub p z.im
  obtain ⟨cl, hcl⟩ := int_prime_dvd_pow_half_sub_legendreSym p d
  rw [hleg] at hcl
  have ha : (z.re : Zsqrtd (-d)) ^ p - (z.re : Zsqrtd (-d)) = (p : Zsqrtd (-d)) * ca := by
    have h := congrArg (Int.cast : ℤ → Zsqrtd (-d)) hca
    push_cast at h
    exact h
  have hb : (z.im : Zsqrtd (-d)) ^ p - (z.im : Zsqrtd (-d)) = (p : Zsqrtd (-d)) * cb := by
    have h := congrArg (Int.cast : ℤ → Zsqrtd (-d)) hcb
    push_cast at h
    exact h
  have hodd : p = 2 * (p / 2) + 1 := by
    have hmod : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
    omega
  have hgen_pow : (quadGen d) ^ p = ((-(d : ℤ)) ^ (p / 2) : Zsqrtd (-d)) * quadGen d := by
    conv_lhs => rw [hodd]
    rw [pow_add, pow_mul, quadGen_sq, pow_one]
  have hl_cast : ((-(d : ℤ)) ^ (p / 2) : Zsqrtd (-d)) - 1 = (p : Zsqrtd (-d)) * cl := by
    have h := congrArg (Int.cast : ℤ → Zsqrtd (-d)) hcl
    push_cast at h ⊢
    exact h
  have hmul : ((z.im : Zsqrtd (-d)) * quadGen d) ^ p =
      (z.im : Zsqrtd (-d)) ^ p * (quadGen d) ^ p := mul_pow _ _ _
  rw [zsqrtd_decompose d z]
  refine ⟨(ca : Zsqrtd (-d)) + (cb : Zsqrtd (-d)) * quadGen d +
      (z.im : Zsqrtd (-d)) ^ p * (cl : Zsqrtd (-d)) * quadGen d +
      (z.re : Zsqrtd (-d)) * ((z.im : Zsqrtd (-d)) * quadGen d) * r, ?_⟩
  linear_combination hr + ha + hmul + (z.im : Zsqrtd (-d)) ^ p * hgen_pow +
    (z.im : Zsqrtd (-d)) ^ p * quadGen d * hl_cast + quadGen d * hb

/-- At any odd prime `p` with `legendreSym p (-d) = -1` (inert in `ℚ(√-d)`), Frobenius on
`ℤ[√-d]` acts as Galois conjugation modulo `p`: `(p : ℤ[√-d]) ∣ z^p - star z`. -/
theorem quad_inert_frob_sub_star (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hleg : legendreSym p (-d) = -1) (z : Zsqrtd (-d)) :
    (p : Zsqrtd (-d)) ∣ z ^ p - star z := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out
    (z.re : Zsqrtd (-d)) ((z.im : Zsqrtd (-d)) * quadGen d)
  obtain ⟨ca, hca⟩ := int_prime_dvd_pow_sub p z.re
  obtain ⟨cb, hcb⟩ := int_prime_dvd_pow_sub p z.im
  obtain ⟨cl, hcl⟩ := int_prime_dvd_pow_half_sub_legendreSym p d
  rw [hleg] at hcl
  have ha : (z.re : Zsqrtd (-d)) ^ p - (z.re : Zsqrtd (-d)) = (p : Zsqrtd (-d)) * ca := by
    have h := congrArg (Int.cast : ℤ → Zsqrtd (-d)) hca
    push_cast at h
    exact h
  have hb : (z.im : Zsqrtd (-d)) ^ p - (z.im : Zsqrtd (-d)) = (p : Zsqrtd (-d)) * cb := by
    have h := congrArg (Int.cast : ℤ → Zsqrtd (-d)) hcb
    push_cast at h
    exact h
  have hodd : p = 2 * (p / 2) + 1 := by
    have hmod : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
    omega
  have hgen_pow : (quadGen d) ^ p = ((-(d : ℤ)) ^ (p / 2) : Zsqrtd (-d)) * quadGen d := by
    conv_lhs => rw [hodd]
    rw [pow_add, pow_mul, quadGen_sq, pow_one]
  have hl_cast : ((-(d : ℤ)) ^ (p / 2) : Zsqrtd (-d)) + 1 = (p : Zsqrtd (-d)) * cl := by
    have h := congrArg (Int.cast : ℤ → Zsqrtd (-d)) hcl
    push_cast at h ⊢
    linear_combination h
  have hmul : ((z.im : Zsqrtd (-d)) * quadGen d) ^ p =
      (z.im : Zsqrtd (-d)) ^ p * (quadGen d) ^ p := mul_pow _ _ _
  have hmain : (p : Zsqrtd (-d)) ∣
      ((z.re : Zsqrtd (-d)) + (z.im : Zsqrtd (-d)) * quadGen d) ^ p -
        ((z.re : Zsqrtd (-d)) - (z.im : Zsqrtd (-d)) * quadGen d) := by
    refine ⟨(ca : Zsqrtd (-d)) - (cb : Zsqrtd (-d)) * quadGen d +
        (z.im : Zsqrtd (-d)) ^ p * (cl : Zsqrtd (-d)) * quadGen d +
        (z.re : Zsqrtd (-d)) * ((z.im : Zsqrtd (-d)) * quadGen d) * r, ?_⟩
    linear_combination hr + ha + hmul + (z.im : Zsqrtd (-d)) ^ p * hgen_pow +
      (z.im : Zsqrtd (-d)) ^ p * quadGen d * hl_cast + (-quadGen d) * hb
  rwa [← zsqrtd_decompose, ← zsqrtd_star_decompose] at hmain

private theorem int_prime_dvd_pred_factorial_add_one' (p : ℕ) [Fact p.Prime] :
    (p : ℤ) ∣ ((p - 1).factorial : ℤ) + 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.wilsons_lemma p]
  ring

/-- Galois-twisted Frobenius target on `ℤ[√-d]`: applies `star` (conjugation) at inert
primes (`legendreSym p (-d) = -1`) and the identity otherwise. -/
def quadFrobTwist (p : ℕ) [Fact p.Prime] (d : ℤ) (z : Zsqrtd (-d)) : Zsqrtd (-d) :=
  if legendreSym p (-d) = -1 then star z else z

/-- **Generalized `ℤ[√-d]` twisted Dwork `+1` valuation jump**:
for every odd prime `p`, every integer `d` unramified modulo `p` (`((-d : ℤ) : ZMod p) ≠ 0`),
and every `z ∈ ℤ[√-d]`,
`(p : ℤ[√-d]) ∣ (quadFrobTwist p d z)^p + (p - 1)! * z`. -/
theorem quad_twisted_dwork_jump (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hunram : (Int.cast (-d) : ZMod p) ≠ 0) (z : Zsqrtd (-d)) :
    (p : Zsqrtd (-d)) ∣
      (quadFrobTwist p d z) ^ p + ((p - 1).factorial : Zsqrtd (-d)) * z := by
  obtain ⟨w, hw⟩ := int_prime_dvd_pred_factorial_add_one' p
  have hwilson : (p : Zsqrtd (-d)) ∣
      ((((p - 1).factorial : ℤ) + 1 : ℤ) : Zsqrtd (-d)) * z := by
    refine ⟨(w : Zsqrtd (-d)) * z, ?_⟩
    have hcast := congrArg (Int.cast : ℤ → Zsqrtd (-d)) hw
    push_cast at hcast ⊢
    rw [hcast]
    ring
  have hfrob : (p : Zsqrtd (-d)) ∣ (quadFrobTwist p d z) ^ p - z := by
    rcases legendreSym.eq_one_or_neg_one p hunram with h1 | hm1
    · unfold quadFrobTwist
      rw [if_neg (by omega : legendreSym p (-d) ≠ -1)]
      exact quad_split_frob_sub_self p hp2 d h1 z
    · unfold quadFrobTwist
      rw [if_pos hm1]
      have h := quad_inert_frob_sub_star p hp2 d hm1 (star z)
      rwa [star_star] at h
  have hsum := dvd_add hfrob hwilson
  convert hsum using 1
  push_cast
  ring

/-- Necessity of the conjugation twist at every inert prime of `ℤ[√-d]`:
when `p` is an odd prime with `legendreSym p (-d) = -1`, the untwisted degree-`p`
Dwork numerator `z^p + (p - 1)! * z` fails divisibility by `p` at `z = √-d`. -/
theorem quad_untwisted_inert_dwork_fails (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hleg : legendreSym p (-d) = -1) :
    ¬ ((p : Zsqrtd (-d)) ∣
        (quadGen d) ^ p + ((p - 1).factorial : Zsqrtd (-d)) * quadGen d) := by
  intro hdvd
  have hinert : (p : Zsqrtd (-d)) ∣ (quadGen d) ^ p - star (quadGen d) :=
    quad_inert_frob_sub_star p hp2 d hleg (quadGen d)
  obtain ⟨w, hw⟩ := int_prime_dvd_pred_factorial_add_one' p
  have hwilson : (p : Zsqrtd (-d)) ∣
      ((((p - 1).factorial : ℤ) + 1 : ℤ) : Zsqrtd (-d)) * quadGen d := by
    refine ⟨(w : Zsqrtd (-d)) * quadGen d, ?_⟩
    have hcast := congrArg (Int.cast : ℤ → Zsqrtd (-d)) hw
    push_cast at hcast ⊢
    rw [hcast]
    ring
  have hstar : star (quadGen d) = -quadGen d := by
    ext <;> simp [quadGen]
  rw [hstar, sub_neg_eq_add] at hinert
  have hcomb : (p : Zsqrtd (-d)) ∣ (-2 : ℤ) * quadGen d := by
    have h1 := dvd_sub hdvd (dvd_add hinert hwilson)
    convert h1 using 1
    push_cast
    ring
  rcases hcomb with ⟨q, hq⟩
  have him := congrArg Zsqrtd.im hq
  simp only [quadGen, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
    Zsqrtd.re_natCast, Zsqrtd.im_natCast, mul_one, mul_zero, add_zero, zero_mul] at him
  have hp_dvd_two : (p : ℤ) ∣ 2 := ⟨-q.im, by linarith⟩
  have hp_le : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hp_dvd_two)
  have hp_ge : 2 ≤ p := hp.out.two_le
  omega

/-!
## 2. Half-integer quadratic order `ℤ[ω_k]` (`ω_k^2 - ω_k + k = 0`, `d = 4k - 1`) at `p = 2`

For `d = 4k - 1 ≡ 3 (mod 4)`, `ℚ(√-d)` has discriminant `-(4k - 1) ≡ 1 (mod 4)` and maximal
order `ℤ[ω_k]` with `ω_k = (1 + √-d) / 2` satisfying `ω_k^2 = ω_k - k` and `conj(ω_k) = 1 - ω_k`.
Unlike `ℤ[i]` where `2` ramifies, `2` is unramified in `ℤ[ω_k]`: split for `Even k`
(`d ≡ 7 (mod 8)`, e.g. `d = 7`) and inert for `Odd k` (`d ≡ 3 (mod 8)`, e.g. `d = 3`).
-/

/-- Elements `a + b ω_k` of the maximal order `ℤ[ω_k]` where `ω_k^2 - ω_k + k = 0`. -/
@[ext]
structure HalfQuadInt (k : ℤ) where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace HalfQuadInt

instance (k : ℤ) : Zero (HalfQuadInt k) := ⟨⟨0, 0⟩⟩
instance (k : ℤ) : One (HalfQuadInt k) := ⟨⟨1, 0⟩⟩
instance (k : ℤ) : Add (HalfQuadInt k) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance (k : ℤ) : Neg (HalfQuadInt k) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance (k : ℤ) : Sub (HalfQuadInt k) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance (k : ℤ) : Mul (HalfQuadInt k) :=
  ⟨fun x y => ⟨x.re * y.re - k * x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩⟩
instance (k : ℤ) : NatCast (HalfQuadInt k) := ⟨fun n => ⟨n, 0⟩⟩
instance (k : ℤ) : IntCast (HalfQuadInt k) := ⟨fun n => ⟨n, 0⟩⟩

@[simp] theorem zero_re (k : ℤ) : (0 : HalfQuadInt k).re = 0 := rfl
@[simp] theorem zero_im (k : ℤ) : (0 : HalfQuadInt k).im = 0 := rfl
@[simp] theorem one_re (k : ℤ) : (1 : HalfQuadInt k).re = 1 := rfl
@[simp] theorem one_im (k : ℤ) : (1 : HalfQuadInt k).im = 0 := rfl
@[simp] theorem add_re {k : ℤ} (x y : HalfQuadInt k) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im {k : ℤ} (x y : HalfQuadInt k) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re {k : ℤ} (x : HalfQuadInt k) : (-x).re = -x.re := rfl
@[simp] theorem neg_im {k : ℤ} (x : HalfQuadInt k) : (-x).im = -x.im := rfl
@[simp] theorem sub_re {k : ℤ} (x y : HalfQuadInt k) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im {k : ℤ} (x y : HalfQuadInt k) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re {k : ℤ} (x y : HalfQuadInt k) :
    (x * y).re = x.re * y.re - k * x.im * y.im := rfl
@[simp] theorem mul_im {k : ℤ} (x y : HalfQuadInt k) :
    (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := rfl
@[simp] theorem natCast_re (k : ℤ) (n : ℕ) : (n : HalfQuadInt k).re = n := rfl
@[simp] theorem natCast_im (k : ℤ) (n : ℕ) : (n : HalfQuadInt k).im = 0 := rfl
@[simp] theorem intCast_re (k : ℤ) (n : ℤ) : (n : HalfQuadInt k).re = n := rfl
@[simp] theorem intCast_im (k : ℤ) (n : ℤ) : (n : HalfQuadInt k).im = 0 := rfl

instance (k : ℤ) : CommRing (HalfQuadInt k) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  nsmul n x := ⟨n * x.re, n * x.im⟩
  zsmul n x := ⟨n * x.re, n * x.im⟩
  natCast := Nat.cast
  intCast := Int.cast
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp <;> ring
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by ext <;> simp <;> ring
  zsmul_neg' n a := by ext <;> simp [Int.negSucc_eq] <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

@[simp] theorem two_re (k : ℤ) : (2 : HalfQuadInt k).re = 2 := rfl
@[simp] theorem two_im (k : ℤ) : (2 : HalfQuadInt k).im = 0 := rfl

/-- The half-integer generator `ω_k = (1 + √-(4k - 1)) / 2`. -/
def omega (k : ℤ) : HalfQuadInt k := ⟨0, 1⟩

/-- Galois conjugation `a + b ω_k ↦ (a + b) - b ω_k` (since `conj(ω_k) = 1 - ω_k`). -/
def conj {k : ℤ} (z : HalfQuadInt k) : HalfQuadInt k :=
  ⟨z.re + z.im, -z.im⟩

theorem omega_sq_sub_omega_add (k : ℤ) :
    (omega k) ^ 2 - omega k + (k : HalfQuadInt k) = 0 := by
  rw [sq]
  ext <;> simp [omega]

theorem conj_involutive {k : ℤ} (z : HalfQuadInt k) : conj (conj z) = z := by
  ext <;> simp [conj]

end HalfQuadInt

/-- Integer parity fact `2 ∣ a^2 + a` for every `a : ℤ`. -/
private theorem int_two_dvd_sq_add (a : ℤ) : (2 : ℤ) ∣ a ^ 2 + a := by
  rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨2 * m ^ 2 + m, by ring⟩
  · exact ⟨2 * m ^ 2 + 3 * m + 1, by ring⟩

/-- At `p = 2` with `Even k` (`d = 4k - 1 ≡ 7 (mod 8)`, e.g. `d = 7`, `ℚ(√-7)`),
`2` splits in `ℤ[ω_k]` and every element satisfies the untwisted degree-`2` Dwork jump
`(2 : HalfQuadInt k) ∣ z^2 + 1! * z`. -/
theorem halfQuad_split_two_dwork_jump {k : ℤ} (hk : Even k) (z : HalfQuadInt k) :
    (2 : HalfQuadInt k) ∣ z ^ 2 + ((2 - 1).factorial : HalfQuadInt k) * z := by
  rcases hk with ⟨m, rfl⟩
  obtain ⟨qa, hqa⟩ := int_two_dvd_sq_add z.re
  obtain ⟨qb, hqb⟩ := int_two_dvd_sq_add z.im
  refine ⟨⟨qa - m * z.im ^ 2, z.re * z.im + qb⟩, ?_⟩
  have hfac : ((2 - 1).factorial : ℕ) = 1 := rfl
  rw [sq, hfac]
  ext <;> simp
  · linear_combination hqa
  · linear_combination hqb

/-- At `p = 2` with `Odd k` (`d = 4k - 1 ≡ 3 (mod 8)`, e.g. `d = 3`, `ℚ(√-3)`),
`2` is inert in `ℤ[ω_k]` and every element satisfies the conjugation-twisted degree-`2`
Dwork jump `(2 : HalfQuadInt k) ∣ (conj z)^2 + 1! * z`. -/
theorem halfQuad_inert_two_twisted_dwork_jump {k : ℤ} (hk : Odd k) (z : HalfQuadInt k) :
    (2 : HalfQuadInt k) ∣
      (HalfQuadInt.conj z) ^ 2 + ((2 - 1).factorial : HalfQuadInt k) * z := by
  rcases hk with ⟨m, rfl⟩
  obtain ⟨qa, hqa⟩ := int_two_dvd_sq_add z.re
  obtain ⟨qb, hqb⟩ := int_two_dvd_sq_add z.im
  refine ⟨⟨qa + z.re * z.im - m * z.im ^ 2, qb - z.re * z.im - z.im ^ 2⟩, ?_⟩
  have hfac : ((2 - 1).factorial : ℕ) = 1 := rfl
  rw [sq, hfac]
  ext <;> simp [HalfQuadInt.conj]
  · linear_combination hqa
  · linear_combination hqb

/-- Necessity of the conjugation twist at `p = 2` for `Odd k` (`d ≡ 3 (mod 8)`):
untwisted `ω_k^2 + 1! * ω_k` is not divisible by `2` in `ℤ[ω_k]`. -/
theorem halfQuad_untwisted_inert_two_fails {k : ℤ} (hk : Odd k) :
    ¬ ((2 : HalfQuadInt k) ∣
        (HalfQuadInt.omega k) ^ 2 +
          ((2 - 1).factorial : HalfQuadInt k) * HalfQuadInt.omega k) := by
  intro ⟨q, hq⟩
  have hfac : ((2 - 1).factorial : ℕ) = 1 := rfl
  rw [sq, hfac] at hq
  have hre := congrArg HalfQuadInt.re hq
  simp [HalfQuadInt.omega] at hre
  rcases hk with ⟨m, rfl⟩
  omega

/-!
## 3. Universal all-primes split and inert realizability via `√-d`
-/

/-- Every odd prime `p` admits explicit positive integers `d_split, d_inert > 0`
such that `p` is unramified-split in `ℚ(√-d_split)` (`legendreSym p (-d_split) = 1`)
and unramified-inert in `ℚ(√-d_inert)` (`legendreSym p (-d_inert) = -1`),
realizing both branches of the degree-`p` Dwork `+1` valuation jump. -/
theorem odd_prime_exists_split_and_inert_quadratic_dwork (p : ℕ) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) :
    (∃ d : ℕ, 0 < d ∧ legendreSym p (-(d : ℤ)) = 1 ∧
      ∀ z : Zsqrtd (-(d : ℤ)),
        (p : Zsqrtd (-(d : ℤ))) ∣ z ^ p + ((p - 1).factorial : Zsqrtd (-(d : ℤ))) * z) ∧
    (∃ d : ℕ, 0 < d ∧ legendreSym p (-(d : ℤ)) = -1 ∧
      ∀ z : Zsqrtd (-(d : ℤ)),
        (p : Zsqrtd (-(d : ℤ))) ∣
          (star z) ^ p + ((p - 1).factorial : Zsqrtd (-(d : ℤ))) * z) := by
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)
  constructor
  · have hcast : (Int.cast (-((p - 1 : ℕ) : ℤ)) : ZMod p) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]
      push_cast
      simp
    have hne0 : (Int.cast (-((p - 1 : ℕ) : ℤ)) : ZMod p) ≠ 0 := by
      rw [hcast]
      exact one_ne_zero
    have hleg : legendreSym p (-((p - 1 : ℕ) : ℤ)) = 1 := by
      rw [legendreSym.eq_one_iff p hne0, hcast]
      exact ⟨1, by ring⟩
    refine ⟨p - 1, by omega, hleg, ?_⟩
    intro z
    have hjump := quad_twisted_dwork_jump p hp2 ((p - 1 : ℕ) : ℤ) hne0 z
    unfold quadFrobTwist at hjump
    rw [if_neg (by rw [hleg]; norm_num)] at hjump
    exact hjump
  · have hchar : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n p]
      exact hp2
    obtain ⟨a, ha_nsq⟩ := FiniteField.exists_nonsquare (F := ZMod p) hchar
    have ha_ne0 : a ≠ 0 := by
      intro h0
      apply ha_nsq
      rw [h0]
      exact ⟨0, by ring⟩
    have hval_pos : 0 < a.val := Nat.pos_of_ne_zero fun hv => ha_ne0 ((ZMod.val_eq_zero a).mp hv)
    have hval_lt : a.val < p := a.val_lt
    let d : ℕ := p - a.val
    have hd_pos : 0 < d := by omega
    have hcast : (Int.cast (-(d : ℤ)) : ZMod p) = a := by
      dsimp [d]
      rw [Nat.cast_sub hval_lt.le]
      push_cast
      simp
    have hleg : legendreSym p (-(d : ℤ)) = -1 := by
      rw [legendreSym.eq_neg_one_iff, hcast]
      exact ha_nsq
    refine ⟨d, hd_pos, hleg, ?_⟩
    intro z
    have hunram : (Int.cast (-(d : ℤ)) : ZMod p) ≠ 0 := by
      rw [hcast]; exact ha_ne0
    have hjump := quad_twisted_dwork_jump p hp2 (d : ℤ) hunram z
    unfold quadFrobTwist at hjump
    rw [if_pos hleg] at hjump
    exact hjump

/-- **Universal All-Primes Quadratic Dwork Coverage**:
every rational prime `p` (both `p = 2` via `ℚ(√-7)` / `ℚ(√-3)` and every odd prime `p`
via `ℤ[√-d]`) admits both an unramified-split and an unramified-inert imaginary quadratic
order achieving the degree-`p` Dwork `+1` valuation jump. -/
theorem every_prime_has_split_and_inert_quadratic_dwork (p : ℕ) [hp : Fact p.Prime] :
    (p = 2 ∧
      (∀ z : HalfQuadInt 2,
        (2 : HalfQuadInt 2) ∣ z ^ 2 + ((2 - 1).factorial : HalfQuadInt 2) * z) ∧
      (∀ z : HalfQuadInt 1,
        (2 : HalfQuadInt 1) ∣
          (HalfQuadInt.conj z) ^ 2 + ((2 - 1).factorial : HalfQuadInt 1) * z)) ∨
    (p ≠ 2 ∧
      (∃ d : ℕ, 0 < d ∧ legendreSym p (-(d : ℤ)) = 1 ∧
        ∀ z : Zsqrtd (-(d : ℤ)),
          (p : Zsqrtd (-(d : ℤ))) ∣ z ^ p + ((p - 1).factorial : Zsqrtd (-(d : ℤ))) * z) ∧
      (∃ d : ℕ, 0 < d ∧ legendreSym p (-(d : ℤ)) = -1 ∧
        ∀ z : Zsqrtd (-(d : ℤ)),
          (p : Zsqrtd (-(d : ℤ))) ∣
            (star z) ^ p + ((p - 1).factorial : Zsqrtd (-(d : ℤ))) * z)) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · left
    exact ⟨rfl, halfQuad_split_two_dwork_jump ⟨1, rfl⟩, halfQuad_inert_two_twisted_dwork_jump ⟨0, rfl⟩⟩
  · right
    exact ⟨hp2, odd_prime_exists_split_and_inert_quadratic_dwork p hp2⟩

/-!
## 4. Galois conjugacy-class projectors and resolution of the inert-prime sign deficit
-/

/-- Split Galois conjugacy-class indicator `(1 + χ) / 2` (`h = 1 ∈ Gal(K/ℚ)`). -/
def splitClassProjector (chiVal : ℝ) : ℝ := (1 + chiVal) / 2

/-- Inert Galois conjugacy-class indicator `(1 - χ) / 2` (`h = conj ∈ Gal(K/ℚ)`). -/
def inertClassProjector (chiVal : ℝ) : ℝ := (1 - chiVal) / 2

/-- Adding the split and inert Galois conjugacy-class projectors recovers the rational
zeta weight `1`, while subtracting them recovers the quadratic character weight `χ`,
and doubling the split projector recovers the untwisted Dedekind weight `1 + χ`. -/
theorem galois_class_projector_decomposition (chiVal : ℝ) :
    splitClassProjector chiVal + inertClassProjector chiVal = 1 ∧
      splitClassProjector chiVal - inertClassProjector chiVal = chiVal ∧
      2 * splitClassProjector chiVal = 1 + chiVal := by
  unfold splitClassProjector inertClassProjector
  refine ⟨by ring, by ring, by ring⟩

/-- Untwisted Gaussian Dedekind von Mangoldt stream `(1 + χ_4(n)) * Λ(n)`. -/
def untwistedGaussianVonMangoldt (n : ℕ) : ℝ :=
  (1 + (ZMod.χ₄ n : ℝ)) * ArithmeticFunction.vonMangoldt n

/-- Relative Dirichlet-beta von Mangoldt stream `χ_4(n) * Λ(n)`. -/
def relativeBetaVonMangoldt (n : ℕ) : ℝ :=
  (ZMod.χ₄ n : ℝ) * ArithmeticFunction.vonMangoldt n

/-- Conjugation-twisted inert-class Gaussian von Mangoldt stream `((1 - χ_4(n)) / 2) * Λ(n)`. -/
def inertTwistedGaussianVonMangoldt (n : ℕ) : ℝ :=
  inertClassProjector (ZMod.χ₄ n : ℝ) * ArithmeticFunction.vonMangoldt n

/-- Reconstructing both the rational `Λ` stream (`ζ`) and the relative `χ_4 Λ` stream (`β`)
from the split-class stream `untwistedGaussianVonMangoldt / 2` and the conjugation-twisted
inert-class stream `inertTwistedGaussianVonMangoldt`. -/
theorem gaussian_split_inert_stream_reconstruction (n : ℕ) :
    untwistedGaussianVonMangoldt n / 2 + inertTwistedGaussianVonMangoldt n =
        ArithmeticFunction.vonMangoldt n ∧
      untwistedGaussianVonMangoldt n / 2 - inertTwistedGaussianVonMangoldt n =
        relativeBetaVonMangoldt n := by
  unfold untwistedGaussianVonMangoldt inertTwistedGaussianVonMangoldt
    relativeBetaVonMangoldt inertClassProjector
  constructor <;> ring

/-- At every inert prime `p ≡ 3 (mod 4)`, the untwisted Dedekind coefficient `(1 + χ_4(p)) Λ(p)`
vanishes and the relative `β` coefficient `χ_4(p) Λ(p)` is strictly negative (`-log p < 0`),
while the conjugation-twisted inert-class coefficient equals `+log p > 0`. -/
theorem inertTwistedGaussianVonMangoldt_prime_mod_four_three_pos
    {p : ℕ} (hp : Nat.Prime p) (hmod : p % 4 = 3) :
    untwistedGaussianVonMangoldt p = 0 ∧
      relativeBetaVonMangoldt p < 0 ∧
      inertTwistedGaussianVonMangoldt p = Real.log (p : ℝ) ∧
      0 < inertTwistedGaussianVonMangoldt p := by
  have hchi : ZMod.χ₄ (p : ZMod 4) = -1 := ZMod.χ₄_nat_three_mod_four hmod
  have hvm : ArithmeticFunction.vonMangoldt p = Real.log (p : ℝ) :=
    ArithmeticFunction.vonMangoldt_apply_prime hp
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  unfold untwistedGaussianVonMangoldt relativeBetaVonMangoldt
    inertTwistedGaussianVonMangoldt inertClassProjector
  rw [hchi, hvm]
  push_cast
  refine ⟨by ring, by linarith, by ring, by linarith⟩

/-- Zero-residue sign-balancing across the two Galois conjugacy classes of a quadratic
extension `K / ℚ` (`ζ_K(s) = ζ(s) L(s, χ)`):
the split-class residue `r_split = -(ord_ζ + ord_L) / 2` and inert-class residue
`r_inert = -(ord_ζ - ord_L) / 2` sum to `-ord_ζ`. In particular, at any real zero `ρ ∈ (0, 1)`
where `ζ(ρ) ≠ 0` (`ord_ζ = 0`) and `ord_L = m_K > 0` (the Siegel/real-zero regime of `β` or
`L(s, χ)`), `r_split = -m_K / 2 < 0` (split-prime deficit) whereas `r_inert = +m_K / 2 > 0`
(strictly positive inert-prime excess). -/
theorem quadratic_real_zero_residue_sign_balance (ordZeta ordL : ℕ) :
    let rSplit : ℝ := -(((ordZeta : ℝ) + (ordL : ℝ)) / 2)
    let rInert : ℝ := -(((ordZeta : ℝ) - (ordL : ℝ)) / 2)
    rSplit + rInert = -(ordZeta : ℝ) ∧
      (ordZeta = 0 → 0 < ordL → rSplit < 0 ∧ 0 < rInert ∧ rSplit + rInert = 0) := by
  dsimp
  refine ⟨by ring, ?_⟩
  intro hz hL
  subst hz
  have hLpos : (0 : ℝ) < (ordL : ℝ) := Nat.cast_pos.mpr hL
  refine ⟨by linarith, by linarith, by ring⟩

end
end F1.ThetaLinkModel
