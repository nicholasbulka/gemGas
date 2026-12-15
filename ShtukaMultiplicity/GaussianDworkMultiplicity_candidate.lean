import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Wilson
import F1.ThetaLinkModel.GaussianTwistedLink_candidate

/-!
# CM Gaussian-integer twisted Dwork jump and the multiplicity engine

> **STATUS: NON-FRONTIER (Archived Pre-Pivot Exploration — 2026-12-14)**
> Retired from the active frontier. Auxiliary-prime radix-`q` digit masking (`erhLowSummand`,
> `erhDigitMaskEquiv`) and tensor momentum-tag vocabulary are no longer on the active path,
> which pivots to intrinsic shtuka variation, Borger `𝔽₁` (`Λ`-ring) Pólya lifts, and native
> CM curve multiplicity without external radices. Retained as a compiled historical artifact.

This module connects the `x`-axis conjugation symmetry of `ℤ[i]` (`v^2 = u^3 - u` CM)
with the dynamic Dwork `+1` valuation jump and the three core algebraic mechanisms
of multiplicity creation:

1. **CM Galois-twisted Dwork jump at split and inert primes**:
   Pairing `p`-th power Frobenius on `ℤ[i]` with complex conjugation at inert primes
   `p ≡ 3 (mod 4)` (`gaussianFrobTwist p z`) yields
   `(p : ℤ[i]) ∣ (gaussianFrobTwist p z)^p + (p - 1)! * z`
   at **degree `p`** for every odd prime `p` (`p ≡ 1` or `3 (mod 4)`) and every `z ∈ ℤ[i]`,
   keeping inert primes on the `O(1 / p)` Dwork scale `(p - 1) / p^2`.
   Conversely, without conjugation, at `z = i` and every inert prime `p ≡ 3 (mod 4)`,
   `(p : ℤ[i]) ∤ i^p + (p - 1)! * i`.

2. **Auxiliary-prime digit carry and rank-preserving `m`-th power injection**:
   For `m = q^u` a power of an auxiliary prime `q`, `b^m ≡ b (mod q)`, so decomposing
   `u₀ + q^m v = (u₀ + q^m (v - b^m)) + (q b)^m` injects a genuine `m`-th power `(q b)^m`
   while the auxiliary residue `c ≡ v - b^m ≡ v - b (mod q)` leaves all `q` choices of `v`
   open, giving a bijective `q^(m + 2)`-element state space (`q`-fold rank survival).

3. **Slope-separated tag addition at frequency `1 / m` and idempotent bit filtering**:
   Formalizes the momentum-splitting induction (Example 5.2) showing `m` factors confined
   to `s ≤ β` (`1 / m ≤ β < 1 / (m - 1)`) with tag `1` on `[1 - (m - 1) β, β]` force
   strictly positive factor momenta (`(0, 0)` avoided) and accumulate all `m` tags at `s = 1`,
   together with the idempotent bit polynomial `P_k(X)` (Lemma 19.3) whose Hasse derivatives
   `[Y^i] P_k(M + Y)` vanish identically for `1 ≤ i < k` whenever `M^2 = M`.
-/

namespace F1.ThetaLinkModel
noncomputable section

open scoped BigOperators
open Polynomial

/-!
## 1. CM Gaussian-integer twisted Dwork `+1` valuation jump
-/

/-- The CM Frobenius twist on `ℤ[i]`: complex conjugation (`x`-axis reflection) at
inert primes `p ≡ 3 (mod 4)`, and the identity elsewhere. -/
def gaussianFrobTwist (p : ℕ) (z : GaussianInt) : GaussianInt :=
  if p % 4 = 3 then star z else z

/-- Wilson's congruence as integer divisibility: `p ∣ (p - 1)! + 1` for every prime `p`. -/
theorem int_prime_dvd_pred_factorial_add_one (p : ℕ) [Fact p.Prime] :
    (p : ℤ) ∣ ((p - 1).factorial : ℤ) + 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.wilsons_lemma p]
  ring

/-- Universal CM Dwork degree-`p` divisibility on `ℤ[i]`:
for every odd prime `p` (both split `p ≡ 1 (mod 4)` and inert `p ≡ 3 (mod 4)`)
and every Gaussian integer `z ∈ ℤ[i]`,
`(p : ℤ[i]) ∣ (gaussianFrobTwist p z)^p + (p - 1)! * z`. -/
theorem gaussian_twisted_dwork_jump (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (z : GaussianInt) :
    (p : GaussianInt) ∣
      (gaussianFrobTwist p z) ^ p + ((p - 1).factorial : GaussianInt) * z := by
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have hodd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
    omega
  obtain ⟨w, hw⟩ := int_prime_dvd_pred_factorial_add_one p
  have hwilson : (p : GaussianInt) ∣
      ((((p - 1).factorial : ℤ) + 1 : ℤ) : GaussianInt) * z := by
    refine ⟨(w : GaussianInt) * z, ?_⟩
    have hcast := congrArg (Int.cast : ℤ → GaussianInt) hw
    push_cast at hcast ⊢
    rw [hcast]
    ring
  have hfrob : (p : GaussianInt) ∣ (gaussianFrobTwist p z) ^ p - z := by
    rcases hmod4 with h1 | h3
    · have hne3 : p % 4 ≠ 3 := by omega
      unfold gaussianFrobTwist
      rw [if_neg hne3]
      exact gaussian_split_powerLink p h1 z
    · unfold gaussianFrobTwist
      rw [if_pos h3]
      exact gaussian_inert_twistedLink p h3 z
  have hsum := dvd_add hfrob hwilson
  convert hsum using 1
  push_cast
  ring

/-- Necessity of the `x`-axis conjugation twist at inert primes:
for every prime `p ≡ 3 (mod 4)`, the untwisted degree-`p` Dwork numerator
`z^p + (p - 1)! * z` is **not** divisible by `p` in `ℤ[i]` at `z = i`. -/
theorem gaussian_untwisted_inert_dwork_fails (p : ℕ) [hp : Fact p.Prime]
    (hp3 : p % 4 = 3) :
    ¬ ((p : GaussianInt) ∣
        gaussianI ^ p + ((p - 1).factorial : GaussianInt) * gaussianI) := by
  intro hdvd
  have hinert : (p : GaussianInt) ∣ gaussianI ^ p - star gaussianI :=
    gaussian_inert_powerLink p hp3 gaussianI
  obtain ⟨w, hw⟩ := int_prime_dvd_pred_factorial_add_one p
  have hwilson : (p : GaussianInt) ∣
      ((((p - 1).factorial : ℤ) + 1 : ℤ) : GaussianInt) * gaussianI := by
    refine ⟨(w : GaussianInt) * gaussianI, ?_⟩
    have hcast := congrArg (Int.cast : ℤ → GaussianInt) hw
    push_cast at hcast ⊢
    rw [hcast]
    ring
  have hstarI : star gaussianI = -gaussianI := by
    ext <;> simp [gaussianI]
  rw [hstarI, sub_neg_eq_add] at hinert
  have hcomb : (p : GaussianInt) ∣ (-2 : ℤ) * gaussianI := by
    have h1 := dvd_sub hdvd (dvd_add hinert hwilson)
    convert h1 using 1
    push_cast
    ring
  rcases hcomb with ⟨q, hq⟩
  have him := congrArg Zsqrtd.im hq
  simp [gaussianI, Zsqrtd.im_mul] at him
  have hdvd2 : (p : ℤ) ∣ 2 := ⟨-q.im, by linarith⟩
  have hnat2 : p ∣ 2 := Int.natCast_dvd_natCast.mp hdvd2
  have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hnat2
  omega

/-!
## 2. Auxiliary-prime digit carry and rank-preserving `m`-th power split
-/

/-- Shadow of Frobenius at `q^u`: for a prime `q`, `b^(q^u) ≡ b (mod q)` for all `u : ℕ`. -/
theorem prime_dvd_pow_prime_pow_sub (q : ℕ) [Fact q.Prime] (u : ℕ) (b : ℤ) :
    (q : ℤ) ∣ b ^ (q ^ u) - b := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  induction u with
  | zero => simp
  | succ u ih =>
      have hsub : (b : ZMod q) ^ (q ^ u) = (b : ZMod q) := sub_eq_zero.mp ih
      rw [pow_succ, pow_mul, hsub, ZMod.pow_card, sub_self]

/-- The low summand `w = u₀ + q^(q^u) * (v - b^(q^u))` of the auxiliary-digit split. -/
def erhLowSummand (q u : ℕ) (u₀ v b : ℤ) : ℤ :=
  u₀ + (q : ℤ) ^ (q ^ u) * (v - b ^ (q ^ u))

/-- The high-power summand `z = (q * b)^(q^u)`, an exact `m = q^u`-th power. -/
def erhHighPowerSummand (q u : ℕ) (b : ℤ) : ℤ :=
  ((q : ℤ) * b) ^ (q ^ u)

/-- Exact reconstruction `w + z = u₀ + q^m * v` with `z` an `m = q^u`-th power. -/
theorem erhLowSummand_add_erhHighPowerSummand (q u : ℕ) (u₀ v b : ℤ) :
    erhLowSummand q u u₀ v b + erhHighPowerSummand q u b =
      u₀ + (q : ℤ) ^ (q ^ u) * v := by
  unfold erhLowSummand erhHighPowerSummand
  rw [mul_pow]
  ring

/-- Modulo `q^(m + 1)` (`m = q^u`), replacing `b` by `b^m` leaves `w` congruent to
`u₀ + q^m * (v - b)`, so `w mod q^(m + 1)` reveals only `c = (v - b) mod q`. -/
theorem erhLowSummand_congr_mod_pow_succ (q : ℕ) [Fact q.Prime] (u : ℕ) (u₀ v b : ℤ) :
    ((q : ℤ) ^ (q ^ u + 1)) ∣
      erhLowSummand q u u₀ v b - (u₀ + (q : ℤ) ^ (q ^ u) * (v - b)) := by
  obtain ⟨k, hk⟩ := prime_dvd_pow_prime_pow_sub q u b
  refine ⟨-k, ?_⟩
  unfold erhLowSummand
  have hdiff :
      u₀ + (q : ℤ) ^ (q ^ u) * (v - b ^ (q ^ u)) - (u₀ + (q : ℤ) ^ (q ^ u) * (v - b)) =
        -(q : ℤ) ^ (q ^ u) * (b ^ (q ^ u) - b) := by
    ring
  rw [hdiff, hk, pow_succ]
  ring

/-- Table (2.5) rank survival bijection: recording `(u₀, c = v - b, v)` on
`Fin (q^m) × ZMod q × ZMod q` is a bijection of cardinality `q^(m + 2)`, leaving all `q`
values of the extra digit `v` independent for every fixed `(u₀, c)`. -/
def erhDigitMaskEquiv (q m : ℕ) :
    Fin (q ^ m) × ZMod q × ZMod q ≃ Fin (q ^ m) × ZMod q × ZMod q where
  toFun x := (x.1, x.2.1 - x.2.2, x.2.1)
  invFun y := (y.1, y.2.2, y.2.2 - y.2.1)
  left_inv := by
    rintro ⟨u₀, v, b⟩
    simp
  right_inv := by
    rintro ⟨u₀, c, v⟩
    simp

/-- Cardinality of the `(u₀, c, v)` tuple space equals `q^(m + 2)` when `0 < q`,
strictly multiplying the `(u₀, c)` state count `q^(m + 1)` by `q`. -/
theorem card_erhDigitMaskSpace {q m : ℕ} [NeZero q] :
    Fintype.card (Fin (q ^ m) × ZMod q × ZMod q) = q ^ (m + 2) := by
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  ring

/-!
## 3. Slope-separated tag addition at frequency `1 / m` (Example 5.2)
-/

/-- Momentum-splitting induction step at frequency `1 / m` (OpenAI ERH Example 5.2):
if `1 / m ≤ β < 1 / (m - 1)` with `m ≥ 2`, `1 ≤ j < m`, and `s = s₁ + s₂` satisfies
`s₁ ≤ j * β` (last spectrum of first `j` factors) and `s₂ ≤ β` (last spectrum of `(j + 1)`-st
factor), then:
1. `s ≤ (j + 1) * β` (spectrum propagation);
2. whenever `s ≥ 1 - (m - (j + 1)) * β`, we have `s₁ ≥ 1 - (m - j) * β > 0` and
   `1 - (m - 1) * β ≤ s₂ ≤ β` with `s₂ > 0` (avoiding the `(0, 0)` origin exception!). -/
theorem slope_tag_addition_step {m j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j < m)
    {β s s₁ s₂ : ℝ}
    (hβ_lo : 1 / (m : ℝ) ≤ β)
    (hβ_hi : β < 1 / ((m : ℝ) - 1))
    (hsplit : s = s₁ + s₂)
    (hs₁ : s₁ ≤ (j : ℝ) * β)
    (hs₂ : s₂ ≤ β) :
    s ≤ ((j + 1 : ℕ) : ℝ) * β ∧
    (1 - ((m - (j + 1) : ℕ) : ℝ) * β ≤ s →
      1 - ((m - j : ℕ) : ℝ) * β ≤ s₁ ∧
      0 < s₁ ∧
      1 - ((m - 1 : ℕ) : ℝ) * β ≤ s₂ ∧
      0 < s₂) := by
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hβ_mul : ((m : ℝ) - 1) * β < 1 := (lt_div_iff₀' hm1_pos).mp hβ_hi
  refine ⟨?_, ?_⟩
  · push_cast
    linarith
  · intro hs_lo
    have hcast_mj1 : ((m - (j + 1) : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : j + 1 ≤ m), Nat.cast_add, Nat.cast_one]
      ring
    have hcast_mj : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) :=
      Nat.cast_sub (le_of_lt hjm)
    have hcast_m1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hcast_mj1] at hs_lo
    rw [hcast_mj, hcast_m1]
    have hs₁_lo : 1 - ((m : ℝ) - (j : ℝ)) * β ≤ s₁ := by linarith
    have hs₂_lo : 1 - ((m : ℝ) - 1) * β ≤ s₂ := by linarith
    have hj_ge1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hβ_pos : 0 < β := lt_of_lt_of_le (div_pos one_pos (by linarith)) hβ_lo
    have hmj_le : ((m : ℝ) - (j : ℝ)) * β ≤ ((m : ℝ) - 1) * β :=
      mul_le_mul_of_nonneg_right (by linarith) hβ_pos.le
    refine ⟨hs₁_lo, by linarith, hs₂_lo, by linarith⟩

/-- Full `m`-fold tag accumulation at target momentum `s = 1`:
if `s = ∑_{i < m} s_i` with every factor confined to `s_i ≤ β` (`1 / m ≤ β < 1 / (m - 1)`),
then at `s = 1` every single factor `i` satisfies `1 - (m - 1) * β ≤ s_i ≤ β` and `0 < s_i`,
so every factor contributes its tag with zero origin-splitting loss. -/
theorem slope_tag_full_multiplicity_at_one {m : ℕ} (hm : 2 ≤ m) {β : ℝ}
    (_hβ_lo : 1 / (m : ℝ) ≤ β)
    (hβ_hi : β < 1 / ((m : ℝ) - 1))
    (s : Fin m → ℝ)
    (hsum : ∑ i : Fin m, s i = 1)
    (hspec : ∀ i : Fin m, s i ≤ β) :
    ∀ i : Fin m, 1 - ((m - 1 : ℕ) : ℝ) * β ≤ s i ∧ s i ≤ β ∧ 0 < s i := by
  intro i
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hβ_mul : ((m : ℝ) - 1) * β < 1 := (lt_div_iff₀' hm1_pos).mp hβ_hi
  have hrest : ∑ j ∈ Finset.univ.erase i, s j ≤ ((m - 1 : ℕ) : ℝ) * β := by
    have hle : ∑ j ∈ Finset.univ.erase i, s j ≤ ∑ _j ∈ Finset.univ.erase i, β :=
      Finset.sum_le_sum fun j _ => hspec j
    simpa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] using hle
  have hsplit : s i + ∑ j ∈ Finset.univ.erase i, s j = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hsum]
  have hlo : 1 - ((m - 1 : ℕ) : ℝ) * β ≤ s i := by linarith
  have hcast_m1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  refine ⟨hlo, hspec i, ?_⟩
  rw [hcast_m1] at hlo
  linarith

/-!
## 4. High-digit idempotent bit polynomial and Hasse-derivative vanishing (Lemma 19.3)
-/

/-- The high-order bit-filtering polynomial
`P_k(X) = ∑_{u = k}^{2k - 1} choose (2k - 1) u * X^u * (1 - X)^(2k - 1 - u)`. -/
def bitFilterPoly (R : Type*) [CommRing R] (k : ℕ) : R[X] :=
  ∑ u ∈ Finset.Ico k (2 * k),
    (Nat.choose (2 * k - 1) u : R) • (X ^ u * (1 - X) ^ (2 * k - 1 - u))

/-- Every coefficient of `bitFilterPoly R k` below degree `k` vanishes (`X^k ∣ P_k(X)`). -/
theorem coeff_bitFilterPoly_eq_zero_of_lt {R : Type*} [CommRing R] {k i : ℕ}
    (hi : i < k) :
    (bitFilterPoly R k).coeff i = 0 := by
  unfold bitFilterPoly
  rw [finset_sum_coeff]
  refine Finset.sum_eq_zero fun u hu => ?_
  have huk : k ≤ u := (Finset.mem_Ico.mp hu).1
  rw [coeff_smul, mul_comm (X ^ u), coeff_mul_X_pow']
  rw [if_neg (not_le_of_gt (lt_of_lt_of_le hi huk)), smul_zero]

/-- `X^k` divides `bitFilterPoly R k`. -/
theorem X_pow_dvd_bitFilterPoly {R : Type*} [CommRing R] (k : ℕ) :
    X ^ k ∣ bitFilterPoly R k := by
  rw [X_pow_dvd_iff]
  intro i hi
  exact coeff_bitFilterPoly_eq_zero_of_lt hi

/-- Symmetry identity `P_k(X) + P_k(1 - X) = 1` for `k ≥ 1`, coming from the two halves
of `(X + (1 - X))^(2k - 1) = 1`. -/
theorem bitFilterPoly_add_comp_one_sub {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    bitFilterPoly R k + (bitFilterPoly R k).comp (1 - X) = 1 := by
  have hbinom := add_pow (X : R[X]) (1 - X) (2 * k - 1)
  have hsum1 : (X + (1 - X) : R[X]) = 1 := by ring
  rw [hsum1, one_pow] at hbinom
  have hsplit : Finset.range (2 * k) = Finset.range k ∪ Finset.Ico k (2 * k) := by
    ext u
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k (2 * k)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have h1 := Finset.mem_range.mp hu1
    have h2 := (Finset.mem_Ico.mp hu2).1
    omega
  have hrange_eq : 2 * k - 1 + 1 = 2 * k := by omega
  rw [hrange_eq, hsplit, Finset.sum_union hdisj] at hbinom
  have hcomp :
      (bitFilterPoly R k).comp (1 - X) =
        ∑ u ∈ Finset.range k,
          (X : R[X]) ^ u * (1 - X) ^ (2 * k - 1 - u) * (Nat.choose (2 * k - 1) u : R[X]) := by
    unfold bitFilterPoly
    rw [sum_comp]
    simp only [smul_comp, mul_comp, pow_comp, X_comp, sub_comp, one_comp]
    have hsub_self : (1 : R[X]) - (1 - X) = X := by ring
    simp_rw [hsub_self]
    refine Finset.sum_bij (fun u _ => 2 * k - 1 - u) ?_ ?_ ?_ ?_
    · intro u hu
      have hu' := Finset.mem_Ico.mp hu
      rw [Finset.mem_range]
      dsimp only
      omega
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := Finset.mem_Ico.mp hu₁
      have h2 := Finset.mem_Ico.mp hu₂
      dsimp only at heq
      omega
    · intro v hv
      have hv' := Finset.mem_range.mp hv
      refine ⟨2 * k - 1 - v, ?_, ?_⟩
      · rw [Finset.mem_Ico]
        omega
      · dsimp only
        omega
    · intro u hu
      have hu' := Finset.mem_Ico.mp hu
      have hle : u ≤ 2 * k - 1 := by omega
      have hsub2 : 2 * k - 1 - (2 * k - 1 - u) = u := by omega
      dsimp only
      rw [hsub2, Nat.choose_symm hle, Algebra.smul_def]
      norm_cast
      ring
  have hhi :
      bitFilterPoly R k =
        ∑ u ∈ Finset.Ico k (2 * k),
          (X : R[X]) ^ u * (1 - X) ^ (2 * k - 1 - u) * (Nat.choose (2 * k - 1) u : R[X]) := by
    unfold bitFilterPoly
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Algebra.smul_def]
    norm_cast
    ring
  rw [hcomp, hhi, add_comm]
  exact hbinom.symm

/-- Universal polynomial evaluation on an idempotent `e^2 = e`:
`f.eval e = f.eval 0 * (1 - e) + f.eval 1 * e`. -/
theorem eval_idempotent {A : Type*} [CommRing A] (f : A[X]) {e : A} (he : e * e = e) :
    f.eval e = f.eval 0 * (1 - e) + f.eval 1 * e := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [eval_add]
      rw [hp, hq]
      ring
  | monomial n a =>
      cases n with
      | zero =>
          simp only [monomial_zero_left, eval_C]
          ring
      | succ n =>
          have he_pow : e ^ (n + 1) = e := by
            induction n with
            | zero => simp
            | succ m ih => rw [pow_succ, ih, he]
          simp only [eval_monomial, he_pow, zero_pow (Nat.succ_ne_zero n), mul_zero,
            zero_mul, zero_add, one_pow, mul_one]

/-- Coefficient of `p.comp (-X)` at index `j`. -/
theorem coeff_comp_neg_X {A : Type*} [CommRing A] (p : A[X]) (j : ℕ) :
    (p.comp (-X)).coeff j = (-1 : A) ^ j * p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [add_comp, coeff_add, hp, hq]
      ring
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, neg_pow]
      have hmul : C a * ((-1 : A[X]) ^ n * X ^ n) = C (a * (-1 : A) ^ n) * X ^ n := by
        simp [mul_assoc]
      rw [hmul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
      split_ifs with h
      · subst h; ring
      · ring

/-- High-digit idempotent bit identity (OpenAI ERH Lemma 19.3):
for any idempotent `M * M = M` in a commutative ring `A` and `k ≥ 1`, expanding
`P_k(M + Y)` in `A[Y]` gives constant term `M` and **identically zero** Hasse-derivative
coefficients `[Y^i] P_k(M + Y) = 0` for all `1 ≤ i < k` (eliminating all low-slot terms!). -/
theorem bitFilterPoly_idempotent_hasse_vanishing
    {A : Type*} [CommRing A] {k : ℕ} (hk : 1 ≤ k) {M : A} (hM : M * M = M) :
    let P_AY : (A[X])[X] := bitFilterPoly A[X] k
    let shifted : A[X] := P_AY.eval (C M + X)
    shifted.coeff 0 = M ∧
    ∀ i : ℕ, 1 ≤ i → i < k → shifted.coeff i = 0 := by
  intro P_AY shifted
  -- Evaluate `Q(Z) = P_k(Z + Y)` at the idempotent `Z = C M` in `A[Y]`:
  let Q : (A[X])[X] := P_AY.comp (X + C (X : A[X]))
  have hQ_eval : Q.eval (C M) = shifted := by
    simp [Q, shifted, eval_comp]
  have hCM_idem : (C M : A[X]) * C M = C M := by
    rw [← C_mul, hM]
  have hQ0 : Q.eval 0 = bitFilterPoly A k := by
    simp only [Q, eval_comp, eval_add, eval_X, eval_C, zero_add]
    unfold P_AY bitFilterPoly
    simp [eval_finset_sum, Algebra.smul_def]
  have hQ1 : Q.eval 1 = 1 - (bitFilterPoly A k).comp (-X) := by
    have h1 : Q.eval 1 = (bitFilterPoly A k).comp (1 + X) := by
      simp only [Q, eval_comp, eval_add, eval_X, eval_C]
      unfold P_AY bitFilterPoly
      simp [sum_comp, eval_finset_sum, Algebra.smul_def]
    rw [h1]
    have hsymm := congrArg (fun p : A[X] => p.comp (-X))
      (bitFilterPoly_add_comp_one_sub (R := A) hk)
    simp only [add_comp, comp_assoc, one_comp] at hsymm
    have h1sub : (1 - X : A[X]).comp (-X) = 1 + X := by
      simp [sub_comp]
    rw [h1sub] at hsymm
    linear_combination hsymm
  have hformula :
      shifted = bitFilterPoly A k * (1 - C M) +
        (1 - (bitFilterPoly A k).comp (-X)) * C M := by
    rw [← hQ_eval, eval_idempotent Q hCM_idem, hQ0, hQ1]
  have hk_pos : 0 < k := hk
  have hP0 : (bitFilterPoly A k).coeff 0 = 0 :=
    coeff_bitFilterPoly_eq_zero_of_lt hk_pos
  rw [hformula]
  refine ⟨?_, ?_⟩
  · have hsub1 : (1 - C M : A[X]) = C (1 - M) := by rw [map_sub, C_1]
    rw [hsub1, coeff_add, mul_comm (bitFilterPoly A k), coeff_C_mul,
      mul_comm _ (C M), coeff_C_mul, coeff_sub, coeff_one_zero,
      coeff_comp_neg_X, hP0]
    ring
  · intro i hi1 hik
    have hPi : (bitFilterPoly A k).coeff i = 0 :=
      coeff_bitFilterPoly_eq_zero_of_lt hik
    have hsub1 : (1 - C M : A[X]) = C (1 - M) := by rw [map_sub, C_1]
    rw [hsub1, coeff_add, mul_comm (bitFilterPoly A k), coeff_C_mul,
      mul_comm _ (C M), coeff_C_mul, coeff_sub]
    have hone_i : (1 : A[X]).coeff i = 0 := by
      rw [coeff_one, if_neg (by omega)]
    rw [hPi, hone_i, coeff_comp_neg_X, hPi]
    ring

end
end F1.ThetaLinkModel
