import ShtukaMultiplicity.ReblockedPoolModPCodim_candidate
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# A fixed base-five criterion on square scales

> **STATUS: ACTIVE FRONTIER (Fixed `q = 5` Square-Scale & Shell-Factorial Equivalence — Zero Tensor Vocabulary)**

For `n ≥ 5` set `X = n²`, `q = 5`, `α = 2 + i`, `k = 5^(Nat.log 5 n)`, and `r = n³`.
The full shell consists of split rational primes in `(X, 5X]`. The integer
`J n` is the part of `(kr)!` supported on that shell. Here `r` normalizes the
factorial inequality and need not equal the rank of any matrix.

The three open bounds below are equivalent. Each is one-sided, with
a constant and a lower threshold allowed to depend on `δ > 0`.

* `SquareBound` controls `k` times the excess of the Dwork-weighted shell.
* `FactorialBound` bounds `log J n` by `(kr/2) log 5 + C r n^δ`.
* `PoolBound` asks for an imported pool witness with loss at most `C n^δ`
  only when the full shell has positive excess.

The last three implications have explicit hypotheses. This file proves
the reductions and equivalences, leaving the common bound open. It uses
the upstream fixed-`q` excess theorem directly, since `k` can be as large as `n`.

Build this module alone from the project root with
`FixedFiveSquareFactorial_candidate.olean`.
-/

namespace F1.ThetaLinkModel.FixedFive

open Finset

/-- All split rational primes in a single base-five shell. -/
def shell (N : ℕ) : Finset ℕ :=
  (Finset.Ioc N (5 * N)).filter (fun p => Nat.Prime p ∧ p % 4 = 1)

/-- The largest power of five at most n, for positive n. -/
def steps (n : ℕ) : ℕ := 5 ^ Nat.log 5 n

/-- The scale for clearing denominators. It does not constrain the pool rank. -/
def rankSize (n : ℕ) : ℕ := n ^ 3

/-- The split-shell part of (steps n * rankSize n)!, in integer quotients. -/
def J (n : ℕ) : ℕ :=
  ∏ p ∈ shell (n ^ 2), p ^ (steps n * rankSize n / p)

noncomputable section

def weight (p : ℕ) : ℝ := dworkSecondGhostSlope p * Real.log (p : ℝ)

def mass (N : ℕ) : ℝ := ∑ p ∈ shell N, weight p

def excess (n : ℕ) : ℝ := mass (n ^ 2) - Real.log 5 / 2

theorem shell_spec {p N : ℕ} (hp : p ∈ shell N) :
    (N < p ∧ p ≤ 5 * N) ∧ Nat.Prime p ∧ p % 4 = 1 :=
  ⟨Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩

theorem steps_le {n : ℕ} (hn : 1 ≤ n) : steps n ≤ n :=
  Nat.pow_log_le_self 5 (show n ≠ 0 by omega)

theorem lt_five_steps (n : ℕ) : n < 5 * steps n := by
  simpa only [steps, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 5) n


/-! ## The split-shell part of the factorial -/

/-- On the square shell every prime square exceeds the factorial argument,
so only the first quotient in Legendre's sum survives. -/
theorem shell_factorial_exponent {n p : ℕ} (hp : p ∈ shell (n ^ 2)) :
    padicValNat p (Nat.factorial (steps n * rankSize n)) =
      steps n * rankSize n / p := by
  have hs := shell_spec hp
  have hpr : p.Prime := hs.2.1
  haveI : Fact p.Prime := ⟨hpr⟩
  have hn : 0 < n := by
    by_contra h
    have hz : n = 0 := by omega
    subst n
    have hle : p ≤ 0 := hs.1.2
    exact (not_le_of_gt hpr.pos) hle
  have hlt : steps n * rankSize n < p ^ 2 := by
    calc
      steps n * rankSize n ≤ n * n ^ 3 := Nat.mul_le_mul_right _ (steps_le hn)
      _ = n ^ 2 * n ^ 2 := by ring
      _ ≤ p * n ^ 2 := Nat.mul_le_mul_right _ hs.1.1.le
      _ < p * p := mul_lt_mul_of_pos_left hs.1.1 hpr.pos
      _ = p ^ 2 := (pow_two p).symm
  have hne : steps n * rankSize n ≠ 0 := by
    unfold steps rankSize
    positivity
  have hlog : Nat.log p (steps n * rankSize n) < 2 := by
    by_contra! h
    exact (not_le_of_gt hlt)
      ((Nat.pow_le_pow_right hpr.pos h).trans (Nat.pow_log_le_self p hne))
  rw [padicValNat_factorial hlog, show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide,
    Finset.sum_singleton, pow_one]

/-- The product retains the full factorial exponent at every shell prime. -/
theorem J_eq_factorial_part (n : ℕ) :
    J n = ∏ p ∈ shell (n ^ 2),
      p ^ (Nat.factorial (steps n * rankSize n)).factorization p := by
  unfold J
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.factorization_def _ (shell_spec hp).2.1, shell_factorial_exponent hp]

/-- The p-exponent is exactly the factorial exponent on the shell,
and is zero everywhere else. -/
theorem J_factorization (n p : ℕ) :
    (J n).factorization p = if p ∈ shell (n ^ 2) then
      (Nat.factorial (steps n * rankSize n)).factorization p else 0 := by
  rw [J_eq_factorial_part, Nat.factorization_prod_apply]
  · by_cases hp : p ∈ shell (n ^ 2)
    · rw [if_pos hp, Finset.sum_eq_single_of_mem p hp]
      · exact Nat.factorization_pow_self (shell_spec hp).2.1
      · intro q hq hqp
        rw [(shell_spec hq).2.1.factorization_pow, Finsupp.single_apply, if_neg hqp]
    · rw [if_neg hp]
      apply Finset.sum_eq_zero
      intro q hq
      have hqp : q ≠ p := fun he => hp (he ▸ hq)
      rw [(shell_spec hq).2.1.factorization_pow, Finsupp.single_apply, if_neg hqp]
  · intro q hq
    exact pow_ne_zero _ (shell_spec hq).2.1.ne_zero

theorem J_pos (n : ℕ) : 0 < J n :=
  Finset.prod_pos fun _ hp => pow_pos (shell_spec hp).2.1.pos _

theorem J_dvd_factorial (n : ℕ) :
    J n ∣ Nat.factorial (steps n * rankSize n) := by
  apply (Nat.factorization_le_iff_dvd (J_pos n).ne' (Nat.factorial_ne_zero _)).mp
  intro p
  rw [J_factorization]
  split
  · exact le_rfl
  · exact Nat.zero_le _

theorem log_J (n : ℕ) :
    Real.log (J n : ℝ) =
      ∑ p ∈ shell (n ^ 2), ((steps n * rankSize n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  unfold J
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (shell_spec hp).2.1.ne_zero)

/-! ## Finite error in the factorial formulation -/

/-- Dividing by p and taking the integer quotient changes the scaled ghost
slope by at most one when the dividend is at most p². Both the quotient
and the ghost term lie between m/p - 1 and m/p. -/
private theorem ghost_floor_error {m p : ℕ} (hp : 0 < p) (hm : m ≤ p ^ 2) :
    |((m / p : ℕ) : ℝ) - (m : ℝ) * dworkSecondGhostSlope p| ≤ 1 := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hupper : ((m / p : ℕ) : ℝ) ≤ (m : ℝ) / (p : ℝ) := by
    apply (le_div_iff₀ hpR).mpr
    exact_mod_cast Nat.div_mul_le_self m p
  have hlower : (m : ℝ) / (p : ℝ) ≤ ((m / p : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ hpR).mpr
    have h : m ≤ (m / p + 1) * p := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (m / p) p]
      have hrem := Nat.mod_lt m hp
      have hdecomp := Nat.div_add_mod m p
      omega
    exact_mod_cast h
  have hnonneg : (0 : ℝ) ≤ (m : ℝ) / (p : ℝ) ^ 2 := by positivity
  have hlim : (m : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
    apply (div_le_iff₀ (pow_pos hpR 2)).mpr
    rw [one_mul]
    exact_mod_cast hm
  have hsplit : (m : ℝ) * dworkSecondGhostSlope p =
      (m : ℝ) / (p : ℝ) - (m : ℝ) / (p : ℝ) ^ 2 := by
    unfold dworkSecondGhostSlope
    field_simp [hpR.ne']
  rw [hsplit]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- An explicit estimate at each positive integer scale, including empty shells. -/
theorem log_J_error {n : ℕ} (hn : 1 ≤ n) :
    |Real.log (J n : ℝ) / (rankSize n : ℝ) - (steps n : ℝ) * mass (n^2)| ≤
      4 * Real.log (5 * (n : ℝ)^2) / (n : ℝ) := by
  let L := Real.log (5 * (n : ℝ)^2)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hrR : (0 : ℝ) < (rankSize n : ℝ) := by
    rw [rankSize, Nat.cast_pow]
    exact pow_pos hnR 3
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hterm : ∀ p ∈ shell (n^2),
      |((steps n * rankSize n / p : ℕ) : ℝ) * Real.log (p : ℝ) -
        (steps n : ℝ) * (rankSize n : ℝ) * weight p| ≤ L := by
    intro p hp
    have hp0 : 0 < p := (shell_spec hp).2.1.pos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp0
    have hlog : Real.log (p : ℝ) ≤ L :=
      Real.log_le_log (zero_lt_one.trans_le hp1) (by exact_mod_cast (shell_spec hp).1.2)
    have hm : steps n * rankSize n ≤ p^2 := by
      calc
        steps n * rankSize n ≤ n * rankSize n := Nat.mul_le_mul_right _ (steps_le hn)
        _ = (n^2)^2 := by unfold rankSize; ring
        _ ≤ p^2 := Nat.pow_le_pow_left (shell_spec hp).1.1.le 2
    have herr := ghost_floor_error hp0 hm
    rw [Nat.cast_mul] at herr
    unfold weight
    rw [← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg (Real.log_nonneg hp1)]
    exact (mul_le_of_le_one_left (Real.log_nonneg hp1) herr).trans hlog
  have hsum :
      |Real.log (J n : ℝ) - (steps n : ℝ) * (rankSize n : ℝ) * mass (n^2)| ≤
        4 * (n : ℝ)^2 * L := by
    rw [log_J, mass, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hL
    have hsub : shell (n^2) ⊆ Finset.Ioc (n^2) (5 * n^2) := Finset.filter_subset _ _
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ioc] at hcard
    exact_mod_cast (by omega : (shell (n^2)).card ≤ 4 * n^2)
  have hrescale :
      Real.log (J n : ℝ) / (rankSize n : ℝ) - (steps n : ℝ) * mass (n^2) =
        (Real.log (J n : ℝ) - (steps n : ℝ) * (rankSize n : ℝ) * mass (n^2)) /
          (rankSize n : ℝ) := by
    field_simp [hrR.ne']
  rw [hrescale, abs_div, abs_of_pos hrR]
  calc
    _ ≤ 4 * (n : ℝ)^2 * L / (rankSize n : ℝ) :=
      div_le_div_of_nonneg_right hsum hrR.le
    _ = 4 * Real.log (5 * (n : ℝ)^2) / (n : ℝ) := by
      rw [rankSize, Nat.cast_pow]
      dsimp only [L]
      field_simp [hnR.ne']

/-! ## Rounding the lower endpoint down to a square -/

/-- Moving the lower endpoint down to a square loses only the upper tail.
There are at most `10*n` integers in that tail, all strictly above `5*n^2`. -/
theorem mass_le_square {n N : ℕ} (hn : 1 ≤ n) (hlo : n^2 ≤ N) (hhi : N < (n+1)^2) :
    mass N ≤ mass (n^2) + 2 * Real.log (5 * (N : ℝ)) / (n : ℝ) := by
  let T := Finset.Ioc (5 * n^2) (5 * N)
  have hn2 : 1 ≤ n^2 := Nat.pow_pos (show 0 < n from hn)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hlog : 0 ≤ Real.log (5 * (N : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 5 * N by omega))
  have hsub : shell N ⊆ shell (n^2) ∪ T := by
    intro p hp
    obtain ⟨⟨hl, hu⟩, hprime, hmod⟩ := shell_spec hp
    apply Finset.mem_union.mpr
    rcases le_or_gt p (5 * n^2) with h | h
    · exact Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hlo hl, h⟩, hprime, hmod⟩)
    · exact Or.inr (Finset.mem_Ioc.mpr ⟨h, hu⟩)
  have hd : Disjoint (shell (n^2)) T := by
    rw [Finset.disjoint_left]
    intro p ha hb
    exact (not_lt_of_ge (shell_spec ha).1.2) (Finset.mem_Ioc.mp hb).1
  have hmain : mass N ≤ mass (n^2) + ∑ p ∈ T, weight p := by
    unfold mass
    rw [← Finset.sum_union hd]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro p hp _
    have hp2 : 2 ≤ p := by
      rcases Finset.mem_union.mp hp with h | h
      · exact (shell_spec h).2.1.two_le
      · have := (Finset.mem_Ioc.mp h).1
        omega
    exact mul_nonneg (dwork_artinHasse_second_ghost_slope hp2).1.1.le
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega)))
  have hcard : T.card ≤ 10 * n := by
    have hN : N ≤ n^2 + 2 * n := by
      have hs : N + 1 ≤ (n + 1)^2 := hhi
      nlinarith
    dsimp only [T]
    rw [Nat.card_Ioc]
    omega
  have hterm : ∀ p ∈ T, weight p ≤
      (1 / (5 * (n : ℝ)^2)) * Real.log (5 * (N : ℝ)) := by
    intro p hp
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hp
    have hp2 : 2 ≤ p := by omega
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
    have hpl : 5 * (n : ℝ)^2 ≤ (p : ℝ) := by exact_mod_cast hl.le
    have hpu : (p : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast hu
    have hsmall : dworkSecondGhostSlope p ≤ 1 / (5 * (n : ℝ)^2) :=
      (dwork_artinHasse_second_ghost_slope hp2).1.2.le.trans
        (one_div_le_one_div_of_le (by positivity) hpl)
    exact mul_le_mul hsmall (Real.log_le_log (zero_lt_one.trans_le hp1) hpu)
      (Real.log_nonneg hp1) (by positivity)
  refine hmain.trans (add_le_add le_rfl ?_)
  calc
    ∑ p ∈ T, weight p
        ≤ ∑ _p ∈ T, (1 / (5 * (n : ℝ)^2)) * Real.log (5 * (N : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = (T.card : ℝ) * ((1 / (5 * (n : ℝ)^2)) * Real.log (5 * (N : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (10 * (n : ℝ)) * ((1 / (5 * (n : ℝ)^2)) * Real.log (5 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (by positivity) hlog)
    _ = 2 * Real.log (5 * (N : ℝ)) / (n : ℝ) := by
          field_simp [hnpos.ne']
          ring


/-! ## Equivalent one-sided subpower estimates -/

/-- Square scales only, at the endpoint k = 5^⌊log₅ n⌋. The left side
is signed, so nonpositive-excess shells cost nothing. -/
def SquareBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧
    ∀ n : ℕ, n₀ ≤ n → (steps n : ℝ) * excess n ≤ C * (n : ℝ) ^ δ

/-- The corresponding unnormalized factorial inequality. -/
def FactorialBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧
    ∀ n : ℕ, n₀ ≤ n →
      Real.log (J n : ℝ) ≤ (steps n : ℝ) * (rankSize n : ℝ) * (Real.log 5 / 2) +
        C * (rankSize n : ℝ) * (n : ℝ) ^ δ

private theorem rankSize_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (rankSize n : ℝ) := by
  unfold rankSize
  positivity

/-- A uniform error bound convenient for absorbing rounding into the constant.
The sharper error, tending to zero, is given by log_J_error. -/
private theorem log_J_error_const {n : ℕ} (hn : 1 ≤ n) :
    |Real.log (J n : ℝ) / (rankSize n : ℝ) - (steps n : ℝ) * mass (n^2)| ≤ 16 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le h1
  refine (log_J_error hn).trans ((div_le_iff₀ hp).mpr ?_)
  rw [Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) (pow_pos hp 2).ne', Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos hp,
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]

private theorem normalize_factorial {n : ℕ} (hn : 1 ≤ n) (C δ : ℝ) :
    Real.log (J n : ℝ) ≤ (steps n : ℝ) * (rankSize n : ℝ) * (Real.log 5 / 2) +
        C * (rankSize n : ℝ) * (n : ℝ) ^ δ ↔
      Real.log (J n : ℝ) / (rankSize n : ℝ) - (steps n : ℝ) * (Real.log 5 / 2) ≤
        C * (n : ℝ) ^ δ := by
  rw [sub_le_iff_le_add, div_le_iff₀ (rankSize_pos hn)]
  constructor <;> intro h <;> linarith only [h]

/-- The floor loss is uniform, so both directions keep the same exponent. -/
theorem squareBound_iff_factorialBound : SquareBound ↔ FactorialBound := by
  constructor
  · intro H δ hδ
    obtain ⟨C, n₀, hc, hh⟩ := H δ hδ
    refine ⟨C + 16, max n₀ 1, by positivity, ?_⟩
    intro n hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    apply (normalize_factorial hn1 _ _).mpr
    have hpow := Real.one_le_rpow (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ)) hδ.le
    have hs := hh n ((le_max_left _ _).trans hn)
    unfold excess at hs
    linarith only [hs, (abs_le.mp (log_J_error_const hn1)).2, hpow]
  · intro H δ hδ
    obtain ⟨C, n₀, hc, hh⟩ := H δ hδ
    refine ⟨C + 16, max n₀ 1, by positivity, ?_⟩
    intro n hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hpow := Real.one_le_rpow (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ)) hδ.le
    have hs := (normalize_factorial hn1 C δ).mp (hh n ((le_max_left _ _).trans hn))
    unfold excess
    linarith only [hs, (abs_le.mp (log_J_error_const hn1)).1, hpow]

/-! ## From square scales to every large integer scale -/

private theorem log_five_mul_le {x δ : ℝ} (hx : 1 ≤ x) (hd : 0 < δ) :
    Real.log (5 * x) ≤ (4 + δ⁻¹) * x ^ δ := by
  have hx0 := zero_lt_one.trans_le hx
  have hpow := Real.one_le_rpow hx hd.le
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 δ)
  rw [Real.log_rpow hx0] at h
  have hlog : Real.log x ≤ δ⁻¹ * x ^ δ := by
    rw [← div_eq_inv_mul, le_div_iff₀ hd]
    linarith only [h]
  rw [Real.log_mul (by norm_num) hx0.ne']
  linarith only [hlog, hpow, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]

private theorem root_le_ten_steps {n N : ℕ} (hn : 1 ≤ n) (hhi : N < (n + 1)^2) :
    (N : ℝ) ^ (1 / 2 : ℝ) ≤ 10 * (steps n : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  have h1 : Real.sqrt (N : ℝ) ≤ (n : ℝ) + 1 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    exact_mod_cast hhi.le
  have h2 : n + 1 ≤ 10 * steps n := by
    have := lt_five_steps n
    omega
  exact h1.trans (by exact_mod_cast h2)

/-- A square-scale upper bound gives the estimate on every sufficiently
large integer N that contradicts the imported fixed-q excess theorem. -/
theorem all_scales_upper (H : SquareBound) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ (A : ℝ) (N₀ : ℕ), 0 ≤ A ∧ ∀ N : ℕ, N₀ ≤ N →
      mass N ≤ Real.log 5 / 2 + A * (N : ℝ) ^ (σ - 1) := by
  let δ := σ - 1 / 2
  have hd : 0 < δ := sub_pos.mpr hσ
  obtain ⟨C, n₀, hC, hbound⟩ := H δ hd
  let A := 10 * (C + 2 * (4 + δ⁻¹))
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A, (max n₀ 1)^2, hA, ?_⟩
  intro N hN
  let n := Nat.sqrt N
  have hn : max n₀ 1 ≤ n := Nat.le_sqrt'.mpr hN
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hlo : n ^ 2 ≤ N := Nat.sqrt_le' N
  have hhi : N < (n + 1)^2 := Nat.lt_succ_sqrt' N
  have hnN : n ≤ N := Nat.sqrt_le_self N
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn1.trans hnN
  have hNp := zero_lt_one.trans_le hN1
  have hlog : 0 ≤ Real.log (5 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hratio : (steps n : ℝ) * (2 * Real.log (5 * (N : ℝ)) / (n : ℝ)) ≤
      2 * Real.log (5 * (N : ℝ)) := by
    rw [← mul_div_assoc, div_le_iff₀ hnR, mul_comm (steps n : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast steps_le hn1) (by positivity)
  have htransfer : (steps n : ℝ) * (mass N - Real.log 5 / 2) ≤
      (C + 2 * (4 + δ⁻¹)) * (N : ℝ) ^ δ := by
    have hs := hbound n ((le_max_left _ _).trans hn)
    unfold excess at hs
    have hpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (n : ℝ))
      (by exact_mod_cast hnN : (n : ℝ) ≤ (N : ℝ)) hd.le
    have hm := mul_le_mul_of_nonneg_left (mass_le_square hn1 hlo hhi)
      (Nat.cast_nonneg (α := ℝ) (steps n))
    linarith only [hm, hratio, hs.trans (mul_le_mul_of_nonneg_left hpow hC),
      log_five_mul_le hN1 hd]
  by_cases hpos : 0 ≤ mass N - Real.log 5 / 2
  · rw [← sub_le_iff_le_add', ← mul_le_mul_iff_right₀
        (Real.rpow_pos_of_pos hNp (1 / 2 : ℝ))]
    calc
      _ ≤ 10 * (steps n : ℝ) * (mass N - Real.log 5 / 2) :=
        mul_le_mul_of_nonneg_right (root_le_ten_steps hn1 hhi) hpos
      _ ≤ A * (N : ℝ) ^ δ := by
        dsimp only [A]
        linarith only [htransfer]
      _ = (N : ℝ) ^ (1 / 2 : ℝ) * (A * (N : ℝ) ^ (σ - 1)) := by
        rw [show δ = 1 / 2 + (σ - 1) by dsimp only [δ]; ring, Real.rpow_add hNp]
        ring
  · exact (sub_nonpos.mp (le_of_not_ge hpos)).trans
      (le_add_of_nonneg_right (mul_nonneg hA (Real.rpow_nonneg hNp.le _)))

/-! ## The conditional fixed-base reducer -/

/-- Use the upstream excess theorem at the single base 5. This argument
does not require a fixed power gap between steps n and n. -/
theorem squareBound_implies_RH_and_betaGRH (H : SquareBound) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH := by
  by_contra hnot
  have hf : ¬IntrinsicGaussianDedekindRightStripFree :=
    mt intrinsicGaussianDedekindRightStripFree_iff.mp hnot
  unfold IntrinsicGaussianDedekindRightStripFree at hf
  push_neg at hf
  obtain ⟨ρ, hlo, hhi, hz⟩ := hf
  obtain ⟨σ, hσ, hσρ⟩ := exists_between hlo
  obtain ⟨A, N₀, hA, hu⟩ := all_scales_upper H hσ
  obtain ⟨N, hN, _, hlarge⟩ := offLineZero_forces_positive_splitPrime_qShell_excess
    hhi hz (by decide : 2 ≤ (5 : ℕ)) hσ hσρ A hA N₀
  apply (not_lt_of_ge (hu N hN))
  simpa only [mass, shell, weight, Nat.cast_ofNat] using hlarge

theorem factorialBound_implies_RH_and_betaGRH (H : FactorialBound) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH :=
  squareBound_implies_RH_and_betaGRH (squareBound_iff_factorialBound.mpr H)

/-! ## The actual calibrated windows at q = 5 -/

/-- Package the full shell on (n², 5n²] with its exact excess as margin.
The hypotheses exclude finitely many small n and nonpositive margins. -/
def window (n : ℕ) (hn : 5 ≤ n) (h : 0 < excess n) :
    ScaleCalibratedCMShtukaWindow where
  cmEndo := ⟨2, 1⟩
  q := 5
  q_prime := by decide
  q_mod_four := by decide
  cmEndo_norm := by decide
  primes := shell (n ^ 2)
  primes_split_gt := by
    intro p hp
    obtain ⟨⟨hl, _⟩, hpr, hm⟩ := shell_spec hp
    exact ⟨hpr, hm, lt_of_le_of_lt (by nlinarith) hl⟩
  margin := excess n
  margin_pos := h
  dworkWeightedSum_ge := by
    change Real.log ((5 : ℕ) : ℝ) / 2 + excess n ≤ mass (n ^ 2)
    unfold excess
    push_cast
    linarith
  scaleX := ((n ^ 2 : ℕ) : ℝ)
  scaleX_ge_one := by
    exact_mod_cast (show 1 ≤ n ^ 2 by nlinarith)
  primes_in_shell := by
    intro p hp
    exact ⟨by exact_mod_cast (shell_spec hp).1.1, by exact_mod_cast (shell_spec hp).1.2⟩

theorem window_steps {n : ℕ} (hn : 5 ≤ n) (h : 0 < excess n) :
    1 ≤ Nat.log 5 n ∧ (window n hn h).q ^ Nat.log 5 n = steps n ∧
      ∀ p ∈ (window n hn h).primes, steps n < p := by
  refine ⟨Nat.le_log_of_pow_le (by decide) (by simpa using hn), rfl, ?_⟩
  intro p hp
  have hl := (shell_spec (N := n ^ 2) hp).1.1
  exact lt_of_le_of_lt ((steps_le (by omega : 1 ≤ n)).trans (by nlinarith)) hl

/-! ## The converse with signed error fields

At a positive window the imported margin inequality is sharp. The proof
uses the one-dimensional identity chain. The two error fields are real
numbers and the witness definition places no sign constraint on them.
-/

private theorem existsFactor (W : ScaleCalibratedCMShtukaWindow) (p : ℕ)
    (hp : p ∈ W.primes) : ∃ z : GaussianInt, Zsqrtd.norm z = (p : ℤ) := by
  haveI : Fact (Nat.Prime p) := ⟨(W.primes_split_gt p hp).1⟩
  have hn : p % 4 ≠ 3 := by
    have := (W.primes_split_gt p hp).2.1
    omega
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) hn
  refine ⟨⟨(a : ℤ), (b : ℤ)⟩, ?_⟩
  simp only [Zsqrtd.norm]
  have habZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
  linarith

private def factor (W : ScaleCalibratedCMShtukaWindow) (p : ℕ) : GaussianInt :=
  if hp : p ∈ W.primes then (existsFactor W p hp).choose else 0

private theorem eval_one (k : ℕ) :
    rawShtukaChainEval (r := 1) (k := k) (L := fun _ => 1) 1 (fun _ => 1) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change rawShtukaChainEval (r := 1) (k := k) (L := fun _ => 1) 1 (fun _ => 1) *
      (1 : Matrix (Fin 1) (Fin 1) GaussianInt).transpose = 1
    rw [ih, Matrix.transpose_one, Matrix.one_mul]

private theorem idMapToComplex :
    (1 : Matrix (Fin 1) (Fin 1) GaussianInt).map GaussianInt.toComplex =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  refine Matrix.ext fun i j => ?_
  have hij : i = j := Subsingleton.elim _ _
  simp [hij, Matrix.one_apply]

/-- The matrix data use no primes. The auxiliary factor choices and slope error use the shell. -/
private def identityWitness (W : ScaleCalibratedCMShtukaWindow) (u : ℕ) :
    CMPaleyZygmundCodimPoolChainWitness W u where
  N_pool := 1
  r_rank := 1
  r_rank_pos := le_rfl
  L := fun _ => 1
  M_pool := 1
  g := fun _ => 1
  Λ_max := fun _ => 1
  spectral_le := by
    intro t
    refine ⟨zero_lt_one, 1, 0, ?_⟩
    rw [idMapToComplex]
    simp [Matrix.transpose_one]
  paley_zygmund_trace_lt := by
    dsimp only
    rw [eval_one, idMapToComplex]
    norm_num [Matrix.trace, Matrix.diag_apply, Matrix.one_apply, Fin.sum_univ_one]
  H_seed := 1
  H_seed_ge_one := le_rfl
  pool_row_l2_le := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  α_shell := factor W
  α_shell_norm := by
    intro p hp
    unfold factor
    rw [dif_pos hp]
    exact (existsFactor W p hp).choose_spec
  slopeDeficit := ((W.q ^ u : ℕ) : ℝ) *
    (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ))
  spectralExcess := -(((W.q ^ u : ℕ) : ℝ) * (Real.log (W.q : ℝ) / 2))
  codim_slope_lower := by
    dsimp only
    rw [sub_self]
    refine Finset.sum_nonneg fun p _ => ?_
    have hp : (1 : ℝ) ≤ (p.1 : ℝ) := by
      exact_mod_cast (W.primes_split_gt p.1 p.2).1.one_lt.le
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (Real.log_nonneg hp)
  net_spectral_budget := by
    dsimp only
    simp only [Real.log_one, mul_zero, Finset.sum_const_zero, add_neg_cancel]
    have hq : (1 : ℝ) ≤ (W.q : ℝ) := by exact_mod_cast W.q_prime.one_lt.le
    exact sub_nonpos.mpr (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
      (div_nonneg (Real.log_nonneg hq) (by norm_num)))

/-- At a canonical positive window the exact pointwise loss threshold
is the amplified excess. The implication to the right needs no sign
assumptions and uses the imported determinant bound. -/
theorem pool_iff {n : ℕ} (hn : 5 ≤ n) (h : 0 < excess n) (b : ℝ) :
    (∃ P : CMPaleyZygmundCodimPoolChainWitness (window n hn h) (Nat.log 5 n),
      P.netLoss ≤ b) ↔ (steps n : ℝ) * excess n ≤ b := by
  constructor
  · rintro ⟨P, hp⟩
    exact (cmPaleyZygmundCodimPoolChain_margin_bound P).trans hp
  · intro he
    refine ⟨identityWitness (window n hn h) (Nat.log 5 n), ?_⟩
    change Real.log 1 + (steps n : ℝ) * mass (n ^ 2) +
      -((steps n : ℝ) * (Real.log ((5 : ℕ) : ℝ) / 2)) ≤ b
    rw [Real.log_one, zero_add, Nat.cast_ofNat, ← sub_eq_add_neg, ← mul_sub]
    exact he

/-- Only full positive-excess shells, at the single base 5, with the exact
integer scale n² and u = Nat.log 5 n. No bound on the rank is imposed. -/
def PoolBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧
    ∀ n : ℕ, n₀ ≤ n → ∀ (hn : 5 ≤ n) (h : 0 < excess n),
      ∃ P : CMPaleyZygmundCodimPoolChainWitness (window n hn h) (Nat.log 5 n),
        P.netLoss ≤ C * (n : ℝ) ^ δ

theorem poolBound_iff_squareBound : PoolBound ↔ SquareBound := by
  constructor
  · intro H δ hd
    obtain ⟨C, n₀, hc, hh⟩ := H δ hd
    refine ⟨C, max n₀ 5, hc, ?_⟩
    intro n hn
    have hn5 := (le_max_right _ _).trans hn
    by_cases h : 0 < excess n
    · exact (pool_iff hn5 h _).mp (hh n ((le_max_left _ _).trans hn) hn5 h)
    · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt h)).trans
        (by positivity)
  · intro H δ hd
    obtain ⟨C, n₀, hc, hh⟩ := H δ hd
    refine ⟨C, n₀, hc, ?_⟩
    intro n hn hn5 h
    exact (pool_iff hn5 h _).mpr (hh n hn)

theorem poolBound_iff_factorialBound : PoolBound ↔ FactorialBound :=
  poolBound_iff_squareBound.trans squareBound_iff_factorialBound

/-- Matrix version of the fixed-base square-scale criterion. -/
theorem poolBound_implies_RH_and_betaGRH (H : PoolBound) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH :=
  squareBound_implies_RH_and_betaGRH (poolBound_iff_squareBound.mp H)

end
end F1.ThetaLinkModel.FixedFive
