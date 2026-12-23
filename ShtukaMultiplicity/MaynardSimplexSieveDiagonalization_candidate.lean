import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.Complex
import ShtukaMultiplicity.ShtukaBladesCesaroMaynardSimplex_candidate

/-!
# PNT-Free `W`-Coprime Squarefree Reciprocal-Totient Asymptotics & Multidimensional Maynard–Tao `S₁` Bilinear Sieve Diagonalization

> **STATUS: ACTIVE FRONTIER (Elementary Cube-Free Compensator Totient Asymptotics & Exact Multidimensional Maynard–Tao `S₁` Diagonalization — Zero Tensor Vocabulary)**

This active-frontier module establishes the unconditional arithmetic and combinatorial diagonalization
foundation for the multidimensional Maynard–Tao discrete-to-simplex sieve transfer:

1. **Elementary PNT-Free `W`-Coprime Squarefree Reciprocal-Totient & Disjoint Simplex Log-Bin Asymptotics**:
   - Proves `sqfree_coprime_inv_totient_eq_conv` and `sqfree_coprime_inv_totient_log_approx` from
     first principles (with zero Prime Number Theorem or Mertens imports) via the exact finite
     Dirichlet convolution `f_W = δ_W * h_W` with the cube-free compensator `totientCubeFreeDelta W`
     and our `~1.227` shtuka mean divisibility series (`sum_range_shtukaDivisibilityTerm_le`):
     `|(∑_{1 ≤ u ≤ ⌊Y⌋, Squarefree u, Coprime u W} 1 / φ(u)) - (φ(W) / W) · ln Y| ≤ totientAsymptoticConst W`
     for every `W ≥ 1` and `Y ≥ 1`.
   - Proves `inSimplexLogBin_properties` and `sqfree_coprime_bin_inv_totient_approx`: on every
     disjoint integer simplex log-bin `inSimplexLogBin R x j u`, the reciprocal-totient sum
     approximates `(φ(W) / W) · simplexBinWidth x j · ln R` within `2 · totientAsymptoticConst W`.

2. **Multidimensional Maynard–Tao Sieve Weights, Exact Möbius Inversion, `2 / √w` Pre-Sieved Tail Bound, & Exact `S₁` Bilinear Diagonalization**:
   - Constructs `maynardSupportSet k R W`, `maynardDiscreteSimplexY`, and `maynardSimplexLambda`,
     proving the Rankin-trick linear-in-`R` support cardinality bound `card_maynardSupportSet_le`
     (`((maynardSupportSet k R W).card : ℝ) ≤ R · (1 + ln R)^k`) and polylogarithmic weight bound
     `abs_maynardSimplexLambda_le` (`|λ_d| ≤ (∑_j g_j)^k · (totientAsymptoticConst 1 + ln R)^{2 k}`).
   - Proves exact multidimensional Möbius inversion `maynardSimplexLambda_moebius_inversion` and the
     universal `W`-pre-sieved `(p - 1)^8 ≥ p^7` (`p ≥ 7`) telescoping tail bound
     `sum_sqfree_coprime_sieve_tail_le` (`∑_{2 ≤ s ≤ R, Squarefree s, Coprime s W} s^2 / φ(s)^4 ≤ 2 / √w`).
   - Proves the `W`-tricked `S₁` progression approximation `maynard_s1_interval_approx` and the
     exact closed-form multidimensional bilinear diagonalization
     `maynardS1QuadraticForm_diagonalization`.
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators
open F1.ExponentialCoverFlow

/-!
## 1. Elementary PNT-Free `W`-Coprime Squarefree Reciprocal-Totient & Disjoint Simplex Log-Bin Asymptotics
-/

/-- Strong induction on positive integers via `1`, prime powers `p^e` (`e ≥ 1`), and coprime products. -/
lemma nat_pos_primePow_coprime_induction {P : ℕ → Prop}
    (h1 : P 1)
    (hpow : ∀ p e : ℕ, Nat.Prime p → 1 ≤ e → P (p ^ e))
    (hmul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → P a → P b → P (a * b)) :
    ∀ u : ℕ, 1 ≤ u → P u := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hu1
    rcases eq_or_lt_of_le hu1 with rfl | hu_gt1
    · exact h1
    · let p := u.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      haveI : Fact p.Prime := ⟨hp⟩
      have hp_dvd : p ∣ u := Nat.minFac_dvd u
      let e := padicValNat p u
      have he1 : 1 ≤ e :=
        (padicValNat_dvd_iff_le (by omega : u ≠ 0)).mp (by simpa using hp_dvd)
      have hpe_dvd : p ^ e ∣ u := pow_padicValNat_dvd
      let a := p ^ e
      let b := u / a
      have hab : a * b = u := Nat.mul_div_cancel' hpe_dvd
      have ha_gt1 : 1 < a := by
        calc 1 < p := hp.one_lt
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he1
      have hb_pos : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with hb0 | hbp
        · rw [hb0, mul_zero] at hab
          omega
        · exact hbp
      rcases eq_or_lt_of_le hb_pos with hb1 | hb_gt1
      · have hu_eq : u = p ^ e := by rw [← hab, ← hb1, mul_one]
        rw [hu_eq]
        exact hpow p e hp he1
      · have hp_ndvd_b : ¬ (p ∣ b) := by
          intro hpb
          have hpe1 : p ^ (e + 1) ∣ u := by
            rw [← hab, pow_succ]
            exact mul_dvd_mul_left (p ^ e) hpb
          have hle : e + 1 ≤ padicValNat p u :=
            (padicValNat_dvd_iff_le (by omega : u ≠ 0)).mp hpe1
          dsimp [e] at hle
          omega
        have hcop : Nat.Coprime a b :=
          Nat.Coprime.pow_left e ((hp.coprime_iff_not_dvd).mpr hp_ndvd_b)
        have ha_lt : a < u := by
          rw [← hab]
          exact lt_mul_of_one_lt_right (by omega) hb_gt1
        have hb_lt : b < u := by
          rw [← hab]
          exact lt_mul_of_one_lt_left (by omega) ha_gt1
        rw [← hab]
        exact hmul a b (by omega) hb_pos hcop (ih a ha_lt (by omega)) (ih b hb_lt hb_pos)

/-- Exact Möbius divisor-sum identity `∑_{d ∈ n.divisors} μ(d) = if n = 1 then 1 else 0` (`n ≥ 1`). -/
lemma sum_divisors_moebius_eq_ite {n : ℕ} (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
      if n = 1 then (1 : ℝ) else 0 := by
  have hmul := congrArg (fun f : ArithmeticFunction ℤ => f n)
    ArithmeticFunction.moebius_mul_coe_zeta
  dsimp only at hmul
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hmul
  have hanti :
      (∑ x ∈ Nat.divisorsAntidiagonal n,
        ArithmeticFunction.moebius x.1 * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2)) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x hx
      dsimp only
      rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hprod, hne0⟩
      exact Nat.mem_divisors.mpr ⟨⟨x.2, hprod.symm⟩, hne0⟩
    · intro x₁ hx₁ x₂ hx₂ h1
      dsimp only at h1
      rcases Nat.mem_divisorsAntidiagonal.mp hx₁ with ⟨hp1, hne0⟩
      rcases Nat.mem_divisorsAntidiagonal.mp hx₂ with ⟨hp2, _⟩
      have hx1_pos : 0 < x₁.1 := by
        by_contra h0
        have hz : x₁.1 = 0 := by omega
        rw [hz, zero_mul] at hp1
        omega
      have h2 : x₁.2 = x₂.2 :=
        Nat.eq_of_mul_eq_mul_left hx1_pos (by rw [hp1, ← hp2, ← h1])
      exact Prod.ext h1 h2
    · intro d hd
      rcases Nat.mem_divisors.mp hd with ⟨hdvd, hne0⟩
      exact ⟨(d, n / d),
        Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hdvd, hne0⟩, rfl⟩
    · intro x hx
      dsimp only
      rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hprod, hne0⟩
      have hx2_ne0 : x.2 ≠ 0 := fun hz => by rw [hz, mul_zero] at hprod; exact hne0 hprod.symm
      simp [ArithmeticFunction.zeta_apply_ne hx2_ne0]
  rw [hanti] at hmul
  have hcast := congrArg (fun z : ℤ => (z : ℝ)) hmul
  push_cast at hcast
  exact hcast

/-- Exact Möbius-totient ratio `φ(W) / W = ∑_{d ∈ W.divisors} μ(d) / d` for every `W ≥ 1`. -/
lemma totient_div_self_eq_sum_moebius_div {W : ℕ} (hW : 1 ≤ W) :
    (Nat.totient W : ℝ) / (W : ℝ) =
      ∑ d ∈ W.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) := by
  have hW_ne0 : W ≠ 0 := by omega
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have htot_eq :
      (Nat.totient W : ℝ) =
        ∑ d ∈ W.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((W / d : ℕ) : ℝ) := by
    have hexp : ∀ d ∈ W.divisors,
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((W / d : ℕ) : ℝ) =
          ∑ e ∈ (W / d).divisors,
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (Nat.totient e : ℝ) := by
      intro d _
      rw [← Finset.mul_sum, ← Nat.cast_sum, Nat.sum_totient (W / d)]
    have hsig1 :
        (∑ d ∈ W.divisors, ∑ e ∈ (W / d).divisors,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (Nat.totient e : ℝ)) =
        ∑ p ∈ W.divisors.sigma (fun d => (W / d).divisors),
          ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * (Nat.totient p.2 : ℝ) :=
      (Finset.sum_sigma W.divisors (fun d => (W / d).divisors)
        (fun p => ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * (Nat.totient p.2 : ℝ))).symm
    rw [Finset.sum_congr rfl hexp, hsig1]
    have hswap :
        (∑ p ∈ W.divisors.sigma (fun d => (W / d).divisors),
          ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * (Nat.totient p.2 : ℝ)) =
        ∑ q ∈ W.divisors.sigma (fun e => (W / e).divisors),
          (Nat.totient q.1 : ℝ) * ((ArithmeticFunction.moebius q.2 : ℤ) : ℝ) := by
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        dsimp only
        rcases Finset.mem_sigma.mp hp with ⟨hd, he⟩
        have hd_dvd : p.1 ∣ W := Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < p.1 := Nat.pos_of_mem_divisors hd
        have he_dvd : p.2 ∣ (W / p.1) := Nat.dvd_of_mem_divisors he
        have hmul_dvd : p.1 * p.2 ∣ W := by
          rcases he_dvd with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          calc W = p.1 * (W / p.1) := (Nat.mul_div_cancel' hd_dvd).symm
            _ = p.1 * (p.2 * c) := by rw [hc]
            _ = (p.1 * p.2) * c := by ring
        have heW : p.2 ∣ W := dvd_trans (dvd_mul_left p.2 p.1) hmul_dvd
        have hd_div : p.1 ∣ (W / p.2) := by
          rcases hmul_dvd with ⟨c, hc⟩
          have hp2_pos : 0 < p.2 := Nat.pos_of_mem_divisors he
          refine ⟨c, ?_⟩
          have h1 : W = p.2 * (p.1 * c) := by linarith [hc, mul_comm p.1 p.2, mul_assoc p.2 p.1 c]
          rw [h1, Nat.mul_div_cancel_left _ hp2_pos]
        have hWe_ne0 : W / p.2 ≠ 0 := by
          intro hz
          rcases hd_div with ⟨c, hc⟩
          rw [hz] at hc
          have : p.1 * c = 0 := hc.symm
          rcases mul_eq_zero.mp this with h10 | hc0
          · omega
          · subst hc0
            have := Nat.div_pos (Nat.le_of_dvd hW heW) (Nat.pos_of_mem_divisors he)
            omega
        exact Finset.mem_sigma.mpr
          ⟨Nat.mem_divisors.mpr ⟨heW, hW_ne0⟩, Nat.mem_divisors.mpr ⟨hd_div, hWe_ne0⟩⟩
      · intro p₁ _ p₂ _ h
        dsimp only at h
        rcases Sigma.mk.inj_iff.mp h with ⟨h2, h1⟩
        exact Sigma.ext (eq_of_heq h1) (heq_of_eq h2)
      · intro q hq
        rcases Finset.mem_sigma.mp hq with ⟨he, hd⟩
        have he_dvd : q.1 ∣ W := Nat.dvd_of_mem_divisors he
        have hd_dvd : q.2 ∣ (W / q.1) := Nat.dvd_of_mem_divisors hd
        have hmul_dvd : q.1 * q.2 ∣ W := by
          rcases hd_dvd with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          calc W = q.1 * (W / q.1) := (Nat.mul_div_cancel' he_dvd).symm
            _ = q.1 * (q.2 * c) := by rw [hc]
            _ = (q.1 * q.2) * c := by ring
        have hdW : q.2 ∣ W := dvd_trans (dvd_mul_left q.2 q.1) hmul_dvd
        have he_div : q.1 ∣ (W / q.2) := by
          rcases hmul_dvd with ⟨c, hc⟩
          have hq2_pos : 0 < q.2 := Nat.pos_of_mem_divisors hd
          refine ⟨c, ?_⟩
          have h1 : W = q.2 * (q.1 * c) := by linarith [hc, mul_comm q.1 q.2, mul_assoc q.2 q.1 c]
          rw [h1, Nat.mul_div_cancel_left _ hq2_pos]
        have hWd_ne0 : W / q.2 ≠ 0 :=
          Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hW hdW) (Nat.pos_of_mem_divisors hd))
        exact ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr
          ⟨Nat.mem_divisors.mpr ⟨hdW, hW_ne0⟩, Nat.mem_divisors.mpr ⟨he_div, hWd_ne0⟩⟩, rfl⟩
      · intro p _
        dsimp only
        ring
    rw [hswap, Finset.sum_sigma]
    have hW_mem : W ∈ W.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hW_ne0⟩
    symm
    rw [Finset.sum_eq_single W]
    · simp_rw [← Finset.mul_sum]
      rw [Nat.div_self hW, sum_divisors_moebius_eq_ite le_rfl, if_pos rfl, mul_one]
    · intro e he he_ne_W
      simp_rw [← Finset.mul_sum]
      have he_dvd : e ∣ W := Nat.dvd_of_mem_divisors he
      have he_pos : 0 < e := Nat.pos_of_mem_divisors he
      have hWe_pos : 1 ≤ W / e := Nat.div_pos (Nat.le_of_dvd hW he_dvd) he_pos
      have hWe_ne1 : W / e ≠ 1 := by
        intro h1
        have := Nat.mul_div_cancel' he_dvd
        rw [h1, mul_one] at this
        exact he_ne_W this
      rw [sum_divisors_moebius_eq_ite hWe_pos, if_neg hWe_ne1, mul_zero]
    · intro hnot
      exact absurd hW_mem hnot
  rw [htot_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ W := Nat.dvd_of_mem_divisors hd
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))
  have hmul : (d : ℝ) * ((W / d : ℕ) : ℝ) = (W : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hd_dvd
  have hW_ne : (W : ℝ) ≠ 0 := ne_of_gt hW_pos
  have hWd_ne : ((W / d : ℕ) : ℝ) ≠ 0 := fun h0 => hW_ne (by rw [← hmul, h0, mul_zero])
  rw [← hmul]
  field_simp

/-- Two-sided harmonic logarithm enclosure: for every real `Z ≥ 1`,
`ln Z ≤ ∑_{m ∈ Icc 1 ⌊Z⌋} (1 / m) ≤ 1 + ln Z`. -/
lemma harmonic_floor_log_approx {Z : ℝ} (hZ : 1 ≤ Z) :
    Real.log Z ≤ (∑ m ∈ Finset.Icc 1 (Nat.floor Z), (1 / (m : ℝ))) ∧
    (∑ m ∈ Finset.Icc 1 (Nat.floor Z), (1 / (m : ℝ))) ≤ 1 + Real.log Z := by
  let N := Nat.floor Z
  have hN1 : 1 ≤ N := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hZ)
  have hN_le_Z : (N : ℝ) ≤ Z := Nat.floor_le (by linarith)
  have hZ_lt_N1 : Z < (N : ℝ) + 1 := Nat.lt_floor_add_one Z
  refine ⟨?_, ?_⟩
  · have htele : Real.log ((N : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) := by
      have hstep : ∀ j ∈ Finset.range N,
          Real.log (((j + 1 : ℕ) : ℝ) + 1) - Real.log ((j : ℝ) + 1) ≤
            1 / (((j + 1 : ℕ) : ℝ)) := by
        intro j _
        have ha : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hb : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) + 1 := by positivity
        have hle := Real.log_le_sub_one_of_pos (div_pos hb ha)
        rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha)] at hle
        have hq : (((j + 1 : ℕ) : ℝ) + 1) / ((j : ℝ) + 1) - 1 = 1 / (((j + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        linarith
      have hbij :
          (∑ j ∈ Finset.range N, (1 / (((j + 1 : ℕ) : ℝ)))) =
            ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) := by
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj
          dsimp only
          have := Finset.mem_range.mp hj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j₁ _ j₂ _ h
          dsimp only at h
          omega
        · intro m hm
          rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
          exact ⟨m - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro _ _
          rfl
      calc Real.log ((N : ℝ) + 1)
          = Real.log ((N : ℝ) + 1) - Real.log (((0 : ℕ) : ℝ) + 1) := by simp
        _ = ∑ j ∈ Finset.range N,
              (Real.log (((j + 1 : ℕ) : ℝ) + 1) - Real.log ((j : ℝ) + 1)) := by
            symm
            exact Finset.sum_range_sub (fun j : ℕ => Real.log ((j : ℝ) + 1)) N
        _ ≤ ∑ j ∈ Finset.range N, (1 / (((j + 1 : ℕ) : ℝ))) := Finset.sum_le_sum hstep
        _ = ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) := hbij
    exact le_trans (Real.log_le_log (by linarith) (le_of_lt hZ_lt_N1)) htele
  · calc (∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)))
        ≤ 1 + Real.log (N : ℝ) := harmonic_Icc_le_one_add_log hN1
      _ ≤ 1 + Real.log Z := by
          have := Real.log_le_log (Nat.cast_pos.mpr hN1) hN_le_Z
          linarith

/-- Exact floor-division identity `⌊Y⌋ / b = ⌊Y / b⌋` for `0 ≤ Y` and `1 ≤ b`. -/
lemma floor_div_nat_eq_floor_div {Y : ℝ} (hY : 0 ≤ Y) {b : ℕ} (hb : 1 ≤ b) :
    Nat.floor Y / b = Nat.floor (Y / (b : ℝ)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  refine le_antisymm ?_ ?_
  · rcases Nat.eq_zero_or_pos (Nat.floor Y / b) with h0 | hpos
    · rw [h0]
      exact Nat.zero_le _
    · rw [Nat.le_floor_iff (div_nonneg hY (le_of_lt hb_pos))]
      rw [le_div_iff₀ hb_pos]
      have hmul_le : (Nat.floor Y / b) * b ≤ Nat.floor Y := Nat.div_mul_le_self _ _
      exact le_trans (by exact_mod_cast hmul_le) (Nat.floor_le hY)
  · rcases Nat.eq_zero_or_pos (Nat.floor (Y / (b : ℝ))) with h0 | hpos
    · rw [h0]
      exact Nat.zero_le _
    · rw [Nat.le_div_iff_mul_le hb]
      rw [Nat.le_floor_iff hY]
      have hfl : (Nat.floor (Y / (b : ℝ)) : ℝ) ≤ Y / (b : ℝ) :=
        Nat.floor_le (div_nonneg hY (le_of_lt hb_pos))
      have hmul : (Nat.floor (Y / (b : ℝ)) : ℝ) * (b : ℝ) ≤ Y := (le_div_iff₀ hb_pos).mp hfl
      exact_mod_cast hmul

/-- Elementary `W`-coprime harmonic asymptotic: for every `W ≥ 1` and `Y ≥ 1`,
`|(∑_{1 ≤ a ≤ ⌊Y⌋, Coprime a W} 1 / a) - (φ(W) / W) ln Y| ≤ W (1 + 2 ln W)`. -/
lemma coprime_harmonic_floor_log_approx {W : ℕ} (hW : 1 ≤ W) {Y : ℝ} (hY : 1 ≤ Y) :
    |(∑ a ∈ (Finset.Icc 1 (Nat.floor Y)).filter (fun a => Nat.Coprime a W), (1 / (a : ℝ))) -
      ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log Y| ≤
    (W : ℝ) * (1 + 2 * Real.log (W : ℝ)) := by
  let N := Nat.floor Y
  have hY0 : 0 ≤ Y := by linarith
  have hW_ne0 : W ≠ 0 := by omega
  have hlogW_nn : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hW)
  -- Expand `1_{Coprime a W}` via `∑_{d ∈ W.divisors, d ∣ a} μ(d)`
  have hmoeb :
      (∑ a ∈ (Finset.Icc 1 N).filter (fun a => Nat.Coprime a W), (1 / (a : ℝ))) =
        ∑ d ∈ W.divisors,
          (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) *
            (∑ m ∈ Finset.Icc 1 (Nat.floor (Y / (d : ℝ))), (1 / (m : ℝ))) := by
    have hpt : ∀ a ∈ Finset.Icc 1 N,
        (if Nat.Coprime a W then (1 : ℝ) / (a : ℝ) else 0) =
          ∑ d ∈ W.divisors,
            if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (1 / (a : ℝ)) else 0 := by
      intro a _
      have hgcd_pos : 1 ≤ Nat.gcd a W := Nat.gcd_pos_of_pos_right a hW
      have hdiv_eq : (Nat.gcd a W).divisors = W.divisors.filter (fun d => d ∣ a) := by
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
        exact ⟨fun ⟨⟨hda, hdW⟩, _⟩ => ⟨⟨hdW, hW_ne0⟩, hda⟩,
          fun ⟨⟨hdW, _⟩, hda⟩ => ⟨⟨hda, hdW⟩, Nat.ne_of_gt hgcd_pos⟩⟩
      have hsum_m := sum_divisors_moebius_eq_ite hgcd_pos
      rw [hdiv_eq] at hsum_m
      have hite_gcd :
          (if Nat.gcd a W = 1 then (1 : ℝ) else 0) =
            (if Nat.Coprime a W then (1 : ℝ) else 0) := rfl
      rw [hite_gcd] at hsum_m
      have hmul_sum := congrArg (fun x : ℝ => x * (1 / (a : ℝ))) hsum_m
      dsimp only at hmul_sum
      rw [Finset.sum_mul, Finset.sum_filter] at hmul_sum
      have hite :
          (if Nat.Coprime a W then (1 : ℝ) else 0) * (1 / (a : ℝ)) =
            if Nat.Coprime a W then (1 : ℝ) / (a : ℝ) else 0 := by
        split_ifs <;> ring
      rw [hite] at hmul_sum
      exact hmul_sum.symm
    rw [Finset.sum_filter, Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    rw [← Finset.sum_filter]
    symm
    rw [Finset.mul_sum, ← floor_div_nat_eq_floor_div hY0 hd_pos]
    refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
    · intro m hm
      dsimp only
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hm_le⟩
      have hdm_le : d * m ≤ N := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd_pos).mp hm_le
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hm1, hdm_le⟩, dvd_mul_right d m⟩
    · intro m₁ _ m₂ _ h
      dsimp only at h
      exact Nat.eq_of_mul_eq_mul_left hd_pos h
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨ha_icc, hd_dvd_a⟩
      rcases Finset.mem_Icc.mp ha_icc with ⟨ha1, haN⟩
      let m := a / d
      have hdm : d * m = a := Nat.mul_div_cancel' hd_dvd_a
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with hm0 | hmp
        · rw [hm0, mul_zero] at hdm
          omega
        · exact hmp
      have hm_le : m ≤ N / d :=
        (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hdm ▸ haN)
      exact ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hdm⟩
    · intro m _
      dsimp only
      push_cast
      ring
  rw [hmoeb, totient_div_self_eq_sum_moebius_div hW, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ d ∈ W.divisors,
      |(((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) *
          (∑ m ∈ Finset.Icc 1 (Nat.floor (Y / (d : ℝ))), (1 / (m : ℝ))) -
        (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * Real.log Y| ≤
      1 + 2 * Real.log (W : ℝ) := by
    intro d hd
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hd_le_W : d ≤ W := Nat.le_of_dvd hW (Nat.dvd_of_mem_divisors hd)
    have hd_r_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hlog_d_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd_r_ge1
    have hlog_d_le : Real.log (d : ℝ) ≤ Real.log (W : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hd_le_W)
    have habs_mu : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hcoef_le : |((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ))]
      exact div_le_one_of_le₀ (le_trans habs_mu hd_r_ge1) (by positivity)
    have hsub :
        (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) *
            (∑ m ∈ Finset.Icc 1 (Nat.floor (Y / (d : ℝ))), (1 / (m : ℝ))) -
          (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * Real.log Y =
        (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) *
          ((∑ m ∈ Finset.Icc 1 (Nat.floor (Y / (d : ℝ))), (1 / (m : ℝ))) - Real.log Y) := by
      ring
    rw [hsub, abs_mul]
    have hinner :
        |(∑ m ∈ Finset.Icc 1 (Nat.floor (Y / (d : ℝ))), (1 / (m : ℝ))) - Real.log Y| ≤
          1 + 2 * Real.log (W : ℝ) := by
      rcases le_or_gt (1 : ℝ) (Y / (d : ℝ)) with hge1 | hlt1
      · rcases harmonic_floor_log_approx hge1 with ⟨hlo, hhi⟩
        rw [Real.log_div (by linarith) (by positivity)] at hlo hhi
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hfl0 : Nat.floor (Y / (d : ℝ)) = 0 :=
          Nat.floor_eq_zero.mpr hlt1
        have hY_lt_d : Y < (d : ℝ) := (div_lt_one (by positivity)).mp hlt1
        have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg hY
        have hlogY_le : Real.log Y ≤ Real.log (d : ℝ) :=
          Real.log_le_log (by linarith) (le_of_lt hY_lt_d)
        rw [hfl0]
        have he0 : Finset.Icc 1 0 = ∅ := by decide
        rw [he0, Finset.sum_empty, zero_sub, abs_neg, abs_of_nonneg hlogY_nn]
        linarith
    calc |((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)| *
            |(∑ m ∈ Finset.Icc 1 (Nat.floor (Y / (d : ℝ))), (1 / (m : ℝ))) - Real.log Y|
        ≤ 1 * (1 + 2 * Real.log (W : ℝ)) :=
          mul_le_mul hcoef_le hinner (abs_nonneg _) (by norm_num)
      _ = 1 + 2 * Real.log (W : ℝ) := one_mul _
  have hcard_le : W.divisors.card ≤ W := by
    have hsub : W.divisors ⊆ Finset.Icc 1 W := fun d hd =>
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        Nat.le_of_dvd hW (Nat.dvd_of_mem_divisors hd)⟩
    calc W.divisors.card ≤ (Finset.Icc 1 W).card := Finset.card_le_card hsub
      _ = W := by rw [Nat.card_Icc]; omega
  calc (∑ d ∈ W.divisors,
          |(((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) *
              (∑ m ∈ Finset.Icc 1 (Nat.floor (Y / (d : ℝ))), (1 / (m : ℝ))) -
            (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * Real.log Y|)
      ≤ ∑ _d ∈ W.divisors, (1 + 2 * Real.log (W : ℝ)) := Finset.sum_le_sum hterm
    _ = (W.divisors.card : ℝ) * (1 + 2 * Real.log (W : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (W : ℝ) * (1 + 2 * Real.log (W : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by linarith)

/-- `W`-coprime reciprocal function `h_W(a) = 1 / a` when `a ≥ 1 ∧ Coprime a W` (`0` otherwise). -/
def coprimeInvReal (W a : ℕ) : ℝ :=
  if a ≠ 0 ∧ Nat.Coprime a W then 1 / (a : ℝ) else 0

open scoped Classical in
/-- `W`-coprime squarefree reciprocal-totient function
`f_W(u) = 1 / φ(u)` when `Squarefree u ∧ Coprime u W` (`0` otherwise). -/
def sqfreeCoprimeInvTotient (W u : ℕ) : ℝ :=
  if Squarefree u ∧ Nat.Coprime u W then 1 / (Nat.totient u : ℝ) else 0

open scoped Classical in
/-- Cube-free compensator `δ_W(b)` for the exact finite Dirichlet convolution `f_W = h_W * δ_W`:
supported on cube-free positive integers coprime to `W`, with prime-power factor
`+1 / (p (p - 1))` at `p^1` and `-1 / (p (p - 1))` at `p^2`. -/
def totientCubeFreeDelta (W b : ℕ) : ℝ :=
  if b ≠ 0 ∧ Nat.Coprime b W ∧ (∀ p ∈ b.primeFactors, ¬ (p ^ 3 ∣ b)) then
    ∏ p ∈ b.primeFactors,
      (if p ^ 2 ∣ b then (-1 : ℝ) else 1) / ((p : ℝ) * ((p : ℝ) - 1))
  else 0

lemma coprimeInvReal_mul_of_coprime (W : ℕ) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (_hcop : Nat.Coprime a b) :
    coprimeInvReal W (a * b) = coprimeInvReal W a * coprimeInvReal W b := by
  unfold coprimeInvReal
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hab0 : a * b ≠ 0 := Nat.mul_ne_zero ha0 hb0
  by_cases hc : Nat.Coprime a W ∧ Nat.Coprime b W
  · rcases hc with ⟨hca, hcb⟩
    have hcab : Nat.Coprime (a * b) W := Nat.coprime_mul_iff_left.mpr ⟨hca, hcb⟩
    rw [if_pos ⟨hab0, hcab⟩, if_pos ⟨ha0, hca⟩, if_pos ⟨hb0, hcb⟩, Nat.cast_mul]
    ring
  · have hnot : ¬ (a * b ≠ 0 ∧ Nat.Coprime (a * b) W) :=
      fun h => hc (Nat.coprime_mul_iff_left.mp h.2)
    rw [if_neg hnot]
    by_cases hca : Nat.Coprime a W
    · have hnb : ¬ (b ≠ 0 ∧ Nat.Coprime b W) := fun h => hc ⟨hca, h.2⟩
      rw [if_neg hnb, mul_zero]
    · have hna : ¬ (a ≠ 0 ∧ Nat.Coprime a W) := fun h => hca h.2
      rw [if_neg hna, zero_mul]

lemma sqfreeCoprimeInvTotient_mul_of_coprime (W : ℕ) {a b : ℕ}
    (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    sqfreeCoprimeInvTotient W (a * b) =
      sqfreeCoprimeInvTotient W a * sqfreeCoprimeInvTotient W b := by
  unfold sqfreeCoprimeInvTotient
  by_cases h : (Squarefree a ∧ Squarefree b) ∧ (Nat.Coprime a W ∧ Nat.Coprime b W)
  · rcases h with ⟨⟨hsa, hsb⟩, ⟨hca, hcb⟩⟩
    have hsab : Squarefree (a * b) := Nat.squarefree_mul_iff.mpr ⟨hcop, hsa, hsb⟩
    have hcab : Nat.Coprime (a * b) W := Nat.coprime_mul_iff_left.mpr ⟨hca, hcb⟩
    rw [if_pos ⟨hsab, hcab⟩, if_pos ⟨hsa, hca⟩, if_pos ⟨hsb, hcb⟩, Nat.totient_mul hcop,
      Nat.cast_mul]
    ring
  · have hnot : ¬ (Squarefree (a * b) ∧ Nat.Coprime (a * b) W) := fun h' =>
      h ⟨(Nat.squarefree_mul_iff.mp h'.1).2, Nat.coprime_mul_iff_left.mp h'.2⟩
    rw [if_neg hnot]
    by_cases ha_ok : Squarefree a ∧ Nat.Coprime a W
    · have hb_bad : ¬ (Squarefree b ∧ Nat.Coprime b W) :=
        fun hb_ok => h ⟨⟨ha_ok.1, hb_ok.1⟩, ⟨ha_ok.2, hb_ok.2⟩⟩
      rw [if_neg hb_bad, mul_zero]
    · rw [if_neg ha_ok, zero_mul]

lemma totientCubeFreeDelta_one (W : ℕ) : totientCubeFreeDelta W 1 = 1 := by
  unfold totientCubeFreeDelta
  simp

lemma totientCubeFreeDelta_prime_pow (W : ℕ) {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    totientCubeFreeDelta W (p ^ e) =
      if Nat.Coprime p W then
        if e = 1 then 1 / ((p : ℝ) * ((p : ℝ) - 1))
        else if e = 2 then (-1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        else 0
      else 0 := by
  unfold totientCubeFreeDelta
  have hpe_ne0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  have hpf : (p ^ e).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
  have hcop_iff : Nat.Coprime (p ^ e) W ↔ Nat.Coprime p W :=
    Nat.coprime_pow_left_iff (by omega) p W
  by_cases hcp : Nat.Coprime p W
  · rw [if_pos hcp]
    have hcp_e : Nat.Coprime (p ^ e) W := hcop_iff.mpr hcp
    rcases eq_or_ne e 1 with rfl | he_ne1
    · simp only [pow_one, ↓reduceIte]
      have hno3 : ∀ q ∈ p.primeFactors, ¬ (q ^ 3 ∣ p) := by
        rw [hp.primeFactors]
        intro q hq hdvd
        rw [Finset.mem_singleton.mp hq] at hdvd
        have hle := Nat.le_of_dvd hp.pos hdvd
        have hp2 := hp.two_le
        have : p * p * p ≥ 2 * 2 * p := by nlinarith
        have h3 : p ^ 3 = p * p * p := by ring
        omega
      have hno2 : ¬ (p ^ 2 ∣ p) := by
        intro hdvd
        have hle := Nat.le_of_dvd hp.pos hdvd
        have hp2 := hp.two_le
        have h2 : p ^ 2 = p * p := by ring
        nlinarith
      rw [if_pos ⟨hp.ne_zero, hcp, hno3⟩, hp.primeFactors, Finset.prod_singleton, if_neg hno2]
    · rcases eq_or_ne e 2 with rfl | he_ne2
      · simp only [he_ne1, ↓reduceIte]
        have hno3 : ∀ q ∈ (p ^ 2).primeFactors, ¬ (q ^ 3 ∣ p ^ 2) := by
          rw [hpf]
          intro q hq hdvd
          rw [Finset.mem_singleton.mp hq] at hdvd
          have hle := Nat.le_of_dvd (pow_pos hp.pos 2) hdvd
          have hp2 := hp.two_le
          have h3 : p ^ 3 = p * (p ^ 2) := by ring
          have : p * (p ^ 2) ≥ 2 * (p ^ 2) :=
            Nat.mul_le_mul_right (p ^ 2) hp2
          have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
          omega
        rw [if_pos ⟨hpe_ne0, hcp_e, hno3⟩, hpf, Finset.prod_singleton, if_pos dvd_rfl]
      · simp only [he_ne1, he_ne2, ↓reduceIte]
        have he3 : 3 ≤ e := by omega
        have hbad : ¬ (p ^ e ≠ 0 ∧ Nat.Coprime (p ^ e) W ∧
            ∀ q ∈ (p ^ e).primeFactors, ¬ (q ^ 3 ∣ p ^ e)) := by
          intro hall
          refine hall.2.2 p ?_ (Nat.pow_dvd_pow p he3)
          rw [hpf]
          exact Finset.mem_singleton_self p
        rw [if_neg hbad]
  · rw [if_neg hcp]
    have hbad : ¬ (p ^ e ≠ 0 ∧ Nat.Coprime (p ^ e) W ∧
        ∀ q ∈ (p ^ e).primeFactors, ¬ (q ^ 3 ∣ p ^ e)) := fun hall => hcp (hcop_iff.mp hall.2.1)
    rw [if_neg hbad]

lemma totientCubeFreeDelta_mul_of_coprime (W : ℕ) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    totientCubeFreeDelta W (a * b) = totientCubeFreeDelta W a * totientCubeFreeDelta W b := by
  unfold totientCubeFreeDelta
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hab0 : a * b ≠ 0 := Nat.mul_ne_zero ha0 hb0
  have hpf_union : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    hcop.primeFactors_mul
  have hdisj : Disjoint a.primeFactors b.primeFactors := hcop.disjoint_primeFactors
  have hdvd_a : ∀ p ∈ a.primeFactors, ∀ k : ℕ, (p ^ k ∣ a * b) ↔ (p ^ k ∣ a) := by
    intro p hp k
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hpa, _⟩
    have hp_ndvd_b : ¬ (p ∣ b) := fun hpb => by
      have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
      rw [hcop.gcd_eq_one] at h1
      exact hp_pr.ne_one (Nat.eq_one_of_dvd_one h1)
    have hcop_pk_b : Nat.Coprime (p ^ k) b :=
      Nat.Coprime.pow_left k ((hp_pr.coprime_iff_not_dvd).mpr hp_ndvd_b)
    exact ⟨fun hd => hcop_pk_b.dvd_of_dvd_mul_right hd, fun hd => dvd_mul_of_dvd_left hd b⟩
  have hdvd_b : ∀ p ∈ b.primeFactors, ∀ k : ℕ, (p ^ k ∣ a * b) ↔ (p ^ k ∣ b) := by
    intro p hp k
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hpb, _⟩
    have hp_ndvd_a : ¬ (p ∣ a) := fun hpa => by
      have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
      rw [hcop.gcd_eq_one] at h1
      exact hp_pr.ne_one (Nat.eq_one_of_dvd_one h1)
    have hcop_pk_a : Nat.Coprime (p ^ k) a :=
      Nat.Coprime.pow_left k ((hp_pr.coprime_iff_not_dvd).mpr hp_ndvd_a)
    exact ⟨fun hd => hcop_pk_a.dvd_of_dvd_mul_left hd, fun hd => dvd_mul_of_dvd_right hd a⟩
  have hcond_iff :
      (a * b ≠ 0 ∧ Nat.Coprime (a * b) W ∧ ∀ p ∈ (a * b).primeFactors, ¬ (p ^ 3 ∣ a * b)) ↔
        (a ≠ 0 ∧ Nat.Coprime a W ∧ ∀ p ∈ a.primeFactors, ¬ (p ^ 3 ∣ a)) ∧
        (b ≠ 0 ∧ Nat.Coprime b W ∧ ∀ p ∈ b.primeFactors, ¬ (p ^ 3 ∣ b)) := by
    rw [Nat.coprime_mul_iff_left, hpf_union]
    constructor
    · rintro ⟨_, ⟨hca, hcb⟩, hcf⟩
      refine ⟨⟨ha0, hca, fun p hp => ?_⟩, ⟨hb0, hcb, fun p hp => ?_⟩⟩
      · rw [← hdvd_a p hp 3]
        exact hcf p (Finset.mem_union_left _ hp)
      · rw [← hdvd_b p hp 3]
        exact hcf p (Finset.mem_union_right _ hp)
    · rintro ⟨⟨_, hca, hcfa⟩, ⟨_, hcb, hcfb⟩⟩
      refine ⟨hab0, ⟨hca, hcb⟩, fun p hp => ?_⟩
      rcases Finset.mem_union.mp hp with hpa | hpb
      · rw [hdvd_a p hpa 3]
        exact hcfa p hpa
      · rw [hdvd_b p hpb 3]
        exact hcfb p hpb
  by_cases hboth :
      (a ≠ 0 ∧ Nat.Coprime a W ∧ ∀ p ∈ a.primeFactors, ¬ (p ^ 3 ∣ a)) ∧
      (b ≠ 0 ∧ Nat.Coprime b W ∧ ∀ p ∈ b.primeFactors, ¬ (p ^ 3 ∣ b))
  · rw [if_pos (hcond_iff.mpr hboth), if_pos hboth.1, if_pos hboth.2, hpf_union,
      Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun p hp => ?_
      by_cases h2 : p ^ 2 ∣ a
      · rw [if_pos ((hdvd_a p hp 2).mpr h2), if_pos h2]
      · rw [if_neg (fun h => h2 ((hdvd_a p hp 2).mp h)), if_neg h2]
    · refine Finset.prod_congr rfl fun p hp => ?_
      by_cases h2 : p ^ 2 ∣ b
      · rw [if_pos ((hdvd_b p hp 2).mpr h2), if_pos h2]
      · rw [if_neg (fun h => h2 ((hdvd_b p hp 2).mp h)), if_neg h2]
  · rw [if_neg (fun h => hboth (hcond_iff.mp h))]
    by_cases ha_ok : a ≠ 0 ∧ Nat.Coprime a W ∧ ∀ p ∈ a.primeFactors, ¬ (p ^ 3 ∣ a)
    · have hb_bad : ¬ (b ≠ 0 ∧ Nat.Coprime b W ∧ ∀ p ∈ b.primeFactors, ¬ (p ^ 3 ∣ b)) :=
        fun hb_ok => hboth ⟨ha_ok, hb_ok⟩
      rw [if_neg hb_bad, mul_zero]
    · rw [if_neg ha_ok, zero_mul]

/-- Multiplicativity of Dirichlet convolution `(α * β)(u) = ∑_{d ∈ u.divisors} α(d) β(u / d)` on
coprime positive integers whenever `α` and `β` are multiplicative on coprime positive integers. -/
lemma dirichletConv_mul_of_coprime {α β : ℕ → ℝ}
    (hα : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → α (a * b) = α a * α b)
    (hβ : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → β (a * b) = β a * β b)
    {u₁ u₂ : ℕ} (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) (hcop : Nat.Coprime u₁ u₂) :
    (∑ d ∈ (u₁ * u₂).divisors, α d * β ((u₁ * u₂) / d)) =
      (∑ d₁ ∈ u₁.divisors, α d₁ * β (u₁ / d₁)) *
        (∑ d₂ ∈ u₂.divisors, α d₂ * β (u₂ / d₂)) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (x : ℕ × ℕ) _ => x.1 * x.2) ?_ ?_ ?_ ?_
  · intro x hx
    dsimp only
    rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
    exact Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hx1) (Nat.dvd_of_mem_divisors hx2),
        Nat.mul_ne_zero (by omega) (by omega)⟩
  · intro x₁ hx₁ x₂ hx₂ hmul
    dsimp only at hmul
    rcases Finset.mem_product.mp hx₁ with ⟨hx1a, hx1b⟩
    rcases Finset.mem_product.mp hx₂ with ⟨hx2a, hx2b⟩
    have hc1 : Nat.Coprime x₁.1 x₂.2 :=
      (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx1a)).coprime_dvd_right
        (Nat.dvd_of_mem_divisors hx2b)
    have hc2 : Nat.Coprime x₂.1 x₁.2 :=
      (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx2a)).coprime_dvd_right
        (Nat.dvd_of_mem_divisors hx1b)
    have hd12 : x₁.1 ∣ x₂.1 := hc1.dvd_of_dvd_mul_right ⟨x₁.2, hmul.symm⟩
    have hd21 : x₂.1 ∣ x₁.1 := hc2.dvd_of_dvd_mul_right ⟨x₂.2, hmul⟩
    have heq1 : x₁.1 = x₂.1 := Nat.dvd_antisymm hd12 hd21
    have hx1_pos : 0 < x₁.1 := Nat.pos_of_mem_divisors hx1a
    have heq2 : x₁.2 = x₂.2 :=
      Nat.eq_of_mul_eq_mul_left hx1_pos (by rw [← heq1] at hmul; exact hmul)
    exact Prod.ext heq1 heq2
  · intro d hd
    have hd_dvd : d ∣ u₁ * u₂ := Nat.dvd_of_mem_divisors hd
    refine ⟨(Nat.gcd d u₁, Nat.gcd d u₂),
      Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d u₁, by omega⟩,
         Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d u₂, by omega⟩⟩, ?_⟩
    dsimp only
    rw [← hcop.gcd_mul d, Nat.gcd_eq_left hd_dvd]
  · intro x hx
    dsimp only
    rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
    have hd1_dvd : x.1 ∣ u₁ := Nat.dvd_of_mem_divisors hx1
    have hd2_dvd : x.2 ∣ u₂ := Nat.dvd_of_mem_divisors hx2
    have hd1_pos : 1 ≤ x.1 := Nat.pos_of_mem_divisors hx1
    have hd2_pos : 1 ≤ x.2 := Nat.pos_of_mem_divisors hx2
    have hq1_pos : 1 ≤ u₁ / x.1 := Nat.div_pos (Nat.le_of_dvd hu₁ hd1_dvd) hd1_pos
    have hq2_pos : 1 ≤ u₂ / x.2 := Nat.div_pos (Nat.le_of_dvd hu₂ hd2_dvd) hd2_pos
    have hcop_d : Nat.Coprime x.1 x.2 :=
      (hcop.coprime_dvd_left hd1_dvd).coprime_dvd_right hd2_dvd
    have hq1_dvd : (u₁ / x.1) ∣ u₁ := Nat.div_dvd_of_dvd hd1_dvd
    have hq2_dvd : (u₂ / x.2) ∣ u₂ := Nat.div_dvd_of_dvd hd2_dvd
    have hcop_q : Nat.Coprime (u₁ / x.1) (u₂ / x.2) :=
      (hcop.coprime_dvd_left hq1_dvd).coprime_dvd_right hq2_dvd
    have hdiv_mul : (u₁ * u₂) / (x.1 * x.2) = (u₁ / x.1) * (u₂ / x.2) :=
      (Nat.div_mul_div_comm hd1_dvd hd2_dvd).symm
    rw [hdiv_mul, hα hd1_pos hd2_pos hcop_d, hβ hq1_pos hq2_pos hcop_q]
    ring

/-- **Exact Finite Dirichlet Convolution Identity `f_W = δ_W * h_W`**:
For every `W : ℕ` and every `u ≥ 1`,
`sqfreeCoprimeInvTotient W u = ∑ b ∈ u.divisors, totientCubeFreeDelta W b * coprimeInvReal W (u / b)`. -/
theorem sqfree_coprime_inv_totient_eq_conv (W : ℕ) :
    ∀ {u : ℕ}, 1 ≤ u →
      sqfreeCoprimeInvTotient W u =
        ∑ b ∈ u.divisors, totientCubeFreeDelta W b * coprimeInvReal W (u / b) := by
  intro u hu
  refine nat_pos_primePow_coprime_induction
    (P := fun n =>
      sqfreeCoprimeInvTotient W n =
        ∑ b ∈ n.divisors, totientCubeFreeDelta W b * coprimeInvReal W (n / b))
    ?_ ?_ ?_ u hu
  · simp [sqfreeCoprimeInvTotient, totientCubeFreeDelta_one, coprimeInvReal]
  · intro p e hp he
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk]
    have hquot : ∀ j ∈ Finset.range (e + 1),
        p ^ e / p ^ j = p ^ (e - j) := fun j hj =>
      Nat.pow_div (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hp.pos
    have hcongr :
        (∑ j ∈ Finset.range (e + 1),
          totientCubeFreeDelta W (p ^ j) * coprimeInvReal W (p ^ e / p ^ j)) =
        ∑ j ∈ Finset.range (e + 1),
          totientCubeFreeDelta W (p ^ j) * coprimeInvReal W (p ^ (e - j)) :=
      Finset.sum_congr rfl fun j hj => by rw [hquot j hj]
    rw [hcongr]
    by_cases hcp : Nat.Coprime p W
    · have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hp_ne : (p : ℝ) ≠ 0 := by linarith
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      have hcop_pow : ∀ k : ℕ, coprimeInvReal W (p ^ k) = 1 / ((p : ℝ) ^ k) := by
        intro k
        unfold coprimeInvReal
        have h1 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
        have h2 : Nat.Coprime (p ^ k) W := Nat.Coprime.pow_left k hcp
        rw [if_pos ⟨h1, h2⟩, Nat.cast_pow]
      rcases eq_or_ne e 1 with rfl | he_ne1
      · -- `e = 1`: `(1) * (1 / p) + (1 / (p (p - 1))) * 1 = 1 / (p - 1)`
        have hr2 : Finset.range 2 = {0, 1} := by decide
        have ht1 : totientCubeFreeDelta W p = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have h := totientCubeFreeDelta_prime_pow W hp le_rfl
          rw [pow_one, if_pos hcp, if_pos rfl] at h
          exact h
        have hc1 : coprimeInvReal W p = 1 / (p : ℝ) := by simpa [pow_one] using hcop_pow 1
        have hc0 : coprimeInvReal W 1 = 1 := by simpa using hcop_pow 0
        rw [hr2, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
        simp only [pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, totientCubeFreeDelta_one,
          ht1, hc1, hc0]
        unfold sqfreeCoprimeInvTotient
        rw [if_pos ⟨hp.squarefree, hcp⟩, Nat.totient_prime hp,
          Nat.cast_sub hp.one_le, Nat.cast_one]
        field_simp
        ring
      · -- `e ≥ 2`: `¬ Squarefree (p ^ e)`, so `f_W (p ^ e) = 0`, and sum over `j ∈ {0, 1, 2}` cancels!
        have he2 : 2 ≤ e := by omega
        have hnot_sf : ¬ Squarefree (p ^ e) := by
          rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
          intro h
          exact he_ne1 h.2
        have hlhs0 : sqfreeCoprimeInvTotient W (p ^ e) = 0 := by
          unfold sqfreeCoprimeInvTotient
          rw [if_neg (fun h => hnot_sf h.1)]
        rw [hlhs0]
        have hsub3 : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (e + 1) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rw [Finset.mem_range]
          omega
        have ht1 : totientCubeFreeDelta W (p ^ 1) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [totientCubeFreeDelta_prime_pow W hp le_rfl]
          simp [hcp]
        have ht2 : totientCubeFreeDelta W (p ^ 2) = (-1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [totientCubeFreeDelta_prime_pow W hp (by omega : 1 ≤ 2)]
          simp [hcp]
        symm
        rw [← Finset.sum_subset hsub3]
        · have h012 :
              (∑ j ∈ ({0, 1, 2} : Finset ℕ),
                totientCubeFreeDelta W (p ^ j) * coprimeInvReal W (p ^ (e - j))) =
              totientCubeFreeDelta W (p ^ 0) * coprimeInvReal W (p ^ (e - 0)) +
              totientCubeFreeDelta W (p ^ 1) * coprimeInvReal W (p ^ (e - 1)) +
              totientCubeFreeDelta W (p ^ 2) * coprimeInvReal W (p ^ (e - 2)) := by
            simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
              Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
              Finset.sum_singleton]
            ring
          rw [h012, pow_zero, totientCubeFreeDelta_one, ht1, ht2,
            hcop_pow (e - 0), hcop_pow (e - 1), hcop_pow (e - 2)]
          have he0 : e - 0 = (e - 2) + 2 := by omega
          have he1' : e - 1 = (e - 2) + 1 := by omega
          rw [he0, he1', pow_add, pow_add, pow_one]
          have hpe2_ne : (p : ℝ) ^ (e - 2) ≠ 0 := pow_ne_zero _ hp_ne
          field_simp
          ring
        · intro j _ hj_not
          have hj3 : 3 ≤ j := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
            omega
          have htj0 : totientCubeFreeDelta W (p ^ j) = 0 := by
            rw [totientCubeFreeDelta_prime_pow W hp (by omega : 1 ≤ j), if_pos hcp,
              if_neg (by omega : j ≠ 1), if_neg (by omega : j ≠ 2)]
          rw [htj0, zero_mul]
    · -- `¬ Nat.Coprime p W`: both sides vanish identically
      have hnot_cp_e : ¬ Nat.Coprime (p ^ e) W :=
        fun hc => hcp ((Nat.coprime_pow_left_iff (by omega) p W).mp hc)
      unfold sqfreeCoprimeInvTotient
      rw [if_neg (fun h => hnot_cp_e h.2)]
      symm
      refine Finset.sum_eq_zero fun j hj => ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · rw [Nat.sub_zero]
        unfold coprimeInvReal
        rw [if_neg (fun h => hnot_cp_e h.2), mul_zero]
      · rw [totientCubeFreeDelta_prime_pow W hp hj_pos, if_neg hcp, zero_mul]
  · intro a b ha hb hcop iha ihb
    rw [sqfreeCoprimeInvTotient_mul_of_coprime W ha hb hcop, iha, ihb]
    symm
    exact dirichletConv_mul_of_coprime
      (fun h1 h2 hc => totientCubeFreeDelta_mul_of_coprime W h1 h2 hc)
      (fun h1 h2 hc => coprimeInvReal_mul_of_coprime W h1 h2 hc)
      ha hb hcop

/-- Finite set of all cube-free `P`-smooth positive integers `(∏_{p ∈ P} p^2).divisors`. -/
def cubeFreeSmoothDivisors (P : Finset ℕ) : Finset ℕ :=
  (∏ p ∈ P, p ^ 2).divisors

/-- Every positive cube-free integer `b` whose prime factors lie in `P` belongs to
`cubeFreeSmoothDivisors P`. -/
lemma mem_cubeFreeSmoothDivisors_of_primeFactors {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) {b : ℕ} (hb : 1 ≤ b)
    (hpf : ∀ p ∈ b.primeFactors, p ∈ P ∧ ¬ (p ^ 3 ∣ b)) :
    b ∈ cubeFreeSmoothDivisors P := by
  unfold cubeFreeSmoothDivisors
  have hprod_pos : 0 < ∏ p ∈ P, p ^ 2 :=
    Finset.prod_pos fun p hp => pow_pos (hP p hp).pos 2
  refine Nat.mem_divisors.mpr ⟨?_, Nat.ne_of_gt hprod_pos⟩
  revert hpf
  refine nat_pos_primePow_coprime_induction
    (P := fun n => (∀ p ∈ n.primeFactors, p ∈ P ∧ ¬ (p ^ 3 ∣ n)) → n ∣ ∏ p ∈ P, p ^ 2)
    (fun _ => one_dvd _) ?_ ?_ b hb
  · intro p e hp he hpf_pe
    have hp_mem : p ∈ (p ^ e).primeFactors := by
      rw [Nat.primeFactors_prime_pow (by omega) hp]
      exact Finset.mem_singleton_self p
    rcases hpf_pe p hp_mem with ⟨hpP, hno3⟩
    have he_le2 : e ≤ 2 := by
      by_contra hgt
      exact hno3 (Nat.pow_dvd_pow p (by omega : 3 ≤ e))
    exact dvd_trans (Nat.pow_dvd_pow p he_le2) (Finset.dvd_prod_of_mem (fun q => q ^ 2) hpP)
  · intro u v hu hv hcop ihu ihv hpf_uv
    have hu_dvd : u ∣ ∏ p ∈ P, p ^ 2 := ihu fun p hp => by
      have hp_uv : p ∈ (u * v).primeFactors := by
        rw [hcop.primeFactors_mul]
        exact Finset.mem_union_left _ hp
      rcases hpf_uv p hp_uv with ⟨hpP, hno3⟩
      exact ⟨hpP, fun hd => hno3 (dvd_mul_of_dvd_left hd v)⟩
    have hv_dvd : v ∣ ∏ p ∈ P, p ^ 2 := ihv fun p hp => by
      have hp_uv : p ∈ (u * v).primeFactors := by
        rw [hcop.primeFactors_mul]
        exact Finset.mem_union_right _ hp
      rcases hpf_uv p hp_uv with ⟨hpP, hno3⟩
      exact ⟨hpP, fun hd => hno3 (dvd_mul_of_dvd_right hd u)⟩
    exact hcop.mul_dvd_of_dvd_of_dvd hu_dvd hv_dvd

/-- Exact Euler-product moment identities on `cubeFreeSmoothDivisors P` for any finite set `P` of
primes coprime to `W`:
1. `∑_{b ∈ cubeFreeSmoothDivisors P} δ_W(b) = 1`;
2. `∑_{b ∈ cubeFreeSmoothDivisors P} |δ_W(b)| = ∏_{p ∈ P} (1 + 2 / (p (p - 1)))`;
3. `∑_{b ∈ cubeFreeSmoothDivisors P} |δ_W(b)| · ln b ≤ (∑ |δ_W(b)|) · (3 ∑_{p ∈ P} (ln p) / (p - 1)^2)`. -/
lemma cubeFreeSmoothDivisors_delta_moments (W : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ Nat.Coprime p W) :
    (∑ b ∈ cubeFreeSmoothDivisors P, totientCubeFreeDelta W b) = 1 ∧
    (∑ b ∈ cubeFreeSmoothDivisors P, |totientCubeFreeDelta W b|) =
      (∏ p ∈ P, (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1)))) ∧
    (∑ b ∈ cubeFreeSmoothDivisors P, |totientCubeFreeDelta W b| * Real.log (b : ℝ)) ≤
      (∏ p ∈ P, (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1)))) *
        (3 * ∑ p ∈ P, Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
  induction P using Finset.induction_on with
  | empty =>
    have hc0 : cubeFreeSmoothDivisors ∅ = {1} := by simp [cubeFreeSmoothDivisors]
    rw [hc0]
    simp [totientCubeFreeDelta_one]
  | @insert p P' hp_not ih =>
    rcases hP p (Finset.mem_insert_self p P') with ⟨hp_pr, hp_cp⟩
    have hP' : ∀ q ∈ P', Nat.Prime q ∧ Nat.Coprime q W :=
      fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rcases ih hP' with ⟨hsum1, habs_eq, hlog_le⟩
    let M' : ℕ := ∏ q ∈ P', q ^ 2
    have hM'_pos : 1 ≤ M' := Finset.prod_pos fun q hq => pow_pos (hP' q hq).1.pos 2
    have hcop_pM' : Nat.Coprime (p ^ 2) M' := by
      refine Nat.Coprime.pow_left 2 (Nat.Coprime.prod_right fun q hq => Nat.Coprime.pow_right 2 ?_)
      refine (hp_pr.coprime_iff_not_dvd).mpr fun hdvd => ?_
      rcases (hP' q hq).1.eq_one_or_self_of_dvd p hdvd with h1 | heq
      · exact hp_pr.ne_one h1
      · subst heq
        exact hp_not hq
    -- General product bijection `(Finset.range 3) ×ˢ cubeFreeSmoothDivisors P' → cubeFreeSmoothDivisors (insert p P')`
    have hbij_sum : ∀ φ : ℕ → ℝ,
        (∑ b ∈ cubeFreeSmoothDivisors (insert p P'), φ b) =
          ∑ e ∈ Finset.range 3, ∑ b' ∈ cubeFreeSmoothDivisors P', φ (p ^ e * b') := by
      intro φ
      rw [← Finset.sum_product']
      unfold cubeFreeSmoothDivisors
      rw [Finset.prod_insert hp_not]
      change (∑ b ∈ (p ^ 2 * M').divisors, φ b) =
        ∑ x ∈ Finset.range 3 ×ˢ M'.divisors, φ (p ^ x.1 * x.2)
      symm
      refine Finset.sum_bij (fun (x : ℕ × ℕ) _ => p ^ x.1 * x.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx
        dsimp only
        rcases Finset.mem_product.mp hx with ⟨he, hb'⟩
        have he_le2 : x.1 ≤ 2 := by
          have := Finset.mem_range.mp he
          omega
        exact Nat.mem_divisors.mpr
          ⟨mul_dvd_mul (Nat.pow_dvd_pow p he_le2) (Nat.dvd_of_mem_divisors hb'),
            Nat.mul_ne_zero (pow_ne_zero _ hp_pr.ne_zero) (by omega)⟩
      · intro x₁ hx₁ x₂ hx₂ hmul
        dsimp only at hmul
        rcases Finset.mem_product.mp hx₁ with ⟨he1, hb1⟩
        rcases Finset.mem_product.mp hx₂ with ⟨he2, hb2⟩
        have hc1 : Nat.Coprime (p ^ x₁.1) x₂.2 := by
          have hp_cp_M' : Nat.Coprime p M' :=
            (Nat.coprime_pow_left_iff (by omega : 0 < 2) p M').mp hcop_pM'
          exact Nat.Coprime.pow_left x₁.1 (hp_cp_M'.coprime_dvd_right (Nat.dvd_of_mem_divisors hb2))
        have hc2 : Nat.Coprime (p ^ x₂.1) x₁.2 := by
          have hp_cp_M' : Nat.Coprime p M' :=
            (Nat.coprime_pow_left_iff (by omega : 0 < 2) p M').mp hcop_pM'
          exact Nat.Coprime.pow_left x₂.1 (hp_cp_M'.coprime_dvd_right (Nat.dvd_of_mem_divisors hb1))
        have hd12 : p ^ x₁.1 ∣ p ^ x₂.1 := hc1.dvd_of_dvd_mul_right ⟨x₁.2, hmul.symm⟩
        have hd21 : p ^ x₂.1 ∣ p ^ x₁.1 := hc2.dvd_of_dvd_mul_right ⟨x₂.2, hmul⟩
        have hpe_eq : p ^ x₁.1 = p ^ x₂.1 := Nat.dvd_antisymm hd12 hd21
        have he_eq : x₁.1 = x₂.1 := Nat.pow_right_injective hp_pr.two_le hpe_eq
        have hb_eq : x₁.2 = x₂.2 :=
          Nat.eq_of_mul_eq_mul_left (pow_pos hp_pr.pos x₁.1) (by rw [← hpe_eq] at hmul; exact hmul)
        exact Prod.ext he_eq hb_eq
      · intro b hb
        have hb_dvd : b ∣ p ^ 2 * M' := Nat.dvd_of_mem_divisors hb
        let d₁ := Nat.gcd b (p ^ 2)
        let d₂ := Nat.gcd b M'
        have hd₁_mem : d₁ ∈ (p ^ 2).divisors :=
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right b (p ^ 2), pow_ne_zero 2 hp_pr.ne_zero⟩
        rw [Nat.divisors_prime_pow hp_pr, Finset.mem_map] at hd₁_mem
        rcases hd₁_mem with ⟨e, he_range, hpe_d₁⟩
        refine ⟨(e, d₂),
          Finset.mem_product.mpr ⟨he_range,
            Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right b M', by omega⟩⟩, ?_⟩
        dsimp only [Function.Embedding.coeFn_mk] at hpe_d₁ ⊢
        rw [hpe_d₁, ← hcop_pM'.gcd_mul b, Nat.gcd_eq_left hb_dvd]
    have hcop_b' : ∀ e : ℕ, ∀ b' ∈ cubeFreeSmoothDivisors P', Nat.Coprime (p ^ e) b' := by
      intro e b' hb'
      have hp_cp_M' : Nat.Coprime p M' :=
        (Nat.coprime_pow_left_iff (by omega : 0 < 2) p M').mp hcop_pM'
      exact Nat.Coprime.pow_left e (hp_cp_M'.coprime_dvd_right (Nat.dvd_of_mem_divisors hb'))
    have hr3 : Finset.range 3 = {0, 1, 2} := by decide
    have hd0 : totientCubeFreeDelta W (p ^ 0) = 1 := by simp [totientCubeFreeDelta_one]
    have hd1 : totientCubeFreeDelta W (p ^ 1) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [totientCubeFreeDelta_prime_pow W hp_pr le_rfl]
      simp [hp_cp]
    have hd2 : totientCubeFreeDelta W (p ^ 2) = (-1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [totientCubeFreeDelta_prime_pow W hp_pr (by omega : 1 ≤ 2)]
      simp [hp_cp]
    have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    have hden_pos : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := mul_pos (by linarith) (by linarith)
    -- 1. Signed sum `= 1`
    have hpart1 :
        (∑ b ∈ cubeFreeSmoothDivisors (insert p P'), totientCubeFreeDelta W b) = 1 := by
      rw [hbij_sum, hr3]
      have hfac : ∀ e ∈ ({0, 1, 2} : Finset ℕ),
          (∑ b' ∈ cubeFreeSmoothDivisors P', totientCubeFreeDelta W (p ^ e * b')) =
            totientCubeFreeDelta W (p ^ e) *
              (∑ b' ∈ cubeFreeSmoothDivisors P', totientCubeFreeDelta W b') := by
        intro e _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' hb' =>
          totientCubeFreeDelta_mul_of_coprime W (pow_pos hp_pr.pos e)
            (Nat.pos_of_mem_divisors hb') (hcop_b' e b' hb')
      rw [Finset.sum_congr rfl hfac]
      simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
        Finset.sum_singleton, hd0, hd1, hd2, hsum1, mul_one]
      ring
    -- 2. Absolute-value sum `= ∏ (1 + 2 / (q (q - 1)))`
    have habs_d1 : |totientCubeFreeDelta W (p ^ 1)| = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [hd1, abs_of_pos (one_div_pos.mpr hden_pos)]
    have habs_d2 : |totientCubeFreeDelta W (p ^ 2)| = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [hd2, neg_div, abs_neg, abs_of_pos (one_div_pos.mpr hden_pos)]
    have hpart2 :
        (∑ b ∈ cubeFreeSmoothDivisors (insert p P'), |totientCubeFreeDelta W b|) =
          ∏ q ∈ insert p P', (1 + 2 / ((q : ℝ) * ((q : ℝ) - 1))) := by
      rw [hbij_sum, hr3, Finset.prod_insert hp_not]
      have hfac : ∀ e ∈ ({0, 1, 2} : Finset ℕ),
          (∑ b' ∈ cubeFreeSmoothDivisors P', |totientCubeFreeDelta W (p ^ e * b')|) =
            |totientCubeFreeDelta W (p ^ e)| *
              (∑ b' ∈ cubeFreeSmoothDivisors P', |totientCubeFreeDelta W b'|) := by
        intro e _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' hb' => by
          rw [totientCubeFreeDelta_mul_of_coprime W (pow_pos hp_pr.pos e)
            (Nat.pos_of_mem_divisors hb') (hcop_b' e b' hb'), abs_mul]
      rw [Finset.sum_congr rfl hfac]
      simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
        Finset.sum_singleton, hd0, abs_one, habs_d1, habs_d2, habs_eq]
      ring
    -- 3. Log-weighted absolute-value sum
    have hpart3 :
        (∑ b ∈ cubeFreeSmoothDivisors (insert p P'),
          |totientCubeFreeDelta W b| * Real.log (b : ℝ)) ≤
        (∏ q ∈ insert p P', (1 + 2 / ((q : ℝ) * ((q : ℝ) - 1)))) *
          (3 * ∑ q ∈ insert p P', Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2) := by
      rw [hbij_sum, hr3, Finset.prod_insert hp_not, Finset.sum_insert hp_not]
      let A' := ∏ q ∈ P', (1 + 2 / ((q : ℝ) * ((q : ℝ) - 1)))
      let L' := ∑ b' ∈ cubeFreeSmoothDivisors P', |totientCubeFreeDelta W b'| * Real.log (b' : ℝ)
      have hA'_pos : 0 < A' := by
        dsimp [A']
        refine Finset.prod_pos fun q hq => ?_
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hP' q hq).1.two_le
        have hqd : (0 : ℝ) < (q : ℝ) * ((q : ℝ) - 1) := mul_pos (by linarith) (by linarith)
        positivity
      have hfac_log : ∀ e ∈ ({0, 1, 2} : Finset ℕ),
          (∑ b' ∈ cubeFreeSmoothDivisors P',
            |totientCubeFreeDelta W (p ^ e * b')| * Real.log ((p ^ e * b' : ℕ) : ℝ)) =
          |totientCubeFreeDelta W (p ^ e)| * ((e : ℝ) * Real.log (p : ℝ) * A' + L') := by
        intro e _
        have hpt : ∀ b' ∈ cubeFreeSmoothDivisors P',
            |totientCubeFreeDelta W (p ^ e * b')| * Real.log ((p ^ e * b' : ℕ) : ℝ) =
              |totientCubeFreeDelta W (p ^ e)| *
                ((e : ℝ) * Real.log (p : ℝ) * |totientCubeFreeDelta W b'| +
                  |totientCubeFreeDelta W b'| * Real.log (b' : ℝ)) := by
          intro b' hb'
          have hb'_pos : 1 ≤ b' := Nat.pos_of_mem_divisors hb'
          rw [totientCubeFreeDelta_mul_of_coprime W (pow_pos hp_pr.pos e) hb'_pos (hcop_b' e b' hb'),
            abs_mul, Nat.cast_mul,
            Real.log_mul (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (pow_pos hp_pr.pos e)))
              (Nat.cast_ne_zero.mpr (by omega)),
            Nat.cast_pow, Real.log_pow]
          ring
        rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.mul_sum, habs_eq]
      rw [Finset.sum_congr rfl hfac_log]
      simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
        Finset.sum_singleton, hd0, abs_one, habs_d1, habs_d2, Nat.cast_zero, zero_mul, zero_add,
        Nat.cast_one, one_mul, Nat.cast_ofNat]
      have hcomb :
          L' +
            (1 / ((p : ℝ) * ((p : ℝ) - 1)) * (Real.log (p : ℝ) * A' + L') +
             1 / ((p : ℝ) * ((p : ℝ) - 1)) * (2 * Real.log (p : ℝ) * A' + L')) =
          (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1))) * L' +
            (3 * Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * A' := by
        ring
      rw [hcomb]
      have hterm1 :
          (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1))) * L' ≤
            (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1))) *
              (A' * (3 * ∑ q ∈ P', Real.log (q : ℝ) / ((q : ℝ) - 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := le_of_lt (Real.log_pos (by linarith))
      have hden_ge_sq : ((p : ℝ) - 1) ^ 2 ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      have hfrac_le :
          3 * Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
            (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1))) *
              (3 * (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)) := by
        calc 3 * Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
            ≤ 3 * Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (by linarith)) hden_ge_sq
          _ = 1 * (3 * (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)) := by ring
          _ ≤ (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1))) *
                (3 * (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)) := by
              have hnn_div : (0 : ℝ) ≤ 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by positivity
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hterm2 :
          (3 * Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * A' ≤
            (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1))) * A' *
              (3 * (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)) := by
        have := mul_le_mul_of_nonneg_right hfrac_le (le_of_lt hA'_pos)
        linarith
      linarith
    exact ⟨hpart1, hpart2, hpart3⟩

/-- Universal upper bounds `∏_{p ∈ P} (1 + 2 / (p (p - 1))) ≤ 8` and
`∑_{p ∈ P} (ln p) / (p - 1)^2 ≤ 2` for any finite set `P` of primes. -/
lemma prime_finset_euler_and_shtuka_bounds (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    (∏ p ∈ P, (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1)))) ≤ 8 ∧
    (∑ p ∈ P, Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2) ≤ 2 := by
  let M : ℕ := P.sup id
  have hsub_P : P ⊆ Finset.Icc 2 (max M 2) := by
    intro p hp
    have hp_le_M : p ≤ M := Finset.le_sup (f := id) hp
    exact Finset.mem_Icc.mpr ⟨(hP p hp).two_le, le_trans hp_le_M (le_max_left M 2)⟩
  -- 1. `∏_{p ∈ P} (1 + 2 / (p (p - 1))) ≤ exp(∑_{m=2}^{max M 2} 2 / (m (m - 1))) ≤ exp 2 ≤ 8`
  have htele :
      (∑ m ∈ Finset.Icc 2 (max M 2), (2 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))) ≤ 2 := by
    let B := max M 2
    have hB2 : 2 ≤ B := le_max_right M 2
    have hbij :
        (∑ m ∈ Finset.Icc 2 B, (2 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))) =
          ∑ j ∈ Finset.range (B - 1),
            (2 / (((j + 1 : ℕ) : ℝ)) - 2 / (((j + 2 : ℕ) : ℝ))) := by
      symm
      refine Finset.sum_bij (fun j _ => j + 2) ?_ ?_ ?_ ?_
      · intro j hj
        dsimp only
        have := Finset.mem_range.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ h
        dsimp only at h
        omega
      · intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨hm2, hmB⟩
        exact ⟨m - 2, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro j _
        dsimp only
        have h1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
        have hsub1 : ((j + 2 : ℕ) : ℝ) - 1 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hsub1]
        field_simp
        push_cast
        ring
    rw [hbij, Finset.sum_range_sub' (fun j : ℕ => 2 / (((j + 1 : ℕ) : ℝ))) (B - 1)]
    have hpos_end : (0 : ℝ) ≤ 2 / (((B - 1 + 1 : ℕ) : ℝ)) := by positivity
    norm_num at hpos_end ⊢
    linarith
  have hprod_le_exp :
      (∏ p ∈ P, (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1)))) ≤
        Real.exp (∑ p ∈ P, 2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod
      (fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
        have : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := mul_pos (by linarith) (by linarith)
        positivity)
      (fun p _ => by linarith [Real.add_one_le_exp (2 / ((p : ℝ) * ((p : ℝ) - 1)))])
  have hsum_P_le2 : (∑ p ∈ P, 2 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 2 :=
    le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_P fun m hm _ => by
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        have : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := mul_pos (by linarith) (by linarith)
        positivity)
      htele
  have hexp2_le8 : Real.exp 2 ≤ 8 := by
    have he1 := Real.exp_one_lt_d9
    have he1_nn : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    have hexp2_eq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp2_eq]
    calc (Real.exp 1) ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 :=
          pow_le_pow_left₀ he1_nn (le_of_lt he1) 2
      _ ≤ 8 := by norm_num
  have h1 : (∏ p ∈ P, (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1)))) ≤ 8 :=
    le_trans hprod_le_exp (le_trans (Real.exp_le_exp.mpr hsum_P_le2) hexp2_le8)
  -- 2. `∑_{p ∈ P} (ln p) / (p - 1)^2 ≤ ∑_{m < max M 2 + 1} shtukaDivisibilityTerm m ≤ 2`
  have hsub_range : P ⊆ Finset.range (max M 2 + 1) := fun p hp =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (hsub_P hp)).2)
  have hpt_term : ∀ p ∈ P,
      Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2 = shtukaDivisibilityTerm p := by
    intro p hp
    unfold shtukaDivisibilityTerm
    rw [if_pos (hP p hp)]
  have h2 : (∑ p ∈ P, Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2) ≤ 2 := by
    rw [Finset.sum_congr rfl hpt_term]
    calc (∑ p ∈ P, shtukaDivisibilityTerm p)
        ≤ ∑ m ∈ Finset.range (max M 2 + 1), shtukaDivisibilityTerm m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_range
            (fun m _ _ => shtukaDivisibilityTerm_nonneg m)
      _ ≤ (12641 : ℝ) / 10000 := sum_range_shtukaDivisibilityTerm_le (max M 2 + 1)
      _ ≤ 2 := by norm_num
  exact ⟨h1, h2⟩

/-- Explicit PNT-free constant `C_tot(W) = 96 + 8 * W * (1 + 2 * ln W)` governing the `W`-coprime
squarefree reciprocal-totient partial sums `S_W(Y)`. -/
noncomputable def totientAsymptoticConst (W : ℕ) : ℝ :=
  96 + 8 * (W : ℝ) * (1 + 2 * Real.log (W : ℝ))

lemma totientAsymptoticConst_pos {W : ℕ} (hW : 1 ≤ W) :
    0 < totientAsymptoticConst W := by
  unfold totientAsymptoticConst
  have hlog : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hW)
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  positivity

/-- Partial sum `S_W(Y) = ∑_{1 ≤ u ≤ ⌊Y⌋, Squarefree u, Coprime u W} 1 / φ(u)`. -/
noncomputable def sqfreeCoprimeTotientSum (W : ℕ) (Y : ℝ) : ℝ :=
  ∑ u ∈ (Finset.Icc 1 (Nat.floor Y)).filter (fun u => Squarefree u ∧ Nat.Coprime u W),
    1 / (Nat.totient u : ℝ)

/-- **Elementary PNT-Free `W`-Coprime Squarefree Reciprocal-Totient Asymptotic**:
For every `W ≥ 1` and every real `Y ≥ 1`,
`|sqfreeCoprimeTotientSum W Y - (φ(W) / W) · ln Y| ≤ totientAsymptoticConst W`. -/
theorem sqfree_coprime_inv_totient_log_approx {W : ℕ} (hW : 1 ≤ W) {Y : ℝ} (hY : 1 ≤ Y) :
    |sqfreeCoprimeTotientSum W Y - ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log Y| ≤
      totientAsymptoticConst W := by
  let B := Nat.floor Y
  have hY0 : 0 ≤ Y := by linarith
  have hB1 : 1 ≤ B := (Nat.le_floor_iff hY0).mpr (by simpa using hY)
  have hB_le_Y : (B : ℝ) ≤ Y := Nat.floor_le hY0
  -- Rewrite `sqfreeCoprimeTotientSum W Y` via `sqfree_coprime_inv_totient_eq_conv`
  have hconv_sum :
      sqfreeCoprimeTotientSum W Y =
        ∑ b ∈ Finset.Icc 1 B,
          totientCubeFreeDelta W b *
            (∑ a ∈ (Finset.Icc 1 (Nat.floor (Y / (b : ℝ)))).filter (fun a => Nat.Coprime a W),
              (1 / (a : ℝ))) := by
    unfold sqfreeCoprimeTotientSum
    have h1 :
        (∑ u ∈ (Finset.Icc 1 B).filter (fun u => Squarefree u ∧ Nat.Coprime u W),
          1 / (Nat.totient u : ℝ)) =
        ∑ u ∈ Finset.Icc 1 B, sqfreeCoprimeInvTotient W u := by
      rw [Finset.sum_filter]
      rfl
    rw [h1]
    have h2 : ∀ u ∈ Finset.Icc 1 B,
        sqfreeCoprimeInvTotient W u =
          ∑ b ∈ Finset.Icc 1 B,
            if b ∣ u then totientCubeFreeDelta W b * coprimeInvReal W (u / b) else 0 := by
      intro u hu
      rcases Finset.mem_Icc.mp hu with ⟨hu1, huB⟩
      rw [sqfree_coprime_inv_totient_eq_conv W hu1]
      have hdiv_eq : u.divisors = (Finset.Icc 1 B).filter (fun b => b ∣ u) := by
        ext b
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨hbu, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hbu hu1,
            le_trans (Nat.le_of_dvd hu1 hbu) huB⟩, hbu⟩,
          fun ⟨_, hbu⟩ => ⟨hbu, by omega⟩⟩
      rw [hdiv_eq, Finset.sum_filter]
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    rcases Finset.mem_Icc.mp hb with ⟨hb1, _⟩
    rw [← Finset.sum_filter, Finset.mul_sum, ← floor_div_nat_eq_floor_div hY0 hb1]
    symm
    rw [Finset.sum_filter]
    have hbij :
        (∑ a ∈ Finset.Icc 1 (B / b),
          totientCubeFreeDelta W b * (if Nat.Coprime a W then 1 / (a : ℝ) else 0)) =
        ∑ u ∈ (Finset.Icc 1 B).filter (fun u => b ∣ u),
          totientCubeFreeDelta W b * coprimeInvReal W (u / b) := by
      refine Finset.sum_bij (fun a _ => b * a) ?_ ?_ ?_ ?_
      · intro a ha
        dsimp only
        rcases Finset.mem_Icc.mp ha with ⟨ha1, ha_le⟩
        have hba_le : b * a ≤ B := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hb1).mp ha_le
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hb1 ha1, hba_le⟩, dvd_mul_right b a⟩
      · intro a₁ _ a₂ _ h
        dsimp only at h
        exact Nat.eq_of_mul_eq_mul_left hb1 h
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu_icc, hbu⟩
        rcases Finset.mem_Icc.mp hu_icc with ⟨hu1, huB⟩
        let a := u / b
        have hba : b * a = u := Nat.mul_div_cancel' hbu
        have ha1 : 1 ≤ a := by
          rcases Nat.eq_zero_or_pos a with ha0 | hap
          · rw [ha0, mul_zero] at hba
            omega
          · exact hap
        have ha_le : a ≤ B / b :=
          (Nat.le_div_iff_mul_le hb1).mpr (by rw [mul_comm]; exact hba ▸ huB)
        exact ⟨a, Finset.mem_Icc.mpr ⟨ha1, ha_le⟩, hba⟩
      · intro a ha
        dsimp only
        have ha_ne0 : a ≠ 0 := by
          have := (Finset.mem_Icc.mp ha).1
          omega
        rw [Nat.mul_div_cancel_left a hb1]
        unfold coprimeInvReal
        by_cases hca : Nat.Coprime a W
        · rw [if_pos hca, if_pos ⟨ha_ne0, hca⟩]
        · rw [if_neg hca, if_neg (fun h => hca h.2)]
    rw [← hbij]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hca : Nat.Coprime a W
    · rw [if_pos hca, if_pos hca]
    · rw [if_neg hca, if_neg hca]; ring
  -- Embed non-vanishing `b ∈ Icc 1 B` into `cubeFreeSmoothDivisors P_B`
  let P_B := (Finset.Icc 2 B).filter (fun p => Nat.Prime p ∧ Nat.Coprime p W)
  have hP_B : ∀ p ∈ P_B, Nat.Prime p ∧ Nat.Coprime p W :=
    fun p hp => (Finset.mem_filter.mp hp).2
  have hP_B_pr : ∀ p ∈ P_B, Nat.Prime p := fun p hp => (hP_B p hp).1
  rcases cubeFreeSmoothDivisors_delta_moments W P_B hP_B with ⟨hsum_delta1, habs_delta, hlog_delta⟩
  rcases prime_finset_euler_and_shtuka_bounds P_B hP_B_pr with ⟨hprod_le8, hshtuka_le2⟩
  have habs_tot_le8 :
      (∑ b ∈ cubeFreeSmoothDivisors P_B, |totientCubeFreeDelta W b|) ≤ 8 := by
    rw [habs_delta]
    exact hprod_le8
  have hlog_tot_le48 :
      (∑ b ∈ cubeFreeSmoothDivisors P_B, |totientCubeFreeDelta W b| * Real.log (b : ℝ)) ≤ 48 := by
    have hprod_nn : 0 ≤ ∏ p ∈ P_B, (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [← habs_delta]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc (∑ b ∈ cubeFreeSmoothDivisors P_B, |totientCubeFreeDelta W b| * Real.log (b : ℝ))
        ≤ (∏ p ∈ P_B, (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1)))) *
            (3 * ∑ p ∈ P_B, Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2) := hlog_delta
      _ ≤ 8 * (3 * 2) :=
          mul_le_mul hprod_le8 (by linarith)
            (mul_nonneg (by norm_num)
              (Finset.sum_nonneg fun p hp =>
                div_nonneg (Real.log_nonneg (by exact_mod_cast (hP_B_pr p hp).one_le))
                  (sq_nonneg _)))
            (by norm_num)
      _ = 48 := by norm_num
  have hmem_smooth : ∀ b ∈ Finset.Icc 1 B,
      totientCubeFreeDelta W b ≠ 0 → b ∈ cubeFreeSmoothDivisors P_B := by
    intro b hb hne0
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbB⟩
    unfold totientCubeFreeDelta at hne0
    split_ifs at hne0 with hcond
    · refine mem_cubeFreeSmoothDivisors_of_primeFactors hP_B_pr hb1 fun p hp => ?_
      rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hpb, _⟩
      have hp_le_B : p ≤ B := le_trans (Nat.le_of_dvd hb1 hpb) hbB
      have hp_cp : Nat.Coprime p W := hcond.2.1.coprime_dvd_left hpb
      exact ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, hp_le_B⟩, hp_pr, hp_cp⟩, hcond.2.2 p hp⟩
    · exact absurd rfl hne0
  let α : ℝ := (Nat.totient W : ℝ) / (W : ℝ)
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hα_le1 : α ≤ 1 := by
    dsimp [α]
    exact (div_le_one (Nat.cast_pos.mpr hW)).mpr (by exact_mod_cast Nat.totient_le W)
  let C₀ : ℝ := (W : ℝ) * (1 + 2 * Real.log (W : ℝ))
  have hC₀_nn : 0 ≤ C₀ := by
    dsimp [C₀]
    have : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hW)
    positivity
  -- Split `sqfreeCoprimeTotientSum W Y - α * ln Y` into 3 pieces:
  -- (i) harmonic remainder `∑_{b ≤ B} δ_W(b) (H_W(Y/b) - α (ln Y - ln b))`,
  -- (ii) `- α ∑_{b ≤ B} δ_W(b) ln b`,
  -- (iii) `α ln Y ((∑_{b ≤ B} δ_W(b)) - 1)`.
  have hdecomp :
      sqfreeCoprimeTotientSum W Y - α * Real.log Y =
        (∑ b ∈ Finset.Icc 1 B,
          totientCubeFreeDelta W b *
            ((∑ a ∈ (Finset.Icc 1 (Nat.floor (Y / (b : ℝ)))).filter (fun a => Nat.Coprime a W),
              (1 / (a : ℝ))) - α * Real.log (Y / (b : ℝ)))) -
        α * (∑ b ∈ Finset.Icc 1 B, totientCubeFreeDelta W b * Real.log (b : ℝ)) +
        α * Real.log Y * ((∑ b ∈ Finset.Icc 1 B, totientCubeFreeDelta W b) - 1) := by
    rw [hconv_sum]
    have hlog_split : ∀ b ∈ Finset.Icc 1 B,
        Real.log (Y / (b : ℝ)) = Real.log Y - Real.log (b : ℝ) := fun b hb =>
      Real.log_div (by linarith) (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hb).1; omega))
    have h1 :
        (∑ b ∈ Finset.Icc 1 B,
          totientCubeFreeDelta W b *
            ((∑ a ∈ (Finset.Icc 1 (Nat.floor (Y / (b : ℝ)))).filter (fun a => Nat.Coprime a W),
              (1 / (a : ℝ))) - α * Real.log (Y / (b : ℝ)))) =
        (∑ b ∈ Finset.Icc 1 B,
          totientCubeFreeDelta W b *
            (∑ a ∈ (Finset.Icc 1 (Nat.floor (Y / (b : ℝ)))).filter (fun a => Nat.Coprime a W),
              (1 / (a : ℝ)))) -
        α * Real.log Y * (∑ b ∈ Finset.Icc 1 B, totientCubeFreeDelta W b) +
        α * (∑ b ∈ Finset.Icc 1 B, totientCubeFreeDelta W b * Real.log (b : ℝ)) := by
      have hcongr :
          (∑ b ∈ Finset.Icc 1 B,
            totientCubeFreeDelta W b *
              ((∑ a ∈ (Finset.Icc 1 (Nat.floor (Y / (b : ℝ)))).filter (fun a => Nat.Coprime a W),
                (1 / (a : ℝ))) - α * Real.log (Y / (b : ℝ)))) =
          ∑ b ∈ Finset.Icc 1 B,
            (totientCubeFreeDelta W b *
              (∑ a ∈ (Finset.Icc 1 (Nat.floor (Y / (b : ℝ)))).filter (fun a => Nat.Coprime a W),
                (1 / (a : ℝ))) -
             α * Real.log Y * totientCubeFreeDelta W b +
             α * (totientCubeFreeDelta W b * Real.log (b : ℝ))) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [hlog_split b hb]
        ring
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
    linarith
  -- Helper: restrict any `|δ_W(b)| * φ b` (`φ ≥ 0`) sum on `Icc 1 B` to `cubeFreeSmoothDivisors P_B`
  have hsum_abs_B_le8 :
      (∑ b ∈ Finset.Icc 1 B, |totientCubeFreeDelta W b|) ≤ 8 := by
    have hfilt :
        (∑ b ∈ Finset.Icc 1 B, |totientCubeFreeDelta W b|) =
          ∑ b ∈ (Finset.Icc 1 B).filter (fun b => totientCubeFreeDelta W b ≠ 0),
            |totientCubeFreeDelta W b| := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hnot => ?_
      have hz : totientCubeFreeDelta W b = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨‹b ∈ Finset.Icc 1 B›, hne⟩)
      simp [hz]
    rw [hfilt]
    refine le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun b hb => hmem_smooth b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2)
        (fun _ _ _ => abs_nonneg _))
      habs_tot_le8
  have hpiece1 :
      |(∑ b ∈ Finset.Icc 1 B,
        totientCubeFreeDelta W b *
          ((∑ a ∈ (Finset.Icc 1 (Nat.floor (Y / (b : ℝ)))).filter (fun a => Nat.Coprime a W),
            (1 / (a : ℝ))) - α * Real.log (Y / (b : ℝ))))| ≤ 8 * C₀ := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ b ∈ Finset.Icc 1 B,
        |totientCubeFreeDelta W b *
          ((∑ a ∈ (Finset.Icc 1 (Nat.floor (Y / (b : ℝ)))).filter (fun a => Nat.Coprime a W),
            (1 / (a : ℝ))) - α * Real.log (Y / (b : ℝ)))| ≤
        |totientCubeFreeDelta W b| * C₀ := by
      intro b hb
      rcases Finset.mem_Icc.mp hb with ⟨hb1, hbB⟩
      have hb_le_Y : (b : ℝ) ≤ Y := le_trans (by exact_mod_cast hbB) hB_le_Y
      have hYb_ge1 : 1 ≤ Y / (b : ℝ) :=
        (one_le_div (Nat.cast_pos.mpr hb1)).mpr hb_le_Y
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (coprime_harmonic_floor_log_approx hW hYb_ge1) (abs_nonneg _)
    calc (∑ b ∈ Finset.Icc 1 B,
            |totientCubeFreeDelta W b *
              ((∑ a ∈ (Finset.Icc 1 (Nat.floor (Y / (b : ℝ)))).filter (fun a => Nat.Coprime a W),
                (1 / (a : ℝ))) - α * Real.log (Y / (b : ℝ)))|)
        ≤ ∑ b ∈ Finset.Icc 1 B, |totientCubeFreeDelta W b| * C₀ := Finset.sum_le_sum hpt
      _ = (∑ b ∈ Finset.Icc 1 B, |totientCubeFreeDelta W b|) * C₀ := (Finset.sum_mul _ _ _).symm
      _ ≤ 8 * C₀ := mul_le_mul_of_nonneg_right hsum_abs_B_le8 hC₀_nn
  have hpiece2 :
      |α * (∑ b ∈ Finset.Icc 1 B, totientCubeFreeDelta W b * Real.log (b : ℝ))| ≤ 48 := by
    rw [abs_mul, abs_of_nonneg hα_nn]
    have hsum_log_le :
        |(∑ b ∈ Finset.Icc 1 B, totientCubeFreeDelta W b * Real.log (b : ℝ))| ≤ 48 := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hpt : ∀ b ∈ Finset.Icc 1 B,
          |totientCubeFreeDelta W b * Real.log (b : ℝ)| =
            |totientCubeFreeDelta W b| * Real.log (b : ℝ) := fun b hb => by
        rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hb).1))]
      rw [Finset.sum_congr rfl hpt]
      have hfilt :
          (∑ b ∈ Finset.Icc 1 B, |totientCubeFreeDelta W b| * Real.log (b : ℝ)) =
            ∑ b ∈ (Finset.Icc 1 B).filter (fun b => totientCubeFreeDelta W b ≠ 0),
              |totientCubeFreeDelta W b| * Real.log (b : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hnot => ?_
        have hz : totientCubeFreeDelta W b = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨‹b ∈ Finset.Icc 1 B›, hne⟩)
        simp [hz]
      rw [hfilt]
      refine le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun b hb => hmem_smooth b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2)
          (fun b hb _ => mul_nonneg (abs_nonneg _)
            (Real.log_nonneg (by exact_mod_cast Nat.pos_of_mem_divisors hb))))
        hlog_tot_le48
    calc α * |(∑ b ∈ Finset.Icc 1 B, totientCubeFreeDelta W b * Real.log (b : ℝ))|
        ≤ 1 * 48 := mul_le_mul hα_le1 hsum_log_le (abs_nonneg _) (by norm_num)
      _ = 48 := one_mul _
  have hpiece3 :
      |α * Real.log Y * ((∑ b ∈ Finset.Icc 1 B, totientCubeFreeDelta W b) - 1)| ≤ 48 := by
    have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg hY
    -- Notice `(∑_{b ∈ Icc 1 B} δ_W(b)) - 1 = - ∑_{b ∈ cubeFreeSmoothDivisors P_B, b > B} δ_W(b)`!
    let S_le := (cubeFreeSmoothDivisors P_B).filter (fun b => b ≤ B)
    let S_gt := (cubeFreeSmoothDivisors P_B).filter (fun b => ¬ (b ≤ B))
    have hsplit_S :
        (∑ b ∈ cubeFreeSmoothDivisors P_B, totientCubeFreeDelta W b) =
          (∑ b ∈ S_le, totientCubeFreeDelta W b) +
            (∑ b ∈ S_gt, totientCubeFreeDelta W b) :=
      (Finset.sum_filter_add_sum_filter_not (cubeFreeSmoothDivisors P_B)
        (fun b => b ≤ B) (totientCubeFreeDelta W)).symm
    have hSle_eq :
        (∑ b ∈ Finset.Icc 1 B, totientCubeFreeDelta W b) =
          ∑ b ∈ S_le, totientCubeFreeDelta W b := by
      have h1 :
          (∑ b ∈ Finset.Icc 1 B, totientCubeFreeDelta W b) =
            ∑ b ∈ (Finset.Icc 1 B).filter (fun b => totientCubeFreeDelta W b ≠ 0),
              totientCubeFreeDelta W b := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hnot => ?_
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨‹b ∈ Finset.Icc 1 B›, hne⟩)
      rw [h1]
      refine Finset.sum_subset
        (fun b hb => Finset.mem_filter.mpr
          ⟨hmem_smooth b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2,
           (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2⟩)
        (fun b hb hnot => ?_)
      rcases Finset.mem_filter.mp hb with ⟨hb_sm, hb_le⟩
      have hb_icc : b ∈ Finset.Icc 1 B :=
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hb_sm, hb_le⟩
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hb_icc, hne⟩)
    have htail_eq :
        (∑ b ∈ Finset.Icc 1 B, totientCubeFreeDelta W b) - 1 =
          -(∑ b ∈ S_gt, totientCubeFreeDelta W b) := by
      linarith [hsum_delta1, hsplit_S, hSle_eq]
    rw [htail_eq, mul_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg hα_nn, abs_of_nonneg hlogY_nn]
    have hgt_log :
        Real.log Y * |(∑ b ∈ S_gt, totientCubeFreeDelta W b)| ≤ 48 := by
      calc Real.log Y * |(∑ b ∈ S_gt, totientCubeFreeDelta W b)|
          ≤ Real.log Y * (∑ b ∈ S_gt, |totientCubeFreeDelta W b|) :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hlogY_nn
        _ = ∑ b ∈ S_gt, |totientCubeFreeDelta W b| * Real.log Y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ ≤ ∑ b ∈ S_gt, |totientCubeFreeDelta W b| * Real.log (b : ℝ) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hb_gt : B < b := Nat.lt_of_not_le (Finset.mem_filter.mp hb).2
            have hY_lt_b : Y < (b : ℝ) :=
              lt_of_lt_of_le (Nat.lt_floor_add_one Y) (by exact_mod_cast (by omega : B + 1 ≤ b))
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_log (by linarith) (le_of_lt hY_lt_b)) (abs_nonneg _)
        _ ≤ ∑ b ∈ cubeFreeSmoothDivisors P_B, |totientCubeFreeDelta W b| * Real.log (b : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun b hb _ => mul_nonneg (abs_nonneg _)
                (Real.log_nonneg (by exact_mod_cast Nat.pos_of_mem_divisors hb)))
        _ ≤ 48 := hlog_tot_le48
    calc α * Real.log Y * |(∑ b ∈ S_gt, totientCubeFreeDelta W b)|
        = α * (Real.log Y * |(∑ b ∈ S_gt, totientCubeFreeDelta W b)|) := by ring
      _ ≤ 1 * 48 := mul_le_mul hα_le1 hgt_log (mul_nonneg hlogY_nn (abs_nonneg _)) (by norm_num)
      _ = 48 := one_mul _
  rw [hdecomp]
  unfold totientAsymptoticConst
  have htri1 := abs_sub
    (∑ b ∈ Finset.Icc 1 B,
      totientCubeFreeDelta W b *
        ((∑ a ∈ (Finset.Icc 1 (Nat.floor (Y / (b : ℝ)))).filter (fun a => Nat.Coprime a W),
          (1 / (a : ℝ))) - α * Real.log (Y / (b : ℝ))))
    (α * (∑ b ∈ Finset.Icc 1 B, totientCubeFreeDelta W b * Real.log (b : ℝ)))
  have htri2 := abs_add_le
    ((∑ b ∈ Finset.Icc 1 B,
      totientCubeFreeDelta W b *
        ((∑ a ∈ (Finset.Icc 1 (Nat.floor (Y / (b : ℝ)))).filter (fun a => Nat.Coprime a W),
          (1 / (a : ℝ))) - α * Real.log (Y / (b : ℝ)))) -
      α * (∑ b ∈ Finset.Icc 1 B, totientCubeFreeDelta W b * Real.log (b : ℝ)))
    (α * Real.log Y * ((∑ b ∈ Finset.Icc 1 B, totientCubeFreeDelta W b) - 1))
  dsimp [C₀] at hpiece1
  linarith

/-- Disjoint integer simplex log-bin `j : Fin L` at scale `R` for a partition `x : Fin (L + 1) → ℝ`:
`[1, R^{x_1}]` at `j = 0`, and `(R^{x_j}, R^{x_{j + 1}}]` for `j ≥ 1`, restricted to squarefree `u`. -/
def inSimplexLogBin {L : ℕ} (R : ℕ) (x : Fin (L + 1) → ℝ) (j : Fin L) (u : ℕ) : Prop :=
  Squarefree u ∧
  (if j.1 = 0 then (1 : ℝ) ≤ (u : ℝ) else (R : ℝ) ^ (x j.castSucc) < (u : ℝ)) ∧
  (u : ℝ) ≤ (R : ℝ) ^ (x j.succ)

open scoped Classical in
/-- Finite `Finset ℕ` of `W`-coprime squarefree integers lying in the `j`-th simplex log-bin. -/
noncomputable def simplexLogBinFinset {L : ℕ} (R W : ℕ) (x : Fin (L + 1) → ℝ) (j : Fin L) :
    Finset ℕ :=
  (Finset.Icc 1 R).filter (fun u => Nat.Coprime u W ∧ inSimplexLogBin R x j u)

/-- **Disjointness & Range Containment of `inSimplexLogBin`**:
For `R ≥ 1` and `IsSimplexPartition L T x`:
1. Every `u` with `inSimplexLogBin R x j u` satisfies `1 ≤ u ≤ R`;
2. Distinct bins `j₁ ≠ j₂` in `Fin L` are pairwise disjoint;
3. Whenever `∑_{i : Fin k} x((a i).succ) ≤ 1` and `∀ i, inSimplexLogBin R x (a i) (r i)`,
   the product satisfies `(∏ i : Fin k, r i) ≤ R`. -/
theorem inSimplexLogBin_properties {L R : ℕ} {T : ℝ} {x : Fin (L + 1) → ℝ}
    (hR : 1 ≤ R) (hx : IsSimplexPartition L T x) :
    (∀ (j : Fin L) (u : ℕ), inSimplexLogBin R x j u → 1 ≤ u ∧ u ≤ R) ∧
    (∀ (j₁ j₂ : Fin L) (u : ℕ),
      inSimplexLogBin R x j₁ u → inSimplexLogBin R x j₂ u → j₁ = j₂) ∧
    (∀ {k : ℕ} (a : Fin k → Fin L) (r : Fin k → ℕ),
      (∑ i : Fin k, x (a i).succ) ≤ 1 →
      (∀ i : Fin k, inSimplexLogBin R x (a i) (r i)) →
      (∏ i : Fin k, r i) ≤ R) := by
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have hbounds : ∀ (j : Fin L) (u : ℕ), inSimplexLogBin R x j u → 1 ≤ u ∧ u ≤ R := by
    intro j u ⟨_, hlo, hhi⟩
    rcases simplexPartition_bounds hx j with ⟨hx_cs_nn, _, hx_s_leT⟩
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by
      split_ifs at hlo with hj0
      · exact hlo
      · have h1_le : (1 : ℝ) ≤ (R : ℝ) ^ (x j.castSucc) :=
          Real.one_le_rpow hR_ge1 hx_cs_nn
        linarith
    have huR : (u : ℝ) ≤ (R : ℝ) := by
      have hpow_le : (R : ℝ) ^ (x j.succ) ≤ (R : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hR_ge1 (le_trans hx_s_leT (le_of_lt hx.2.1))
      rw [Real.rpow_one] at hpow_le
      exact le_trans hhi hpow_le
    exact ⟨by exact_mod_cast hu1, by exact_mod_cast huR⟩
  have hdisj : ∀ (j₁ j₂ : Fin L) (u : ℕ),
      inSimplexLogBin R x j₁ u → inSimplexLogBin R x j₂ u → j₁ = j₂ := by
    intro j₁ j₂ u h1 h2
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · exfalso
      have hj2_ne0 : j₂.1 ≠ 0 := by
        have : j₁.1 < j₂.1 := hlt
        omega
      have hhi1 := h1.2.2
      have hlo2 := h2.2.1
      rw [if_neg hj2_ne0] at hlo2
      have hsucc_le : j₁.succ ≤ j₂.castSucc := by
        change j₁.1 + 1 ≤ j₂.1
        have : j₁.1 < j₂.1 := hlt
        omega
      have hx_le : x j₁.succ ≤ x j₂.castSucc := by
        rcases eq_or_lt_of_le hsucc_le with he | hl
        · rw [he]
        · exact le_of_lt (hx.2.2.2.2 hl)
      have hrpow_le : (R : ℝ) ^ (x j₁.succ) ≤ (R : ℝ) ^ (x j₂.castSucc) :=
        Real.rpow_le_rpow_of_exponent_le hR_ge1 hx_le
      linarith
    · exact heq
    · exfalso
      have hj1_ne0 : j₁.1 ≠ 0 := by
        have : j₂.1 < j₁.1 := hgt
        omega
      have hhi2 := h2.2.2
      have hlo1 := h1.2.1
      rw [if_neg hj1_ne0] at hlo1
      have hsucc_le : j₂.succ ≤ j₁.castSucc := by
        change j₂.1 + 1 ≤ j₁.1
        have : j₂.1 < j₁.1 := hgt
        omega
      have hx_le : x j₂.succ ≤ x j₁.castSucc := by
        rcases eq_or_lt_of_le hsucc_le with he | hl
        · rw [he]
        · exact le_of_lt (hx.2.2.2.2 hl)
      have hrpow_le : (R : ℝ) ^ (x j₂.succ) ≤ (R : ℝ) ^ (x j₁.castSucc) :=
        Real.rpow_le_rpow_of_exponent_le hR_ge1 hx_le
      linarith
  refine ⟨hbounds, hdisj, ?_⟩
  intro k a r hsum_le hbin
  have hprod_r :
      ((∏ i : Fin k, r i : ℕ) : ℝ) ≤ (R : ℝ) := by
    rw [Nat.cast_prod]
    calc (∏ i : Fin k, (r i : ℝ))
        ≤ ∏ i : Fin k, (R : ℝ) ^ (x (a i).succ) :=
          Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hbin i).2.2)
      _ = (R : ℝ) ^ (∑ i : Fin k, x (a i).succ) := (Real.rpow_sum_of_pos hR_pos _ _).symm
      _ ≤ (R : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR_ge1 hsum_le
      _ = (R : ℝ) := Real.rpow_one _
  exact_mod_cast hprod_r

/-- **Elementary PNT-Free Disjoint Simplex Log-Bin Reciprocal-Totient Asymptotic**:
For every `W ≥ 1`, `R ≥ 1`, `IsSimplexPartition L T x`, and `j : Fin L`,
`|(∑_{u ∈ simplexLogBinFinset R W x j} 1 / φ(u)) - (φ(W) / W) · simplexBinWidth x j · ln R| ≤ 2 · totientAsymptoticConst W`. -/
theorem sqfree_coprime_bin_inv_totient_approx {L R W : ℕ} {T : ℝ} {x : Fin (L + 1) → ℝ}
    (hW : 1 ≤ W) (hR : 1 ≤ R) (hx : IsSimplexPartition L T x) (j : Fin L) :
    |(∑ u ∈ simplexLogBinFinset R W x j, (1 / (Nat.totient u : ℝ))) -
      ((Nat.totient W : ℝ) / (W : ℝ)) * simplexBinWidth x j * Real.log (R : ℝ)| ≤
    2 * totientAsymptoticConst W := by
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  rcases simplexPartition_bounds hx j with ⟨hx_cs_nn, _, hx_s_leT⟩
  let Y₂ : ℝ := (R : ℝ) ^ (x j.succ)
  let Y₁ : ℝ := (R : ℝ) ^ (x j.castSucc)
  have hY₁_ge1 : 1 ≤ Y₁ := Real.one_le_rpow hR_ge1 hx_cs_nn
  have hY₂_ge1 : 1 ≤ Y₂ :=
    Real.one_le_rpow hR_ge1 (le_of_lt (simplexPartition_bounds hx j).2.1)
  have hY₂_le_R : Y₂ ≤ (R : ℝ) := by
    calc (R : ℝ) ^ (x j.succ) ≤ (R : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hR_ge1 (le_trans hx_s_leT (le_of_lt hx.2.1))
      _ = (R : ℝ) := Real.rpow_one _
  have hfl₂_le_R : Nat.floor Y₂ ≤ R := by
    calc Nat.floor Y₂ ≤ Nat.floor (R : ℝ) := Nat.floor_mono hY₂_le_R
      _ = R := Nat.floor_natCast R
  have hlog_Y₂ : Real.log Y₂ = x j.succ * Real.log (R : ℝ) :=
    Real.log_rpow hR_pos (x j.succ)
  have hlog_Y₁ : Real.log Y₁ = x j.castSucc * Real.log (R : ℝ) :=
    Real.log_rpow hR_pos (x j.castSucc)
  have hC_pos : 0 < totientAsymptoticConst W := totientAsymptoticConst_pos hW
  by_cases hj0 : j.1 = 0
  · have hj_eq0 : j.castSucc = 0 := Fin.ext hj0
    have hx0 : x j.castSucc = 0 := by rw [hj_eq0, hx.2.2.1]
    have hbin_eq :
        simplexLogBinFinset R W x j =
          (Finset.Icc 1 (Nat.floor Y₂)).filter (fun u => Squarefree u ∧ Nat.Coprime u W) := by
      ext u
      simp only [simplexLogBinFinset, inSimplexLogBin, hj0, ↓reduceIte, Finset.mem_filter,
        Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hu1, _⟩, hcp, hsf, _, hle_Y₂⟩
        exact ⟨⟨hu1, (Nat.le_floor_iff (by positivity)).mpr hle_Y₂⟩, hsf, hcp⟩
      · rintro ⟨⟨hu1, hu_fl⟩, hsf, hcp⟩
        have hle_Y₂ : (u : ℝ) ≤ Y₂ := le_trans (by exact_mod_cast hu_fl) (Nat.floor_le (by positivity))
        exact ⟨⟨hu1, le_trans hu_fl hfl₂_le_R⟩, hcp, hsf, by exact_mod_cast hu1, hle_Y₂⟩
    have hsum_eq :
        (∑ u ∈ simplexLogBinFinset R W x j, (1 / (Nat.totient u : ℝ))) =
          sqfreeCoprimeTotientSum W Y₂ := by
      rw [hbin_eq]
      rfl
    have hmain_eq :
        ((Nat.totient W : ℝ) / (W : ℝ)) * simplexBinWidth x j * Real.log (R : ℝ) =
          ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log Y₂ := by
      unfold simplexBinWidth
      rw [hx0, sub_zero, hlog_Y₂]
      ring
    rw [hsum_eq, hmain_eq]
    exact le_trans (sqfree_coprime_inv_totient_log_approx hW hY₂_ge1) (by linarith)
  · -- `j.1 ≠ 0`: bin sum equals `sqfreeCoprimeTotientSum W Y₂ - sqfreeCoprimeTotientSum W Y₁`
    have hY₁_le_Y₂ : Y₁ ≤ Y₂ :=
      Real.rpow_le_rpow_of_exponent_le hR_ge1
        (le_of_lt (hx.2.2.2.2 Fin.castSucc_lt_succ))
    have hfl₁_le_fl₂ : Nat.floor Y₁ ≤ Nat.floor Y₂ := Nat.floor_mono hY₁_le_Y₂
    let S₂ := (Finset.Icc 1 (Nat.floor Y₂)).filter (fun u => Squarefree u ∧ Nat.Coprime u W)
    let S₁ := (Finset.Icc 1 (Nat.floor Y₁)).filter (fun u => Squarefree u ∧ Nat.Coprime u W)
    have hS₁_sub : S₁ ⊆ S₂ := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_icc, hcond⟩
      rcases Finset.mem_Icc.mp hu_icc with ⟨hu1, hu_fl₁⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, le_trans hu_fl₁ hfl₁_le_fl₂⟩, hcond⟩
    have hsdiff_eq : simplexLogBinFinset R W x j = S₂ \ S₁ := by
      ext u
      simp only [simplexLogBinFinset, inSimplexLogBin, hj0, ↓reduceIte, S₂, S₁,
        Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hu1, _⟩, hcp, hsf, hgt_Y₁, hle_Y₂⟩
        refine ⟨⟨⟨hu1, (Nat.le_floor_iff (by positivity)).mpr hle_Y₂⟩, hsf, hcp⟩, ?_⟩
        rintro ⟨⟨_, hu_fl₁⟩, _⟩
        have hle_Y₁ : (u : ℝ) ≤ Y₁ := le_trans (by exact_mod_cast hu_fl₁) (Nat.floor_le (by positivity))
        linarith
      · rintro ⟨⟨⟨hu1, hu_fl₂⟩, hsf, hcp⟩, hnot₁⟩
        have hle_Y₂ : (u : ℝ) ≤ Y₂ :=
          le_trans (by exact_mod_cast hu_fl₂) (Nat.floor_le (by positivity))
        have hgt_Y₁ : Y₁ < (u : ℝ) := by
          by_contra hle₁
          push_neg at hle₁
          exact hnot₁ ⟨⟨hu1, (Nat.le_floor_iff (by positivity)).mpr hle₁⟩, hsf, hcp⟩
        exact ⟨⟨hu1, le_trans hu_fl₂ hfl₂_le_R⟩, hcp, hsf, hgt_Y₁, hle_Y₂⟩
    have hsum_diff :
        (∑ u ∈ simplexLogBinFinset R W x j, (1 / (Nat.totient u : ℝ))) =
          sqfreeCoprimeTotientSum W Y₂ - sqfreeCoprimeTotientSum W Y₁ := by
      rw [hsdiff_eq]
      unfold sqfreeCoprimeTotientSum
      exact Finset.sum_sdiff_eq_sub hS₁_sub
    have hmain_diff :
        ((Nat.totient W : ℝ) / (W : ℝ)) * simplexBinWidth x j * Real.log (R : ℝ) =
          ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log Y₂ -
            ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log Y₁ := by
      unfold simplexBinWidth
      rw [hlog_Y₂, hlog_Y₁]
      ring
    rw [hsum_diff, hmain_diff]
    have hrew :
        (sqfreeCoprimeTotientSum W Y₂ - sqfreeCoprimeTotientSum W Y₁) -
            (((Nat.totient W : ℝ) / (W : ℝ)) * Real.log Y₂ -
              ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log Y₁) =
          (sqfreeCoprimeTotientSum W Y₂ - ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log Y₂) -
            (sqfreeCoprimeTotientSum W Y₁ - ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log Y₁) := by
      ring
    rw [hrew]
    have htri := abs_sub
      (sqfreeCoprimeTotientSum W Y₂ - ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log Y₂)
      (sqfreeCoprimeTotientSum W Y₁ - ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log Y₁)
    have hb2 := sqfree_coprime_inv_totient_log_approx hW hY₂_ge1
    have hb1 := sqfree_coprime_inv_totient_log_approx hW hY₁_ge1
    linarith

/-!
## 2. Multidimensional Maynard–Tao Sieve Weights, Exact Möbius Inversion, & `(p - 1)^8 ≥ p^7` Sieve Tail Bounds
-/

open scoped Classical in
/-- Multidimensional Maynard–Tao divisor support set
`𝒟_k(R, W) = {d : Fin k → Icc 1 R | ∏_i d_i ≤ R ∧ Squarefree (∏_i d_i) ∧ Coprime (∏_i d_i) W}`. -/
def maynardSupportSet (k R W : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 R)).filter
    (fun d => (∏ i : Fin k, d i) ≤ R ∧
      Squarefree (∏ i : Fin k, d i) ∧
      Nat.Coprime (∏ i : Fin k, d i) W)

/-- Coordinatewise properties of every `d ∈ maynardSupportSet k R W`:
`1 ≤ d_i ≤ R`, `∏_i d_i ≤ R`, `Squarefree (d_i)`, `Coprime (d_i) W`, and pairwise coprimality
`i ≠ j → Coprime (d_i) (d_j)`. -/
lemma maynardSupportSet_coords {k R W : ℕ} {d : Fin k → ℕ}
    (hd : d ∈ maynardSupportSet k R W) :
    (∀ i : Fin k, 1 ≤ d i ∧ d i ≤ R) ∧
    (∏ i : Fin k, d i) ≤ R ∧
    (∀ i : Fin k, Squarefree (d i)) ∧
    (∀ i : Fin k, Nat.Coprime (d i) W) ∧
    (∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (d j)) := by
  rcases Finset.mem_filter.mp hd with ⟨hpi, hprod_le, hsf_prod, hcp_prod⟩
  have hbounds : ∀ i : Fin k, 1 ≤ d i ∧ d i ≤ R := fun i =>
    Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hpi i)
  have hsf_i : ∀ i : Fin k, Squarefree (d i) := fun i =>
    hsf_prod.squarefree_of_dvd (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  have hcp_i : ∀ i : Fin k, Nat.Coprime (d i) W := fun i =>
    hcp_prod.coprime_dvd_left (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  have hpair : ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (d j) := by
    intro i j hij
    have hj_mem : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hfac :
        (∏ m : Fin k, d m) =
          (d i * d j) * (∏ m ∈ (Finset.univ.erase i).erase j, d m) := by
      rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) d hj_mem, mul_assoc]
    have hsf_ij : Squarefree (d i * d j) :=
      hsf_prod.squarefree_of_dvd ⟨∏ m ∈ (Finset.univ.erase i).erase j, d m, hfac⟩
    exact (Nat.squarefree_mul_iff.mp hsf_ij).1
  exact ⟨hbounds, hprod_le, hsf_i, hcp_i, hpair⟩

/-- Pairwise-coprime squarefree criterion for membership in `maynardSupportSet k R W`. -/
lemma mem_maynardSupportSet_of_coords {k R W : ℕ} {d : Fin k → ℕ}
    (hbounds : ∀ i : Fin k, 1 ≤ d i ∧ d i ≤ R)
    (hprod_le : (∏ i : Fin k, d i) ≤ R)
    (hsf : ∀ i : Fin k, Squarefree (d i))
    (hcpW : ∀ i : Fin k, Nat.Coprime (d i) W)
    (hpair : ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (d j)) :
    d ∈ maynardSupportSet k R W := by
  have hfin : ∀ S : Finset (Fin k),
      Squarefree (∏ i ∈ S, d i) ∧ Nat.Coprime (∏ i ∈ S, d i) W := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨by simp, by simp⟩
    | @insert i₀ S' hi₀_not ih =>
      rw [Finset.prod_insert hi₀_not]
      have hcop_S' : Nat.Coprime (d i₀) (∏ j ∈ S', d j) :=
        Nat.Coprime.prod_right fun j hj => hpair i₀ j (fun h => hi₀_not (h ▸ hj))
      exact ⟨Nat.squarefree_mul_iff.mpr ⟨hcop_S', hsf i₀, ih.1⟩,
        Nat.coprime_mul_iff_left.mpr ⟨hcpW i₀, ih.2⟩⟩
  rcases hfin Finset.univ with ⟨hsf_u, hcp_u⟩
  exact Finset.mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr (hbounds i)),
      hprod_le, hsf_u, hcp_u⟩

/-- Downward divisor closure of `maynardSupportSet k R W`: if `r ∈ maynardSupportSet k R W` and
`∀ i, 1 ≤ d_i ∧ d_i ∣ r_i`, then `d ∈ maynardSupportSet k R W`. -/
lemma maynardSupportSet_of_dvd {k R W : ℕ} {d r : Fin k → ℕ}
    (hr : r ∈ maynardSupportSet k R W)
    (hd : ∀ i : Fin k, 1 ≤ d i ∧ d i ∣ r i) :
    d ∈ maynardSupportSet k R W := by
  rcases Finset.mem_filter.mp hr with ⟨hpi_r, hprod_r, hsf_r, hcp_r⟩
  have hr_pos : 0 < ∏ i : Fin k, r i :=
    Finset.prod_pos fun i _ => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hpi_r i)).1
  have hdvd_prod : (∏ i : Fin k, d i) ∣ (∏ i : Fin k, r i) :=
    Finset.prod_dvd_prod_of_dvd d r (fun i _ => (hd i).2)
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_, ?_, ?_⟩
  · have hri := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hpi_r i)
    exact Finset.mem_Icc.mpr ⟨(hd i).1, le_trans (Nat.le_of_dvd hri.1 (hd i).2) hri.2⟩
  · exact le_trans (Nat.le_of_dvd hr_pos hdvd_prod) hprod_r
  · exact hsf_r.squarefree_of_dvd hdvd_prod
  · exact hcp_r.coprime_dvd_left hdvd_prod

/-- **Rankin-Trick Support Cardinality Bound**:
Because every `d ∈ maynardSupportSet k R W` satisfies `∏_{i=1}^k d_i ≤ R` (`R ≥ 1`), the support
size grows **linearly in `R`** (not as `R^k`):
`((maynardSupportSet k R W).card : ℝ) ≤ R * (1 + ln R)^k`. -/
theorem card_maynardSupportSet_le {k R W : ℕ} (hR : 1 ≤ R) :
    ((maynardSupportSet k R W).card : ℝ) ≤ (R : ℝ) * (1 + Real.log (R : ℝ)) ^ k := by
  have hpt : ∀ d ∈ maynardSupportSet k R W,
      (1 : ℝ) ≤ (R : ℝ) * (∏ i : Fin k, (1 / (d i : ℝ))) := by
    intro d hd
    rcases maynardSupportSet_coords hd with ⟨hbounds, hprod_le, _, _, _⟩
    have hprod_pos : (0 : ℝ) < ∏ i : Fin k, (d i : ℝ) :=
      Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hbounds i).1
    have hprod_r_le : (∏ i : Fin k, (d i : ℝ)) ≤ (R : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast hprod_le
    have hinv_eq : (∏ i : Fin k, (1 / (d i : ℝ))) = 1 / (∏ i : Fin k, (d i : ℝ)) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
    rw [hinv_eq]
    have hdiv : (1 : ℝ) ≤ (R : ℝ) / (∏ i : Fin k, (d i : ℝ)) :=
      (one_le_div hprod_pos).mpr hprod_r_le
    linarith [show (R : ℝ) * (1 / (∏ i : Fin k, (d i : ℝ))) = (R : ℝ) / (∏ i : Fin k, (d i : ℝ))
      by ring]
  calc ((maynardSupportSet k R W).card : ℝ)
      = ∑ _d ∈ maynardSupportSet k R W, (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ d ∈ maynardSupportSet k R W, ((R : ℝ) * (∏ i : Fin k, (1 / (d i : ℝ)))) :=
          Finset.sum_le_sum hpt
    _ = (R : ℝ) * (∑ d ∈ maynardSupportSet k R W, (∏ i : Fin k, (1 / (d i : ℝ)))) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (R : ℝ) *
          (∑ d ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 R),
            (∏ i : Fin k, (1 / (d i : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun d _ _ => Finset.prod_nonneg fun _ _ => by positivity))
            (by positivity)
    _ = (R : ℝ) * (∏ _i : Fin k, (∑ u ∈ Finset.Icc 1 R, (1 / (u : ℝ)))) := by
          rw [Finset.prod_univ_sum]
    _ = (R : ℝ) * (∑ u ∈ Finset.Icc 1 R, (1 / (u : ℝ))) ^ k := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (R : ℝ) * (1 + Real.log (R : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
              (harmonic_Icc_le_one_add_log hR) k)
            (by positivity)

open scoped Classical in
/-- Discrete Maynard–Tao simplex step profile `y_r` on `maynardSupportSet k R W`, evaluating to
`∏_{i=1}^k g(a_i)` whenever `r` falls in the disjoint simplex sub-box `a : Fin k → Fin L` with
`∑_{i=1}^k x((a i).succ) ≤ 1`. -/
def maynardDiscreteSimplexY (k L R W : ℕ) (x : Fin (L + 1) → ℝ) (g : Fin L → ℝ)
    (r : Fin k → ℕ) : ℝ :=
  if r ∈ maynardSupportSet k R W then
    ∑ a : Fin k → Fin L,
      if (∑ i : Fin k, x (a i).succ) ≤ 1 ∧ (∀ i : Fin k, inSimplexLogBin R x (a i) (r i)) then
        ∏ i : Fin k, g (a i)
      else 0
  else 0

open scoped Classical in
/-- Exact nonnegativity, upper bound, and square-sum collapse of `maynardDiscreteSimplexY` (by
disjointness of the log-bins `inSimplexLogBin`). -/
lemma maynardDiscreteSimplexY_properties {k L R W : ℕ} {T : ℝ} {x : Fin (L + 1) → ℝ}
    {g : Fin L → ℝ} (hR : 1 ≤ R) (hx : IsSimplexPartition L T x)
    (hg_nn : ∀ j : Fin L, 0 ≤ g j) (r : Fin k → ℕ) :
    0 ≤ maynardDiscreteSimplexY k L R W x g r ∧
    maynardDiscreteSimplexY k L R W x g r ≤ (∑ j : Fin L, g j) ^ k ∧
    (maynardDiscreteSimplexY k L R W x g r) ^ 2 =
      (if r ∈ maynardSupportSet k R W then
        ∑ a : Fin k → Fin L,
          if (∑ i : Fin k, x (a i).succ) ≤ 1 ∧ (∀ i : Fin k, inSimplexLogBin R x (a i) (r i)) then
            ∏ i : Fin k, (g (a i)) ^ 2
          else 0
      else 0) := by
  have hdisj := (inSimplexLogBin_properties hR hx).2.1
  have hg_le_sum : ∀ j : Fin L, g j ≤ ∑ m : Fin L, g m := fun j =>
    Finset.single_le_sum (fun m _ => hg_nn m) (Finset.mem_univ j)
  have hprod_le : ∀ a : Fin k → Fin L,
      (∏ i : Fin k, g (a i)) ≤ (∑ m : Fin L, g m) ^ k := fun a => by
    calc (∏ i : Fin k, g (a i))
        ≤ ∏ _i : Fin k, (∑ m : Fin L, g m) :=
          Finset.prod_le_prod (fun i _ => hg_nn (a i)) (fun i _ => hg_le_sum (a i))
      _ = (∑ m : Fin L, g m) ^ k := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_nn : 0 ≤ (∑ m : Fin L, g m) ^ k :=
    pow_nonneg (Finset.sum_nonneg fun m _ => hg_nn m) k
  unfold maynardDiscreteSimplexY
  by_cases hr : r ∈ maynardSupportSet k R W
  · rw [if_pos hr, if_pos hr]
    by_cases hex : ∃ a₀ : Fin k → Fin L, ∀ i : Fin k, inSimplexLogBin R x (a₀ i) (r i)
    · obtain ⟨a₀, ha₀⟩ := hex
      have huniq : ∀ a : Fin k → Fin L,
          (∀ i : Fin k, inSimplexLogBin R x (a i) (r i)) → a = a₀ := fun a ha =>
        funext fun i => hdisj (a i) (a₀ i) (r i) (ha i) (ha₀ i)
      have hs1 :
          (∑ a : Fin k → Fin L,
            if (∑ i : Fin k, x (a i).succ) ≤ 1 ∧ (∀ i : Fin k, inSimplexLogBin R x (a i) (r i)) then
              ∏ i : Fin k, g (a i)
            else 0) =
          if (∑ i : Fin k, x (a₀ i).succ) ≤ 1 then ∏ i : Fin k, g (a₀ i) else 0 := by
        rw [Finset.sum_eq_single a₀]
        · by_cases hc : (∑ i : Fin k, x (a₀ i).succ) ≤ 1
          · rw [if_pos ⟨hc, ha₀⟩, if_pos hc]
          · rw [if_neg (fun h => hc h.1), if_neg hc]
        · intro a _ ha_ne
          rw [if_neg (fun h => ha_ne (huniq a h.2))]
        · intro hnot
          exact absurd (Finset.mem_univ a₀) hnot
      have hs2 :
          (∑ a : Fin k → Fin L,
            if (∑ i : Fin k, x (a i).succ) ≤ 1 ∧ (∀ i : Fin k, inSimplexLogBin R x (a i) (r i)) then
              ∏ i : Fin k, (g (a i)) ^ 2
            else 0) =
          if (∑ i : Fin k, x (a₀ i).succ) ≤ 1 then ∏ i : Fin k, (g (a₀ i)) ^ 2 else 0 := by
        rw [Finset.sum_eq_single a₀]
        · by_cases hc : (∑ i : Fin k, x (a₀ i).succ) ≤ 1
          · rw [if_pos ⟨hc, ha₀⟩, if_pos hc]
          · rw [if_neg (fun h => hc h.1), if_neg hc]
        · intro a _ ha_ne
          rw [if_neg (fun h => ha_ne (huniq a h.2))]
        · intro hnot
          exact absurd (Finset.mem_univ a₀) hnot
      rw [hs1, hs2]
      by_cases hc : (∑ i : Fin k, x (a₀ i).succ) ≤ 1
      · rw [if_pos hc, if_pos hc]
        exact ⟨Finset.prod_nonneg (fun i _ => hg_nn (a₀ i)), hprod_le a₀,
          (Finset.prod_pow _ _ _).symm⟩
      · rw [if_neg hc, if_neg hc]
        exact ⟨le_rfl, hsum_nn, by norm_num⟩
    · have hs1 :
          (∑ a : Fin k → Fin L,
            if (∑ i : Fin k, x (a i).succ) ≤ 1 ∧ (∀ i : Fin k, inSimplexLogBin R x (a i) (r i)) then
              ∏ i : Fin k, g (a i)
            else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => if_neg (fun h => hex ⟨a, h.2⟩)
      have hs2 :
          (∑ a : Fin k → Fin L,
            if (∑ i : Fin k, x (a i).succ) ≤ 1 ∧ (∀ i : Fin k, inSimplexLogBin R x (a i) (r i)) then
              ∏ i : Fin k, (g (a i)) ^ 2
            else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => if_neg (fun h => hex ⟨a, h.2⟩)
      rw [hs1, hs2]
      exact ⟨le_rfl, hsum_nn, by norm_num⟩
  · rw [if_neg hr, if_neg hr]
    exact ⟨le_rfl, hsum_nn, by norm_num⟩

open scoped Classical in
/-- Multidimensional Maynard–Tao Selberg sieve weights
`λ_d = (∏_i μ(d_i) d_i) ∑_{r ∈ 𝒟_k(R, W), ∀ i, d_i ∣ r_i} y_r / (∏_i φ(r_i))`
for `d ∈ maynardSupportSet k R W` (`0` outside). -/
def maynardSimplexLambda (k L R W : ℕ) (x : Fin (L + 1) → ℝ) (g : Fin L → ℝ)
    (d : Fin k → ℕ) : ℝ :=
  if d ∈ maynardSupportSet k R W then
    (∏ i : Fin k, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) * (d i : ℝ)) *
      ∑ r ∈ maynardSupportSet k R W,
        if ∀ i : Fin k, d i ∣ r i then
          maynardDiscreteSimplexY k L R W x g r / (∏ i : Fin k, (Nat.totient (r i) : ℝ))
        else 0
  else 0

/-- Exact squarefree totient-ratio expansion `d / φ(d) = ∑_{u ∈ d.divisors} 1 / φ(u)` for every
squarefree positive integer `d`. -/
lemma sqfree_div_totient_eq_sum_divisors {d : ℕ} (hd1 : 1 ≤ d) (hsf : Squarefree d) :
    (d : ℝ) / (Nat.totient d : ℝ) = ∑ u ∈ d.divisors, (1 / (Nat.totient u : ℝ)) := by
  revert hsf
  refine nat_pos_primePow_coprime_induction
    (P := fun n => Squarefree n →
      (n : ℝ) / (Nat.totient n : ℝ) = ∑ u ∈ n.divisors, (1 / (Nat.totient u : ℝ)))
    (fun _ => by simp) ?_ ?_ d hd1
  · intro p e hp he hsf_pe
    have he1 : e = 1 :=
      (Nat.squarefree_pow_iff hp.ne_one (by omega)).mp hsf_pe |>.2
    subst he1
    rw [pow_one, hp.divisors, Finset.sum_pair hp.one_lt.ne, Nat.totient_one, Nat.totient_prime hp,
      Nat.cast_one, Nat.cast_sub hp.one_le, Nat.cast_one]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  · intro a b ha hb hcop iha ihb hsf_ab
    rcases (Nat.squarefree_mul_iff.mp hsf_ab).2 with ⟨hsfa, hsfb⟩
    rw [Nat.cast_mul, Nat.totient_mul hcop, Nat.cast_mul, ← div_mul_div_comm,
      iha hsfa, ihb hsfb]
    have hconv := dirichletConv_mul_of_coprime
      (α := fun u => 1 / (Nat.totient u : ℝ))
      (β := fun _ => (1 : ℝ))
      (fun _ _ hc => by dsimp only; rw [Nat.totient_mul hc, Nat.cast_mul]; ring)
      (fun _ _ _ => by dsimp only; ring)
      ha hb hcop
    simpa [mul_one] using hconv.symm

theorem abs_maynardSimplexLambda_le {k L R W : ℕ} {T : ℝ} {x : Fin (L + 1) → ℝ}
    {g : Fin L → ℝ} (hR : 1 ≤ R) (hx : IsSimplexPartition L T x)
    (hg_nn : ∀ j : Fin L, 0 ≤ g j) (d : Fin k → ℕ) :
    |maynardSimplexLambda k L R W x g d| ≤
      (∑ j : Fin L, g j) ^ k * (totientAsymptoticConst 1 + Real.log (R : ℝ)) ^ (2 * k) := by
  let B_log : ℝ := totientAsymptoticConst 1 + Real.log (R : ℝ)
  have hS1_le : sqfreeCoprimeTotientSum 1 (R : ℝ) ≤ B_log := by
    have h := (abs_le.mp (sqfree_coprime_inv_totient_log_approx le_rfl
      (by exact_mod_cast hR : (1 : ℝ) ≤ (R : ℝ)))).2
    simp only [Nat.totient_one, Nat.cast_one, div_self one_ne_zero, one_mul] at h
    dsimp [B_log]
    linarith
  have hBlog_pos : 0 < B_log := by
    dsimp [B_log]
    have h1 := totientAsymptoticConst_pos le_rfl
    have h2 : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR)
    linarith
  have hg_pow_nn : 0 ≤ (∑ j : Fin L, g j) ^ k :=
    pow_nonneg (Finset.sum_nonneg fun j _ => hg_nn j) k
  let S₁ := (Finset.Icc 1 (Nat.floor (R : ℝ))).filter (fun u => Squarefree u ∧ Nat.Coprime u 1)
  have hS1_sum_eq :
      (∑ u ∈ S₁, (1 / (Nat.totient u : ℝ))) = sqfreeCoprimeTotientSum 1 (R : ℝ) := rfl
  unfold maynardSimplexLambda
  classical
  by_cases hd : d ∈ maynardSupportSet k R W
  · rw [if_pos hd]
    rcases maynardSupportSet_coords hd with ⟨hd_bds, _, hd_sf, _, _⟩
    -- Pull `d_i / φ(d_i)` out by writing `φ(r_i) = φ(d_i) φ(r_i / d_i)` when `d_i ∣ r_i` (`Squarefree r_i`)
    have hd_tot_le : (∏ i : Fin k, ((d i : ℝ) / (Nat.totient (d i) : ℝ))) ≤ B_log ^ k := by
      have hpt_i : ∀ i : Fin k, (d i : ℝ) / (Nat.totient (d i) : ℝ) ≤ B_log := by
        intro i
        rw [sqfree_div_totient_eq_sum_divisors (hd_bds i).1 (hd_sf i)]
        have hsub : (d i).divisors ⊆
            (Finset.Icc 1 (Nat.floor (R : ℝ))).filter (fun u => Squarefree u ∧ Nat.Coprime u 1) := by
          intro u hu
          rw [Nat.floor_natCast]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hu,
              le_trans (Nat.le_of_dvd (hd_bds i).1 (Nat.dvd_of_mem_divisors hu)) (hd_bds i).2⟩,
             (hd_sf i).squarefree_of_dvd (Nat.dvd_of_mem_divisors hu),
             Nat.coprime_one_right u⟩
        exact le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)))
          hS1_le
      calc (∏ i : Fin k, ((d i : ℝ) / (Nat.totient (d i) : ℝ)))
          ≤ ∏ _i : Fin k, B_log :=
            Finset.prod_le_prod (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (fun i _ => hpt_i i)
        _ = B_log ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have habs_pref :
        |∏ i : Fin k, (((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) * (d i : ℝ))| ≤
          ∏ i : Fin k, (d i : ℝ) := by
      rw [Finset.abs_prod]
      refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
      have habs_di : |(d i : ℝ)| = (d i : ℝ) := abs_of_nonneg (Nat.cast_nonneg (d i))
      rw [abs_mul, habs_di]
      have hmu : |((ArithmeticFunction.moebius (d i) : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d i)
      calc |((ArithmeticFunction.moebius (d i) : ℤ) : ℝ)| * (d i : ℝ)
          ≤ 1 * (d i : ℝ) := mul_le_mul_of_nonneg_right hmu (Nat.cast_nonneg _)
        _ = (d i : ℝ) := one_mul _
    -- Reindex `{r ∈ maynardSupportSet k R W | ∀ i, d_i ∣ r_i}` via `r ↦ fun i => r_i / d_i` into `piFinset S_1`
    have hsum_r_le :
        (∏ i : Fin k, (d i : ℝ)) *
          |(∑ r ∈ maynardSupportSet k R W,
            if ∀ i : Fin k, d i ∣ r i then
              maynardDiscreteSimplexY k L R W x g r / (∏ i : Fin k, (Nat.totient (r i) : ℝ))
            else 0)| ≤
        (∑ j : Fin L, g j) ^ k * B_log ^ (2 * k) := by
      have hsum_nn_term : ∀ r ∈ maynardSupportSet k R W,
          0 ≤ (if ∀ i : Fin k, d i ∣ r i then
            maynardDiscreteSimplexY k L R W x g r / (∏ i : Fin k, (Nat.totient (r i) : ℝ))
          else 0) := by
        intro r _
        split_ifs
        · exact div_nonneg (maynardDiscreteSimplexY_properties (W := W) hR hx hg_nn r).1
            (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
        · exact le_rfl
      rw [abs_of_nonneg (Finset.sum_nonneg hsum_nn_term), ← Finset.sum_filter]
      let D_dvd := (maynardSupportSet k R W).filter (fun r => ∀ i : Fin k, d i ∣ r i)
      have hpt_r : ∀ r ∈ D_dvd,
          (∏ i : Fin k, (d i : ℝ)) *
            (maynardDiscreteSimplexY k L R W x g r / (∏ i : Fin k, (Nat.totient (r i) : ℝ))) ≤
          (∑ j : Fin L, g j) ^ k *
            (∏ i : Fin k, ((d i : ℝ) / (Nat.totient (d i) : ℝ))) *
            (∏ i : Fin k, (1 / (Nat.totient (r i / d i) : ℝ))) := by
        intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hr_mem, hdvd⟩
        rcases maynardSupportSet_coords hr_mem with ⟨hr_bds, _, hr_sf, _, _⟩
        have htot_split : ∀ i : Fin k,
            (Nat.totient (r i) : ℝ) =
              (Nat.totient (d i) : ℝ) * (Nat.totient (r i / d i) : ℝ) := by
          intro i
          have hmul : d i * (r i / d i) = r i := Nat.mul_div_cancel' (hdvd i)
          have hcop_i : Nat.Coprime (d i) (r i / d i) :=
            (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hr_sf i)).1
          conv_lhs => rw [← hmul]
          rw [Nat.totient_mul hcop_i, Nat.cast_mul]
        have hprod_tot :
            (∏ i : Fin k, (Nat.totient (r i) : ℝ)) =
              (∏ i : Fin k, (Nat.totient (d i) : ℝ)) *
                (∏ i : Fin k, (Nat.totient (r i / d i) : ℝ)) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => htot_split i
        have hy_le := (maynardDiscreteSimplexY_properties (W := W) hR hx hg_nn r).2.1
        have hquot_id :
            (∏ i : Fin k, (d i : ℝ)) *
              ((∑ j : Fin L, g j) ^ k / (∏ i : Fin k, (Nat.totient (r i) : ℝ))) =
            (∑ j : Fin L, g j) ^ k *
              (∏ i : Fin k, ((d i : ℝ) / (Nat.totient (d i) : ℝ))) *
              (∏ i : Fin k, (1 / (Nat.totient (r i / d i) : ℝ))) := by
          rw [hprod_tot, Finset.prod_div_distrib]
          have hinv :
              (∏ i : Fin k, (1 / (Nat.totient (r i / d i) : ℝ))) =
                1 / (∏ i : Fin k, (Nat.totient (r i / d i) : ℝ)) := by
            rw [Finset.prod_div_distrib, Finset.prod_const_one]
          rw [hinv]
          ring
        calc (∏ i : Fin k, (d i : ℝ)) *
              (maynardDiscreteSimplexY k L R W x g r / (∏ i : Fin k, (Nat.totient (r i) : ℝ)))
            ≤ (∏ i : Fin k, (d i : ℝ)) *
                ((∑ j : Fin L, g j) ^ k / (∏ i : Fin k, (Nat.totient (r i) : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hy_le (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
                (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
          _ = _ := hquot_id
      -- Inject `D_dvd` into `Fintype.piFinset (fun _ : Fin k => S₁)` via `φ r i = r i / d i`
      let φ_div : (Fin k → ℕ) → (Fin k → ℕ) := fun r i => r i / d i
      have hmaps : ∀ r ∈ D_dvd, φ_div r ∈ Fintype.piFinset (fun _ : Fin k => S₁) := by
        intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hr_mem, hdvd⟩
        rcases maynardSupportSet_coords hr_mem with ⟨hr_bds, _, hr_sf, _, _⟩
        refine Fintype.mem_piFinset.mpr fun i => ?_
        dsimp [φ_div, S₁]
        rw [Nat.floor_natCast]
        have hq_pos : 1 ≤ r i / d i :=
          Nat.div_pos (Nat.le_of_dvd (hr_bds i).1 (hdvd i)) (hd_bds i).1
        have hq_le : r i / d i ≤ R := le_trans (Nat.div_le_self _ _) (hr_bds i).2
        have hq_sf : Squarefree (r i / d i) :=
          (hr_sf i).squarefree_of_dvd (Nat.div_dvd_of_dvd (hdvd i))
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, hq_sf, Nat.coprime_one_right _⟩
      have hinj_φ : ∀ r₁ ∈ D_dvd, ∀ r₂ ∈ D_dvd, φ_div r₁ = φ_div r₂ → r₁ = r₂ := by
        intro r₁ hr₁ r₂ hr₂ hφ
        have hd1 := (Finset.mem_filter.mp hr₁).2
        have hd2 := (Finset.mem_filter.mp hr₂).2
        funext i
        have hi := congrFun hφ i
        dsimp [φ_div] at hi
        rw [← Nat.mul_div_cancel' (hd1 i), ← Nat.mul_div_cancel' (hd2 i), hi]
      have hsum_quot_le :
          (∑ r ∈ D_dvd, (∏ i : Fin k, (1 / (Nat.totient (r i / d i) : ℝ)))) ≤ B_log ^ k := by
        have hfib :
            (∑ r ∈ D_dvd, (∏ i : Fin k, (1 / (Nat.totient (r i / d i) : ℝ)))) ≤
              ∑ e ∈ Fintype.piFinset (fun _ : Fin k => S₁),
                (∏ i : Fin k, (1 / (Nat.totient (e i) : ℝ))) := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_le_sum fun e _ => ?_
          have hcongr_f :
              (∑ r ∈ D_dvd.filter (fun r => φ_div r = e),
                (∏ i : Fin k, (1 / (Nat.totient (r i / d i) : ℝ)))) =
              ((D_dvd.filter (fun r => φ_div r = e)).card : ℝ) *
                (∏ i : Fin k, (1 / (Nat.totient (e i) : ℝ))) := by
            have hpt_f : ∀ r ∈ D_dvd.filter (fun r => φ_div r = e),
                (∏ i : Fin k, (1 / (Nat.totient (r i / d i) : ℝ))) =
                  ∏ i : Fin k, (1 / (Nat.totient (e i) : ℝ)) := by
              intro r hr_f
              have heq : φ_div r = e := (Finset.mem_filter.mp hr_f).2
              refine Finset.prod_congr rfl fun i _ => ?_
              have hi : r i / d i = e i := congrFun heq i
              rw [hi]
            rw [Finset.sum_congr rfl hpt_f, Finset.sum_const, nsmul_eq_mul]
          rw [hcongr_f]
          have hcard_le1 : (D_dvd.filter (fun r => φ_div r = e)).card ≤ 1 :=
            Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ =>
              hinj_φ r₁ (Finset.mem_filter.mp hr₁).1 r₂ (Finset.mem_filter.mp hr₂).1
                ((Finset.mem_filter.mp hr₁).2.trans (Finset.mem_filter.mp hr₂).2.symm)
          calc ((D_dvd.filter (fun r => φ_div r = e)).card : ℝ) *
                  (∏ i : Fin k, (1 / (Nat.totient (e i) : ℝ)))
              ≤ 1 * (∏ i : Fin k, (1 / (Nat.totient (e i) : ℝ))) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le1)
                  (Finset.prod_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
            _ = ∏ i : Fin k, (1 / (Nat.totient (e i) : ℝ)) := one_mul _
        calc (∑ r ∈ D_dvd, (∏ i : Fin k, (1 / (Nat.totient (r i / d i) : ℝ))))
            ≤ ∑ e ∈ Fintype.piFinset (fun _ : Fin k => S₁),
                (∏ i : Fin k, (1 / (Nat.totient (e i) : ℝ))) := hfib
          _ = ∏ _i : Fin k, (∑ u ∈ S₁, (1 / (Nat.totient u : ℝ))) :=
              (Finset.prod_univ_sum (fun _ : Fin k => S₁)
                (fun (_ : Fin k) (u : ℕ) => (1 / (Nat.totient u : ℝ)))).symm
          _ = (sqfreeCoprimeTotientSum 1 (R : ℝ)) ^ k := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hS1_sum_eq]
          _ ≤ B_log ^ k :=
              pow_le_pow_left₀
                (by rw [← hS1_sum_eq]; exact Finset.sum_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
                hS1_le k
      calc (∏ i : Fin k, (d i : ℝ)) *
              (∑ r ∈ D_dvd,
                maynardDiscreteSimplexY k L R W x g r / (∏ i : Fin k, (Nat.totient (r i) : ℝ)))
          = ∑ r ∈ D_dvd,
              (∏ i : Fin k, (d i : ℝ)) *
                (maynardDiscreteSimplexY k L R W x g r / (∏ i : Fin k, (Nat.totient (r i) : ℝ))) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ r ∈ D_dvd,
              ((∑ j : Fin L, g j) ^ k *
                (∏ i : Fin k, ((d i : ℝ) / (Nat.totient (d i) : ℝ))) *
                (∏ i : Fin k, (1 / (Nat.totient (r i / d i) : ℝ)))) :=
            Finset.sum_le_sum hpt_r
        _ = (∑ j : Fin L, g j) ^ k *
              (∏ i : Fin k, ((d i : ℝ) / (Nat.totient (d i) : ℝ))) *
              (∑ r ∈ D_dvd, (∏ i : Fin k, (1 / (Nat.totient (r i / d i) : ℝ)))) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (∑ j : Fin L, g j) ^ k * B_log ^ k * B_log ^ k := by
            have h1 :
                (∑ j : Fin L, g j) ^ k * (∏ i : Fin k, ((d i : ℝ) / (Nat.totient (d i) : ℝ))) ≤
                  (∑ j : Fin L, g j) ^ k * B_log ^ k :=
              mul_le_mul_of_nonneg_left hd_tot_le hg_pow_nn
            exact mul_le_mul h1 hsum_quot_le
              (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
                one_div_nonneg.mpr (Nat.cast_nonneg _))
              (mul_nonneg hg_pow_nn (pow_nonneg (le_of_lt hBlog_pos) k))
        _ = (∑ j : Fin L, g j) ^ k * B_log ^ (2 * k) := by
            rw [mul_assoc, ← pow_add, two_mul]
    rw [abs_mul]
    calc |∏ i : Fin k, (((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) * (d i : ℝ))| *
            |(∑ r ∈ maynardSupportSet k R W,
              if ∀ i : Fin k, d i ∣ r i then
                maynardDiscreteSimplexY k L R W x g r / (∏ i : Fin k, (Nat.totient (r i) : ℝ))
              else 0)|
        ≤ (∏ i : Fin k, (d i : ℝ)) *
            |(∑ r ∈ maynardSupportSet k R W,
              if ∀ i : Fin k, d i ∣ r i then
                maynardDiscreteSimplexY k L R W x g r / (∏ i : Fin k, (Nat.totient (r i) : ℝ))
              else 0)| :=
          mul_le_mul_of_nonneg_right habs_pref (abs_nonneg _)
      _ ≤ (∑ j : Fin L, g j) ^ k * B_log ^ (2 * k) := hsum_r_le
  · rw [if_neg hd, abs_zero]
    exact mul_nonneg hg_pow_nn (pow_nonneg (le_of_lt hBlog_pos) (2 * k))

/-- 1D squarefree interval Möbius sum `∑_{d ∈ r.divisors, a ∣ d} μ(d) = if r = a then μ(a) else 0`. -/
lemma sum_moebius_interval_dvd {a r : ℕ} (ha : 1 ≤ a) (hr : 1 ≤ r)
    (hsf : Squarefree r) (hdvd : a ∣ r) :
    (∑ d ∈ r.divisors.filter (fun d => a ∣ d),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
    if r = a then ((ArithmeticFunction.moebius a : ℤ) : ℝ) else 0 := by
  let c := r / a
  have hac : a * c = r := Nat.mul_div_cancel' hdvd
  have hc_pos : 1 ≤ c := Nat.div_pos (Nat.le_of_dvd hr hdvd) ha
  have hcop : Nat.Coprime a c := (Nat.squarefree_mul_iff.mp (hac.symm ▸ hsf)).1
  have hbij :
      (∑ d ∈ r.divisors.filter (fun d => a ∣ d),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
      ((ArithmeticFunction.moebius a : ℤ) : ℝ) *
        (∑ e ∈ c.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ)) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun e _ => a * e) ?_ ?_ ?_ ?_
    · intro e he
      dsimp only
      refine Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩, dvd_mul_right a e⟩
      rw [← hac]
      exact mul_dvd_mul_left a (Nat.dvd_of_mem_divisors he)
    · intro e₁ _ e₂ _ h
      dsimp only at h
      exact Nat.eq_of_mul_eq_mul_left ha h
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_div, had⟩
      let e := d / a
      have hae : a * e = d := Nat.mul_div_cancel' had
      have he_dvd_c : e ∣ c := by
        rcases Nat.dvd_of_mem_divisors hd_div with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left ha
        calc a * c = r := hac
          _ = d * m := hm
          _ = (a * e) * m := by rw [hae]
          _ = a * (e * m) := by ring
      exact ⟨e, Nat.mem_divisors.mpr ⟨he_dvd_c, by omega⟩, hae⟩
    · intro e he
      dsimp only
      have hcop_e : Nat.Coprime a e := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors he)
      have hmu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_e
      exact_mod_cast hmu.symm
  rw [hbij, sum_divisors_moebius_eq_ite hc_pos]
  by_cases hca : r = a
  · have hc1 : c = 1 := Nat.eq_of_mul_eq_mul_left ha (by rw [hac, hca, mul_one])
    rw [if_pos hc1, if_pos hca, mul_one]
  · have hc_ne1 : c ≠ 1 := fun h1 => hca (by rw [← hac, h1, mul_one])
    rw [if_neg hc_ne1, if_neg hca, mul_zero]

/-- **Exact Multidimensional Möbius Inversion of `maynardSimplexLambda`**:
For **every** positive tuple `A : Fin k → ℕ` (`∀ i, 1 ≤ A_i`),
`∑_{d ∈ maynardSupportSet k R W, ∀ i, A_i ∣ d_i} λ_d / (∏_i d_i) = (∏_i μ(A_i) / φ(A_i)) · y_A`. -/
theorem maynardSimplexLambda_moebius_inversion {k L R W : ℕ}
    (x : Fin (L + 1) → ℝ) (g : Fin L → ℝ)
    {A : Fin k → ℕ} (hA_pos : ∀ i : Fin k, 1 ≤ A i) :
    (∑ d ∈ (maynardSupportSet k R W).filter (fun d => ∀ i : Fin k, A i ∣ d i),
      maynardSimplexLambda k L R W x g d / (∏ i : Fin k, (d i : ℝ))) =
    (∏ i : Fin k, (((ArithmeticFunction.moebius (A i) : ℤ) : ℝ) / (Nat.totient (A i) : ℝ))) *
      maynardDiscreteSimplexY k L R W x g A := by
  by_cases hA_mem : A ∈ maynardSupportSet k R W
  · -- Expand `λ_d / (∏_i d_i)` on `d ∈ maynardSupportSet k R W`
    have hpt : ∀ d ∈ (maynardSupportSet k R W).filter (fun d => ∀ i : Fin k, A i ∣ d i),
        maynardSimplexLambda k L R W x g d / (∏ i : Fin k, (d i : ℝ)) =
          ∑ r ∈ maynardSupportSet k R W,
            if (∀ i : Fin k, d i ∣ r i) then
              (∏ i : Fin k, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ)) *
                (maynardDiscreteSimplexY k L R W x g r / (∏ i : Fin k, (Nat.totient (r i) : ℝ)))
            else 0 := by
      intro d hd
      have hd_mem : d ∈ maynardSupportSet k R W := (Finset.mem_filter.mp hd).1
      rcases maynardSupportSet_coords hd_mem with ⟨hd_bds, _, _, _, _⟩
      have hprod_ne : (∏ i : Fin k, (d i : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (by have := (hd_bds i).1; omega)
      unfold maynardSimplexLambda
      rw [if_pos hd_mem, Finset.prod_mul_distrib,
        mul_comm (∏ i : Fin k, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ)),
        mul_assoc, mul_div_cancel_left₀ _ hprod_ne, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hdr : ∀ i : Fin k, d i ∣ r i
      · rw [if_pos hdr, if_pos hdr]
      · rw [if_neg hdr, if_neg hdr, mul_zero]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    -- Collapse the `r`-sum to the single point `r = A`!
    rw [Finset.sum_eq_single A]
    · -- At `r = A`, only `d = A` satisfies `∀ i, A_i ∣ d_i ∧ d_i ∣ A_i`!
      have hA_filt : A ∈ (maynardSupportSet k R W).filter (fun d => ∀ i : Fin k, A i ∣ d i) :=
        Finset.mem_filter.mpr ⟨hA_mem, fun _ => dvd_rfl⟩
      rw [Finset.sum_eq_single A]
      · rw [if_pos (fun _ => dvd_rfl), Finset.prod_div_distrib]
        ring
      · intro d hd hd_ne
        have hAd : ∀ i : Fin k, A i ∣ d i := (Finset.mem_filter.mp hd).2
        have hnot_dA : ¬ (∀ i : Fin k, d i ∣ A i) := fun hdA =>
          hd_ne (funext fun i => Nat.dvd_antisymm (hdA i) (hAd i))
        rw [if_neg hnot_dA]
      · intro hnot
        exact absurd hA_filt hnot
    · intro r hr hr_ne
      rcases maynardSupportSet_coords hr with ⟨hr_bds, _, hr_sf, _, _⟩
      by_cases hAr : ∀ i : Fin k, A i ∣ r i
      · -- The set `{d ∈ 𝒟_k(R, W) | ∀ i, A_i ∣ d_i ∧ d_i ∣ r_i}` is the product box `∏_i {d_i ∣ r_i | A_i ∣ d_i}`
        let box := Fintype.piFinset
          (fun i : Fin k => (r i).divisors.filter (fun u => A i ∣ u))
        have hsum_box :
            (∑ d ∈ (maynardSupportSet k R W).filter (fun d => ∀ i : Fin k, A i ∣ d i),
              if (∀ i : Fin k, d i ∣ r i) then
                (∏ i : Fin k, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ)) *
                  (maynardDiscreteSimplexY k L R W x g r / (∏ i : Fin k, (Nat.totient (r i) : ℝ)))
              else 0) =
            (∑ d ∈ box, (∏ i : Fin k, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ))) *
              (maynardDiscreteSimplexY k L R W x g r / (∏ i : Fin k, (Nat.totient (r i) : ℝ))) := by
          rw [← Finset.sum_filter, Finset.filter_filter, ← Finset.sum_mul]
          congr 1
          congr 1
          ext d
          simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
          constructor
          · rintro ⟨_, hAd, hdr⟩
            exact fun i => ⟨⟨hdr i, Nat.ne_of_gt (hr_bds i).1⟩, hAd i⟩
          · intro hbox
            have hd_pos_dvd : ∀ i : Fin k, 1 ≤ d i ∧ d i ∣ r i := fun i =>
              ⟨Nat.pos_of_dvd_of_pos (hbox i).1.1 (hr_bds i).1, (hbox i).1.1⟩
            exact ⟨maynardSupportSet_of_dvd hr hd_pos_dvd,
              ⟨fun i => (hbox i).2, fun i => (hbox i).1.1⟩⟩
        have hpi_sum :
            (∑ d ∈ box, (∏ i : Fin k, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ))) =
              ∏ i : Fin k,
                (∑ u ∈ (r i).divisors.filter (fun u => A i ∣ u),
                  ((ArithmeticFunction.moebius u : ℤ) : ℝ)) :=
          (Finset.prod_univ_sum
            (fun i : Fin k => (r i).divisors.filter (fun u => A i ∣ u))
            (fun (_ : Fin k) (u : ℕ) => ((ArithmeticFunction.moebius u : ℤ) : ℝ))).symm
        rw [hsum_box, hpi_sum]
        obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : Fin k, r i₀ ≠ A i₀ := by
          by_contra hall
          push_neg at hall
          exact hr_ne (funext hall)
        have hzero_i₀ :
            (∑ u ∈ (r i₀).divisors.filter (fun u => A i₀ ∣ u),
              ((ArithmeticFunction.moebius u : ℤ) : ℝ)) = 0 := by
          rw [sum_moebius_interval_dvd (hA_pos i₀) (hr_bds i₀).1 (hr_sf i₀) (hAr i₀),
            if_neg hi₀_ne]
        have hprod0 :
            (∏ i : Fin k,
              (∑ u ∈ (r i).divisors.filter (fun u => A i ∣ u),
                ((ArithmeticFunction.moebius u : ℤ) : ℝ))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) hzero_i₀
        rw [hprod0, zero_mul]
      · refine Finset.sum_eq_zero fun d hd => ?_
        have hAd : ∀ i : Fin k, A i ∣ d i := (Finset.mem_filter.mp hd).2
        have hnot_dr : ¬ (∀ i : Fin k, d i ∣ r i) := fun hdr =>
          hAr (fun i => dvd_trans (hAd i) (hdr i))
        rw [if_neg hnot_dr]
    · intro hnot
      exact absurd hA_mem hnot
  · -- `A ∉ maynardSupportSet k R W`: both sides vanish identically!
    have hempty :
        (maynardSupportSet k R W).filter (fun d => ∀ i : Fin k, A i ∣ d i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd hAd
      exact hA_mem (maynardSupportSet_of_dvd hd (fun i => ⟨hA_pos i, hAd i⟩))
    rw [hempty, Finset.sum_empty]
    unfold maynardDiscreteSimplexY
    rw [if_neg hA_mem, mul_zero]

/-- Elementary polynomial inequality `x^7 ≤ (x - 1)^8` for every real `x ≥ 7`. -/
lemma pow_seven_le_sub_one_pow_eight {x : ℝ} (hx : 7 ≤ x) :
    x ^ 7 ≤ (x - 1) ^ 8 := by
  let t : ℝ := x - 7
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hx_eq : x = t + 7 := by dsimp [t]; ring
  rw [hx_eq]
  have hpoly :
      ((t + 7) - 1) ^ 8 - (t + 7) ^ 7 =
        t ^ 8 + 47 * t ^ 7 + 959 * t ^ 6 + 11067 * t ^ 5 + 78715 * t ^ 4 +
          351421 * t ^ 3 + 953421 * t ^ 2 + 1415945 * t + 856073 := by
    ring
  have hpos :
      0 ≤ t ^ 8 + 47 * t ^ 7 + 959 * t ^ 6 + 11067 * t ^ 5 + 78715 * t ^ 4 +
        351421 * t ^ 3 + 953421 * t ^ 2 + 1415945 * t + 856073 := by
    positivity
  linarith

/-- **Universal `W`-Pre-Sieved Totient Tail Bound (`≤ 2 / √w`)**:
For every pre-sieve threshold `w ≥ 7`, `R ≥ 1`, and `W = ∏_{p ∈ (Icc 2 w).filter Prime} p`:
1. `(∑_{2 ≤ s ≤ R, Squarefree s, Coprime s W} 1 / φ(s)^2) ≤ ∑_{2 ≤ s ≤ R, Squarefree s, Coprime s W} s^2 / φ(s)^4`;
2. `(∑_{2 ≤ s ≤ R, Squarefree s, Coprime s W} s^2 / φ(s)^4) ≤ 2 / √w`. -/
theorem sum_sqfree_coprime_sieve_tail_le {w R : ℕ} (hw : 7 ≤ w) :
    let W := ∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p
    let S_tail := (Finset.Icc 2 R).filter (fun s => Squarefree s ∧ Nat.Coprime s W)
    (∑ s ∈ S_tail, (1 / (Nat.totient s : ℝ) ^ 2)) ≤
      (∑ s ∈ S_tail, ((s : ℝ) ^ 2 / (Nat.totient s : ℝ) ^ 4)) ∧
    (∑ s ∈ S_tail, ((s : ℝ) ^ 2 / (Nat.totient s : ℝ) ^ 4)) ≤
      2 / Real.sqrt (w : ℝ) := by
  let P_w := (Finset.Icc 2 w).filter Nat.Prime
  let W := ∏ p ∈ P_w, p
  let S_tail := (Finset.Icc 2 R).filter (fun s => Squarefree s ∧ Nat.Coprime s W)
  have h1 :
      (∑ s ∈ S_tail, (1 / (Nat.totient s : ℝ) ^ 2)) ≤
        ∑ s ∈ S_tail, ((s : ℝ) ^ 2 / (Nat.totient s : ℝ) ^ 4) := by
    refine Finset.sum_le_sum fun s hs => ?_
    have hs_pos : 1 ≤ s := le_trans (by omega : 1 ≤ 2) (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
    have htot_le : (Nat.totient s : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.totient_le s
    have htot_pos : (0 : ℝ) < (Nat.totient s : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hs_pos)
    have hsq_le : (Nat.totient s : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt htot_pos) htot_le 2
    calc 1 / (Nat.totient s : ℝ) ^ 2
        = (Nat.totient s : ℝ) ^ 2 / (Nat.totient s : ℝ) ^ 4 := by
            have hne : (Nat.totient s : ℝ) ≠ 0 := ne_of_gt htot_pos
            field_simp
      _ ≤ (s : ℝ) ^ 2 / (Nat.totient s : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right hsq_le (by positivity)
  -- Every `s ∈ S_tail` has all prime factors `> w ≥ 7`, hence `s > w` and `s^7 ≤ φ(s)^8`!
  have hs_gt_and_pow : ∀ s ∈ S_tail, w < s ∧ (s : ℝ) ^ 7 ≤ (Nat.totient s : ℝ) ^ 8 := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hs_icc, hsf_s, hcp_s⟩
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs_icc).1
    have hpf_gt : ∀ p ∈ s.primeFactors, w < p := by
      intro p hp
      rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hps, _⟩
      by_contra hle_w
      push_neg at hle_w
      have hp_mem : p ∈ P_w :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, hle_w⟩, hp_pr⟩
      have hpW : p ∣ W := Finset.dvd_prod_of_mem (fun q => q) hp_mem
      have hpg : p ∣ Nat.gcd s W := Nat.dvd_gcd hps hpW
      rw [hcp_s.gcd_eq_one] at hpg
      exact hp_pr.ne_one (Nat.eq_one_of_dvd_one hpg)
    have hmin_mem : s.minFac ∈ s.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd s, by omega⟩
    have hw_lt_s : w < s :=
      lt_of_lt_of_le (hpf_gt s.minFac hmin_mem) (Nat.minFac_le (by omega))
    -- Prove `(s : ℝ)^7 ≤ (φ(s) : ℝ)^8` by squarefree prime-factor product
    have hs_prod : ∏ p ∈ s.primeFactors, p = s := Nat.prod_primeFactors_of_squarefree hsf_s
    have htot_prod : Nat.totient s = ∏ p ∈ s.primeFactors, (p - 1) := by
      rw [Nat.totient_eq_div_primeFactors_mul s, hs_prod, Nat.div_self (by omega), one_mul]
    have hpow7 : (s : ℝ) ^ 7 = ∏ p ∈ s.primeFactors, ((p : ℝ) ^ 7) := by
      conv_lhs => rw [← hs_prod]
      rw [Nat.cast_prod, ← Finset.prod_pow]
    have hpow8 : (Nat.totient s : ℝ) ^ 8 = ∏ p ∈ s.primeFactors, (((p : ℝ) - 1) ^ 8) := by
      rw [htot_prod, Nat.cast_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (Nat.mem_primeFactors.mp hp).1.one_le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [hpow7, hpow8]
    refine ⟨hw_lt_s, Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_⟩
    have hp7 : (7 : ℝ) ≤ (p : ℝ) := by
      have hwp := hpf_gt p hp
      exact_mod_cast (by omega : 7 ≤ p)
    exact pow_seven_le_sub_one_pow_eight hp7
  -- Pointwise bound `s^2 / φ(s)^4 ≤ 2 * (1 / √(s - 1) - 1 / √s)` and telescope over `Ioc w R`
  have h2 :
      (∑ s ∈ S_tail, ((s : ℝ) ^ 2 / (Nat.totient s : ℝ) ^ 4)) ≤ 2 / Real.sqrt (w : ℝ) := by
    rcases lt_or_ge R (w + 1) with hR_small | hR_ge
    · have hempty : S_tail = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro s hs hcond
        have hsR : s ≤ R := (Finset.mem_Icc.mp hs).2
        have hws : w < s := (hs_gt_and_pow s (Finset.mem_filter.mpr ⟨hs, hcond⟩)).1
        omega
      rw [hempty, Finset.sum_empty]
      positivity
    · have hsub_ioc : S_tail ⊆ Finset.Ioc w R := fun s hs =>
        Finset.mem_Ioc.mpr ⟨(hs_gt_and_pow s hs).1,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2⟩
      have hpt_tele : ∀ s ∈ S_tail,
          (s : ℝ) ^ 2 / (Nat.totient s : ℝ) ^ 4 ≤
            2 / Real.sqrt ((s : ℝ) - 1) - 2 / Real.sqrt (s : ℝ) := by
        intro s hs
        rcases hs_gt_and_pow s hs with ⟨hws, hpow78⟩
        have hs8 : (8 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 8 ≤ s)
        have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
        have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
        have htot_pos : (0 : ℝ) < (Nat.totient s : ℝ) :=
          Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
        -- First show `(s^2 / φ(s)^4)^2 ≤ (1 / (s * √s))^2`
        have hsq_le :
            ((s : ℝ) ^ 2 / (Nat.totient s : ℝ) ^ 4) ^ 2 ≤
              (1 / ((s : ℝ) * Real.sqrt (s : ℝ))) ^ 2 := by
          have hlhs : ((s : ℝ) ^ 2 / (Nat.totient s : ℝ) ^ 4) ^ 2 =
              (s : ℝ) ^ 4 / (Nat.totient s : ℝ) ^ 8 := by ring
          have hrhs : (1 / ((s : ℝ) * Real.sqrt (s : ℝ))) ^ 2 = 1 / (s : ℝ) ^ 3 := by
            rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hs_pos)]
            ring
          rw [hlhs, hrhs, div_le_div_iff₀ (pow_pos htot_pos 8) (pow_pos hs_pos 3)]
          have hs7 : (s : ℝ) ^ 4 * (s : ℝ) ^ 3 = (s : ℝ) ^ 7 := by ring
          linarith
        have hstep1 :
            (s : ℝ) ^ 2 / (Nat.totient s : ℝ) ^ 4 ≤ 1 / ((s : ℝ) * Real.sqrt (s : ℝ)) := by
          have ha_nn : 0 ≤ (s : ℝ) ^ 2 / (Nat.totient s : ℝ) ^ 4 := by positivity
          have hb_nn : 0 ≤ 1 / ((s : ℝ) * Real.sqrt (s : ℝ)) := by positivity
          nlinarith [sq_nonneg ((s : ℝ) ^ 2 / (Nat.totient s : ℝ) ^ 4 -
            1 / ((s : ℝ) * Real.sqrt (s : ℝ)))]
        -- Second show `1 / (s * √s) ≤ 2 / √(s - 1) - 2 / √s`
        have hstep2 :
            1 / ((s : ℝ) * Real.sqrt (s : ℝ)) ≤
              2 / Real.sqrt ((s : ℝ) - 1) - 2 / Real.sqrt (s : ℝ) := by
          let u := Real.sqrt ((s : ℝ) - 1)
          let v := Real.sqrt (s : ℝ)
          have hu_pos : 0 < u := Real.sqrt_pos.mpr hs1_pos
          have hv_pos : 0 < v := Real.sqrt_pos.mpr hs_pos
          have hu_le_v : u ≤ v := Real.sqrt_le_sqrt (by linarith)
          have hv2_sub_u2 : v ^ 2 - u ^ 2 = 1 := by
            dsimp [u, v]
            rw [Real.sq_sqrt (le_of_lt hs_pos), Real.sq_sqrt (le_of_lt hs1_pos)]
            ring
          have hvu_diff : v - u = 1 / (v + u) := by
            have hsum_ne : v + u ≠ 0 := by linarith
            apply (eq_div_iff hsum_ne).mpr
            nlinarith [hv2_sub_u2]
          have hdiff_eq :
              2 / u - 2 / v = 2 / (u * v * (v + u)) := by
            have hu_ne : u ≠ 0 := ne_of_gt hu_pos
            have hv_ne : v ≠ 0 := ne_of_gt hv_pos
            have hsum_ne : v + u ≠ 0 := by linarith
            calc 2 / u - 2 / v = 2 * (v - u) / (u * v) := by field_simp
              _ = 2 * (1 / (v + u)) / (u * v) := by rw [hvu_diff]
              _ = 2 / (u * v * (v + u)) := by field_simp
          have hden_le : u * v * (v + u) ≤ 2 * ((s : ℝ) * v) := by
            have hv2 : v * v = (s : ℝ) := Real.mul_self_sqrt (le_of_lt hs_pos)
            have huv_le : u * v ≤ v * v := mul_le_mul_of_nonneg_right hu_le_v (le_of_lt hv_pos)
            have hsum_le : v + u ≤ 2 * v := by linarith
            calc u * v * (v + u) ≤ (v * v) * (2 * v) :=
                  mul_le_mul huv_le hsum_le (by positivity) (by positivity)
              _ = 2 * ((s : ℝ) * v) := by rw [hv2]; ring
          change 1 / ((s : ℝ) * v) ≤ 2 / u - 2 / v
          rw [hdiff_eq]
          calc 1 / ((s : ℝ) * v) = 2 / (2 * ((s : ℝ) * v)) := by field_simp
            _ ≤ 2 / (u * v * (v + u)) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
        exact le_trans hstep1 hstep2
      have htele_ioc :
          (∑ s ∈ Finset.Ioc w R,
            (2 / Real.sqrt ((s : ℝ) - 1) - 2 / Real.sqrt (s : ℝ))) ≤
          2 / Real.sqrt (w : ℝ) := by
        have hbij :
            (∑ s ∈ Finset.Ioc w R,
              (2 / Real.sqrt ((s : ℝ) - 1) - 2 / Real.sqrt (s : ℝ))) =
            ∑ j ∈ Finset.range (R - w),
              (2 / Real.sqrt ((w + j : ℕ) : ℝ) - 2 / Real.sqrt ((w + (j + 1) : ℕ) : ℝ)) := by
          symm
          refine Finset.sum_bij (fun j _ => w + 1 + j) ?_ ?_ ?_ ?_
          · intro j hj
            dsimp only
            have := Finset.mem_range.mp hj
            exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
          · intro j₁ _ j₂ _ h
            dsimp only at h
            omega
          · intro s hs
            rcases Finset.mem_Ioc.mp hs with ⟨h1, h2⟩
            exact ⟨s - (w + 1), Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
          · intro j _
            dsimp only
            have hc1 : ((w + 1 + j : ℕ) : ℝ) - 1 = ((w + j : ℕ) : ℝ) := by push_cast; ring
            have hc2 : w + (j + 1) = w + 1 + j := by omega
            rw [hc1, hc2]
        rw [hbij, Finset.sum_range_sub' (fun j : ℕ => 2 / Real.sqrt ((w + j : ℕ) : ℝ)) (R - w)]
        have hend_nn : (0 : ℝ) ≤ 2 / Real.sqrt ((w + (R - w) : ℕ) : ℝ) := by positivity
        simp only [Nat.add_zero]
        linarith
      calc (∑ s ∈ S_tail, ((s : ℝ) ^ 2 / (Nat.totient s : ℝ) ^ 4))
          ≤ ∑ s ∈ S_tail, (2 / Real.sqrt ((s : ℝ) - 1) - 2 / Real.sqrt (s : ℝ)) :=
            Finset.sum_le_sum hpt_tele
        _ ≤ ∑ s ∈ Finset.Ioc w R, (2 / Real.sqrt ((s : ℝ) - 1) - 2 / Real.sqrt (s : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_ioc fun s hs _ => by
              have hws : (w : ℝ) < (s : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hs).1
              have hw7 : (7 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
              have hle : Real.sqrt ((s : ℝ) - 1) ≤ Real.sqrt (s : ℝ) :=
                Real.sqrt_le_sqrt (by linarith)
              have hpos1 : 0 < Real.sqrt ((s : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
              have hdiv : 2 / Real.sqrt (s : ℝ) ≤ 2 / Real.sqrt ((s : ℝ) - 1) :=
                div_le_div_of_nonneg_left (by norm_num) hpos1 hle
              linarith
        _ ≤ 2 / Real.sqrt (w : ℝ) := htele_ioc
  exact ⟨h1, h2⟩

/-- Elementary upper Bernoulli inequality `(1 + t)^N - 1 ≤ 2 N t` whenever `0 ≤ t` and `N t ≤ 1 / 2`. -/
lemma one_add_pow_sub_one_le_two_mul (N : ℕ) {t : ℝ} (ht_nn : 0 ≤ t)
    (hNt : (N : ℝ) * t ≤ 1 / 2) :
    (1 + t) ^ N - 1 ≤ 2 * (N : ℝ) * t := by
  induction N with
  | zero =>
    simp
  | succ m ih =>
    push_cast at hNt ⊢
    have hm_le : (m : ℝ) * t ≤ 1 / 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have ht_le : t ≤ 1 / 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hih := ih hm_le
    have hstep : (1 + t) ^ (m + 1) - 1 = (1 + t) * ((1 + t) ^ m - 1) + t := by
      rw [pow_succ']
      ring
    rw [hstep]
    nlinarith [mul_le_mul_of_nonneg_left hih (by linarith : 0 ≤ 1 + t)]

/-!
### Exact Bilinear `S₁` Denominator Diagonalization & Unconditional Simplex Asymptotic
-/

/-- Uniform progression-count approximation on `Finset.Icc X (2 * X)`:
for every modulus `Q ≥ 1`, residue `r < Q`, and `X : ℕ`,
`|#{m ∈ Icc X (2 * X) | m % Q = r} - X / Q| ≤ 2`. -/
lemma card_Icc_mod_approx {Q r : ℕ} (hQ : 1 ≤ Q) (hr : r < Q) (X : ℕ) :
    |(((Finset.Icc X (2 * X)).filter (fun m => m % Q = r)).card : ℝ) -
      (X : ℝ) / (Q : ℝ)| ≤ 2 := by
  -- Single-period uniqueness: `# {m ∈ Ico Y (Y + Q) | m % Q = r} = 1`
  have hsingle : ∀ Y : ℕ, ((Finset.Ico Y (Y + Q)).filter (fun m => m % Q = r)).card = 1 := by
    intro Y
    let δ := (r + Q - Y % Q) % Q
    have hδ_lt : δ < Q := Nat.mod_lt _ hQ
    have hm_mod : (Y + δ) % Q = r := by
      have hYm_lt : Y % Q < Q := Nat.mod_lt Y hQ
      calc (Y + δ) % Q
          = (Y % Q + ((r + Q - Y % Q) % Q) % Q) % Q := Nat.add_mod Y δ Q
        _ = (Y % Q + (r + Q - Y % Q) % Q) % Q := by rw [Nat.mod_mod]
        _ = (Y % Q + (r + Q - Y % Q)) % Q := by rw [Nat.add_mod_mod]
        _ = (r + Q) % Q := by
            have hsum : Y % Q + (r + Q - Y % Q) = r + Q := by omega
            rw [hsum]
        _ = r % Q := Nat.add_mod_right r Q
        _ = r := Nat.mod_eq_of_lt hr
    have hset : (Finset.Ico Y (Y + Q)).filter (fun m => m % Q = r) = {Y + δ} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hmod⟩
        rcases le_or_gt m (Y + δ) with hle | hgt
        · have hdvd : Q ∣ ((Y + δ) - m) := by
            refine (Nat.modEq_iff_dvd' hle).mp ?_
            change m % Q = (Y + δ) % Q
            rw [hmod, hm_mod]
          rcases Nat.eq_zero_or_pos ((Y + δ) - m) with h0 | hpos
          · omega
          · have := Nat.le_of_dvd hpos hdvd
            omega
        · have hdvd : Q ∣ (m - (Y + δ)) := by
            refine (Nat.modEq_iff_dvd' (le_of_lt hgt)).mp ?_
            change (Y + δ) % Q = m % Q
            rw [hmod, hm_mod]
          have := Nat.le_of_dvd (by omega) hdvd
          omega
      · rintro rfl
        exact ⟨⟨by omega, by omega⟩, hm_mod⟩
    rw [hset, Finset.card_singleton]
  -- Multi-period exact count `# {m ∈ Ico Y (Y + q * Q) | m % Q = r} = q`
  have hmul_per : ∀ Y q : ℕ,
      ((Finset.Ico Y (Y + q * Q)).filter (fun m => m % Q = r)).card = q := by
    intro Y q
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : Y + (q + 1) * Q = (Y + q * Q) + Q := by ring
      rw [hsplit]
      have hunion :
          Finset.Ico Y ((Y + q * Q) + Q) =
            Finset.Ico Y (Y + q * Q) ∪ Finset.Ico (Y + q * Q) ((Y + q * Q) + Q) :=
        (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
      have hdisj :
          Disjoint
            ((Finset.Ico Y (Y + q * Q)).filter (fun m => m % Q = r))
            ((Finset.Ico (Y + q * Q) ((Y + q * Q) + Q)).filter (fun m => m % Q = r)) := by
        refine Finset.disjoint_filter_filter ?_
        rw [Finset.disjoint_left]
        intro m h1 h2
        have a1 := Finset.mem_Ico.mp h1
        have a2 := Finset.mem_Ico.mp h2
        omega
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih, hsingle]
  let N := X + 1
  have hicc_eq : Finset.Icc X (2 * X) = Finset.Ico X (X + N) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ico, N]
    omega
  rw [hicc_eq]
  let q := N / Q
  let rem := N % Q
  have hN_eq : N = q * Q + rem := by
    have h := Nat.div_add_mod N Q
    dsimp [q, rem]
    linarith
  have hrem_le : rem ≤ Q := le_of_lt (Nat.mod_lt N hQ)
  have hunion :
      Finset.Ico X (X + (q * Q + rem)) =
        Finset.Ico X (X + q * Q) ∪ Finset.Ico (X + q * Q) (X + q * Q + rem) := by
    rw [← add_assoc X (q * Q) rem]
    exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  have hdisj :
      Disjoint
        ((Finset.Ico X (X + q * Q)).filter (fun m => m % Q = r))
        ((Finset.Ico (X + q * Q) (X + q * Q + rem)).filter (fun m => m % Q = r)) := by
    refine Finset.disjoint_filter_filter ?_
    rw [Finset.disjoint_left]
    intro m h1 h2
    have a1 := Finset.mem_Ico.mp h1
    have a2 := Finset.mem_Ico.mp h2
    omega
  have hcard_eq :
      ((Finset.Ico X (X + N)).filter (fun m => m % Q = r)).card =
        q + ((Finset.Ico (X + q * Q) (X + q * Q + rem)).filter (fun m => m % Q = r)).card := by
    conv_lhs => rw [hN_eq]
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj, hmul_per X q]
  have htail_le1 :
      ((Finset.Ico (X + q * Q) (X + q * Q + rem)).filter (fun m => m % Q = r)).card ≤ 1 := by
    rw [← hsingle (X + q * Q)]
    refine Finset.card_le_card fun m hm => ?_
    rcases Finset.mem_filter.mp hm with ⟨hm_ico, hmod⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm_ico).1,
        lt_of_lt_of_le (Finset.mem_Ico.mp hm_ico).2 (by omega)⟩, hmod⟩
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hN_cast : (X : ℝ) + 1 = (q : ℝ) * (Q : ℝ) + (rem : ℝ) := by
    have h1 : ((X + 1 : ℕ) : ℝ) = ((q * Q + rem : ℕ) : ℝ) := congrArg Nat.cast hN_eq
    push_cast at h1
    exact h1
  have hrem_div : 0 ≤ (rem : ℝ) / (Q : ℝ) ∧ (rem : ℝ) / (Q : ℝ) ≤ 1 :=
    ⟨by positivity, (div_le_one hQ_pos).mpr (by exact_mod_cast hrem_le)⟩
  have h1Q : 0 ≤ 1 / (Q : ℝ) ∧ 1 / (Q : ℝ) ≤ 1 :=
    ⟨by positivity, (div_le_one hQ_pos).mpr hQ_ge1⟩
  have hXQ_eq : (X : ℝ) / (Q : ℝ) = (q : ℝ) + (rem : ℝ) / (Q : ℝ) - 1 / (Q : ℝ) := by
    have hQ_ne : (Q : ℝ) ≠ 0 := ne_of_gt hQ_pos
    have : (X : ℝ) = (q : ℝ) * (Q : ℝ) + (rem : ℝ) - 1 := by linarith
    rw [this]
    field_simp
  let ct : ℝ :=
    (((Finset.Ico (X + q * Q) (X + q * Q + rem)).filter (fun m => m % Q = r)).card : ℝ)
  have hct : 0 ≤ ct ∧ ct ≤ 1 :=
    ⟨Nat.cast_nonneg _, by simpa [ct] using (Nat.cast_le (α := ℝ)).mpr htail_le1⟩
  rw [hcard_eq, Nat.cast_add, hXQ_eq]
  change |((q : ℝ) + ct) - ((q : ℝ) + (rem : ℝ) / (Q : ℝ) - 1 / (Q : ℝ))| ≤ 2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

open scoped Classical in
/-- Main-term bilinear `S₁` quadratic form
`𝒬₁(λ) = ∑_{d₁, d₂ ∈ 𝒟_k(R, W), pairwise coprime lcm(d_{1,i}, d_{2,i})} λ_{d₁} λ_{d₂} / ∏_i lcm(d_{1,i}, d_{2,i})`. -/
def maynardS1QuadraticForm (k R W : ℕ) (lam : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d₁ ∈ maynardSupportSet k R W, ∑ d₂ ∈ maynardSupportSet k R W,
    if ∀ i j : Fin k, i ≠ j →
        Nat.Coprime (Nat.lcm (d₁ i) (d₂ i)) (Nat.lcm (d₁ j) (d₂ j)) then
      lam d₁ * lam d₂ / (∏ i : Fin k, (Nat.lcm (d₁ i) (d₂ i) : ℝ))
    else 0

/-- **Unconditional `W`-Tricked `S₁` Progression Approximation**:
Along any `W`-tricked admissible progression `n = W * m + b₀` (`w ≥ max_i h_i`) and any divisor
profile `lam` supported on `maynardSupportSet k R W`,
`|(∑_{m ∈ Icc X (2 * X)} maynardTupleWeight k R h lam (W * m + b₀)) - X · maynardS1QuadraticForm k R W lam| ≤ 2 · (∑_{d ∈ maynardSupportSet k R W} |lam d|)^2`. -/
theorem maynard_s1_interval_approx {k w b₀ R X : ℕ} {h : Fin k → ℕ}
    (hinj : Function.Injective h) (hdiam : ∀ i : Fin k, h i ≤ w)
    (havoid : ∀ m : ℕ, ∀ p ∈ (Finset.Icc 2 w).filter Nat.Prime, ∀ i : Fin k,
      ¬ (p ∣ ((∏ p' ∈ (Finset.Icc 2 w).filter Nat.Prime, p') * m + b₀ + h i)))
    {lam : (Fin k → ℕ) → ℝ}
    (hsupp : ∀ d : Fin k → ℕ,
      d ∉ maynardSupportSet k R (∏ p' ∈ (Finset.Icc 2 w).filter Nat.Prime, p') → lam d = 0) :
    let W := ∏ p' ∈ (Finset.Icc 2 w).filter Nat.Prime, p'
    |(∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀)) -
      (X : ℝ) * maynardS1QuadraticForm k R W lam| ≤
    2 * (∑ d ∈ maynardSupportSet k R W, |lam d|) ^ 2 := by
  classical
  dsimp only
  let W := ∏ p' ∈ (Finset.Icc 2 w).filter Nat.Prime, p'
  let D := maynardSupportSet k R W
  -- Restrict `maynardTupleAmplitude` to `D` and expand `maynardTupleWeight = A(n)^2`
  have hamp : ∀ n : ℕ,
      maynardTupleAmplitude k R h lam n =
        ∑ d ∈ D, if (∀ i : Fin k, d i ∣ (n + h i)) then lam d else 0 := by
    intro n
    unfold maynardTupleAmplitude
    have hsub : D ⊆ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 R) := by
      intro d hd
      exact (Finset.mem_filter.mp hd).1
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hprod_le : (∏ i : Fin k, d i) ≤ R := (maynardSupportSet_coords hd).2.1
      by_cases hdvd : ∀ i : Fin k, d i ∣ (n + h i)
      · rw [if_pos ⟨hprod_le, hdvd⟩, if_pos hdvd]
      · rw [if_neg (fun h' => hdvd h'.2), if_neg hdvd]
    · intro d _ hd_not
      rw [hsupp d hd_not, ite_self]
  have hwt_sum :
      (∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀)) =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D,
          lam d₁ * lam d₂ *
            (((Finset.Icc X (2 * X)).filter
              (fun m => ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (W * m + b₀ + h i))).card : ℝ) := by
    have hpt : ∀ m ∈ Finset.Icc X (2 * X),
        maynardTupleWeight k R h lam (W * m + b₀) =
          ∑ d₁ ∈ D, ∑ d₂ ∈ D,
            if ∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (W * m + b₀ + h i) then
              lam d₁ * lam d₂
            else 0 := by
      intro m _
      unfold maynardTupleWeight
      rw [hamp (W * m + b₀), sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      have hdvd_iff :
          ((∀ i : Fin k, d₁ i ∣ (W * m + b₀ + h i)) ∧
           (∀ i : Fin k, d₂ i ∣ (W * m + b₀ + h i))) ↔
          (∀ i : Fin k, Nat.lcm (d₁ i) (d₂ i) ∣ (W * m + b₀ + h i)) := by
        constructor
        · rintro ⟨h1, h2⟩ i
          exact Nat.lcm_dvd (h1 i) (h2 i)
        · intro hlcm
          exact ⟨fun i => dvd_trans (Nat.dvd_lcm_left _ _) (hlcm i),
            fun i => dvd_trans (Nat.dvd_lcm_right _ _) (hlcm i)⟩
      by_cases h1 : ∀ i : Fin k, d₁ i ∣ (W * m + b₀ + h i)
      · by_cases h2 : ∀ i : Fin k, d₂ i ∣ (W * m + b₀ + h i)
        · rw [if_pos h1, if_pos h2, if_pos (hdvd_iff.mp ⟨h1, h2⟩)]
        · rw [if_pos h1, if_neg h2, mul_zero, if_neg (fun hl => h2 (hdvd_iff.mpr hl).2)]
      · rw [if_neg h1, zero_mul, if_neg (fun hl => h1 (hdvd_iff.mpr hl).1)]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Compare each `(d₁, d₂)` term against `(X : ℝ) * maynardS1QuadraticForm`
  rw [hwt_sum]
  unfold maynardS1QuadraticForm
  change |(∑ d₁ ∈ D, ∑ d₂ ∈ D, _) - (X : ℝ) * (∑ d₁ ∈ D, ∑ d₂ ∈ D, _)| ≤ _
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  have hsq_abs :
      2 * (∑ d ∈ D, |lam d|) ^ 2 =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, 2 * (|lam d₁| * |lam d₂|) := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum]
  rw [hsq_abs]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d₁ hd₁ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d₂ hd₂ => ?_)
  rcases maynardSupportSet_coords hd₁ with ⟨hb1, _, _, hcW1, _⟩
  rcases maynardSupportSet_coords hd₂ with ⟨hb2, _, _, hcW2, _⟩
  let q : Fin k → ℕ := fun i => Nat.lcm (d₁ i) (d₂ i)
  have hq_pos : ∀ i : Fin k, 1 ≤ q i := fun i =>
    Nat.lcm_pos (hb1 i).1 (hb2 i).1
  have hq_cpW : ∀ i : Fin k, Nat.Coprime (q i) W := fun i =>
    (hcW1 i).mul_left (hcW2 i) |>.coprime_dvd_left (Nat.lcm_dvd_mul (d₁ i) (d₂ i))
  rcases wTrick_divisor_system_crt_collapse hinj hdiam havoid q hq_pos with ⟨hcrt_nec, hcrt_suf⟩
  by_cases hpair : ∀ i j : Fin k, i ≠ j → Nat.Coprime (q i) (q j)
  · rw [if_pos hpair]
    obtain ⟨m₀, hm₀_lt, hm₀_iff⟩ := hcrt_suf ⟨hq_cpW, hpair⟩
    let Q := ∏ i : Fin k, q i
    have hQ_pos : 1 ≤ Q := Nat.succ_le_of_lt (Finset.prod_pos fun i _ => hq_pos i)
    have hfilt_eq :
        (Finset.Icc X (2 * X)).filter (fun m => ∀ i : Fin k, q i ∣ (W * m + b₀ + h i)) =
          (Finset.Icc X (2 * X)).filter (fun m => m % Q = m₀) :=
      Finset.filter_congr fun m _ => hm₀_iff m
    rw [hfilt_eq]
    have hQ_cast : (Q : ℝ) = ∏ i : Fin k, (Nat.lcm (d₁ i) (d₂ i) : ℝ) := by
      dsimp [Q, q]
      rw [Nat.cast_prod]
    rw [← hQ_cast]
    have hrew :
        lam d₁ * lam d₂ * (((Finset.Icc X (2 * X)).filter (fun m => m % Q = m₀)).card : ℝ) -
          (X : ℝ) * (lam d₁ * lam d₂ / (Q : ℝ)) =
        (lam d₁ * lam d₂) *
          ((((Finset.Icc X (2 * X)).filter (fun m => m % Q = m₀)).card : ℝ) -
            (X : ℝ) / (Q : ℝ)) := by
      ring
    rw [hrew, abs_mul, abs_mul]
    have herr := card_Icc_mod_approx hQ_pos hm₀_lt X
    have habs_nn : 0 ≤ |lam d₁| * |lam d₂| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  · rw [if_neg hpair, mul_zero, sub_zero]
    have hempty :
        (Finset.Icc X (2 * X)).filter (fun m => ∀ i : Fin k, q i ∣ (W * m + b₀ + h i)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m _ hm
      exact hpair (hcrt_nec ⟨m, hm⟩).2
    change |lam d₁ * lam d₂ *
      (((Finset.Icc X (2 * X)).filter (fun m => ∀ i : Fin k, q i ∣ (W * m + b₀ + h i))).card : ℝ)| ≤ _
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero, abs_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Divisibility, totient, and Möbius factorization across pairwise-coprime finite products. -/
lemma pairwise_coprime_prod_properties {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (f i) (f j)) :
    (∀ m : ℕ, (∏ i ∈ S, f i) ∣ m ↔ (∀ i ∈ S, f i ∣ m)) ∧
    Nat.totient (∏ i ∈ S, f i) = (∏ i ∈ S, Nat.totient (f i)) ∧
    ArithmeticFunction.moebius (∏ i ∈ S, f i) = (∏ i ∈ S, ArithmeticFunction.moebius (f i)) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun m => by simp, by simp, by simp⟩
  | @insert i₀ S' hi₀_not ih =>
    have hpair' : ∀ i ∈ S', ∀ j ∈ S', i ≠ j → Nat.Coprime (f i) (f j) :=
      fun i hi j hj hij => hpair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    rcases ih hpair' with ⟨hdvd_ih, htot_ih, hmu_ih⟩
    have hcop_i₀ : Nat.Coprime (f i₀) (∏ j ∈ S', f j) :=
      Nat.Coprime.prod_right fun j hj =>
        hpair i₀ (Finset.mem_insert_self i₀ S') j (Finset.mem_insert_of_mem hj)
          (fun h => hi₀_not (h ▸ hj))
    refine ⟨fun m => ?_, ?_, ?_⟩
    · rw [Finset.prod_insert hi₀_not]
      constructor
      · intro hmul i hi
        rcases Finset.mem_insert.mp hi with rfl | hiS'
        · exact dvd_trans (dvd_mul_right _ _) hmul
        · exact (hdvd_ih m).mp (dvd_trans (dvd_mul_left _ _) hmul) i hiS'
      · intro hall
        exact hcop_i₀.mul_dvd_of_dvd_of_dvd
          (hall i₀ (Finset.mem_insert_self i₀ S'))
          ((hdvd_ih m).mpr fun j hj => hall j (Finset.mem_insert_of_mem hj))
    · rw [Finset.prod_insert hi₀_not, Finset.prod_insert hi₀_not,
        Nat.totient_mul hcop_i₀, htot_ih]
    · rw [Finset.prod_insert hi₀_not, Finset.prod_insert hi₀_not,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_i₀, hmu_ih]

/-- For `d₁, d₂ ∈ maynardSupportSet k R W`, pairwise coprimality of `lcm(d₁ i, d₂ i)` holds iff
every off-diagonal cross-pair `(d₁ i, d₂ j)` (`i ≠ j`) is coprime. -/
lemma lcm_pairwise_coprime_iff_offDiag {k R W : ℕ} {d₁ d₂ : Fin k → ℕ}
    (hd₁ : d₁ ∈ maynardSupportSet k R W) (hd₂ : d₂ ∈ maynardSupportSet k R W) :
    (∀ i j : Fin k, i ≠ j →
      Nat.Coprime (Nat.lcm (d₁ i) (d₂ i)) (Nat.lcm (d₁ j) (d₂ j))) ↔
    (∀ p : Fin k × Fin k, p.1 ≠ p.2 → Nat.Coprime (d₁ p.1) (d₂ p.2)) := by
  rcases maynardSupportSet_coords hd₁ with ⟨_, _, _, _, hpair1⟩
  rcases maynardSupportSet_coords hd₂ with ⟨_, _, _, _, hpair2⟩
  constructor
  · intro hlcm p hp
    exact ((hlcm p.1 p.2 hp).coprime_dvd_left (Nat.dvd_lcm_left _ _)).coprime_dvd_right
      (Nat.dvd_lcm_right _ _)
  · intro hoff i j hij
    have hc12 : Nat.Coprime (d₁ i) (d₂ j) := hoff (i, j) hij
    have hc21 : Nat.Coprime (d₂ i) (d₁ j) := (hoff (j, i) hij.symm).symm
    have hmul : Nat.Coprime (d₁ i * d₂ i) (d₁ j * d₂ j) :=
      Nat.Coprime.mul_left
        (Nat.Coprime.mul_right (hpair1 i j hij) hc12)
        (Nat.Coprime.mul_right hc21 (hpair2 i j hij))
    exact (hmul.coprime_dvd_left (Nat.lcm_dvd_mul _ _)).coprime_dvd_right (Nat.lcm_dvd_mul _ _)

/-- Computable `Finset` of `W`-coprime squarefree integers in `[1, R]`. -/
def sqfreeCoprimeFinset (R W : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R).filter (fun u => Squarefree u ∧ Nat.Coprime u W)

lemma sum_sqfreeCoprimeFinset_eq_totientSum (R W : ℕ) :
    (∑ u ∈ sqfreeCoprimeFinset R W, (1 / (Nat.totient u : ℝ))) =
      sqfreeCoprimeTotientSum W (R : ℝ) := by
  unfold sqfreeCoprimeFinset sqfreeCoprimeTotientSum
  rw [Nat.floor_natCast]

/-- Ambient `(u, s)` product space for `S₁` diagonalization (`s (i, i) = 1` on the diagonal). -/
def s1AmbientSet (k R W : ℕ) : Finset ((Fin k → ℕ) × (Fin k × Fin k → ℕ)) :=
  Fintype.piFinset (fun _ : Fin k => sqfreeCoprimeFinset R W) ×ˢ
    Fintype.piFinset (fun p : Fin k × Fin k =>
      if p.1 = p.2 then ({1} : Finset ℕ) else sqfreeCoprimeFinset R W)

/-- Pairwise-coprime `(u, s)` configuration space for `S₁` diagonalization. -/
def s1ConfigSet (k R W : ℕ) : Finset ((Fin k → ℕ) × (Fin k × Fin k → ℕ)) :=
  (s1AmbientSet k R W).filter (fun c =>
    (∀ i j : Fin k, i ≠ j → Nat.Coprime (c.1 i) (c.1 j)) ∧
    (∀ (i : Fin k) (p : Fin k × Fin k), Nat.Coprime (c.1 i) (c.2 p)) ∧
    (∀ p₁ p₂ : Fin k × Fin k, p₁ ≠ p₂ → Nat.Coprime (c.2 p₁) (c.2 p₂)))

/-- Left divisor tuple `A₁(u, s)_i = u_i · ∏_j s_{i, j}`. -/
def s1LeftTuple {k : ℕ} (c : (Fin k → ℕ) × (Fin k × Fin k → ℕ)) (i : Fin k) : ℕ :=
  c.1 i * ∏ j : Fin k, c.2 (i, j)

/-- Right divisor tuple `A₂(u, s)_j = u_j · ∏_i s_{i, j}`. -/
def s1RightTuple {k : ℕ} (c : (Fin k → ℕ) × (Fin k × Fin k → ℕ)) (j : Fin k) : ℕ :=
  c.1 j * ∏ i : Fin k, c.2 (i, j)

/-- **Exact Closed-Form Multidimensional Diagonalization of `maynardS1QuadraticForm`**:
For every `k, L, R, W : ℕ`, `x : Fin (L + 1) → ℝ`, and `g : Fin L → ℝ`,
`maynardS1QuadraticForm k R W (maynardSimplexLambda k L R W x g)` equals
`∑_{c ∈ s1ConfigSet k R W} (∏_{p : Fin k × Fin k} μ(c.2 p) / φ(c.2 p)^2) · (y_{A₁(c)} y_{A₂(c)} / ∏_i φ(c.1 i))`. -/
theorem maynardS1QuadraticForm_diagonalization (k L R W : ℕ)
    (x : Fin (L + 1) → ℝ) (g : Fin L → ℝ) :
    maynardS1QuadraticForm k R W (maynardSimplexLambda k L R W x g) =
      ∑ c ∈ s1ConfigSet k R W,
        (∏ p : Fin k × Fin k,
          (((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2)) *
        (maynardDiscreteSimplexY k L R W x g (s1LeftTuple c) *
          maynardDiscreteSimplexY k L R W x g (s1RightTuple c) /
          (∏ i : Fin k, (Nat.totient (c.1 i) : ℝ))) := by
  classical
  let D := maynardSupportSet k R W
  let lam := maynardSimplexLambda k L R W x g
  -- Step 1: Expand each `(d₁, d₂) ∈ D × D` term into a sum over `c ∈ s1ConfigSet k R W`
  have hterm_exp : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
      (if ∀ i j : Fin k, i ≠ j →
          Nat.Coprime (Nat.lcm (d₁ i) (d₂ i)) (Nat.lcm (d₁ j) (d₂ j)) then
        lam d₁ * lam d₂ / (∏ i : Fin k, (Nat.lcm (d₁ i) (d₂ i) : ℝ))
      else 0) =
      ∑ c ∈ s1ConfigSet k R W,
        if (∀ i : Fin k, s1LeftTuple c i ∣ d₁ i) ∧ (∀ j : Fin k, s1RightTuple c j ∣ d₂ j) then
          (∏ i : Fin k, (Nat.totient (c.1 i) : ℝ)) *
            (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)) *
            (lam d₁ / (∏ i : Fin k, (d₁ i : ℝ))) *
            (lam d₂ / (∏ j : Fin k, (d₂ j : ℝ)))
        else 0 := by
    intro d₁ hd₁ d₂ hd₂
    rcases maynardSupportSet_coords hd₁ with ⟨hb1, _, hsf1, hcpW1, hpair1⟩
    rcases maynardSupportSet_coords hd₂ with ⟨hb2, _, hsf2, hcpW2, hpair2⟩
    -- Rewrite `1 / ∏ lcm(d₁ i, d₂ i)` via `gcd * lcm = d₁ * d₂` and `gcd = ∑_{u ∣ gcd} φ(u)`
    have hlcm_inv :
        1 / (∏ i : Fin k, (Nat.lcm (d₁ i) (d₂ i) : ℝ)) =
          (1 / ((∏ i : Fin k, (d₁ i : ℝ)) * (∏ j : Fin k, (d₂ j : ℝ)))) *
            (∑ u ∈ Fintype.piFinset (fun i : Fin k => (Nat.gcd (d₁ i) (d₂ i)).divisors),
              (∏ i : Fin k, (Nat.totient (u i) : ℝ))) := by
      have hgcd_prod :
          (∏ i : Fin k, (Nat.gcd (d₁ i) (d₂ i) : ℝ)) *
            (∏ i : Fin k, (Nat.lcm (d₁ i) (d₂ i) : ℝ)) =
          (∏ i : Fin k, (d₁ i : ℝ)) * (∏ j : Fin k, (d₂ j : ℝ)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        exact_mod_cast Nat.gcd_mul_lcm (d₁ i) (d₂ i)
      have htot_sum :
          (∏ i : Fin k, (Nat.gcd (d₁ i) (d₂ i) : ℝ)) =
            ∑ u ∈ Fintype.piFinset (fun i : Fin k => (Nat.gcd (d₁ i) (d₂ i)).divisors),
              (∏ i : Fin k, (Nat.totient (u i) : ℝ)) := by
        have hpt_i : ∀ i : Fin k,
            (Nat.gcd (d₁ i) (d₂ i) : ℝ) =
              ∑ u ∈ (Nat.gcd (d₁ i) (d₂ i)).divisors, (Nat.totient u : ℝ) := fun i => by
          rw [← Nat.cast_sum, Nat.sum_totient]
        simp_rw [hpt_i]
        exact Finset.prod_univ_sum
          (fun i : Fin k => (Nat.gcd (d₁ i) (d₂ i)).divisors)
          (fun (_ : Fin k) (u : ℕ) => (Nat.totient u : ℝ))
      have hd1_ne : (∏ i : Fin k, (d₁ i : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (by have := (hb1 i).1; omega)
      have hd2_ne : (∏ j : Fin k, (d₂ j : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (by have := (hb2 j).1; omega)
      have hlcm_ne : (∏ i : Fin k, (Nat.lcm (d₁ i) (d₂ i) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ =>
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lcm_pos (hb1 i).1 (hb2 i).1))
      have hgcd_ne : (∏ i : Fin k, (Nat.gcd (d₁ i) (d₂ i) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ =>
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (hb1 i).1))
      rw [← htot_sum, ← hgcd_prod]
      field_simp
    -- Rewrite cross-coprimality indicator via `∏_{p : Fin k × Fin k} ∑_{s_p} μ(s_p)`
    let pairBox := Fintype.piFinset (fun p : Fin k × Fin k =>
      if p.1 = p.2 then ({1} : Finset ℕ) else (Nat.gcd (d₁ p.1) (d₂ p.2)).divisors)
    have hcop_ind :
        (if ∀ i j : Fin k, i ≠ j →
            Nat.Coprime (Nat.lcm (d₁ i) (d₂ i)) (Nat.lcm (d₁ j) (d₂ j)) then (1 : ℝ) else 0) =
        ∑ s ∈ pairBox, (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)) := by
      have hiff := lcm_pairwise_coprime_iff_offDiag hd₁ hd₂
      have hlhs :
          (if ∀ i j : Fin k, i ≠ j →
              Nat.Coprime (Nat.lcm (d₁ i) (d₂ i)) (Nat.lcm (d₁ j) (d₂ j)) then (1 : ℝ) else 0) =
          ∏ p : Fin k × Fin k,
            (if p.1 = p.2 then (1 : ℝ)
             else if Nat.Coprime (d₁ p.1) (d₂ p.2) then 1 else 0) := by
        by_cases hall : ∀ p : Fin k × Fin k, p.1 ≠ p.2 → Nat.Coprime (d₁ p.1) (d₂ p.2)
        · rw [if_pos (hiff.mpr hall)]
          symm
          refine Finset.prod_eq_one fun p _ => ?_
          by_cases hp : p.1 = p.2
          · rw [if_pos hp]
          · rw [if_neg hp, if_pos (hall p hp)]
        · rw [if_neg (fun h => hall (hiff.mp h))]
          push_neg at hall
          obtain ⟨p₀, hp₀_ne, hp₀_nc⟩ := hall
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
          rw [if_neg hp₀_ne, if_neg hp₀_nc]
      rw [hlhs]
      have hpt_p : ∀ p : Fin k × Fin k,
          (if p.1 = p.2 then (1 : ℝ)
           else if Nat.Coprime (d₁ p.1) (d₂ p.2) then 1 else 0) =
          ∑ u ∈ (if p.1 = p.2 then ({1} : Finset ℕ) else (Nat.gcd (d₁ p.1) (d₂ p.2)).divisors),
            ((ArithmeticFunction.moebius u : ℤ) : ℝ) := by
        intro p
        by_cases hp : p.1 = p.2
        · rw [if_pos hp, if_pos hp, Finset.sum_singleton]
          simp
        · rw [if_neg hp, if_neg hp]
          have hgcd_pos : 1 ≤ Nat.gcd (d₁ p.1) (d₂ p.2) :=
            Nat.gcd_pos_of_pos_left _ (hb1 p.1).1
          rw [sum_divisors_moebius_eq_ite hgcd_pos]
      simp_rw [hpt_p]
      exact Finset.prod_univ_sum
        (fun p : Fin k × Fin k =>
          if p.1 = p.2 then ({1} : Finset ℕ) else (Nat.gcd (d₁ p.1) (d₂ p.2)).divisors)
        (fun (_ : Fin k × Fin k) (u : ℕ) => ((ArithmeticFunction.moebius u : ℤ) : ℝ))
    -- Identify the exact Cartesian product `uBox ×ˢ pairBox` with the filtered `s1ConfigSet k R W`
    let uBox := Fintype.piFinset (fun i : Fin k => (Nat.gcd (d₁ i) (d₂ i)).divisors)
    have hset_eq :
        uBox ×ˢ pairBox =
          (s1ConfigSet k R W).filter (fun c =>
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
          by_cases hp : p.1 = p.2
          · rw [if_pos hp, Finset.mem_singleton] at hsp
            rw [hsp]; exact one_dvd _
          · rw [if_neg hp] at hsp
            exact dvd_trans (Nat.dvd_of_mem_divisors hsp) (Nat.gcd_dvd_left _ _)
        have hs_d2 : ∀ p : Fin k × Fin k, c.2 p ∣ d₂ p.2 := fun p => by
          have hsp := hs p
          by_cases hp : p.1 = p.2
          · rw [if_pos hp, Finset.mem_singleton] at hsp
            rw [hsp]; exact one_dvd _
          · rw [if_neg hp] at hsp
            exact dvd_trans (Nat.dvd_of_mem_divisors hsp) (Nat.gcd_dvd_right _ _)
        have hc_amb : c ∈ s1AmbientSet k R W := by
          refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,
            Fintype.mem_piFinset.mpr fun p => ?_⟩
          · unfold sqfreeCoprimeFinset
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (hu i),
                le_trans (Nat.le_of_dvd (hb1 i).1 (hu_d1 i)) (hb1 i).2⟩,
               (hsf1 i).squarefree_of_dvd (hu_d1 i),
               (hcpW1 i).coprime_dvd_left (hu_d1 i)⟩
          · have hsp := hs p
            by_cases hp : p.1 = p.2
            · rw [if_pos hp] at hsp ⊢
              exact hsp
            · rw [if_neg hp] at hsp ⊢
              unfold sqfreeCoprimeFinset
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hsp,
                  le_trans (Nat.le_of_dvd (hb1 p.1).1 (hs_d1 p)) (hb1 p.1).2⟩,
                 (hsf1 p.1).squarefree_of_dvd (hs_d1 p),
                 (hcpW1 p.1).coprime_dvd_left (hs_d1 p)⟩
        have hcp_uu : ∀ i j : Fin k, i ≠ j → Nat.Coprime (c.1 i) (c.1 j) := fun i j hij =>
          ((hpair1 i j hij).coprime_dvd_left (hu_d1 i)).coprime_dvd_right (hu_d1 j)
        have hcp_us : ∀ (i : Fin k) (p : Fin k × Fin k), Nat.Coprime (c.1 i) (c.2 p) := by
          intro i p
          by_cases hp_diag : p.1 = p.2
          · have hsp1 : c.2 p = 1 := by
              have hsp := hs p
              rw [if_pos hp_diag, Finset.mem_singleton] at hsp
              exact hsp
            rw [hsp1]; exact Nat.coprime_one_right _
          · by_cases hip : i = p.1
            · rw [hip]
              exact ((hpair2 p.1 p.2 hp_diag).coprime_dvd_left (hu_d2 p.1)).coprime_dvd_right (hs_d2 p)
            · exact ((hpair1 i p.1 hip).coprime_dvd_left (hu_d1 i)).coprime_dvd_right (hs_d1 p)
        have hcp_ss : ∀ p₁ p₂ : Fin k × Fin k, p₁ ≠ p₂ → Nat.Coprime (c.2 p₁) (c.2 p₂) := by
          intro p₁ p₂ hne
          by_cases hd1_diag : p₁.1 = p₁.2
          · have h1 : c.2 p₁ = 1 := by
              have hsp := hs p₁
              rw [if_pos hd1_diag, Finset.mem_singleton] at hsp
              exact hsp
            rw [h1]; exact Nat.coprime_one_left _
          · by_cases hd2_diag : p₂.1 = p₂.2
            · have h2 : c.2 p₂ = 1 := by
                have hsp := hs p₂
                rw [if_pos hd2_diag, Finset.mem_singleton] at hsp
                exact hsp
              rw [h2]; exact Nat.coprime_one_right _
            · by_cases hfst : p₁.1 = p₂.1
              · have hsnd : p₁.2 ≠ p₂.2 := fun hs2 => hne (Prod.ext hfst hs2)
                exact ((hpair2 p₁.2 p₂.2 hsnd).coprime_dvd_left (hs_d2 p₁)).coprime_dvd_right
                  (hs_d2 p₂)
              · exact ((hpair1 p₁.1 p₂.1 hfst).coprime_dvd_left (hs_d1 p₁)).coprime_dvd_right
                  (hs_d1 p₂)
        have hleft_dvd : ∀ i : Fin k, s1LeftTuple c i ∣ d₁ i := by
          intro i
          unfold s1LeftTuple
          have hcop_row : Nat.Coprime (c.1 i) (∏ j : Fin k, c.2 (i, j)) :=
            Nat.Coprime.prod_right fun j _ => hcp_us i (i, j)
          refine hcop_row.mul_dvd_of_dvd_of_dvd (hu_d1 i) ?_
          refine ((pairwise_coprime_prod_properties Finset.univ (fun j => c.2 (i, j)) ?_).1
            (d₁ i)).mpr (fun j _ => hs_d1 (i, j))
          intro j₁ _ j₂ _ hj_ne
          exact hcp_ss (i, j₁) (i, j₂) (fun h => hj_ne (Prod.mk.inj h).2)
        have hright_dvd : ∀ j : Fin k, s1RightTuple c j ∣ d₂ j := by
          intro j
          unfold s1RightTuple
          have hcop_col : Nat.Coprime (c.1 j) (∏ i : Fin k, c.2 (i, j)) :=
            Nat.Coprime.prod_right fun i _ => hcp_us j (i, j)
          refine hcop_col.mul_dvd_of_dvd_of_dvd (hu_d2 j) ?_
          refine ((pairwise_coprime_prod_properties Finset.univ (fun i => c.2 (i, j)) ?_).1
            (d₂ j)).mpr (fun i _ => hs_d2 (i, j))
          intro i₁ _ i₂ _ hi_ne
          exact hcp_ss (i₁, j) (i₂, j) (fun h => hi_ne (Prod.mk.inj h).1)
        exact ⟨Finset.mem_filter.mpr ⟨hc_amb, hcp_uu, hcp_us, hcp_ss⟩, hleft_dvd, hright_dvd⟩
      · rintro ⟨hc_cfg, hleft_dvd, hright_dvd⟩
        rcases Finset.mem_filter.mp hc_cfg with ⟨hc_amb, _⟩
        rcases Finset.mem_product.mp hc_amb with ⟨_, hc_s_amb⟩
        refine ⟨fun i => ?_, fun p => ?_⟩
        · have hu1 : c.1 i ∣ d₁ i := dvd_trans (dvd_mul_right _ _) (hleft_dvd i)
          have hu2 : c.1 i ∣ d₂ i := dvd_trans (dvd_mul_right _ _) (hright_dvd i)
          exact Nat.mem_divisors.mpr
            ⟨Nat.dvd_gcd hu1 hu2, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (hb1 i).1)⟩
        · by_cases hp : p.1 = p.2
          · have hsp := Fintype.mem_piFinset.mp hc_s_amb p
            rw [if_pos hp] at hsp ⊢
            exact hsp
          · rw [if_neg hp]
            have hs1 : c.2 p ∣ d₁ p.1 :=
              dvd_trans
                (dvd_trans (Finset.dvd_prod_of_mem (fun j => c.2 (p.1, j)) (Finset.mem_univ p.2))
                  (dvd_mul_left _ (c.1 p.1)))
                (hleft_dvd p.1)
            have hs2 : c.2 p ∣ d₂ p.2 :=
              dvd_trans
                (dvd_trans (Finset.dvd_prod_of_mem (fun i => c.2 (i, p.2)) (Finset.mem_univ p.1))
                  (dvd_mul_left _ (c.1 p.2)))
                (hright_dvd p.2)
            exact Nat.mem_divisors.mpr
              ⟨Nat.dvd_gcd hs1 hs2, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (hb1 p.1).1)⟩
    have hrew_if :
        (if ∀ i j : Fin k, i ≠ j →
            Nat.Coprime (Nat.lcm (d₁ i) (d₂ i)) (Nat.lcm (d₁ j) (d₂ j)) then
          lam d₁ * lam d₂ / (∏ i : Fin k, (Nat.lcm (d₁ i) (d₂ i) : ℝ))
        else 0) =
        (if ∀ i j : Fin k, i ≠ j →
            Nat.Coprime (Nat.lcm (d₁ i) (d₂ i)) (Nat.lcm (d₁ j) (d₂ j)) then (1 : ℝ) else 0) *
          (lam d₁ * lam d₂ * (1 / (∏ i : Fin k, (Nat.lcm (d₁ i) (d₂ i) : ℝ)))) := by
      split_ifs <;> ring
    rw [hrew_if, hcop_ind, hlcm_inv]
    have hprod_sums :
        (∑ s ∈ pairBox, (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ))) *
          (lam d₁ * lam d₂ *
            ((1 / ((∏ i : Fin k, (d₁ i : ℝ)) * (∏ j : Fin k, (d₂ j : ℝ)))) *
              (∑ u ∈ uBox, (∏ i : Fin k, (Nat.totient (u i) : ℝ))))) =
        ∑ c ∈ uBox ×ˢ pairBox,
          ((∏ i : Fin k, (Nat.totient (c.1 i) : ℝ)) *
            (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)) *
            (lam d₁ / (∏ i : Fin k, (d₁ i : ℝ))) *
            (lam d₂ / (∏ j : Fin k, (d₂ j : ℝ)))) := by
      have hcomm_mul :
          (∑ s ∈ pairBox, (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ))) *
            (lam d₁ * lam d₂ *
              ((1 / ((∏ i : Fin k, (d₁ i : ℝ)) * (∏ j : Fin k, (d₂ j : ℝ)))) *
                (∑ u ∈ uBox, (∏ i : Fin k, (Nat.totient (u i) : ℝ))))) =
          ((∑ u ∈ uBox, (∏ i : Fin k, (Nat.totient (u i) : ℝ))) *
            (∑ s ∈ pairBox, (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (s p) : ℤ) : ℝ)))) *
            ((lam d₁ / (∏ i : Fin k, (d₁ i : ℝ))) * (lam d₂ / (∏ j : Fin k, (d₂ j : ℝ)))) := by
        ring
      rw [hcomm_mul, Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hprod_sums, hset_eq, Finset.sum_filter]
  -- Step 2: Swap `(d₁, d₂)` inside `c ∈ s1ConfigSet k R W` and apply `maynardSimplexLambda_moebius_inversion`
  unfold maynardS1QuadraticForm
  change (∑ d₁ ∈ D, ∑ d₂ ∈ D, _) = _
  rw [Finset.sum_congr rfl (fun d₁ hd₁ => Finset.sum_congr rfl (fun d₂ hd₂ => hterm_exp d₁ hd₁ d₂ hd₂))]
  have hswap1 :
      (∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ c ∈ s1ConfigSet k R W,
        if (∀ i : Fin k, s1LeftTuple c i ∣ d₁ i) ∧ (∀ j : Fin k, s1RightTuple c j ∣ d₂ j) then
          (∏ i : Fin k, (Nat.totient (c.1 i) : ℝ)) *
            (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)) *
            (lam d₁ / (∏ i : Fin k, (d₁ i : ℝ))) *
            (lam d₂ / (∏ j : Fin k, (d₂ j : ℝ)))
        else 0) =
      ∑ c ∈ s1ConfigSet k R W,
        ((∏ i : Fin k, (Nat.totient (c.1 i) : ℝ)) *
          (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ))) *
        (∑ d₁ ∈ D.filter (fun d₁ => ∀ i : Fin k, s1LeftTuple c i ∣ d₁ i),
          lam d₁ / (∏ i : Fin k, (d₁ i : ℝ))) *
        (∑ d₂ ∈ D.filter (fun d₂ => ∀ j : Fin k, s1RightTuple c j ∣ d₂ j),
          lam d₂ / (∏ j : Fin k, (d₂ j : ℝ))) := by
    have h1 : ∀ d₁ ∈ D,
        (∑ d₂ ∈ D, ∑ c ∈ s1ConfigSet k R W,
          if (∀ i : Fin k, s1LeftTuple c i ∣ d₁ i) ∧ (∀ j : Fin k, s1RightTuple c j ∣ d₂ j) then
            (∏ i : Fin k, (Nat.totient (c.1 i) : ℝ)) *
              (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)) *
              (lam d₁ / (∏ i : Fin k, (d₁ i : ℝ))) *
              (lam d₂ / (∏ j : Fin k, (d₂ j : ℝ)))
          else 0) =
        ∑ c ∈ s1ConfigSet k R W, ∑ d₂ ∈ D,
          if (∀ i : Fin k, s1LeftTuple c i ∣ d₁ i) ∧ (∀ j : Fin k, s1RightTuple c j ∣ d₂ j) then
            (∏ i : Fin k, (Nat.totient (c.1 i) : ℝ)) *
              (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)) *
              (lam d₁ / (∏ i : Fin k, (d₁ i : ℝ))) *
              (lam d₂ / (∏ j : Fin k, (d₂ j : ℝ)))
          else 0 := fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_filter, Finset.sum_filter, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    by_cases hL : ∀ i : Fin k, s1LeftTuple c i ∣ d₁ i
    · by_cases hR' : ∀ j : Fin k, s1RightTuple c j ∣ d₂ j
      · rw [if_pos ⟨hL, hR'⟩, if_pos hL, if_pos hR']
        ring
      · rw [if_neg (fun h => hR' h.2), if_pos hL, if_neg hR', mul_zero, mul_zero]
    · rw [if_neg (fun h => hL h.1), if_neg hL, zero_mul, mul_zero]
  rw [hswap1]
  refine Finset.sum_congr rfl fun c hc => ?_
  rcases Finset.mem_filter.mp hc with ⟨hc_amb, _hcp_uu, hcp_us, hcp_ss⟩
  rcases Finset.mem_product.mp hc_amb with ⟨hc_u, hc_s⟩
  have hu_prop : ∀ i : Fin k, 1 ≤ c.1 i ∧ Squarefree (c.1 i) := fun i => by
    have hi := Fintype.mem_piFinset.mp hc_u i
    unfold sqfreeCoprimeFinset at hi
    exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1, (Finset.mem_filter.mp hi).2.1⟩
  have hs_prop : ∀ p : Fin k × Fin k, 1 ≤ c.2 p ∧ Squarefree (c.2 p) := fun p => by
    have hp := Fintype.mem_piFinset.mp hc_s p
    by_cases hd : p.1 = p.2
    · rw [if_pos hd, Finset.mem_singleton] at hp
      rw [hp]
      exact ⟨le_rfl, squarefree_one⟩
    · rw [if_neg hd] at hp
      unfold sqfreeCoprimeFinset at hp
      exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2.1⟩
  have hA1_pos : ∀ i : Fin k, 1 ≤ s1LeftTuple c i := fun i =>
    Nat.mul_pos (hu_prop i).1 (Finset.prod_pos fun j _ => (hs_prop (i, j)).1)
  have hA2_pos : ∀ j : Fin k, 1 ≤ s1RightTuple c j := fun j =>
    Nat.mul_pos (hu_prop j).1 (Finset.prod_pos fun i _ => (hs_prop (i, j)).1)
  dsimp only [D, lam]
  rw [maynardSimplexLambda_moebius_inversion x g hA1_pos,
    maynardSimplexLambda_moebius_inversion x g hA2_pos]
  -- Factor `μ` and `φ` on `s1LeftTuple c` and `s1RightTuple c`
  have hA1_fac : ∀ i : Fin k,
      ((ArithmeticFunction.moebius (s1LeftTuple c i) : ℤ) : ℝ) /
          (Nat.totient (s1LeftTuple c i) : ℝ) =
        (((ArithmeticFunction.moebius (c.1 i) : ℤ) : ℝ) / (Nat.totient (c.1 i) : ℝ)) *
          (∏ j : Fin k,
            (((ArithmeticFunction.moebius (c.2 (i, j)) : ℤ) : ℝ) /
              (Nat.totient (c.2 (i, j)) : ℝ))) := by
    intro i
    unfold s1LeftTuple
    have hcop_row : Nat.Coprime (c.1 i) (∏ j : Fin k, c.2 (i, j)) :=
      Nat.Coprime.prod_right fun j _ => hcp_us i (i, j)
    rcases pairwise_coprime_prod_properties Finset.univ (fun j => c.2 (i, j))
      (fun j₁ _ j₂ _ hj => hcp_ss (i, j₁) (i, j₂) (fun h => hj (Prod.mk.inj h).2))
      with ⟨_, htot_row, hmu_row⟩
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_row,
      Nat.totient_mul hcop_row, hmu_row, htot_row]
    push_cast
    rw [Finset.prod_div_distrib]
    ring
  have hA2_fac : ∀ j : Fin k,
      ((ArithmeticFunction.moebius (s1RightTuple c j) : ℤ) : ℝ) /
          (Nat.totient (s1RightTuple c j) : ℝ) =
        (((ArithmeticFunction.moebius (c.1 j) : ℤ) : ℝ) / (Nat.totient (c.1 j) : ℝ)) *
          (∏ i : Fin k,
            (((ArithmeticFunction.moebius (c.2 (i, j)) : ℤ) : ℝ) /
              (Nat.totient (c.2 (i, j)) : ℝ))) := by
    intro j
    unfold s1RightTuple
    have hcop_col : Nat.Coprime (c.1 j) (∏ i : Fin k, c.2 (i, j)) :=
      Nat.Coprime.prod_right fun i _ => hcp_us j (i, j)
    rcases pairwise_coprime_prod_properties Finset.univ (fun i => c.2 (i, j))
      (fun i₁ _ i₂ _ hi => hcp_ss (i₁, j) (i₂, j) (fun h => hi (Prod.mk.inj h).1))
      with ⟨_, htot_col, hmu_col⟩
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_col,
      Nat.totient_mul hcop_col, hmu_col, htot_col]
    push_cast
    rw [Finset.prod_div_distrib]
    ring
  simp_rw [hA1_fac, hA2_fac, Finset.prod_mul_distrib]
  -- Collapse `∏ i, ∏ j, f (i, j)` and `∏ j, ∏ i, f (i, j)` to `∏ p : Fin k × Fin k, f p`
  have hprod_row :
      (∏ i : Fin k, ∏ j : Fin k,
        (((ArithmeticFunction.moebius (c.2 (i, j)) : ℤ) : ℝ) /
          (Nat.totient (c.2 (i, j)) : ℝ))) =
      ∏ p : Fin k × Fin k,
        (((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) / (Nat.totient (c.2 p) : ℝ)) :=
    (Fintype.prod_prod_type
      (fun p : Fin k × Fin k =>
        (((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) / (Nat.totient (c.2 p) : ℝ)))).symm
  have hprod_col :
      (∏ j : Fin k, ∏ i : Fin k,
        (((ArithmeticFunction.moebius (c.2 (i, j)) : ℤ) : ℝ) /
          (Nat.totient (c.2 (i, j)) : ℝ))) =
      ∏ p : Fin k × Fin k,
        (((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) / (Nat.totient (c.2 p) : ℝ)) := by
    rw [Finset.prod_comm]
    exact (Fintype.prod_prod_type
      (fun p : Fin k × Fin k =>
        (((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) / (Nat.totient (c.2 p) : ℝ)))).symm
  rw [hprod_row, hprod_col]
  -- Use `μ(u)^2 = 1` and `φ(u) > 0` on both products
  have hu_cancel :
      (∏ i : Fin k, (Nat.totient (c.1 i) : ℝ)) *
        (∏ i : Fin k, (((ArithmeticFunction.moebius (c.1 i) : ℤ) : ℝ) / (Nat.totient (c.1 i) : ℝ))) *
        (∏ i : Fin k, (((ArithmeticFunction.moebius (c.1 i) : ℤ) : ℝ) / (Nat.totient (c.1 i) : ℝ))) =
      1 / (∏ i : Fin k, (Nat.totient (c.1 i) : ℝ)) := by
    have hpt :
        (∏ i : Fin k, (Nat.totient (c.1 i) : ℝ)) *
          ((∏ i : Fin k, (((ArithmeticFunction.moebius (c.1 i) : ℤ) : ℝ) / (Nat.totient (c.1 i) : ℝ))) *
            (∏ i : Fin k, (((ArithmeticFunction.moebius (c.1 i) : ℤ) : ℝ) / (Nat.totient (c.1 i) : ℝ)))) =
        ∏ i : Fin k,
          ((Nat.totient (c.1 i) : ℝ) *
            ((((ArithmeticFunction.moebius (c.1 i) : ℤ) : ℝ) / (Nat.totient (c.1 i) : ℝ)) *
              (((ArithmeticFunction.moebius (c.1 i) : ℤ) : ℝ) / (Nat.totient (c.1 i) : ℝ)))) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have hmul_assoc :
        (∏ i : Fin k, (Nat.totient (c.1 i) : ℝ)) *
          (∏ i : Fin k, (((ArithmeticFunction.moebius (c.1 i) : ℤ) : ℝ) / (Nat.totient (c.1 i) : ℝ))) *
          (∏ i : Fin k, (((ArithmeticFunction.moebius (c.1 i) : ℤ) : ℝ) / (Nat.totient (c.1 i) : ℝ))) =
        (∏ i : Fin k, (Nat.totient (c.1 i) : ℝ)) *
          ((∏ i : Fin k, (((ArithmeticFunction.moebius (c.1 i) : ℤ) : ℝ) / (Nat.totient (c.1 i) : ℝ))) *
            (∏ i : Fin k, (((ArithmeticFunction.moebius (c.1 i) : ℤ) : ℝ) / (Nat.totient (c.1 i) : ℝ)))) :=
      mul_assoc _ _ _
    have h1_div :
        (1 : ℝ) / (∏ i : Fin k, (Nat.totient (c.1 i) : ℝ)) =
          ∏ i : Fin k, ((1 : ℝ) / (Nat.totient (c.1 i) : ℝ)) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
    rw [hmul_assoc, hpt, h1_div]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hmu_sq : ((ArithmeticFunction.moebius (c.1 i) : ℤ) : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hu_prop i).2
    have htot_ne : (Nat.totient (c.1 i) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr (hu_prop i).1))
    field_simp
    linarith [hmu_sq]
  have hs_cancel :
      (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)) *
        (∏ p : Fin k × Fin k,
          (((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) / (Nat.totient (c.2 p) : ℝ))) *
        (∏ p : Fin k × Fin k,
          (((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) / (Nat.totient (c.2 p) : ℝ))) =
      ∏ p : Fin k × Fin k,
        (((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2) := by
    rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hmu_sq : ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hs_prop p).2
    have htot_ne : (Nat.totient (c.2 p) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr (hs_prop p).1))
    field_simp
    have h3 :
        ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) ^ 3 =
          ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) *
            ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) ^ 2 := by ring
    rw [h3, hmu_sq, mul_one]
  calc ((∏ i : Fin k, (Nat.totient (c.1 i) : ℝ)) *
          (∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ))) *
        (((∏ i : Fin k, (((ArithmeticFunction.moebius (c.1 i) : ℤ) : ℝ) / (Nat.totient (c.1 i) : ℝ))) *
            (∏ p : Fin k × Fin k,
              (((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) / (Nat.totient (c.2 p) : ℝ)))) *
          maynardDiscreteSimplexY k L R W x g (s1LeftTuple c)) *
        (((∏ j : Fin k, (((ArithmeticFunction.moebius (c.1 j) : ℤ) : ℝ) / (Nat.totient (c.1 j) : ℝ))) *
            (∏ p : Fin k × Fin k,
              (((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) / (Nat.totient (c.2 p) : ℝ)))) *
          maynardDiscreteSimplexY k L R W x g (s1RightTuple c))
      = ((∏ p : Fin k × Fin k, ((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ)) *
          (∏ p : Fin k × Fin k,
            (((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) / (Nat.totient (c.2 p) : ℝ))) *
          (∏ p : Fin k × Fin k,
            (((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) / (Nat.totient (c.2 p) : ℝ)))) *
        ((∏ i : Fin k, (Nat.totient (c.1 i) : ℝ)) *
          (∏ i : Fin k, (((ArithmeticFunction.moebius (c.1 i) : ℤ) : ℝ) / (Nat.totient (c.1 i) : ℝ))) *
          (∏ i : Fin k, (((ArithmeticFunction.moebius (c.1 i) : ℤ) : ℝ) / (Nat.totient (c.1 i) : ℝ)))) *
        (maynardDiscreteSimplexY k L R W x g (s1LeftTuple c) *
          maynardDiscreteSimplexY k L R W x g (s1RightTuple c)) := by
        ring
    _ = (∏ p : Fin k × Fin k,
          (((ArithmeticFunction.moebius (c.2 p) : ℤ) : ℝ) / (Nat.totient (c.2 p) : ℝ) ^ 2)) *
        (1 / (∏ i : Fin k, (Nat.totient (c.1 i) : ℝ))) *
        (maynardDiscreteSimplexY k L R W x g (s1LeftTuple c) *
          maynardDiscreteSimplexY k L R W x g (s1RightTuple c)) := by
        rw [hs_cancel, hu_cancel]
    _ = _ := by ring

end

end F1.ThetaLinkModel

