import ShtukaMultiplicity.DecoupledBetaZetaExplicit_candidate
import ShtukaMultiplicity.CanonicalShtukaRoutes_candidate

/-!
# Assembled Native CM-Shtuka Horizontal Multiplicity & Decoupled Dedekind–Hurwitz Reducers

> **STATUS: ACTIVE FRONTIER (Assembled Native Absolute Shtuka / CM Lemniscatic / Borger `Λ`-Ring / Belyi–Beta Multiplicity Engine)**

This module assembles the unconditionally proved native components from
`DecoupledBetaZetaExplicit_candidate`, `CalibratedShtukaRHComparator_candidate`,
`ConjugateSimplexBelyiMultiplicity_candidate`, and `CanonicalShtukaRoutes_candidate` into one
coupled horizontal-multiplicity architecture on the lemniscatic CM curve `v^2 = u^3 - u` (`ℤ[i]`):

1. **Section 1 — Sharp Unit-Free CM `α^j`-Lattice Rounding Representatives on `ℤ[i]`**
   (`cmBalancedQuot`, `cmBalancedRem`, `cmBalancedModRep_bounds`, `cmAlphaPowModRep_bounds`):
   - Because `ℚ(i)` is imaginary quadratic with a square fundamental domain, nearest-integer
     rounding of `(x · conj β) / N(β)` constructs explicit `q_quot, r ∈ ℤ[i]` with
     `x = β · q_quot + r` and `2 · N(r) ≤ N(β)` (`‖(r : ℂ)‖^2 ≤ N(β) / 2`).
   - Specializing to `β = α^j` (`N(α) = q`) gives `α^j ∣ x - r` and
     `‖(r : ℂ)‖ ≤ (√q)^j / √2 ≤ (√q)^j`: zero unit-group overhead (`δ_z = 0`) against the per-step
     CM budget `(log q) / 2`.

2. **Section 2 — Dual-Modulus Keep/Correction Auxiliary-Shift & Slope-Window Assembly**
   (`cmAuxShiftPad`, `assembled_keepCorrection_dualModulus_dichotomy`):
   - Coupling `cmAuxShiftPad α r₀ b A := α^r₀ · b + A` with
     `cmTwistRescaling_isomorphism_and_adelic_balance` and `orderedSlope_window_oneSlot_vanishing`:
     - Modulo `α^r₀`, `cmAuxShiftPad α r₀ b A - A` vanishes, revealing the bounded auxiliary shift `A`;
     - Modulo any integer `p` coprime to `q = N(α)`, an explicit inverse `β_p ∈ ℤ[i]` recovers `b`
       via `(p : ℤ[i]) ∣ β_p · (cmAuxShiftPad α r₀ b A - A) - b`;
     - Across `2m` designated commuting slots (`S_des.card = 2 * m`, `1 ≤ m`), multilinear expansion
       of `∏_{r ∈ S_des} (L_op r - A_op r)` partitions cleanly into **Keep subsets (`K.card < m`)**
       (each retaining `> m` unperturbed `L_op` slots for mod-`p` Frobenius multiplicity) and
       **Correction subsets (`m ≤ K.card`)** (each compressed archimedeanly by `(B / G)^m · G^(2m)`
       and containing an `A`-slot `r₀ ∈ K` whose sub-window slope `< a` triggers exact one-slot
       annihilation `polInv M B_all = 0` for every `r₀ ∈ B_all`).

3. **Section 3 — Stirling Binomial Bound & Legendre–Fenchel Exponential Activation Decay**
   (`binomial_le_exp_mul_div_pow`, `legendre_fenchel_entropy_bound`,
   `AllOddScaleCalibratedCMShtukaWindow`, `allOddScaleCalibratedWindow_properties`,
   `no_spurious_inert_single_prime_window_at_five_seven`, `cmWindow_activation_exponential_decay`):
   - Proves `(n.choose k : ℝ) ≤ (e · n / k)^k` for `1 ≤ k` and Legendre–Fenchel duality
     `k · log(e · Df / k) ≤ R · k + Df · exp(-R)` for all `k > 0`, `Df > 0`, `R ∈ ℝ`.
   - Extends `ScaleCalibratedCMShtukaWindow` to `AllOddScaleCalibratedCMShtukaWindow` (covering
     **both** split primes `p ≡ 1 (mod 4)` and inert primes `p ≡ 3 (mod 4)` via the bounded-`[0, 1]`
     Belyi–Beta CM `Λ`-ring Frobenius lift `b_{(p + 1) / 2}`), and proves the exponential activation
     decay law `(m · W.margin / 2) · k_bar ≤ U + Df · exp(-(m · W.margin / 2))` with `δ_z = 0`.

4. **Section 4 — Shared-Carry `H`-vs.-`J` Cancellation Law & Assembled Dedekind / `β`-GRH / `ζ`-RH Reducers**
   (`assembled_carry_sharing_surplus_lower_bound`, `CMShtukaCarryTowerRealization`,
   `assembled_cm_shtuka_functional_contradiction`, `assembled_cm_shtuka_implies_RH_and_betaGRH`,
   `assembled_cm_shtuka_implies_standalone_betaGRH`, `assembled_cm_shtuka_implies_standalone_zetaRH`):
   - Proves exact cancellation of the shared carry-tower baselines (`P_base + B_share` and single-level
     functionals `H_single`, `J_single`), isolating the linear extra-digit surplus
     `v_mult · A_digits · Delta_slope · log q`.
   - Connects `CMShtukaCarryTowerRealization` directly to our unconditional explicit prime-oscillation
     theorems for `RiemannHypothesis ∧ IntrinsicBetaCompletedRH`, standalone `IntrinsicBetaCompletedRH`,
     and standalone `RiemannHypothesis`.
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators Classical Matrix Polynomial ZMod
open Polynomial Matrix

/-! ## Section 1. Sharp Unit-Free CM `α^j`-Lattice Rounding Representatives on `ℤ[i]` -/

/-- Nearest-integer quotient `⌊(2 a + Q) / (2 Q)⌋` for `Q > 0`, satisfying `|2 (a - Q k)| ≤ Q`. -/
def intRoundDiv (a Q : ℤ) : ℤ :=
  (2 * a + Q) / (2 * Q)

private lemma two_mul_sub_intRoundDiv_sq_le {a Q : ℤ} (hQ : 0 < Q) :
    (2 * (a - Q * intRoundDiv a Q)) ^ 2 ≤ Q ^ 2 := by
  have h2Q : 0 < 2 * Q := by omega
  let k : ℤ := intRoundDiv a Q
  let u : ℤ := (2 * a + Q) % (2 * Q)
  have hdiv : (2 * Q) * k + u = 2 * a + Q := Int.mul_ediv_add_emod (2 * a + Q) (2 * Q)
  have hu_nonneg : 0 ≤ u := Int.emod_nonneg (2 * a + Q) (by omega)
  have hu_lt : u < 2 * Q := Int.emod_lt_of_pos (2 * a + Q) h2Q
  have hdiff : 2 * (a - Q * k) = u - Q := by
    change 2 * (a - Q * intRoundDiv a Q) = u - Q at *
    linarith
  change (2 * (a - Q * k)) ^ 2 ≤ Q ^ 2
  rw [hdiff]
  nlinarith

/-- Nearest-lattice Gaussian-integer quotient of `x ∈ ℤ[i]` by a nonzero `β ∈ ℤ[i]`. -/
def cmBalancedQuot (x β : GaussianInt) : GaussianInt :=
  let Q : ℤ := Zsqrtd.norm β
  let w : GaussianInt := x * star β
  ⟨intRoundDiv w.re Q, intRoundDiv w.im Q⟩

/-- Balanced Gaussian-integer remainder `r = x - β · cmBalancedQuot x β ∈ ℤ[i]`. -/
def cmBalancedRem (x β : GaussianInt) : GaussianInt :=
  x - β * cmBalancedQuot x β

/-- **Sharp Unit-Free Gaussian-Integer Balanced Remainder Bound**:
For any `x, β ∈ ℤ[i]` with `0 < Zsqrtd.norm β`:
1. `x = β * cmBalancedQuot x β + cmBalancedRem x β` (so `β ∣ x - cmBalancedRem x β`);
2. `2 * Zsqrtd.norm (cmBalancedRem x β) ≤ Zsqrtd.norm β`;
3. `‖(cmBalancedRem x β : ℂ)‖ ^ 2 ≤ (Zsqrtd.norm β : ℝ) / 2`. -/
theorem cmBalancedModRep_bounds (x : GaussianInt) {β : GaussianInt}
    (hβ : 0 < Zsqrtd.norm β) :
    (x = β * cmBalancedQuot x β + cmBalancedRem x β ∧ β ∣ x - cmBalancedRem x β) ∧
      2 * Zsqrtd.norm (cmBalancedRem x β) ≤ Zsqrtd.norm β ∧
      ‖((cmBalancedRem x β : GaussianInt) : ℂ)‖ ^ 2 ≤ (Zsqrtd.norm β : ℝ) / 2 := by
  let Q : ℤ := Zsqrtd.norm β
  let q_quot : GaussianInt := cmBalancedQuot x β
  let r : GaussianInt := cmBalancedRem x β
  have hQ_pos : 0 < Q := hβ
  have hdecomp : x = β * q_quot + r := by
    dsimp [r, q_quot, cmBalancedRem]
    ring
  have hdvd : β ∣ x - r := ⟨q_quot, by dsimp [r, q_quot, cmBalancedRem]; ring⟩
  have hβ_mul_star : β * star β = (Q : GaussianInt) := by
    have h1 : β * star β = ((Zsqrtd.norm β : ℤ) : GaussianInt) := by
      ext
      · simp [Zsqrtd.norm]
      · simp [Zsqrtd.norm]; ring
    exact h1
  have hr_star : r * star β = x * star β - (Q : GaussianInt) * q_quot := by
    dsimp [r, q_quot, cmBalancedRem]
    calc (x - β * cmBalancedQuot x β) * star β
        = x * star β - (β * star β) * cmBalancedQuot x β := by ring
      _ = x * star β - (Q : GaussianInt) * cmBalancedQuot x β := by rw [hβ_mul_star]
  have hre : (r * star β).re = (x * star β).re - Q * intRoundDiv (x * star β).re Q := by
    rw [hr_star]
    simp [q_quot, cmBalancedQuot, Q]
  have him : (r * star β).im = (x * star β).im - Q * intRoundDiv (x * star β).im Q := by
    rw [hr_star]
    simp [q_quot, cmBalancedQuot, Q]
  have hnorm_star : Zsqrtd.norm (star β) = Q := by
    dsimp [Q]
    simp [Zsqrtd.norm]
  have hnorm_prod : 4 * (Zsqrtd.norm r * Q) ≤ 2 * Q ^ 2 := by
    have hmul : Zsqrtd.norm (r * star β) = Zsqrtd.norm r * Q := by
      rw [Zsqrtd.norm_mul, hnorm_star]
    have hsq : 4 * Zsqrtd.norm (r * star β) =
        (2 * (r * star β).re) ^ 2 + (2 * (r * star β).im) ^ 2 := by
      simp only [Zsqrtd.norm]
      ring
    have h1 := two_mul_sub_intRoundDiv_sq_le (a := (x * star β).re) hQ_pos
    have h2 := two_mul_sub_intRoundDiv_sq_le (a := (x * star β).im) hQ_pos
    rw [← hre] at h1
    rw [← him] at h2
    nlinarith
  have hnorm_le : 2 * Zsqrtd.norm r ≤ Q := by
    nlinarith
  have hC_sq : ‖((r : GaussianInt) : ℂ)‖ ^ 2 = (Zsqrtd.norm r : ℝ) := by
    have h2 : Zsqrtd.norm r = r.re ^ 2 + r.im ^ 2 := by simp only [Zsqrtd.norm]; ring
    rw [h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
    push_cast
    ring
  refine ⟨⟨hdecomp, hdvd⟩, hnorm_le, ?_⟩
  rw [hC_sq]
  have hcast : (2 : ℝ) * (Zsqrtd.norm r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hnorm_le
  linarith

/-- **CM `α^j`-Power Balanced Representative Theorem (Zero Unit-Group Overhead)**:
For any CM endomorphism `α ∈ ℤ[i]` of positive norm `Zsqrtd.norm α = q` (`1 ≤ q`), any level `j : ℕ`,
and any `x ∈ ℤ[i]`, the remainder `r = cmBalancedRem x (α ^ j)` satisfies:
1. `α ^ j ∣ x - r`;
2. `2 * Zsqrtd.norm r ≤ (q : ℤ) ^ j`;
3. `‖(r : ℂ)‖ ≤ (Real.sqrt (q : ℝ)) ^ j / Real.sqrt 2` and `‖(r : ℂ)‖ ≤ (Real.sqrt (q : ℝ)) ^ j`. -/
theorem cmAlphaPowModRep_bounds {α : GaussianInt} {q : ℕ}
    (hq : 1 ≤ q) (hnorm : Zsqrtd.norm α = (q : ℤ)) (j : ℕ) (x : GaussianInt) :
    (α ^ j ∣ x - cmBalancedRem x (α ^ j)) ∧
      2 * Zsqrtd.norm (cmBalancedRem x (α ^ j)) ≤ (q : ℤ) ^ j ∧
      ‖((cmBalancedRem x (α ^ j) : GaussianInt) : ℂ)‖ ≤
        (Real.sqrt (q : ℝ)) ^ j / Real.sqrt 2 ∧
      ‖((cmBalancedRem x (α ^ j) : GaussianInt) : ℂ)‖ ≤ (Real.sqrt (q : ℝ)) ^ j := by
  have hnorm_pow : Zsqrtd.norm (α ^ j) = (q : ℤ) ^ j := by
    induction j with
    | zero => simp [Zsqrtd.norm]
    | succ j ih => rw [pow_succ, Zsqrtd.norm_mul, ih, hnorm, pow_succ]
  have hq_pos_Z : (0 : ℤ) < (q : ℤ) := by omega
  have hpow_pos : 0 < Zsqrtd.norm (α ^ j) := by
    rw [hnorm_pow]
    exact pow_pos hq_pos_Z j
  rcases cmBalancedModRep_bounds x hpow_pos with ⟨⟨_, hdvd⟩, hZ, hC⟩
  rw [hnorm_pow] at hZ hC
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hcast_pow : (((q : ℤ) ^ j : ℤ) : ℝ) = ((Real.sqrt (q : ℝ)) ^ j) ^ 2 := by
    push_cast
    rw [← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt hq_nonneg]
  rw [hcast_pow] at hC
  have hr_le_div :
      ‖((cmBalancedRem x (α ^ j) : GaussianInt) : ℂ)‖ ≤
        (Real.sqrt (q : ℝ)) ^ j / Real.sqrt 2 := by
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hrhs_nonneg : 0 ≤ (Real.sqrt (q : ℝ)) ^ j / Real.sqrt 2 :=
      div_nonneg (pow_nonneg (Real.sqrt_nonneg _) j) hsqrt2_pos.le
    have hsq_rhs : ((Real.sqrt (q : ℝ)) ^ j / Real.sqrt 2) ^ 2 =
        ((Real.sqrt (q : ℝ)) ^ j) ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [norm_nonneg ((cmBalancedRem x (α ^ j) : GaussianInt) : ℂ)]
  have hdiv_le :
      (Real.sqrt (q : ℝ)) ^ j / Real.sqrt 2 ≤ (Real.sqrt (q : ℝ)) ^ j := by
    have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact div_le_self (pow_nonneg (Real.sqrt_nonneg _) j) hsqrt2_ge1
  exact ⟨hdvd, hZ, hr_le_div, hr_le_div.trans hdiv_le⟩

/-! ## Section 2. Dual-Modulus Keep/Correction Auxiliary-Shift & Slope-Window Assembly -/

/-- Dual-modulus CM auxiliary-shift combination `L_A = α^r₀ · b + A ∈ ℤ[i]`:
reduces to `A` modulo `α^r₀`, while `L_A - A = α^r₀ · b` recovers `b` up to an invertible CM unit
modulo every integer `p` coprime to `q = N(α)`. -/
def cmAuxShiftPad (α : GaussianInt) (r₀ : ℕ) (b A : GaussianInt) : GaussianInt :=
  α ^ r₀ * b + A

private lemma finset_prod_sub_powerset {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]
    (S : Finset ι) (L_op A_op : ι → R) :
    (∏ r ∈ S, (L_op r - A_op r)) =
      ∑ K ∈ S.powerset,
        (-1 : R) ^ K.card * ((∏ r ∈ K, A_op r) * (∏ r ∈ S \ K, L_op r)) := by
  induction S using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.sum_powerset_insert ha]
      rw [sub_eq_add_neg, add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun K hK => ?_
        have hK_sub : K ⊆ s := Finset.mem_powerset.mp hK
        have haK : a ∉ K := fun hmem => ha (hK_sub hmem)
        have hsdiff : insert a s \ K = insert a (s \ K) :=
          Finset.insert_sdiff_of_notMem s haK
        rw [hsdiff, Finset.prod_insert (by simp [ha])]
        ring
      · refine Finset.sum_congr rfl fun K hK => ?_
        have hK_sub : K ⊆ s := Finset.mem_powerset.mp hK
        have haK : a ∉ K := fun hmem => ha (hK_sub hmem)
        have hsdiff : insert a s \ insert a K = s \ K := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxs, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact ⟨hxs, fun hxK => hnot (Or.inr hxK)⟩
          · rintro ⟨hxs, hnotK⟩
            refine ⟨Or.inr hxs, ?_⟩
            rintro (rfl | hxK)
            · exact ha hxs
            · exact hnotK hxK
        rw [Finset.card_insert_of_notMem haK, pow_succ, Finset.prod_insert haK, hsdiff]
        ring

/-- **Dual-Modulus Keep/Correction Auxiliary-Shift & Slope-Window Dichotomy**:
Assembles the four algebraic mechanisms of the auxiliary-shift pad decomposition across `2m`
designated slots (`S_des.card = 2 * m`, `1 ≤ m`):
1. *Dual-Modulus Pad Reveal vs. Unit Recovery*: for `Zsqrtd.norm α = q`, `1 ≤ r₀`, and any `b, A ∈ ℤ[i]`,
   `α ^ r₀ ∣ (cmAuxShiftPad α r₀ b A - A)` (revealing `A` modulo `α ^ r₀`), while for every `p`
   coprime to `q`, there exists `β_p ∈ ℤ[i]` with `(p : ℤ[i]) ∣ β_p * (cmAuxShiftPad α r₀ b A - A) - b`;
2. *Exact Keep (`K.card < m`) + Correction (`m ≤ K.card`) Multilinear Decomposition*:
   `∏_{r ∈ S_des} (L_op r - A_op r)` splits into Keep subsets (`K.card < m`), every one of which
   retains `m + 1 ≤ (S_des \ K).card` unperturbed `L_op` slots, plus Correction subsets (`m ≤ K.card`);
3. *Archimedean Factor Compression on Every Correction Subset (`m ≤ K.card`)*:
   whenever `0 ≤ B`, `B ≤ G`, `0 ≤ A_norm ≤ B`, and `0 ≤ L_norm ≤ G` on `S_des`, every Correction
   subset satisfies `(∏_{r ∈ K} A_norm r) * (∏_{r ∈ S_des \ K} L_norm r) ≤ B ^ m * G ^ m`;
4. *Exact Mod-`α^N` One-Slot Slope-Window Annihilation of Every Correction Subset*:
   every Correction subset `K` (`m ≤ K.card`, `1 ≤ m`) contains at least one slot `r₀ ∈ K`, and
   whenever `r₀` carries a sub-window operator `A₀` at slope `< a` (`a ≤ b`), any decreasing
   3-window factorization `((H_rest * M_rest) * L_rest) * polSingle r₀ A₀ = (H * M) * L` with
   `IsWithoutSlot r₀ M_rest` forces `polInv M B_all = 0` for **every** `B_all` containing `r₀`. -/
theorem assembled_keepCorrection_dualModulus_dichotomy :
    (∀ {α : GaussianInt} {q : ℕ}, Zsqrtd.norm α = (q : ℤ) → ∀ (r₀ : ℕ) (b A : GaussianInt),
      (α ^ r₀ ∣ cmAuxShiftPad α r₀ b A - A) ∧
      (∀ p : ℕ, Nat.Coprime p q →
        ∃ β_p : GaussianInt, (p : GaussianInt) ∣ β_p * (cmAuxShiftPad α r₀ b A - A) - b)) ∧
    (∀ {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R] {m : ℕ} (S_des : Finset ι),
      S_des.card = 2 * m → ∀ (L_op A_op : ι → R),
      (∏ r ∈ S_des, (L_op r - A_op r)) =
        (∑ K ∈ S_des.powerset.filter (fun K => K.card < m),
          (-1 : R) ^ K.card * ((∏ r ∈ K, A_op r) * (∏ r ∈ S_des \ K, L_op r))) +
        (∑ K ∈ S_des.powerset.filter (fun K => m ≤ K.card),
          (-1 : R) ^ K.card * ((∏ r ∈ K, A_op r) * (∏ r ∈ S_des \ K, L_op r))) ∧
      (∀ K ∈ S_des.powerset.filter (fun K => K.card < m),
        m + 1 ≤ (S_des \ K).card)) ∧
    (∀ {ι : Type*} [DecidableEq ι] {m : ℕ} (S_des : Finset ι),
      S_des.card = 2 * m → ∀ {B G : ℝ}, 0 ≤ B → B ≤ G →
      ∀ (A_norm L_norm : ι → ℝ),
        (∀ r ∈ S_des, 0 ≤ A_norm r ∧ A_norm r ≤ B) →
        (∀ r ∈ S_des, 0 ≤ L_norm r ∧ L_norm r ≤ G) →
        ∀ K ∈ S_des.powerset.filter (fun K => m ≤ K.card),
          (∏ r ∈ K, A_norm r) * (∏ r ∈ S_des \ K, L_norm r) ≤ B ^ m * G ^ m) ∧
    (∀ {n m : ℕ}, 1 ≤ m → ∀ {S_des K : Finset (Fin n)},
      K ∈ S_des.powerset.filter (fun K => m ≤ K.card) →
      ∃ r₀ ∈ K,
        ∀ {C : Type*} [Fintype C] [DecidableEq C] {R : Type*} [CommRing R]
          {w : Fin n → ℝ}, (∀ r, 0 < w r) → ∀ (t : C → ℝ) {a b : ℝ}, a ≤ b →
          ∀ {A₀ : Matrix C C R} {H_rest M_rest L_rest H M L : PolarizedSeries n C R},
            IsSlopeSupported w t (fun s => s < a) (polSingle r₀ A₀) →
            IsWithoutSlot r₀ M_rest →
            H_rest ∅ = 1 → M_rest ∅ = 1 → L_rest ∅ = 1 →
            H ∅ = 1 → M ∅ = 1 → L ∅ = 1 →
            IsSlopeSupported w t (fun s => b ≤ s) H_rest →
            IsSlopeSupported w t (fun s => a ≤ s ∧ s < b) M_rest →
            IsSlopeSupported w t (fun s => s < a) L_rest →
            IsSlopeSupported w t (fun s => b ≤ s) H →
            IsSlopeSupported w t (fun s => a ≤ s ∧ s < b) M →
            IsSlopeSupported w t (fun s => s < a) L →
            polMul (polMul (polMul H_rest M_rest) L_rest) (polSingle r₀ A₀) =
              polMul (polMul H M) L →
            ∀ B_all : Finset (Fin n), r₀ ∈ B_all → polInv M B_all = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α q hnorm r₀ b A
    have hsub : cmAuxShiftPad α r₀ b A - A = α ^ r₀ * b := by
      unfold cmAuxShiftPad
      ring
    refine ⟨⟨b, hsub⟩, ?_⟩
    intro p hcop
    obtain ⟨β_p, k, hk⟩ := cmTwistRescaling_isomorphism_and_adelic_balance.{0}.2.1 hnorm r₀ p hcop
    refine ⟨β_p, k * b, ?_⟩
    rw [hsub]
    calc β_p * (α ^ r₀ * b) - b = (α ^ r₀ * β_p - 1) * b := by ring
      _ = ((p : GaussianInt) * k) * b := by rw [hk]
      _ = (p : GaussianInt) * (k * b) := by ring
  · intro ι _ R _ m S_des hcard L_op A_op
    refine ⟨?_, ?_⟩
    · rw [finset_prod_sub_powerset S_des L_op A_op]
      have hsplit := Finset.sum_filter_add_sum_filter_not S_des.powerset (fun K => K.card < m)
        (fun K => (-1 : R) ^ K.card * ((∏ r ∈ K, A_op r) * (∏ r ∈ S_des \ K, L_op r)))
      have hnot : S_des.powerset.filter (fun K => ¬K.card < m) =
          S_des.powerset.filter (fun K => m ≤ K.card) := by
        ext K
        simp only [Finset.mem_filter, not_lt]
      rw [hnot] at hsplit
      exact hsplit.symm
    · intro K hK
      simp only [Finset.mem_filter, Finset.mem_powerset] at hK
      have hsd : (S_des \ K).card = S_des.card - K.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hK.1]
      omega
  · intro ι _ m S_des hcard B G hB0 hBG A_norm L_norm hA hL K hK
    simp only [Finset.mem_filter, Finset.mem_powerset] at hK
    rcases hK with ⟨hK_sub, hm_le⟩
    have hK_le : K.card ≤ 2 * m := by
      have := Finset.card_le_card hK_sub
      omega
    have hsd_card : (S_des \ K).card = 2 * m - K.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hK_sub, hcard]
    have hprodA : (∏ r ∈ K, A_norm r) ≤ B ^ K.card := by
      calc ∏ r ∈ K, A_norm r
          ≤ ∏ _r ∈ K, B :=
            Finset.prod_le_prod (fun r hr => (hA r (hK_sub hr)).1) (fun r hr => (hA r (hK_sub hr)).2)
        _ = B ^ K.card := Finset.prod_const B
    have hprodL : (∏ r ∈ S_des \ K, L_norm r) ≤ G ^ (S_des \ K).card := by
      calc ∏ r ∈ S_des \ K, L_norm r
          ≤ ∏ _r ∈ S_des \ K, G :=
            Finset.prod_le_prod
              (fun r hr => (hL r (Finset.sdiff_subset hr)).1)
              (fun r hr => (hL r (Finset.sdiff_subset hr)).2)
        _ = G ^ (S_des \ K).card := Finset.prod_const G
    have hA_nonneg : 0 ≤ ∏ r ∈ K, A_norm r :=
      Finset.prod_nonneg fun r hr => (hA r (hK_sub hr)).1
    have hG0 : 0 ≤ G := hB0.trans hBG
    have hmul_le : (∏ r ∈ K, A_norm r) * (∏ r ∈ S_des \ K, L_norm r) ≤
        B ^ K.card * G ^ (2 * m - K.card) := by
      rw [← hsd_card]
      exact mul_le_mul hprodA hprodL
        (Finset.prod_nonneg fun r hr => (hL r (Finset.sdiff_subset hr)).1)
        (pow_nonneg hB0 K.card)
    have hBG_step : B ^ K.card * G ^ (2 * m - K.card) ≤ B ^ m * G ^ m := by
      have hk_split : K.card = m + (K.card - m) := by omega
      have hB_pow : B ^ K.card = B ^ m * B ^ (K.card - m) := by
        conv_lhs => rw [hk_split]
        exact pow_add B m (K.card - m)
      have hB_to_G : B ^ (K.card - m) ≤ G ^ (K.card - m) :=
        pow_le_pow_left₀ hB0 hBG (K.card - m)
      calc B ^ K.card * G ^ (2 * m - K.card)
          = B ^ m * (B ^ (K.card - m) * G ^ (2 * m - K.card)) := by rw [hB_pow]; ring
        _ ≤ B ^ m * (G ^ (K.card - m) * G ^ (2 * m - K.card)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hB_to_G (pow_nonneg hG0 _))
              (pow_nonneg hB0 m)
        _ = B ^ m * G ^ m := by
            rw [← pow_add, show (K.card - m) + (2 * m - K.card) = m by omega]
    exact hmul_le.trans hBG_step
  · intro n m hm S_des K hK
    simp only [Finset.mem_filter] at hK
    have hpos : 0 < K.card := lt_of_lt_of_le (by omega) hK.2
    obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp hpos
    refine ⟨r₀, hr₀, ?_⟩
    intro C _ _ R _ w hw t a b hab A₀ H_rest M_rest L_rest H M L
      hS₀ hW_rest hHr0 hMr0 hLr0 hH0 hM0 hL0 hHr hMr hLr hH hM hL hfac B_all hB_all
    exact ((orderedSlope_window_oneSlot_vanishing hw t hab).2.2
      hS₀ hW_rest hHr0 hMr0 hLr0 hH0 hM0 hL0 hHr hMr hLr hH hM hL hfac).2 B_all hB_all

/-! ## Section 3. Stirling Binomial Bound, Legendre–Fenchel Duality, & All-Odd-Primes CM Shell Activation -/

private lemma nat_choose_mul_factorial_le_pow :
    ∀ (n k : ℕ), n.choose k * k.factorial ≤ n ^ k := by
  intro n
  induction n with
  | zero =>
      intro k
      rcases k with _ | k
      · simp
      · simp
  | succ n ih =>
      intro k
      rcases k with _ | k
      · simp
      · have hstep : (n + 1).choose (k + 1) * (k + 1).factorial =
            (n + 1) * (n.choose k * k.factorial) := by
          rw [Nat.factorial_succ]
          calc (n + 1).choose (k + 1) * ((k + 1) * k.factorial)
              = ((n + 1).choose (k + 1) * (k + 1)) * k.factorial := by ring
            _ = ((n + 1) * n.choose k) * k.factorial := by rw [← Nat.add_one_mul_choose_eq]
            _ = (n + 1) * (n.choose k * k.factorial) := by ring
        rw [hstep, pow_succ']
        refine Nat.mul_le_mul_left (n + 1) ?_
        exact (ih k).trans (Nat.pow_le_pow_left (Nat.le_succ n) k)

private lemma pow_self_le_factorial_mul_exp_pow :
    ∀ k : ℕ, (k : ℝ) ^ k ≤ (k.factorial : ℝ) * (Real.exp 1) ^ k := by
  intro k
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rcases k with _ | k
      · simp
      · let m : ℕ := k + 1
        change ((m + 1 : ℕ) : ℝ) ^ (m + 1) ≤ ((m + 1).factorial : ℝ) * (Real.exp 1) ^ (m + 1)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hratio : ((m + 1 : ℕ) : ℝ) = (m : ℝ) * (1 + 1 / (m : ℝ)) := by
          push_cast
          field_simp [hm_pos.ne']
        have hexp_step : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
          have h1 : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
            linarith [Real.add_one_le_exp (1 / (m : ℝ))]
          have hnn : 0 ≤ 1 + 1 / (m : ℝ) := by positivity
          calc (1 + 1 / (m : ℝ)) ^ m
              ≤ (Real.exp (1 / (m : ℝ))) ^ m := pow_le_pow_left₀ hnn h1 m
            _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul (1 / (m : ℝ)) m).symm
            _ = Real.exp 1 := by rw [mul_one_div_cancel hm_pos.ne']
        have hpow_m : ((m + 1 : ℕ) : ℝ) ^ m ≤
            (m.factorial : ℝ) * (Real.exp 1) ^ (m + 1) := by
          calc ((m + 1 : ℕ) : ℝ) ^ m
              = (m : ℝ) ^ m * (1 + 1 / (m : ℝ)) ^ m := by rw [hratio, mul_pow]
            _ ≤ ((m.factorial : ℝ) * (Real.exp 1) ^ m) * Real.exp 1 :=
                mul_le_mul ih hexp_step (by positivity) (by positivity)
            _ = (m.factorial : ℝ) * (Real.exp 1) ^ (m + 1) := by rw [pow_succ]; ring
        have hfac_m : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ m, Nat.cast_mul]
        calc ((m + 1 : ℕ) : ℝ) ^ (m + 1)
            = ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ m := by rw [pow_succ']
          _ ≤ ((m + 1 : ℕ) : ℝ) * ((m.factorial : ℝ) * (Real.exp 1) ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left hpow_m hm1_pos.le
          _ = ((m + 1).factorial : ℝ) * (Real.exp 1) ^ (m + 1) := by
              rw [hfac_m]; ring

/-- **Stirling-Type Exponential Binomial Upper Bound**:
1. For all `n, k ∈ ℕ` with `1 ≤ k`, `(n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k`.
2. When `1 ≤ k ≤ n`, `Real.log (n.choose k : ℝ) ≤ k * Real.log (Real.exp 1 * n / k)`. -/
theorem binomial_le_exp_mul_div_pow (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k ∧
      (k ≤ n →
        Real.log (n.choose k : ℝ) ≤
          (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk_pow_pos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hk_pos k
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h1 : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast nat_choose_mul_factorial_le_pow n k
  have h2 : (k : ℝ) ^ k ≤ (k.factorial : ℝ) * (Real.exp 1) ^ k :=
    pow_self_le_factorial_mul_exp_pow k
  have hcomb : (n.choose k : ℝ) * (k : ℝ) ^ k ≤ ((Real.exp 1 * (n : ℝ)) ^ k) := by
    have hmul : ((n.choose k : ℝ) * (k.factorial : ℝ)) * (k : ℝ) ^ k ≤
        (n : ℝ) ^ k * ((k.factorial : ℝ) * (Real.exp 1) ^ k) :=
      mul_le_mul h1 h2 hk_pow_pos.le (by positivity)
    have hrew_l : ((n.choose k : ℝ) * (k.factorial : ℝ)) * (k : ℝ) ^ k =
        (k.factorial : ℝ) * ((n.choose k : ℝ) * (k : ℝ) ^ k) := by ring
    have hrew_r : (n : ℝ) ^ k * ((k.factorial : ℝ) * (Real.exp 1) ^ k) =
        (k.factorial : ℝ) * (Real.exp 1 * (n : ℝ)) ^ k := by rw [mul_pow]; ring
    rw [hrew_l, hrew_r] at hmul
    exact le_of_mul_le_mul_left hmul hfac_pos
  have hmain : (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
    rw [div_pow, le_div_iff₀ hk_pow_pos]
    exact hcomb
  refine ⟨hmain, ?_⟩
  intro hkn
  have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  calc Real.log (n.choose k : ℝ)
      ≤ Real.log ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k) :=
        Real.log_le_log hchoose_pos hmain
    _ = (k : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (k : ℝ)) :=
        Real.log_pow _ k

/-- **Legendre–Fenchel Binomial-Entropy Upper Bound**:
For all `k > 0`, `Df > 0`, and any dual slope parameter `R : ℝ`,
`k * Real.log (Real.exp 1 * Df / k) ≤ R * k + Df * Real.exp (-R)`. -/
theorem legendre_fenchel_entropy_bound {k Df : ℝ} (hk : 0 < k) (hDf : 0 < Df) (R : ℝ) :
    k * Real.log (Real.exp 1 * Df / k) ≤ R * k + Df * Real.exp (-R) := by
  let u : ℝ := Df * Real.exp (-R) / k
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hlog_u : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  have hdecomp : Real.exp 1 * Df / k = Real.exp (1 + R) * u := by
    dsimp [u]
    have hadd : (1 + R) + -R = 1 := by ring
    calc Real.exp 1 * Df / k
        = (Real.exp (1 + R) * Real.exp (-R)) * Df / k := by
            rw [← Real.exp_add, hadd]
      _ = Real.exp (1 + R) * (Df * Real.exp (-R) / k) := by ring
  rw [hdecomp, Real.log_mul (Real.exp_pos (1 + R)).ne' hu_pos.ne', Real.log_exp]
  have hstep : 1 + R + Real.log u ≤ R + u := by linarith
  have hmul := mul_le_mul_of_nonneg_left hstep hk.le
  have hrhs : k * (R + u) = R * k + Df * Real.exp (-R) := by
    dsimp [u]
    field_simp [hk.ne']
  linarith

/-- **All-Odd-Primes Scale-Calibrated CM-Shtuka Shell Window**:
Generalizes `ScaleCalibratedCMShtukaWindow` from split primes (`p ≡ 1 mod 4`) to **all odd primes**
(`p ≠ 2`, both split `p ≡ 1 mod 4` and inert `p ≡ 3 mod 4`) in the `q`-adic shell
`scaleX < p ≤ q · scaleX`, leveraging the simultaneous bounded-`[0, 1]` Belyi–Beta CM `Λ`-ring
Frobenius lift `b_{(p + 1) / 2}(X)` across both split and inert primes on `ℤ[i]`. -/
structure AllOddScaleCalibratedCMShtukaWindow where
  cmEndo : GaussianInt
  q : ℕ
  q_prime : Nat.Prime q
  q_mod_four : q % 4 = 1
  cmEndo_norm : Zsqrtd.norm cmEndo = (q : ℤ)
  primes : Finset ℕ
  primes_odd_gt : ∀ p ∈ primes, Nat.Prime p ∧ p ≠ 2 ∧ q < p
  scaleX : ℝ
  scaleX_ge_one : 1 ≤ scaleX
  primes_in_shell : ∀ p ∈ primes, scaleX < (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) * scaleX
  margin : ℝ
  margin_pos : 0 < margin
  dworkWeightedSum_ge :
    Real.log (q : ℝ) / 2 + margin ≤
      ∑ p ∈ primes, dworkSecondGhostSlope p * Real.log (p : ℝ)

/-- Canonical inclusion of any split-prime `ScaleCalibratedCMShtukaWindow` into
`AllOddScaleCalibratedCMShtukaWindow`. -/
def ScaleCalibratedCMShtukaWindow.toAllOdd
    (W : ScaleCalibratedCMShtukaWindow) : AllOddScaleCalibratedCMShtukaWindow where
  cmEndo := W.cmEndo
  q := W.q
  q_prime := W.q_prime
  q_mod_four := W.q_mod_four
  cmEndo_norm := W.cmEndo_norm
  primes := W.primes
  primes_odd_gt := fun p hp =>
    let ⟨hp_prime, hp_mod, hqp⟩ := W.primes_split_gt p hp
    ⟨hp_prime, by omega, hqp⟩
  scaleX := W.scaleX
  scaleX_ge_one := W.scaleX_ge_one
  primes_in_shell := W.primes_in_shell
  margin := W.margin
  margin_pos := W.margin_pos
  dworkWeightedSum_ge := W.dworkWeightedSum_ge

/-- **All-Odd-Primes Shell Sanity Bounds & Simultaneous CM `Λ`-Ring / Mod-`p` Unit Properties**:
For every `W : AllOddScaleCalibratedCMShtukaWindow`:
1. `W.primes.Nonempty` and `((W.q : ℝ) / 2) * log W.q < ∑_{p ∈ W.primes} log p`;
2. `∀ p₁, p₂ ∈ W.primes, |log p₂ - log p₁| < log W.q` (single logarithmic shell of width `< log q`);
3. Every `p ∈ W.primes` (split **or** inert!) is coprime to `W.q` (making `W.cmEndo ^ r₀` invertible
   modulo `(p : ℤ[i])` for all `r₀`) **and** carries the bounded-`[0, 1]` Belyi–Beta CM `Λ`-ring
   Frobenius lift `(p : ℤ[i]) ∣ aeval z (belyiBetaPoly ((p + 1) / 2)) - gaussianLambdaPsi p z` for
   all `z ∈ ℤ[i]`. -/
theorem allOddScaleCalibratedWindow_properties (W : AllOddScaleCalibratedCMShtukaWindow) :
    W.primes.Nonempty ∧
      ((W.q : ℝ) / 2) * Real.log (W.q : ℝ) < ∑ p ∈ W.primes, Real.log (p : ℝ) ∧
      (∀ p₁ ∈ W.primes, ∀ p₂ ∈ W.primes,
        |Real.log (p₂ : ℝ) - Real.log (p₁ : ℝ)| < Real.log (W.q : ℝ)) ∧
      (∀ p ∈ W.primes,
        Nat.Coprime p W.q ∧
        (∀ r₀ : ℕ, ∃ β_p : GaussianInt, (p : GaussianInt) ∣ W.cmEndo ^ r₀ * β_p - 1) ∧
        (∀ z : GaussianInt,
          (p : GaussianInt) ∣
            aeval z (belyiBetaPoly ((p + 1) / 2)) - gaussianLambdaPsi p z)) := by
  have hq_gt1 : (1 : ℝ) < (W.q : ℝ) := by exact_mod_cast W.q_prime.one_lt
  have hq_pos : (0 : ℝ) < (W.q : ℝ) := by linarith
  have hX_pos : 0 < W.scaleX := zero_lt_one.trans_le W.scaleX_ge_one
  have hpos_sum : 0 < ∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ) := by
    have := W.dworkWeightedSum_ge
    have := W.margin_pos
    have := Real.log_pos hq_gt1
    linarith
  have hne : W.primes.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hpos_sum
    exact lt_irrefl 0 hpos_sum
  have hterm : ∀ p ∈ W.primes,
      dworkSecondGhostSlope p * Real.log (p : ℝ) < (1 / (W.q : ℝ)) * Real.log (p : ℝ) := by
    intro p hp
    rcases W.primes_odd_gt p hp with ⟨hp_prime, _, hqp⟩
    have hdwork_lt := (dwork_artinHasse_second_ghost_slope hp_prime.two_le).1.2
    have hp_gt_q : (W.q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
    have hinv_lt : 1 / (p : ℝ) < 1 / (W.q : ℝ) := one_div_lt_one_div_of_lt hq_pos hp_gt_q
    have hlog_p_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    exact mul_lt_mul_of_pos_right (hdwork_lt.trans hinv_lt) hlog_p_pos
  have hsum_lt :
      (∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)) <
        (1 / (W.q : ℝ)) * ∑ p ∈ W.primes, Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty hne hterm
  have hbudget : Real.log (W.q : ℝ) / 2 <
      (1 / (W.q : ℝ)) * ∑ p ∈ W.primes, Real.log (p : ℝ) := by
    have := W.dworkWeightedSum_ge
    have := W.margin_pos
    linarith
  have hmul := mul_lt_mul_of_pos_left hbudget hq_pos
  have hrhs : (W.q : ℝ) * ((1 / (W.q : ℝ)) * ∑ p ∈ W.primes, Real.log (p : ℝ)) =
      ∑ p ∈ W.primes, Real.log (p : ℝ) := by
    field_simp [hq_pos.ne']
  have hsum_gt : ((W.q : ℝ) / 2) * Real.log (W.q : ℝ) < ∑ p ∈ W.primes, Real.log (p : ℝ) := by
    linarith
  refine ⟨hne, hsum_gt, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂
    rcases W.primes_in_shell p₁ hp₁ with ⟨h1_gt, h1_le⟩
    rcases W.primes_in_shell p₂ hp₂ with ⟨h2_gt, h2_le⟩
    have h1_low : Real.log W.scaleX < Real.log (p₁ : ℝ) := Real.log_lt_log hX_pos h1_gt
    have h1_high : Real.log (p₁ : ℝ) ≤ Real.log (W.q : ℝ) + Real.log W.scaleX := by
      rw [← Real.log_mul hq_pos.ne' hX_pos.ne']
      exact Real.log_le_log (hX_pos.trans h1_gt) h1_le
    have h2_low : Real.log W.scaleX < Real.log (p₂ : ℝ) := Real.log_lt_log hX_pos h2_gt
    have h2_high : Real.log (p₂ : ℝ) ≤ Real.log (W.q : ℝ) + Real.log W.scaleX := by
      rw [← Real.log_mul hq_pos.ne' hX_pos.ne']
      exact Real.log_le_log (hX_pos.trans h2_gt) h2_le
    rw [abs_lt]
    constructor <;> linarith
  · intro p hp
    rcases W.primes_odd_gt p hp with ⟨hp_prime, hp2, hqp⟩
    have hcop : Nat.Coprime p W.q :=
      (hp_prime.coprime_iff_not_dvd).mpr fun hdvd =>
        not_le_of_gt hqp (Nat.le_of_dvd W.q_prime.pos hdvd)
    refine ⟨hcop,
      fun r₀ => cmTwistRescaling_isomorphism_and_adelic_balance.{0}.2.1 W.cmEndo_norm r₀ p hcop,
      (belyiBetaPoly_half_prime_add_one_frobenius_lift hp_prime hp2).2.1⟩

/-- **Anti-Inflation Certificate at the First Inert Prime `p = 7 > q = 5` (`7 ≡ 3 mod 4`)**:
Even after admitting inert primes into `AllOddScaleCalibratedCMShtukaWindow`, the smallest odd prime
`p = 7 > q = 5` has Dwork-weighted slope `(6 / 49) * log 7 < (log 5) / 2`, so no spurious singleton
window `{7}` exists at `q = 5`. -/
theorem no_spurious_inert_single_prime_window_at_five_seven :
    ¬∃ W : AllOddScaleCalibratedCMShtukaWindow, W.q = 5 ∧ W.primes = {7} := by
  rintro ⟨W, hq5, hp7⟩
  have hineq := W.dworkWeightedSum_ge
  have hmarg := W.margin_pos
  rw [hq5, hp7, Finset.sum_singleton] at hineq
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog5_gt : (1.38 : ℝ) < Real.log (5 : ℝ) := by
    have h45 : Real.log (4 : ℝ) < Real.log (5 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    linarith
  have hlog7_lt : Real.log (7 : ℝ) < 3 := by
    have h78 : Real.log (7 : ℝ) < Real.log (8 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    linarith
  have hd7 : dworkSecondGhostSlope 7 = 6 / 49 := by
    unfold dworkSecondGhostSlope; norm_num
  rw [hd7] at hineq
  linarith

/-- **Calibrated CM-Shtuka Window Exponential Activation Decay Law**:
Because Section 1 (`cmAlphaPowModRep_bounds`) bounds balanced `α^m`-representatives on `ℤ[i]` by
`‖(r : ℂ)‖ ≤ (√q)^m` with **zero** positive rounding slack (`δ_z = 0`), every
`W : AllOddScaleCalibratedCMShtukaWindow` and every multiplicity `m ≥ 1` gains linear surplus
`r = m · W.margin > 0` over `h_z = (m / 2) · log W.q`:
1. `(m : ℝ) * (Real.log W.q / 2) + (m : ℝ) * W.margin ≤ (m : ℝ) * ∑_{p ∈ W.primes} d_p * log p`;
2. Whenever an activation degree `k_bar > 0`, polynomial degree `Df > 0`, and baseline `U : ℝ`
   satisfy the binomial-translation product-formula inequality
   `Γ_W(m) * k_bar ≤ k_bar * ((m : ℝ) * (Real.log W.q / 2)) + k_bar * log(e * Df / k_bar) + U`,
   the Legendre–Fenchel bound cancels `Γ_W(m) * k_bar` and proves exponential degree suppression:
   `(((m : ℝ) * W.margin) / 2) * k_bar ≤ U + Df * Real.exp (-(((m : ℝ) * W.margin) / 2))`. -/
theorem cmWindow_activation_exponential_decay (W : AllOddScaleCalibratedCMShtukaWindow)
    {m : ℕ} (hm : 1 ≤ m) :
    let Γ_W : ℝ := (m : ℝ) * ∑ p ∈ W.primes, dworkSecondGhostSlope p * Real.log (p : ℝ)
    let h_z : ℝ := (m : ℝ) * (Real.log (W.q : ℝ) / 2)
    let r : ℝ := (m : ℝ) * W.margin
    0 < r ∧
      h_z + r ≤ Γ_W ∧
      (∀ {k_bar Df : ℝ} (U : ℝ), 0 < k_bar → 0 < Df →
        Γ_W * k_bar ≤ k_bar * h_z + k_bar * Real.log (Real.exp 1 * Df / k_bar) + U →
        (r / 2) * k_bar ≤ U + Df * Real.exp (-(r / 2))) := by
  intro Γ_W h_z r
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hr_pos : 0 < r := mul_pos hm_pos W.margin_pos
  have hgain : h_z + r ≤ Γ_W := by
    dsimp [h_z, r, Γ_W]
    have hmul := mul_le_mul_of_nonneg_left W.dworkWeightedSum_ge hm_pos.le
    linarith
  refine ⟨hr_pos, hgain, ?_⟩
  intro k_bar Df U hk hDf hact
  let R : ℝ := Γ_W - h_z - r / 2
  have hR_ge : r / 2 ≤ R := by dsimp [R]; linarith
  have hlf := legendre_fenchel_entropy_bound hk hDf R
  have hexp_le : Real.exp (-R) ≤ Real.exp (-(r / 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hDf_exp : Df * Real.exp (-R) ≤ Df * Real.exp (-(r / 2)) :=
    mul_le_mul_of_nonneg_left hexp_le hDf.le
  have hcancel : Γ_W * k_bar = k_bar * h_z + R * k_bar + (r / 2) * k_bar := by
    dsimp [R]; ring
  linarith

/-! ## Section 4. Shared-Carry `H`-vs.-`J` Cancellation Law & Assembled Dedekind / `β`-GRH / `ζ`-RH Reducers -/

/-- **Assembled Shared-Carry `H`-vs.-`J` Cancellation Law**:
Across any finite set of CM carry-tower levels `levels : Finset ℕ` (`0 < n_norm`) sharing baseline
degree `P_base` and additive difference-share budget `B_share`:
- if each single level satisfies `H_single j + B_shift j - n_norm * b_err j ≤ J_single j`,
- the carry-coupled upper functional satisfies
  `H_tot ≤ (∑_{j ∈ levels} H_single j) + P_base + B_share + n_norm * (N_len * I_F * log_q + log_C_card)`, and
- the mod-`α^N` window-annihilated lower functional satisfies
  `(∑_{j ∈ levels} J_single j) + P_base + B_share + n_norm * (N_len * Delta_slope * log_q + v_mult * A_digits * Delta_slope * log_q - ∑_{j ∈ levels} (eps_err j + tau_err j)) ≤ J_tot`,
then `P_base`, `B_share`, `∑ H_single`, and `∑ J_single` cancel identically, yielding:
`v_mult * A_digits * Delta_slope * log_q - N_len * (I_F - Delta_slope) * log_q - log_C_card - ∑_{j ∈ levels} (b_err j + eps_err j + tau_err j) ≤ (J_tot - H_tot - ∑_{j ∈ levels} B_shift j) / n_norm`. -/
theorem assembled_carry_sharing_surplus_lower_bound
    (levels : Finset ℕ) {n_norm : ℝ} (hn : 0 < n_norm)
    (P_base B_share N_len I_F Delta_slope log_q log_C_card v_mult A_digits H_tot J_tot : ℝ)
    (H_single J_single B_shift b_err eps_err tau_err : ℕ → ℝ)
    (h_single : ∀ j ∈ levels, H_single j + B_shift j - n_norm * b_err j ≤ J_single j)
    (h_upper : H_tot ≤
      (∑ j ∈ levels, H_single j) + P_base + B_share +
        n_norm * (N_len * I_F * log_q + log_C_card))
    (h_lower :
      (∑ j ∈ levels, J_single j) + P_base + B_share +
        n_norm * (N_len * Delta_slope * log_q + v_mult * A_digits * Delta_slope * log_q -
          ∑ j ∈ levels, (eps_err j + tau_err j)) ≤ J_tot) :
    v_mult * A_digits * Delta_slope * log_q -
        N_len * (I_F - Delta_slope) * log_q -
        log_C_card -
        (∑ j ∈ levels, (b_err j + eps_err j + tau_err j)) ≤
      (J_tot - H_tot - ∑ j ∈ levels, B_shift j) / n_norm := by
  have hsum_single :
      (∑ j ∈ levels, H_single j) + (∑ j ∈ levels, B_shift j) -
        n_norm * (∑ j ∈ levels, b_err j) ≤ ∑ j ∈ levels, J_single j := by
    have h1 := Finset.sum_le_sum h_single
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    exact h1
  have hsum_err :
      (∑ j ∈ levels, (b_err j + eps_err j + tau_err j)) =
        (∑ j ∈ levels, b_err j) + (∑ j ∈ levels, (eps_err j + tau_err j)) := by
    simp only [add_assoc, Finset.sum_add_distrib]
  rw [le_div_iff₀ hn, hsum_err]
  linarith

/-- **Assembled Native CM-Shtuka Carry-Tower Functional Realization**:
Packages the exact degree-functional comparison data `(H_tot, J_tot)` on the CM carry tower of an
`AllOddScaleCalibratedCMShtukaWindow`:
- isometric sector slope match (`I_F = Delta_slope > 0`),
- global adelic product-formula upper bound `(J_tot - H_tot - ∑ B_shift) / n_norm ≤ η_adelic`, and
- extra-`A`-digit gain `v_mult * A_digits * Delta_slope * log W.q` strictly exceeding the carry-set
  entropy `log_C_card`, per-level activation/truncation errors, and `η_adelic`. -/
structure CMShtukaCarryTowerRealization (W : AllOddScaleCalibratedCMShtukaWindow) where
  levels : Finset ℕ
  n_norm : ℝ
  n_norm_pos : 0 < n_norm
  P_base : ℝ
  B_share : ℝ
  N_len : ℝ
  Delta_slope : ℝ
  Delta_slope_pos : 0 < Delta_slope
  log_C_card : ℝ
  v_mult : ℝ
  A_digits : ℝ
  η_adelic : ℝ
  H_tot : ℝ
  J_tot : ℝ
  H_single : ℕ → ℝ
  J_single : ℕ → ℝ
  B_shift : ℕ → ℝ
  b_err : ℕ → ℝ
  eps_err : ℕ → ℝ
  tau_err : ℕ → ℝ
  single_level_shift :
    ∀ j ∈ levels, H_single j + B_shift j - n_norm * b_err j ≤ J_single j
  carry_upper_bound :
    H_tot ≤ (∑ j ∈ levels, H_single j) + P_base + B_share +
      n_norm * (N_len * Delta_slope * Real.log (W.q : ℝ) + log_C_card)
  window_residue_lower_bound :
    (∑ j ∈ levels, J_single j) + P_base + B_share +
      n_norm * (N_len * Delta_slope * Real.log (W.q : ℝ) +
        v_mult * A_digits * Delta_slope * Real.log (W.q : ℝ) -
        ∑ j ∈ levels, (eps_err j + tau_err j)) ≤ J_tot
  adelic_product_upper_bound :
    (J_tot - H_tot - ∑ j ∈ levels, B_shift j) / n_norm ≤ η_adelic
  extra_digit_surplus_dominates :
    log_C_card + (∑ j ∈ levels, (b_err j + eps_err j + tau_err j)) + η_adelic <
      v_mult * A_digits * Delta_slope * Real.log (W.q : ℝ)

/-- **Assembled CM-Shtuka Carry-Tower Contradiction**:
No `W : AllOddScaleCalibratedCMShtukaWindow` can coexist with a `CMShtukaCarryTowerRealization W`. -/
theorem assembled_cm_shtuka_functional_contradiction
    (W : AllOddScaleCalibratedCMShtukaWindow)
    (R : CMShtukaCarryTowerRealization W) : False := by
  have hlow := assembled_carry_sharing_surplus_lower_bound
    R.levels R.n_norm_pos R.P_base R.B_share R.N_len R.Delta_slope R.Delta_slope
    (Real.log (W.q : ℝ)) R.log_C_card R.v_mult R.A_digits R.H_tot R.J_tot
    R.H_single R.J_single R.B_shift R.b_err R.eps_err R.tau_err
    R.single_level_shift R.carry_upper_bound R.window_residue_lower_bound
  have hhigh := R.adelic_product_upper_bound
  have hdom := R.extra_digit_surplus_dominates
  linarith

/-- **End-to-End Assembled CM-Shtuka Reducer for Coupled Dedekind `ζ_ℚ(i)` (`ζ`-RH ∧ `β`-GRH)**:
Combines our unconditionally proved split-prime explicit oscillation theorem
`not_RH_forces_nonreal_zero_and_splitPrime_oscillation` with scale-shell window extraction and
`assembled_cm_shtuka_functional_contradiction`. -/
theorem assembled_cm_shtuka_implies_RH_and_betaGRH
    (h_shell_extract :
      ∀ σ₁ : ℝ, 1 / 2 < σ₁ → σ₁ < 1 →
        (∀ C : ℝ, 0 ≤ C → ∀ N₀ : ℕ,
          ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ C * (N : ℝ) ^ σ₁ < |splitPrimeTheta N - (N : ℝ)|) →
        Nonempty ScaleCalibratedCMShtukaWindow)
    (h_tower_realization :
      ∀ W : AllOddScaleCalibratedCMShtukaWindow,
        Nonempty (CMShtukaCarryTowerRealization W)) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH := by
  by_contra hnot
  obtain ⟨ρ₀, hhalf, hone, _, _, hosc⟩ :=
    not_RH_forces_nonreal_zero_and_splitPrime_oscillation hnot
  let σ₁ : ℝ := (1 / 2 + ρ₀.re) / 2
  have hσ₁_low : 1 / 2 < σ₁ := by dsimp [σ₁]; linarith
  have hσ₁_high : σ₁ < ρ₀.re := by dsimp [σ₁]; linarith
  obtain ⟨W⟩ := h_shell_extract σ₁ hσ₁_low (hσ₁_high.trans hone) (hosc σ₁ hσ₁_low hσ₁_high)
  obtain ⟨R⟩ := h_tower_realization W.toAllOdd
  exact assembled_cm_shtuka_functional_contradiction W.toAllOdd R

/-- **End-to-End Assembled CM-Shtuka Reducer for Standalone `IntrinsicBetaCompletedRH` (`β`-GRH Alone)**:
Combines our unconditionally proved standalone `β(s)` right-strip equivalence
`intrinsicBetaCompletedRH_iff_rightStripFree` and first-power signed split-minus-inert oscillation
theorem `betaOffLineZero_forces_splitMinusInert_prime_oscillation` (with **no** pole at `s = 1` and
**no** main term `N`) with all-odd-primes CM shell extraction and
`assembled_cm_shtuka_functional_contradiction`. -/
theorem assembled_cm_shtuka_implies_standalone_betaGRH
    (h_beta_shell_extract :
      ∀ σ₁ : ℝ, 1 / 2 < σ₁ → σ₁ < 1 →
        (∀ C : ℝ, 0 ≤ C → ∀ N₀ : ℕ,
          ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ C * (N : ℝ) ^ σ₁ < |splitMinusInertPrimeTheta N|) →
        Nonempty AllOddScaleCalibratedCMShtukaWindow)
    (h_tower_realization :
      ∀ W : AllOddScaleCalibratedCMShtukaWindow,
        Nonempty (CMShtukaCarryTowerRealization W)) :
    IntrinsicBetaCompletedRH := by
  rw [intrinsicBetaCompletedRH_iff_rightStripFree]
  intro ρ₀ hhalf hone hzero
  let σ₁ : ℝ := (1 / 2 + ρ₀.re) / 2
  have hσ₁_low : 1 / 2 < σ₁ := by dsimp [σ₁]; linarith
  have hσ₁_high : σ₁ < ρ₀.re := by dsimp [σ₁]; linarith
  have hosc : ∀ C : ℝ, 0 ≤ C → ∀ N₀ : ℕ,
      ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ C * (N : ℝ) ^ σ₁ < |splitMinusInertPrimeTheta N| :=
    fun C hC N₀ => betaOffLineZero_forces_splitMinusInert_prime_oscillation hzero hσ₁_low hσ₁_high C hC N₀
  obtain ⟨W⟩ := h_beta_shell_extract σ₁ hσ₁_low (hσ₁_high.trans hone) hosc
  obtain ⟨R⟩ := h_tower_realization W
  exact assembled_cm_shtuka_functional_contradiction W R

/-- **End-to-End Assembled CM-Shtuka Reducer for Standalone `RiemannHypothesis` (`ζ`-RH Alone)**:
Combines our unconditionally proved standalone `ζ(s)` right-strip equivalence
`riemannHypothesis_iff_rightStripFree` and classical prime-`ϑ` oscillation theorem
`zetaOffLineZero_forces_primeTheta_oscillation` with all-odd-primes CM shell extraction and
`assembled_cm_shtuka_functional_contradiction`. -/
theorem assembled_cm_shtuka_implies_standalone_zetaRH
    (h_zeta_shell_extract :
      ∀ σ₁ : ℝ, 1 / 2 < σ₁ → σ₁ < 1 →
        (∀ C : ℝ, 0 ≤ C → ∀ N₀ : ℕ,
          ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ C * (N : ℝ) ^ σ₁ < |classicalPrimeTheta N - (N : ℝ)|) →
        Nonempty AllOddScaleCalibratedCMShtukaWindow)
    (h_tower_realization :
      ∀ W : AllOddScaleCalibratedCMShtukaWindow,
        Nonempty (CMShtukaCarryTowerRealization W)) :
    RiemannHypothesis := by
  rw [riemannHypothesis_iff_rightStripFree]
  intro ρ₀ hhalf hone hzero
  let σ₁ : ℝ := (1 / 2 + ρ₀.re) / 2
  have hσ₁_low : 1 / 2 < σ₁ := by dsimp [σ₁]; linarith
  have hσ₁_high : σ₁ < ρ₀.re := by dsimp [σ₁]; linarith
  have hosc : ∀ C : ℝ, 0 ≤ C → ∀ N₀ : ℕ,
      ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ C * (N : ℝ) ^ σ₁ < |classicalPrimeTheta N - (N : ℝ)| :=
    fun C hC N₀ => zetaOffLineZero_forces_primeTheta_oscillation hone hzero hσ₁_low hσ₁_high C hC N₀
  obtain ⟨W⟩ := h_zeta_shell_extract σ₁ hσ₁_low (hσ₁_high.trans hone) hosc
  obtain ⟨R⟩ := h_tower_realization W
  exact assembled_cm_shtuka_functional_contradiction W R

end
end F1.ThetaLinkModel
