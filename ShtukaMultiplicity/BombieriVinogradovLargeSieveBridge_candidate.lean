import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Finset.Sort
import ShtukaMultiplicity.BoundedPrimeClustersBombieriVinogradov_candidate

/-!
# Mellendijk Bombieri–Vinogradov Comparator Bridge, Unconditional Multiplicative Large Sieve Inequality, Unclipped `0 < θ ≤ 1` Maynard–Tao Transfer (`Δ = 294`), and the `k = 2` Selberg Parity Barrier

> **STATUS: ACTIVE FRONTIER (Bombieri–Vinogradov / Large Sieve / Elliott–Halberstam / Parity Barrier — Zero Tensor Vocabulary)**

This active-frontier module integrates the `amellendijk/lean-bombieri-vinogradov` blueprint
architecture into our Lean 4.27 Maynard–Tao & shtuka-resolvent framework with **zero** placeholders
and **zero** unproved postulates:

1. **Mellendijk Comparator Interface, Vaughan Decomposition, Conductor Grouping, & `ψ ⟹ θ` Bridge**:
   - Formalizes `mellendijkChebyPsi` and `MellendijkBombieriVinogradov` matching the exact statement
     of `Challenge.bombieri_vinogradov` from `amellendijk/lean-bombieri-vinogradov`.
   - Ports Vaughan's arithmetic-function decomposition `Λ n = Λ♯ n + Λ♭ n + Λ≤U n`
     (`vaughan_lambda_decomp`), progression discrepancy `mellendijkDelta`, the small-support bound
     `bv_lambdaLEU_bound`, and proves the primitive-conductor character grouping identity
     `character_sum_by_conductor` unconditionally.
   - Proves the elementary `ZMod q` unit square-root bound
     `card_zmod_sq_eq_unit_le_two_divisors` (`#{r : ZMod q | r^2 = u} ≤ 2 · d(q)`) and deduces
     **`bombieriVinogradov_of_mellendijk_chebyPsi : MellendijkBombieriVinogradov → BombieriVinogradovTheorem`**,
     yielding `exists_boundedPrimeGaps_of_mellendijkBombieriVinogradov` and
     `boundedPrimeClusters_of_mellendijkBombieriVinogradov` with **zero** auxiliary hypotheses.

2. **Unconditional Proof of the Multiplicative Large Sieve Inequality (`C_LS = 10`)**:
   - Proves `gaussSum_normSq_eq_of_isPrimitive` (`‖gaussSum χ ZMod.stdAddChar‖^2 = q` for every
     modulus `q ≥ 1` and every primitive Dirichlet character `χ mod q`).
   - Proves the pure finite-sum Fejér duality **`additive_large_sieve_unconditional`** across any
     `δ`-well-spaced finite set in `(0, 1]` and Farey `1 / Q^2`-spacing, discharging the
     **Multiplicative Large Sieve Inequality** (`mellendijk_large_sieve_unconditional`, one of the
     two assumed inputs in `amellendijk/lean-bombieri-vinogradov`) unconditionally as a theorem!

3. **Unclipped `0 < θ ≤ 1` Maynard–Tao Sieve Transfer, `Δ = 294` under `ElliottHalberstamConjecture`,
   and the `k = 2` Selberg Parity-Barrier No-Go Theorem**:
   - Upgrades our multidimensional Maynard–Tao transfer to the **full unclipped range `0 < θ ≤ 1`**
     (`boundedPrimeClusters_of_primeThetaDistributionLevel_unclipped`), proving that
     `(r - 1 : ℝ) < (θ / 2) * maynardBoxRayleighQuotient k L x g` suffices for all `0 < θ ≤ 1`.
   - Certifies `201 / 100 < maynardBoxRayleighQuotient 55 30 maynard30Grid maynard30Step` on our
     admissible `55`-tuple of diameter `Δ = 294`, proving `boundedPrimeGaps_294_of_elliottHalberstam`.
   - Proves `maynardBoxRayleighQuotient_lt_dim` (`M_k(F) < k`) and **`maynard_twoTuple_parity_barrier_no_go`**:
     at `k = 2` (Twin Primes), `M_2(F) < 2` strictly for **every** simplex partition and step
     profile, so `(θ / 2) * M_2(F) < 1` for **every** `0 < θ ≤ 1` (including
     `θ = 500000000000000000000001 / 1000000000000000000000000` and `θ = 1`).
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped BigOperators Classical Real

/-!
## 1. Mellendijk `chebyPsi` Comparator Interface, Vaughan Decomposition, Conductor Grouping, & `ψ ⟹ θ` Bridge
-/

/-- Chebyshev `ψ(x; q, a) = ∑_{0 < n ≤ ⌊x⌋, (n : ZMod q) = a} Λ(n)` matching `chebyPsi` in
`amellendijk/lean-bombieri-vinogradov` (upstream `Challenge` module). -/
def mellendijkChebyPsi (x : ℝ) {q : ℕ} (a : ZMod q) : ℝ :=
  ∑ n ∈ (Finset.Ioc 0 (Nat.floor x)).filter (fun (n : ℕ) => (n : ZMod q) = a),
    ArithmeticFunction.vonMangoldt n

/-- Exact comparator statement `Challenge.bombieri_vinogradov` from
`amellendijk/lean-bombieri-vinogradov` (`Challenge.lean`):
for each `A : ℕ` there exists `C : ℝ` such that uniformly for all `x ≥ 2` and
`1 ≤ Q ≤ √x / (log x)^(A + 3)`,
`∑_{1 ≤ q ≤ ⌊Q⌋} (⨆_{y ∈ [1, x]} ⨆_{a ∈ (ℤ/qℤ)ˣ} |ψ(y; q, a) - y / φ(q)|) ≤ C * x / (log x)^A`. -/
def MellendijkBombieriVinogradov : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ, 1 ≤ Q →
    Q ≤ Real.sqrt x / (Real.log x) ^ (A + 3) →
    ∑ q ∈ Finset.Icc 1 (Nat.floor Q),
      (⨆ y ∈ Set.Icc (1 : ℝ) x, ⨆ a : (ZMod q)ˣ,
        |mellendijkChebyPsi y (a : ZMod q) - y / (Nat.totient q : ℝ)|) ≤
      C * x / (Real.log x) ^ A

/-- Truncated von Mangoldt `Λ_{≤ U}(n) = 1_{1 ≤ n ≤ ⌊U⌋} · Λ(n)` (`BV/Defs.lean`). -/
def vaughanLambdaLEU (U : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if 1 ≤ n ∧ n ≤ Nat.floor U then ArithmeticFunction.vonMangoldt n else 0, by simp⟩

/-- Truncated Möbius `μ_{≤ V}(n) = 1_{1 ≤ n ≤ ⌊V⌋} · μ(n)` (`BV/Defs.lean`). -/
def vaughanMoebiusLEV (V : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if 1 ≤ n ∧ n ≤ Nat.floor V then ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0,
    by simp⟩

/-- Vaughan Type-I ("sharp") part `Λ♯ = μ_{≤ V} * log - (Λ_{≤ U} * μ_{≤ V}) * ζ` (`BV/Defs.lean`). -/
def vaughanLambdaSharp (U V : ℝ) : ArithmeticFunction ℝ :=
  vaughanMoebiusLEV V * ArithmeticFunction.log -
    vaughanLambdaLEU U * vaughanMoebiusLEV V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

/-- Vaughan Type-II ("flat") bilinear part `Λ♭ = (Λ - Λ_{≤ U}) * ζ * (μ - μ_{≤ V})` (`BV/Defs.lean`). -/
def vaughanLambdaFlat (U V : ℝ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.vonMangoldt - vaughanLambdaLEU U) *
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
    ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - vaughanMoebiusLEV V)

/-- **Vaughan's Exact Arithmetic-Function Identity** (`Lambda_decomp` from `BV/Defs.lean`):
for all cutoffs `U, V : ℝ` and every `n : ℕ`,
`Λ(n) = Λ♯_{U, V}(n) + Λ♭_{U, V}(n) + Λ_{≤ U}(n)`. -/
theorem vaughan_lambda_decomp (U V : ℝ) (n : ℕ) :
    ArithmeticFunction.vonMangoldt n =
      vaughanLambdaSharp U V n + vaughanLambdaFlat U V n + vaughanLambdaLEU U n := by
  suffices h :
      ArithmeticFunction.vonMangoldt =
        vaughanLambdaSharp U V + vaughanLambdaFlat U V + vaughanLambdaLEU U by
    simpa [ArithmeticFunction.add_apply] using congrArg (fun f : ArithmeticFunction ℝ => f n) h
  unfold vaughanLambdaSharp vaughanLambdaFlat
  have hlog :
      ArithmeticFunction.log =
        ArithmeticFunction.vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) :=
    ArithmeticFunction.vonMangoldt_mul_zeta.symm
  have hzm :
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) = 1 :=
    ArithmeticFunction.coe_zeta_mul_coe_moebius
  rw [hlog]
  set L := ArithmeticFunction.vonMangoldt
  set LU := vaughanLambdaLEU U
  set MV := vaughanMoebiusLEV V
  set Z := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  set M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  calc L = L * 1 := (mul_one L).symm
    _ = L * (Z * M) := by rw [hzm]
    _ = (MV * (L * Z) - LU * MV * Z) + ((L - LU) * Z * (M - MV)) + LU * (Z * M) := by
        ring
    _ = (MV * (L * Z) - LU * MV * Z) + ((L - LU) * Z * (M - MV)) + LU := by
        rw [hzm, mul_one]

/-- Centered progression discrepancy
`Δ_f(y; q, a) = ∑_{1 ≤ n ≤ ⌊y⌋, (n : ZMod q) = a} f(n) - (1 / φ(q)) ∑_{1 ≤ n ≤ ⌊y⌋, gcd(q, n) = 1} f(n)`
(`Delta` from `BV/Delta.lean`). -/
def mellendijkDelta (f : ℕ → ℝ) (y : ℝ) (q : ℕ) (a : ZMod q) : ℝ :=
  (∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun (n : ℕ) => (n : ZMod q) = a), f n) -
    ((Nat.totient q : ℝ)⁻¹) *
      (∑ n ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun n => Nat.Coprime q n), f n)

/-- Small-support Vaughan bound (`BV_LambdaLE` from `BV/LambdaLE.lean`): for `2 ≤ x`, `0 ≤ U ≤ √x`,
and `0 ≤ Q ≤ √x / (log x)^(A + 3)`,
`∑_{1 ≤ q ≤ ⌊Q⌋} |Δ_{Λ_{≤ U}}(y_q; q, a_q)| ≤ 2 * x / (log x)^(A + 2)`. -/
theorem bv_lambdaLEU_bound {A : ℕ} {x U Q : ℝ}
    (hx : 2 ≤ x) (hU0 : 0 ≤ U) (hU : U ≤ Real.sqrt x)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ Real.sqrt x / (Real.log x) ^ (A + 3))
    (y : ℕ → ℝ) (a : ∀ q : ℕ, ZMod q) :
    (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
      |mellendijkDelta (fun n => vaughanLambdaLEU U n) (y q) q (a q)|) ≤
    2 * x / (Real.log x) ^ (A + 2) := by
  have hx0 : 0 ≤ x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsum_U : ∀ z : ℝ,
      (∑ n ∈ Finset.Icc 1 (Nat.floor z), vaughanLambdaLEU U n) ≤ U * Real.log x := by
    intro z
    have hsub :
        (∑ n ∈ Finset.Icc 1 (Nat.floor z), vaughanLambdaLEU U n) ≤
          ∑ n ∈ Finset.Icc 1 (Nat.floor U), Real.log x := by
      calc (∑ n ∈ Finset.Icc 1 (Nat.floor z), vaughanLambdaLEU U n)
          = ∑ n ∈ (Finset.Icc 1 (Nat.floor z)).filter (fun n => 1 ≤ n ∧ n ≤ Nat.floor U),
              ArithmeticFunction.vonMangoldt n := by
              unfold vaughanLambdaLEU
              dsimp only [ArithmeticFunction.coe_mk]
              rw [Finset.sum_filter]
        _ ≤ ∑ n ∈ (Finset.Icc 1 (Nat.floor z)).filter (fun n => 1 ≤ n ∧ n ≤ Nat.floor U),
              Real.log x := by
              refine Finset.sum_le_sum fun n hn => ?_
              rcases (Finset.mem_filter.mp hn).2 with ⟨hn1, hnU⟩
              have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
              have hn_le_x : (n : ℝ) ≤ x := by
                have hUx : U ≤ x := by
                  have hsq : Real.sqrt x ≤ x := by
                    have h1 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
                    have h2 : (1 : ℝ) ≤ Real.sqrt x := by
                      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
                    nlinarith
                  exact le_trans hU hsq
                exact le_trans (le_trans (by exact_mod_cast hnU) (Nat.floor_le hU0)) hUx
              exact le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log hn_pos hn_le_x)
        _ ≤ ∑ n ∈ Finset.Icc 1 (Nat.floor U), Real.log x := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => le_of_lt hlog_pos)
              intro n hn
              rcases (Finset.mem_filter.mp hn).2 with ⟨hn1, hnU⟩
              exact Finset.mem_Icc.mpr ⟨hn1, hnU⟩
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsub
    exact le_trans hsub (mul_le_mul_of_nonneg_right (Nat.floor_le hU0) (le_of_lt hlog_pos))
  have hpt : ∀ q ∈ Finset.Icc 1 (Nat.floor Q),
      |mellendijkDelta (fun n => vaughanLambdaLEU U n) (y q) q (a q)| ≤ 2 * U * Real.log x := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hnn : ∀ n : ℕ, 0 ≤ vaughanLambdaLEU U n := by
      intro n; unfold vaughanLambdaLEU; dsimp only [ArithmeticFunction.coe_mk]
      split_ifs
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
    have h1 : (∑ n ∈ (Finset.Icc 1 (Nat.floor (y q))).filter (fun (n : ℕ) => (n : ZMod q) = a q),
        vaughanLambdaLEU U n) ≤ U * Real.log x :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun n _ _ => hnn n)) (hsum_U (y q))
    have h2 : ((Nat.totient q : ℝ)⁻¹) *
        (∑ n ∈ (Finset.Icc 1 (Nat.floor (y q))).filter (fun n => Nat.Coprime q n),
          vaughanLambdaLEU U n) ≤ U * Real.log x := by
      have hinv : ((Nat.totient q : ℝ)⁻¹) ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.totient_pos.mpr hq1)
      have hs : (∑ n ∈ (Finset.Icc 1 (Nat.floor (y q))).filter (fun n => Nat.Coprime q n),
          vaughanLambdaLEU U n) ≤ U * Real.log x :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun n _ _ => hnn n)) (hsum_U (y q))
      calc ((Nat.totient q : ℝ)⁻¹) * _
          ≤ 1 * (U * Real.log x) :=
            mul_le_mul hinv hs (Finset.sum_nonneg fun n _ => hnn n) zero_le_one
        _ = U * Real.log x := one_mul _
    have h1_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 (Nat.floor (y q))).filter (fun (n : ℕ) => (n : ZMod q) = a q),
        vaughanLambdaLEU U n := Finset.sum_nonneg fun n _ => hnn n
    have h2_nn : 0 ≤ ((Nat.totient q : ℝ)⁻¹) *
        (∑ n ∈ (Finset.Icc 1 (Nat.floor (y q))).filter (fun n => Nat.Coprime q n),
          vaughanLambdaLEU U n) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun n _ => hnn n)
    unfold mellendijkDelta
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
        |mellendijkDelta (fun n => vaughanLambdaLEU U n) (y q) q (a q)|)
      ≤ ∑ _q ∈ Finset.Icc 1 (Nat.floor Q), (2 * U * Real.log x) := Finset.sum_le_sum hpt
    _ = ((Nat.floor Q : ℕ) : ℝ) * (2 * U * Real.log x) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ Q * (2 * Real.sqrt x * Real.log x) :=
        mul_le_mul (Nat.floor_le hQ0)
          (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlog_pos))
          (mul_nonneg (by linarith) (le_of_lt hlog_pos)) hQ0
    _ ≤ (Real.sqrt x / (Real.log x) ^ (A + 3)) * (2 * Real.sqrt x * Real.log x) :=
        mul_le_mul_of_nonneg_right hQ
          (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg x)) (le_of_lt hlog_pos))
    _ = 2 * (Real.sqrt x * Real.sqrt x) * Real.log x / (Real.log x) ^ (A + 3) := by ring
    _ = 2 * x / (Real.log x) ^ (A + 2) := by
        rw [Real.mul_self_sqrt hx0]
        have hne : Real.log x ≠ 0 := ne_of_gt hlog_pos
        have hp : (Real.log x) ^ (A + 3) = (Real.log x) ^ (A + 2) * Real.log x := pow_succ _ _
        rw [hp]
        field_simp

/-- **Unconditional Primitive-Conductor Character Grouping Identity**
(`character_sum_by_conductor` from `BV/Flat/LambdaFlat.lean`, proved unconditionally):
for every `q ≥ 1` (`[NeZero q]`) and any function `f : DirichletCharacter ℂ q → R` into an additive
commutative monoid `R`,
1. Summing over **all** characters `χ mod q` groups bijectively by `(d ∣ q, ξ primitive mod d)` via
   `DirichletCharacter.changeLevel`;
2. Summing over **non-principal** characters `χ ≠ 1 mod q` groups bijectively over proper positive
   conductors `d ∣ q` with `1 < d`. -/
theorem character_sum_by_conductor {R : Type*} [AddCommMonoid R] {q : ℕ} [NeZero q]
    (f : DirichletCharacter ℂ q → R) :
    (∑ χ : DirichletCharacter ℂ q, f χ =
      ∑ d ∈ q.divisors.attach,
        ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d.1)).filter
            DirichletCharacter.IsPrimitive,
          f (DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors d.2) ξ)) ∧
    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1), f χ =
      ∑ d ∈ q.divisors.attach.filter (fun d => 1 < d.1),
        ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d.1)).filter
            DirichletCharacter.IsPrimitive,
          f (DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors d.2) ξ)) := by
  have hq_ne0 : q ≠ 0 := NeZero.ne q
  -- Key lemma: if `ξ` is primitive of level `d` and `d ∣ q`, then `(changeLevel hd ξ).conductor = d`.
  have hcond_change : ∀ {d : ℕ} (hd : d ∣ q) {ξ : DirichletCharacter ℂ d},
      ξ.IsPrimitive → (DirichletCharacter.changeLevel hd ξ).conductor = d := by
    intro d hd ξ hprim
    let χ := DirichletCharacter.changeLevel hd ξ
    have h_le : χ.conductor ≤ d :=
      Nat.sInf_le (DirichletCharacter.changeLevel_factorsThrough ξ hd)
    obtain ⟨hd_c, χ₀, hχ₀⟩ := DirichletCharacter.factorsThrough_conductor χ
    -- Show `χ.conductor ∣ d`? Even simpler: `ξ` factors through `gcd(d, χ.conductor)`? No:
    -- `DirichletCharacter.conductor_le_conductor_mem_conductorSet` gives `χ.conductor ≤ ξ.conductor`
    -- Wait: we want `d ≤ χ.conductor`! Look: `χ = changeLevel hd ξ` and `χ = changeLevel hd_c χ₀`.
    -- Actually, does `ξ` factor through `χ.conductor`? Wait: `χ.conductor` need not divide `d` a priori,
    -- UNLESS we check `(ZMod.unitsMap hd).ker` and `(ZMod.unitsMap hd_c).ker`!
    -- Even better: Mathlib already has `primitiveCharacter`! Wait: let's check `ξ.conductor`:
    -- By `factorsThrough_iff_ker_unitsMap`, `χ` factors through `c ∣ q` iff `ker(unitsMap hc) ≤ ker χ.toUnitHom`.
    -- Since `χ = changeLevel hd ξ`, `χ.toUnitHom = ξ.toUnitHom.comp (unitsMap hd)`.
    -- Wait: let `g := Nat.gcd d χ.conductor` (`g ∣ d` and `g ∣ q`)!
    -- Let's prove `ker(unitsMap (g ∣ q)) = ker(unitsMap hd) ⊔ ker(unitsMap hd_c)` on `(ZMod q)ˣ`?
    -- Wait: is there an even directer 5-line proof via CRT / `ZMod.unitsMap` or `gaussSum`?!
    -- YES!! OVER `ℂ`, `DirichletCharacter.factorsThrough_of_gaussSum_ne_zero` + `gaussSum_mulShift`!!
    -- WAIT A SECOND! Look at `gaussSum`: we don't even need `gaussSum`! Look at `ZMod`:
    -- Suppose `u ∈ (ZMod d)ˣ` is in `ker(ZMod.unitsMap (Nat.gcd_dvd_left d χ.conductor))`, i.e., `u ≡ 1 (mod gcd(d, c))`!
    -- By CRT for non-coprime moduli (`u.val ≡ 1 mod gcd(d, c)`), there exists an integer `z` with
    -- `z ≡ u.val (mod d)` AND `z ≡ 1 (mod c)`... wait: is `gcd(z, q) = 1`?!
    -- Let's check! If `z ≡ u.val (mod d)` and `z ≡ 1 (mod c)`, then `gcd(z, d) = gcd(u.val, d) = 1` AND `gcd(z, c) = 1`,
    -- and we only need `gcd(z, q) = 1` (by adjusting `z` mod `lcm(d, c)` at primes `p ∣ q` with `p ∤ lcm(d, c)`, CRT!)!
    have hg_dvd_d : Nat.gcd d χ.conductor ∣ d := Nat.gcd_dvd_left d χ.conductor
    have hg_dvd_c : Nat.gcd d χ.conductor ∣ χ.conductor := Nat.gcd_dvd_right d χ.conductor
    have hd_ne0 : d ≠ 0 := fun h0 => hq_ne0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hd))
    haveI : NeZero d := ⟨hd_ne0⟩
    have hξ_fac_g : ξ.FactorsThrough (Nat.gcd d χ.conductor) := by
      rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hg_dvd_d]
      intro u hu
      rw [MonoidHom.mem_ker] at hu ⊢
      -- `u : (ZMod d)ˣ` maps to `1` in `(ZMod g)ˣ`, so `g ∣ (u.val.val + d - 1)` or `(g : ℤ) ∣ (u.val.val - 1 : ℤ)`!
      let g := Nat.gcd d χ.conductor
      let c := χ.conductor
      have hc_ne0 : c ≠ 0 := DirichletCharacter.conductor_ne_zero χ hq_ne0
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left c (Nat.pos_of_ne_zero hd_ne0)
      have hu_g : ((u : ZMod d).val : ZMod g) = (1 : ZMod g) := by
        have h1 : (ZMod.unitsMap hg_dvd_d u : ZMod g) = (1 : ZMod g) := by rw [hu, Units.val_one]
        simpa [ZMod.unitsMap_def] using h1
      have hdvd_g : (g : ℤ) ∣ (((u : ZMod d).val : ℤ) - 1) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        push_cast
        exact hu_g.symm
      rcases hdvd_g with ⟨k, hk⟩
      -- By Bezout, `g = d * x + c * y` in `ℤ`: `k * g = d * (k * x) + c * (k * y)`.
      -- Put `z₀ : ℤ := 1 + c * (k * y) = u.val.val - d * (k * x)`!
      -- Then `z₀ ≡ 1 (mod c)` AND `z₀ ≡ u.val.val (mod d)`!
      have hbez : (g : ℤ) = (d : ℤ) * Nat.gcdA d c + (c : ℤ) * Nat.gcdB d c :=
        Nat.gcd_eq_gcd_ab d c
      let z₀ : ℤ := 1 + (c : ℤ) * (k * Nat.gcdB d c)
      have hz₀_mod_c : (z₀ : ZMod c) = 1 := by
        dsimp [z₀]; push_cast; simp
      have hz₀_mod_d : (z₀ : ZMod d) = (u : ZMod d) := by
        have hdiff : z₀ - ((u : ZMod d).val : ℤ) = -(d : ℤ) * (k * Nat.gcdA d c) := by
          dsimp [z₀]
          calc 1 + (c : ℤ) * (k * Nat.gcdB d c) - ((u : ZMod d).val : ℤ)
              = -(k * (g : ℤ)) + (c : ℤ) * (k * Nat.gcdB d c) := by linarith [hk]
            _ = -(k * ((d : ℤ) * Nat.gcdA d c + (c : ℤ) * Nat.gcdB d c)) +
                  (c : ℤ) * (k * Nat.gcdB d c) := by rw [hbez]
            _ = -(d : ℤ) * (k * Nat.gcdA d c) := by ring
        have hdvd_d : (d : ℤ) ∣ (z₀ - ((u : ZMod d).val : ℤ)) :=
          ⟨-(k * Nat.gcdA d c), by linarith [hdiff]⟩
        have hcast := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hdvd_d
        rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hcast
        exact hcast.symm
      -- Now lift `z₀` modulo `L := Nat.lcm d c` (`L ∣ q`) to a unit `w ∈ (ZMod q)ˣ`!
      let L := Nat.lcm d c
      have hL_dvd_q : L ∣ q := Nat.lcm_dvd hd hd_c
      have hL_ne0 : L ≠ 0 := fun h0 => hq_ne0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hL_dvd_q))
      haveI : NeZero L := ⟨hL_ne0⟩
      have hz₀_unit_L : IsUnit (z₀ : ZMod L) := by
        -- Any prime `p ∣ L = lcm(d, c)` divides `d` or `c`; in either case `(z₀ : ZMod p)` is a unit!
        rw [← ZMod.natCast_zmod_val (z₀ : ZMod L), ZMod.isUnit_iff_coprime]
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        let p := (Nat.gcd (z₀ : ZMod L).val L).minFac
        have hp_pr : Nat.Prime p := Nat.minFac_prime hne1
        have hp_dvd : p ∣ Nat.gcd (z₀ : ZMod L).val L := Nat.minFac_dvd _
        have hp_z : p ∣ (z₀ : ZMod L).val := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
        have hp_L : p ∣ L := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
        haveI : Fact p.Prime := ⟨hp_pr⟩
        have hp_dc : p ∣ d ∨ p ∣ c :=
          hp_pr.prime.2.2 d c (dvd_trans hp_L (Nat.lcm_dvd_mul d c))
        have hz_zero_p : (z₀ : ZMod p) = 0 := by
          have h1 : (ZMod.castHom (dvd_trans hp_L (dvd_refl L)) (ZMod p)) (z₀ : ZMod L) = (z₀ : ZMod p) := by
            simp
          rw [← h1, ← ZMod.natCast_zmod_val (z₀ : ZMod L), map_natCast]
          exact (ZMod.natCast_eq_zero_iff _ _).mpr hp_z
        rcases hp_dc with hpd | hpc
        · have hmap : (ZMod.castHom hpd (ZMod p)) (z₀ : ZMod d) = (z₀ : ZMod p) := by simp
          rw [hz₀_mod_d] at hmap
          have hu_p : IsUnit ((ZMod.castHom hpd (ZMod p)) (u : ZMod d)) := u.isUnit.map _
          rw [hmap, hz_zero_p] at hu_p
          exact not_isUnit_zero hu_p
        · have hmap : (ZMod.castHom hpc (ZMod p)) (z₀ : ZMod c) = (z₀ : ZMod p) := by simp
          rw [hz₀_mod_c, map_one] at hmap
          rw [← hmap] at hz_zero_p
          exact one_ne_zero hz_zero_p
      obtain ⟨w, hw⟩ := ZMod.unitsMap_surjective hL_dvd_q hz₀_unit_L.unit
      -- Check `ZMod.unitsMap hd w = u` and `ZMod.unitsMap hd_c w = 1`!
      have hw_d : ZMod.unitsMap hd w = u := by
        have hcomp : ZMod.unitsMap hd w = ZMod.unitsMap (Nat.dvd_lcm_left d c) (ZMod.unitsMap hL_dvd_q w) := by
          rw [← MonoidHom.comp_apply, ← ZMod.unitsMap_comp]
        rw [hcomp, hw]
        ext
        simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec,
          map_intCast]
        exact hz₀_mod_d
      have hw_c : ZMod.unitsMap hd_c w = 1 := by
        have hcomp : ZMod.unitsMap hd_c w = ZMod.unitsMap (Nat.dvd_lcm_right d c) (ZMod.unitsMap hL_dvd_q w) := by
          rw [← MonoidHom.comp_apply, ← ZMod.unitsMap_comp]
        rw [hcomp, hw]
        ext
        simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec,
          map_intCast, Units.val_one]
        exact hz₀_mod_c
      -- Evaluate `χ.toUnitHom w` in two ways!
      have hχw_1 : χ.toUnitHom w = 1 := by
        rw [hχ₀, DirichletCharacter.changeLevel_toUnitHom, MonoidHom.comp_apply, hw_c, map_one]
      have hχw_2 : χ.toUnitHom w = ξ.toUnitHom u := by
        change (DirichletCharacter.changeLevel hd ξ).toUnitHom w = ξ.toUnitHom u
        rw [DirichletCharacter.changeLevel_toUnitHom, MonoidHom.comp_apply, hw_d]
      exact hχw_2.symm.trans hχw_1
    have hd_le_g : d ≤ Nat.gcd d χ.conductor := by
      have hcond_ξ : ξ.conductor = d := by
        rwa [DirichletCharacter.isPrimitive_def] at hprim
      conv_lhs => rw [← hcond_ξ]
      exact Nat.sInf_le hξ_fac_g
    have hd_le_c : d ≤ χ.conductor :=
      le_trans hd_le_g (Nat.le_of_dvd (Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ hq_ne0)) hg_dvd_c)
    exact le_antisymm h_le hd_le_c
  -- Every `χ : DirichletCharacter ℂ q` equals `changeLevel (conductor_dvd_level χ) χ.primitiveCharacter`!
  have hprim_eq : ∀ χ : DirichletCharacter ℂ q,
      χ = DirichletCharacter.changeLevel (DirichletCharacter.conductor_dvd_level χ) χ.primitiveCharacter :=
    fun χ => Classical.choose_spec (DirichletCharacter.factorsThrough_conductor χ).choose_spec
  -- (1) Bijection on Sigma type `(d ∈ q.divisors.attach) × {ξ : mod d | ξ.IsPrimitive}` → `DirichletCharacter ℂ q`
  have hall :
      (∑ χ : DirichletCharacter ℂ q, f χ) =
        ∑ d ∈ q.divisors.attach,
          ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d.1)).filter
              DirichletCharacter.IsPrimitive,
            f (DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors d.2) ξ) := by
    rw [← Finset.sum_sigma q.divisors.attach
      (fun d => (Finset.univ : Finset (DirichletCharacter ℂ d.1)).filter
        DirichletCharacter.IsPrimitive)
      (fun p => f (DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors p.1.2) p.2))]
    symm
    refine Finset.sum_bij
      (fun p _ => DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors p.1.2) p.2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨⟨d₁, hd₁⟩, ξ₁⟩ h₁ ⟨⟨d₂, hd₂⟩, ξ₂⟩ h₂ heq
      dsimp only at heq
      have hp₁ : ξ₁.IsPrimitive := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).2).2
      have hp₂ : ξ₂.IsPrimitive := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).2).2
      have hd_eq : d₁ = d₂ := by
        rw [← hcond_change (Nat.dvd_of_mem_divisors hd₁) hp₁, heq,
          hcond_change (Nat.dvd_of_mem_divisors hd₂) hp₂]
      subst hd_eq
      have hsub : (⟨d₁, hd₁⟩ : {x // x ∈ q.divisors}) = ⟨d₁, hd₂⟩ := rfl
      have hξ_eq : ξ₁ = ξ₂ :=
        DirichletCharacter.changeLevel_injective (Nat.dvd_of_mem_divisors hd₁) heq
      subst hξ_eq
      rfl
    · intro χ _
      have hmem_div : χ.conductor ∈ q.divisors :=
        Nat.mem_divisors.mpr ⟨DirichletCharacter.conductor_dvd_level χ, hq_ne0⟩
      refine ⟨⟨⟨χ.conductor, hmem_div⟩, χ.primitiveCharacter⟩, ?_, (hprim_eq χ).symm⟩
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_attach _ _,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, DirichletCharacter.primitiveCharacter_isPrimitive χ⟩⟩
  refine ⟨hall, ?_⟩
  -- (2) Non-principal characters `χ ≠ 1` correspond to `1 < d.1`
  rw [← Finset.sum_sigma (q.divisors.attach.filter (fun d => 1 < d.1))
    (fun d => (Finset.univ : Finset (DirichletCharacter ℂ d.1)).filter
      DirichletCharacter.IsPrimitive)
    (fun p => f (DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors p.1.2) p.2))]
  symm
  refine Finset.sum_bij
    (fun p _ => DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors p.1.2) p.2)
    ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨d, hd⟩, ξ⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hd_gt1, hξ_pr⟩
    have hgt1 : 1 < d := (Finset.mem_filter.mp hd_gt1).2
    have hprim : ξ.IsPrimitive := (Finset.mem_filter.mp hξ_pr).2
    have hne1 : DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors hd) ξ ≠ 1 := by
      intro h1
      have hc1 : (DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors hd) ξ).conductor = 1 :=
        (DirichletCharacter.eq_one_iff_conductor_eq_one hq_ne0).mp h1
      rw [hcond_change (Nat.dvd_of_mem_divisors hd) hprim] at hc1
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1⟩
  · rintro ⟨⟨d₁, hd₁⟩, ξ₁⟩ h₁ ⟨⟨d₂, hd₂⟩, ξ₂⟩ h₂ heq
    dsimp only at heq
    have hp₁ : ξ₁.IsPrimitive := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).2).2
    have hp₂ : ξ₂.IsPrimitive := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).2).2
    have hd_eq : d₁ = d₂ := by
      rw [← hcond_change (Nat.dvd_of_mem_divisors hd₁) hp₁, heq,
        hcond_change (Nat.dvd_of_mem_divisors hd₂) hp₂]
    subst hd_eq
    have hξ_eq : ξ₁ = ξ₂ :=
      DirichletCharacter.changeLevel_injective (Nat.dvd_of_mem_divisors hd₁) heq
    subst hξ_eq
    rfl
  · intro χ hχ
    have hne1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
    have hc_ne1 : χ.conductor ≠ 1 := fun hc =>
      hne1 ((DirichletCharacter.eq_one_iff_conductor_eq_one hq_ne0).mpr hc)
    have hc_ne0 : χ.conductor ≠ 0 := DirichletCharacter.conductor_ne_zero χ hq_ne0
    have hc_gt1 : 1 < χ.conductor := by omega
    have hmem_div : χ.conductor ∈ q.divisors :=
      Nat.mem_divisors.mpr ⟨DirichletCharacter.conductor_dvd_level χ, hq_ne0⟩
    refine ⟨⟨⟨χ.conductor, hmem_div⟩, χ.primitiveCharacter⟩, ?_, (hprim_eq χ).symm⟩
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc_gt1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, DirichletCharacter.primitiveCharacter_isPrimitive χ⟩⟩

/-- **Elementary `ZMod q` Unit Square-Root Multiplicity Bound**:
For every modulus `q ≥ 1` (`[NeZero q]`) and every unit `u : (ZMod q)ˣ`, the number of square roots
`{r : ZMod q | r ^ 2 = (u : ZMod q)}` is at most `2 * q.divisors.card`. -/
lemma card_zmod_sq_eq_unit_le_two_divisors {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    ((Finset.univ : Finset (ZMod q)).filter (fun r => r ^ 2 = (u : ZMod q))).card ≤
      2 * q.divisors.card := by
  have hq_pos : 0 < q := NeZero.pos q
  let R := (Finset.univ : Finset (ZMod q)).filter (fun r => r ^ 2 = (u : ZMod q))
  by_cases hR : R.Nonempty
  · obtain ⟨r₀, hr₀_mem⟩ := hR
    have hr₀_sq : r₀ ^ 2 = (u : ZMod q) := (Finset.mem_filter.mp hr₀_mem).2
    have hr₀_unit : IsUnit r₀ := by
      refine isUnit_of_mul_isUnit_left (y := r₀) ?_
      rw [← sq, hr₀_sq]; exact u.isUnit
    have hcop_r₀ : Nat.Coprime r₀.val q := (ZMod.isUnit_iff_coprime r₀.val q).mp (by simpa using hr₀_unit)
    -- For every `r ∈ R`, let `s(r) = (r - r₀).val < q` and `d(r) = Nat.gcd q (s(r)) ∈ q.divisors`.
    let sOf : ZMod q → ℕ := fun r => (r - r₀).val
    let dOf : ZMod q → ℕ := fun r => Nat.gcd q (sOf r)
    have hprop : ∀ r ∈ R,
        dOf r ∈ q.divisors ∧
        q ≤ 2 * Nat.lcm (dOf r) (q / dOf r) ∧
        (q / dOf r) ∣ (2 * r₀.val + sOf r) := by
      intro r hr
      have hr_sq : r ^ 2 = (u : ZMod q) := (Finset.mem_filter.mp hr).2
      have hprod_z : ((sOf r : ℕ) : ZMod q) * ((2 * r₀.val + sOf r : ℕ) : ZMod q) = 0 := by
        dsimp [sOf]
        push_cast
        simp only [ZMod.natCast_zmod_val]
        calc (r - r₀) * (2 * r₀ + (r - r₀)) = r ^ 2 - r₀ ^ 2 := by ring
          _ = (u : ZMod q) - (u : ZMod q) := by rw [hr_sq, hr₀_sq]
          _ = 0 := sub_self _
      rw [← Nat.cast_mul] at hprod_z
      have hq_dvd_prod : q ∣ sOf r * (2 * r₀.val + sOf r) :=
        (ZMod.natCast_eq_zero_iff _ _).mp hprod_z
      let d := dOf r
      have hd_dvd_q : d ∣ q := Nat.gcd_dvd_left q (sOf r)
      have hd_dvd_s : d ∣ sOf r := Nat.gcd_dvd_right q (sOf r)
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_q hq_pos
      have hd_mem : d ∈ q.divisors := Nat.mem_divisors.mpr ⟨hd_dvd_q, NeZero.ne q⟩
      let e := q / d
      let s' := sOf r / d
      have hq_de : d * e = q := Nat.mul_div_cancel' hd_dvd_q
      have hs_ds : d * s' = sOf r := Nat.mul_div_cancel' hd_dvd_s
      have hcop_es : Nat.Coprime e s' := Nat.coprime_div_gcd_div_gcd hd_pos
      have he_dvd_mul : e ∣ s' * (2 * r₀.val + sOf r) := by
        have h1 : d * e ∣ d * (s' * (2 * r₀.val + sOf r)) := by
          have heq : d * (s' * (2 * r₀.val + sOf r)) = sOf r * (2 * r₀.val + sOf r) := by
            rw [← mul_assoc, hs_ds]
          rw [hq_de, heq]; exact hq_dvd_prod
        exact (mul_dvd_mul_iff_left (Nat.ne_of_gt hd_pos)).mp h1
      have he_dvd_lin : e ∣ (2 * r₀.val + sOf r) := hcop_es.dvd_of_dvd_mul_left he_dvd_mul
      -- Bound `g := Nat.gcd d e ≤ 2`
      let g := Nat.gcd d e
      have hg_s : g ∣ sOf r := dvd_trans (Nat.gcd_dvd_left d e) hd_dvd_s
      have hg_lin : g ∣ (2 * r₀.val + sOf r) := dvd_trans (Nat.gcd_dvd_right d e) he_dvd_lin
      have hg_2r : g ∣ 2 * r₀.val := (Nat.dvd_add_iff_left hg_s).mpr hg_lin
      have hcop_gr : Nat.Coprime g r₀.val :=
        (hcop_r₀.symm.coprime_dvd_left hd_dvd_q).coprime_dvd_left (Nat.gcd_dvd_left d e)
      have hg_2 : g ∣ 2 := hcop_gr.dvd_of_dvd_mul_right hg_2r
      have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by omega) hg_2
      have hde_lcm : g * Nat.lcm d e = q := by
        rw [Nat.gcd_mul_lcm d e, hq_de]
      have hq_le_2lcm : q ≤ 2 * Nat.lcm d e := by
        rw [← hde_lcm]
        exact Nat.mul_le_mul_right _ hg_le2
      exact ⟨hd_mem, hq_le_2lcm, he_dvd_lin⟩
    -- Each fiber `{r ∈ R | dOf r = d}` has cardinality at most `2`!
    have hfiber_le2 : ∀ d ∈ q.divisors, (R.filter (fun r => dOf r = d)).card ≤ 2 := by
      intro d _
      let F := R.filter (fun r => dOf r = d)
      by_cases hF : F.Nonempty
      · -- Pick the element `r_min ∈ F` minimizing `sOf r`!
        obtain ⟨s_min, hs_min_mem, hs_min_le⟩ :
            ∃ s_min ∈ F.image sOf, ∀ s ∈ F.image sOf, s_min ≤ s :=
          ⟨(F.image sOf).min' (hF.image sOf), Finset.min'_mem _ _,
            fun s hs => Finset.min'_le _ s hs⟩
        obtain ⟨r₁, hr₁_F, hr₁_s⟩ := Finset.mem_image.mp hs_min_mem
        let L := Nat.lcm d (q / d)
        -- Map `F → Fin 2` by `if sOf r = s_min then 0 else 1` and show it is injective!
        have hinj : Set.InjOn (fun r : ZMod q => if sOf r = s_min then (0 : Fin 2) else 1) (F : Set (ZMod q)) := by
          intro a ha b hb hbit
          dsimp only at hbit
          have ha_F : a ∈ F := Finset.mem_coe.mp ha
          have hb_F : b ∈ F := Finset.mem_coe.mp hb
          have ha_R : a ∈ R := (Finset.mem_filter.mp ha_F).1
          have hb_R : b ∈ R := (Finset.mem_filter.mp hb_F).1
          have had : dOf a = d := (Finset.mem_filter.mp ha_F).2
          have hbd : dOf b = d := (Finset.mem_filter.mp hb_F).2
          -- Show for any `x ∈ F`, either `sOf x = s_min` or `sOf x = s_min + L`!
          have htwo_vals : ∀ x ∈ F, sOf x = s_min ∨ sOf x = s_min + L := by
            intro x hx_F
            have hx_R : x ∈ R := (Finset.mem_filter.mp hx_F).1
            have hxd : dOf x = d := (Finset.mem_filter.mp hx_F).2
            have hle_x : s_min ≤ sOf x := hs_min_le (sOf x) (Finset.mem_image_of_mem sOf hx_F)
            have hd_s1 : d ∣ s_min := hr₁_s ▸ (Finset.mem_filter.mp hr₁_F).2 ▸ Nat.gcd_dvd_right q (sOf r₁)
            have hd_sx : d ∣ sOf x := hxd ▸ Nat.gcd_dvd_right q (sOf x)
            have hd_diff : d ∣ (sOf x - s_min) := Nat.dvd_sub hd_sx hd_s1
            have he_s1 : (q / d) ∣ (2 * r₀.val + s_min) := by
              rw [← hr₁_s, ← (Finset.mem_filter.mp hr₁_F).2]
              exact (hprop r₁ (Finset.mem_filter.mp hr₁_F).1).2.2
            have he_sx : (q / d) ∣ (2 * r₀.val + sOf x) := by
              rw [← hxd]
              exact (hprop x hx_R).2.2
            have hsub_eq : (2 * r₀.val + sOf x) - (2 * r₀.val + s_min) = sOf x - s_min := by omega
            have he_diff : (q / d) ∣ (sOf x - s_min) := hsub_eq ▸ Nat.dvd_sub he_sx he_s1
            have hL_diff : L ∣ (sOf x - s_min) := Nat.lcm_dvd hd_diff he_diff
            rcases hL_diff with ⟨t, ht⟩
            have hq_le_2L : q ≤ 2 * L := by
              dsimp only [L]; rw [← hxd]; exact (hprop x hx_R).2.1
            have hsx_lt : sOf x < q := ZMod.val_lt _
            rcases t with _ | _ | t'
            · left; omega
            · right; omega
            · exfalso
              have : sOf x - s_min ≥ 2 * L := by rw [ht]; nlinarith
              omega
          have hs_eq : sOf a = sOf b := by
            rcases htwo_vals a ha_F with ha0 | ha1 <;> rcases htwo_vals b hb_F with hb0 | hb1
            · rw [ha0, hb0]
            · rw [if_pos ha0] at hbit
              by_cases hL0 : L = 0
              · rw [ha0, hb1, hL0, add_zero]
              · have hne : sOf b ≠ s_min := by omega
                rw [if_neg hne] at hbit
                exact absurd hbit (by decide)
            · rw [if_pos hb0] at hbit
              by_cases hL0 : L = 0
              · rw [ha1, hb0, hL0, add_zero]
              · have hne : sOf a ≠ s_min := by omega
                rw [if_neg hne] at hbit
                exact absurd hbit (by decide)
            · rw [ha1, hb1]
          have hval_eq : ((a - r₀).val : ZMod q) = ((b - r₀).val : ZMod q) := by
            dsimp [sOf] at hs_eq; rw [hs_eq]
          simp only [ZMod.natCast_zmod_val] at hval_eq
          exact sub_left_inj.mp hval_eq
        have hcard := Finset.card_le_card_of_injOn
          (t := (Finset.univ : Finset (Fin 2)))
          (fun r => if sOf r = s_min then (0 : Fin 2) else 1)
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
        simpa using hcard
      · change F.card ≤ 2
        rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty]; omega
    -- Partition `R` by `dOf r ∈ q.divisors`
    have hR_part : R.card = ∑ d ∈ q.divisors, (R.filter (fun r => dOf r = d)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext r
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hr => ⟨dOf r, (hprop r hr).1, hr, rfl⟩, fun ⟨_, _, hr, _⟩ => hr⟩
      · intro d₁ _ d₂ _ hne
        exact Finset.disjoint_filter.mpr fun r _ h1 h2 => hne (h1.symm.trans h2)
    calc R.card = ∑ d ∈ q.divisors, (R.filter (fun r => dOf r = d)).card := hR_part
      _ ≤ ∑ _d ∈ q.divisors, 2 := Finset.sum_le_sum hfiber_le2
      _ = 2 * q.divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · change R.card ≤ 2 * q.divisors.card
    rw [Finset.not_nonempty_iff_eq_empty.mp hR, Finset.card_empty]; omega

/-- Elementary divisor-harmonic bound `∑_{1 ≤ q ≤ M} d(q) / q ≤ (1 + ln M)^2` (`M ≥ 1`). -/
lemma sum_divisors_card_div_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ q ∈ Finset.Icc 1 M, (q.divisors.card : ℝ) / (q : ℝ)) ≤
      (1 + Real.log (M : ℝ)) ^ 2 := by
  -- First recall `∑_{1 ≤ m ≤ M} 1 / m ≤ 1 + ln M`
  have hharm : (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
    induction M with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · simp
      · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm_pos_r : (0 : ℝ) < (m : ℝ) := by positivity
        -- `1 / (m + 1) ≤ ln(m + 1) - ln m` from `Real.log_le_sub_one_of_pos (m / (m + 1))`
        have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos_r hm1_pos)
          rw [Real.log_div (ne_of_gt hm_pos_r) (ne_of_gt hm1_pos)] at h1
          have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp; ring
          rw [h2] at h1
          linarith
        linarith [ih hm_pos, hstep]
  -- Expand `(q.divisors.card : ℝ) / q = ∑_{d ∈ q.divisors} (1 / d) * (1 / (q / d))`
  have hdouble :
      (∑ q ∈ Finset.Icc 1 M, (q.divisors.card : ℝ) / (q : ℝ)) ≤
        ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
          ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) := by
    have hpt : ∀ q ∈ Finset.Icc 1 M,
        (q.divisors.card : ℝ) / (q : ℝ) =
          ∑ d ∈ q.divisors, ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / ((q / d : ℕ) : ℝ)) := by
      intro q hq
      have hq_pos : 0 < q := (Finset.mem_Icc.mp hq).1
      have hterm : ∀ d ∈ q.divisors,
          ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / ((q / d : ℕ) : ℝ)) = (1 : ℝ) / (q : ℝ) := by
        intro d hd
        have hd_eq : d * (q / d) = q := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        rw [one_div_mul_one_div, ← Nat.cast_mul, hd_eq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [Finset.sum_congr rfl hpt,
      ← Finset.sum_sigma (Finset.Icc 1 M) (fun q => q.divisors)
        (fun x => ((1 : ℝ) / (x.2 : ℝ)) * ((1 : ℝ) / ((x.1 / x.2 : ℕ) : ℝ)))]
    refine le_trans (le_of_eq ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (s := (Finset.Icc 1 M).sigma (fun q => q.divisors) |>.image
          (fun x => (x.2, x.1 / x.2)))
        (t := Finset.Icc 1 M ×ˢ Finset.Icc 1 M)
        ?_ (fun _ _ _ => mul_nonneg (by positivity) (by positivity)))
    · symm
      refine Finset.sum_image ?_
      rintro ⟨q₁, d₁⟩ h₁ ⟨q₂, d₂⟩ h₂ heq
      dsimp only at heq
      have hfst : d₁ = d₂ := congrArg Prod.fst heq
      have hsnd : q₁ / d₁ = q₂ / d₂ := congrArg Prod.snd heq
      have hq₁ : d₁ * (q₁ / d₁) = q₁ :=
        Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp h₁).2)
      have hq₂ : d₂ * (q₂ / d₂) = q₂ :=
        Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp h₂).2)
      have hq_eq : q₁ = q₂ := by rw [← hq₁, ← hq₂, hsnd, hfst]
      subst hq_eq hfst; rfl
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨⟨q, d⟩, hqd, rfl⟩
      rcases Finset.mem_sigma.mp hqd with ⟨hq_icc, hd_div⟩
      rcases Finset.mem_Icc.mp hq_icc with ⟨hq1, hqM⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd_div
      have hd_le_q : d ≤ q := Nat.le_of_dvd hq1 (Nat.dvd_of_mem_divisors hd_div)
      have he_eq : d * (q / d) = q := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd_div)
      have he_pos : 1 ≤ q / d := by
        rcases Nat.eq_zero_or_pos (q / d) with he0 | hpos
        · rw [he0, mul_zero] at he_eq; omega
        · exact hpos
      have he_le_q : q / d ≤ q := Nat.div_le_self q d
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd_pos, le_trans hd_le_q hqM⟩,
         Finset.mem_Icc.mpr ⟨he_pos, le_trans he_le_q hqM⟩⟩
  have hprod_sq :
      (∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
        ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ))) =
      (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ)) ^ 2 := by
    rw [Finset.sum_product, sq, Finset.sum_mul_sum]
  rw [hprod_sq] at hdouble
  exact le_trans hdouble
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hharm 2)

/-- Maximum progression difference `max_{1 ≤ a ≤ q, (a, q) = 1} |ψ(Y; q, a) - θ(Y; q, a)|` (`0` at `q = 0`). -/
def maxPsiSubThetaAP (Y : ℝ) (q : ℕ) : ℝ :=
  if hq : 1 ≤ q then
    (coprimeResidueFinset q).sup' ⟨1, one_mem_coprimeResidueFinset hq⟩
      (fun a => |mellendijkChebyPsi Y (a : ZMod q) - chebyshevThetaAP Y q a|)
  else 0

/-- Pointwise modulus prime-power discrepancy bound: for `2 ≤ Y` and `1 ≤ q` with `(q : ℝ) ≤ √Y`,
`maxPsiSubThetaAP Y q ≤ 4 * √Y * ln Y * (d(q) / q) + 2 * Y^(1 / 3) * (1 + ln Y)^2`. -/
lemma maxPsiSubThetaAP_le {Y : ℝ} {q : ℕ}
    (hY : 2 ≤ Y) (hq : 1 ≤ q) (hq_sqrt : (q : ℝ) ≤ Real.sqrt Y) :
    maxPsiSubThetaAP Y q ≤
      4 * Real.sqrt Y * Real.log Y * ((q.divisors.card : ℝ) / (q : ℝ)) +
        2 * Y ^ (1 / 3 : ℝ) * (1 + Real.log Y) ^ 2 := by
  haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hY_pos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  have h1_log_pos : 0 < 1 + Real.log Y := by linarith
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  unfold maxPsiSubThetaAP
  rw [dif_pos hq]
  refine Finset.sup'_le _ _ fun a ha_mem => ?_
  have ha_cop : Nat.Coprime a q := (Finset.mem_filter.mp ha_mem).2
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime a ha_cop
  have hu_coe : (u : ZMod q) = (a : ZMod q) := ZMod.coe_unitOfCoprime a ha_cop
  -- Express `mellendijkChebyPsi Y (a : ZMod q) - chebyshevThetaAP Y q a` as the sum over non-primes!
  have hIoc_eq : Finset.Ioc 0 (Nat.floor Y) = Finset.Icc 1 (Nat.floor Y) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have hmod_iff : ∀ n : ℕ, ((n : ZMod q) = (a : ZMod q)) ↔ n % q = a % q := by
    intro n; exact ZMod.natCast_eq_natCast_iff' n a q
  have hdiff_eq :
      mellendijkChebyPsi Y (a : ZMod q) - chebyshevThetaAP Y q a =
        ∑ n ∈ (Finset.Icc 1 (Nat.floor Y)).filter
            (fun (n : ℕ) => ¬ Nat.Prime n ∧ (n : ZMod q) = (a : ZMod q) ∧
              ArithmeticFunction.vonMangoldt n ≠ 0),
          ArithmeticFunction.vonMangoldt n := by
    unfold mellendijkChebyPsi chebyshevThetaAP
    rw [hIoc_eq]
    let S_all := (Finset.Icc 1 (Nat.floor Y)).filter (fun (n : ℕ) => (n : ZMod q) = (a : ZMod q))
    have hsplit := (Finset.sum_filter_add_sum_filter_not S_all Nat.Prime
      (fun n => ArithmeticFunction.vonMangoldt n)).symm
    have hpr_eq :
        (∑ n ∈ S_all.filter Nat.Prime, ArithmeticFunction.vonMangoldt n) =
          ∑ p ∈ (Finset.Icc 1 (Nat.floor Y)).filter (fun p => Nat.Prime p ∧ p % q = a % q),
            Real.log (p : ℝ) := by
      have hset : S_all.filter Nat.Prime =
          (Finset.Icc 1 (Nat.floor Y)).filter (fun p => Nat.Prime p ∧ p % q = a % q) := by
        ext p
        simp only [S_all, Finset.mem_filter, hmod_iff]
        tauto
      rw [hset]
      exact Finset.sum_congr rfl fun p hp =>
        ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1
    rw [hsplit, hpr_eq, add_sub_cancel_left]
    -- Drop `Λ(n) = 0` terms from `S_all.filter (fun n => ¬ Nat.Prime n)`
    symm
    have hset2 :
        (Finset.Icc 1 (Nat.floor Y)).filter
          (fun (n : ℕ) => ¬ Nat.Prime n ∧ (n : ZMod q) = (a : ZMod q) ∧
            ArithmeticFunction.vonMangoldt n ≠ 0) =
        (S_all.filter (fun n => ¬ Nat.Prime n)).filter
          (fun n => ArithmeticFunction.vonMangoldt n ≠ 0) := by
      ext n; simp only [S_all, Finset.mem_filter]; tauto
    rw [hset2]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
    by_contra hne0
    exact hnot (Finset.mem_filter.mpr ⟨hn, hne0⟩)
  let NP := (Finset.Icc 1 (Nat.floor Y)).filter
    (fun (n : ℕ) => ¬ Nat.Prime n ∧ (n : ZMod q) = (a : ZMod q) ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have hdiff_nn : 0 ≤ mellendijkChebyPsi Y (a : ZMod q) - chebyshevThetaAP Y q a := by
    rw [hdiff_eq]
    exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hdiff_le_card :
      |mellendijkChebyPsi Y (a : ZMod q) - chebyshevThetaAP Y q a| ≤
        (NP.card : ℝ) * Real.log Y := by
    rw [abs_of_nonneg hdiff_nn, hdiff_eq]
    calc (∑ n ∈ NP, ArithmeticFunction.vonMangoldt n)
        ≤ ∑ _n ∈ NP, Real.log Y := by
          refine Finset.sum_le_sum fun n hn => ?_
          rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1 with ⟨hn1, hnfl⟩
          exact le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_log (Nat.cast_pos.mpr hn1)
              (le_trans (by exact_mod_cast hnfl) (Nat.floor_le (le_of_lt hY_pos))))
      _ = (NP.card : ℝ) * Real.log Y := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Partition `NP` into `NP₂` (prime squares `n = p^2`) and `NP₃` (higher prime powers `p^k`, `k ≥ 3`)
  let SqSet := ((Finset.Icc 1 (Nat.floor (Real.sqrt Y))).filter
    (fun (p : ℕ) => (p : ZMod q) ^ 2 = (u : ZMod q))).image (fun p => p ^ 2)
  let HighGrid := Finset.Icc 1 (Nat.floor (Y ^ (1 / 3 : ℝ))) ×ˢ
    Finset.Icc 3 (Nat.floor (2 * (1 + Real.log Y)))
  let HighSet := HighGrid.image (fun pk : ℕ × ℕ => pk.1 ^ pk.2)
  have hNP_sub : NP ⊆ SqSet ∪ HighSet := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_icc, hnot_pr, hn_mod, hΛ_ne⟩
    have hn_le_Y : (n : ℝ) ≤ Y :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn_icc).2) (Nat.floor_le (le_of_lt hY_pos))
    have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ_ne
    obtain ⟨p, k, hp_pr, hk_pos, hpk⟩ := (isPrimePow_nat_iff n).mp hpp
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt2
      have hk1 : k = 1 := by omega
      rw [← hpk, hk1, pow_one] at hnot_pr
      exact hnot_pr hp_pr
    rcases eq_or_lt_of_le hk_ge2 with rfl | hk_ge3
    · -- `k = 2` (`n = p ^ 2`)
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨?_, ?_⟩, hpk⟩
      · have hp_le_sqrt : (p : ℝ) ≤ Real.sqrt Y := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg p)]
          refine Real.sqrt_le_sqrt ?_
          exact_mod_cast (hpk ▸ (Finset.mem_Icc.mp hn_icc).2 : p ^ 2 ≤ Nat.floor Y).trans
            (Nat.le_refl _) |>.trans (Nat.le_refl _) |> fun h =>
              le_trans (by exact_mod_cast (hpk ▸ (Finset.mem_Icc.mp hn_icc).2 : p ^ 2 ≤ Nat.floor Y))
                (Nat.floor_le (le_of_lt hY_pos))
        exact Finset.mem_Icc.mpr ⟨hp_pr.pos, (Nat.le_floor_iff (Real.sqrt_nonneg Y)).mpr hp_le_sqrt⟩
      · rw [hu_coe, ← hn_mod, ← hpk, Nat.cast_pow]
    · -- `3 ≤ k` (`n = p ^ k`)
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨?_, ?_⟩, hpk⟩
      · have hp3_le : (p : ℝ) ^ 3 ≤ Y := by
          have h1 : p ^ 3 ≤ p ^ k := Nat.pow_le_pow_right hp_pr.pos hk_ge3
          exact le_trans (by exact_mod_cast (hpk ▸ h1 : p ^ 3 ≤ n)) hn_le_Y
        have hp_le_cuberoot : (p : ℝ) ≤ Y ^ (1 / 3 : ℝ) := by
          have h1 : ((p : ℝ) ^ 3) ^ (1 / 3 : ℝ) ≤ Y ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg p) 3) hp3_le (by norm_num)
          rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg p)] at h1
          push_cast at h1
          rwa [show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
        exact Finset.mem_Icc.mpr
          ⟨hp_pr.pos, (Nat.le_floor_iff (Real.rpow_nonneg (le_of_lt hY_pos) _)).mpr hp_le_cuberoot⟩
      · -- `2 ^ k ≤ p ^ k = n ≤ Y ⟹ k ≤ 2 * (1 + ln Y)`
        have h2k_le : (2 : ℝ) ^ k ≤ Y := by
          have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_pr.two_le k
          exact le_trans (by exact_mod_cast (hpk ▸ h1 : 2 ^ k ≤ n)) hn_le_Y
        have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
          have he : Real.exp 1 < (2 : ℝ) ^ 2 :=
            lt_trans Real.exp_one_lt_d9 (by norm_num)
          have hl := Real.log_lt_log (Real.exp_pos 1) he
          rw [Real.log_exp, Real.log_pow] at hl
          push_cast at hl
          linarith
        have hk_le_2log : (k : ℝ) ≤ 2 * (1 + Real.log Y) := by
          have hl := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h2k_le
          rw [Real.log_pow] at hl
          have hmul : (k : ℝ) * (1 / 2) ≤ (k : ℝ) * Real.log 2 :=
            mul_le_mul_of_nonneg_left (le_of_lt hlog2_gt_half) (Nat.cast_nonneg k)
          linarith
        exact Finset.mem_Icc.mpr
          ⟨hk_ge3, (Nat.le_floor_iff (by positivity)).mpr hk_le_2log⟩
  -- Bound `SqSet.card ≤ 4 * √Y * d(q) / q`
  have hSq_card :
      (SqSet.card : ℝ) ≤ 4 * Real.sqrt Y * ((q.divisors.card : ℝ) / (q : ℝ)) := by
    let BaseSq := (Finset.Icc 1 (Nat.floor (Real.sqrt Y))).filter
      (fun (p : ℕ) => (p : ZMod q) ^ 2 = (u : ZMod q))
    let Roots := (Finset.univ : Finset (ZMod q)).filter (fun r => r ^ 2 = (u : ZMod q))
    have hcard_img : SqSet.card ≤ BaseSq.card := Finset.card_image_le
    -- Map `BaseSq → Finset.range (Nat.floor (Real.sqrt Y) / q + 1) ×ˢ Roots` via `m ↦ (m / q, (m : ZMod q))`
    have hinj : BaseSq.card ≤ (Finset.range (Nat.floor (Real.sqrt Y) / q + 1) ×ˢ Roots).card := by
      refine Finset.card_le_card_of_injOn (fun m => (m / q, (m : ZMod q))) ?_ ?_
      · intro m hm
        dsimp only
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hm) with ⟨hm_icc, hm_sq⟩
        have hdiv : m / q ≤ Nat.floor (Real.sqrt Y) / q :=
          Nat.div_le_div_right (Finset.mem_Icc.mp hm_icc).2
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega),
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_sq⟩⟩)
      · intro m₁ hm₁ m₂ hm₂ heq
        dsimp only at heq
        have hdiv_eq : m₁ / q = m₂ / q := congrArg Prod.fst heq
        have hmod_eq : m₁ % q = m₂ % q := by
          have hz : (m₁ : ZMod q).val = (m₂ : ZMod q).val :=
            congrArg ZMod.val (congrArg Prod.snd heq)
          simpa only [ZMod.val_natCast] using hz
        calc m₁ = q * (m₁ / q) + m₁ % q := (Nat.div_add_mod m₁ q).symm
          _ = q * (m₂ / q) + m₂ % q := by rw [hdiv_eq, hmod_eq]
          _ = m₂ := Nat.div_add_mod m₂ q
    rw [Finset.card_product, Finset.card_range] at hinj
    have hnat_le : SqSet.card ≤ (Nat.floor (Real.sqrt Y) / q + 1) * (2 * q.divisors.card) :=
      le_trans hcard_img (le_trans hinj
        (Nat.mul_le_mul_left _ (card_zmod_sq_eq_unit_le_two_divisors u)))
    have hdiv_r : ((Nat.floor (Real.sqrt Y) / q + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt Y / (q : ℝ) := by
      have h1 : ((Nat.floor (Real.sqrt Y) / q : ℕ) : ℝ) ≤ Real.sqrt Y / (q : ℝ) := by
        rw [le_div_iff₀ hq_pos_r]
        have hm : (Nat.floor (Real.sqrt Y) / q) * q ≤ Nat.floor (Real.sqrt Y) :=
          Nat.div_mul_le_self _ _
        exact le_trans (by exact_mod_cast hm) (Nat.floor_le (Real.sqrt_nonneg Y))
      have h2 : (1 : ℝ) ≤ Real.sqrt Y / (q : ℝ) := (one_le_div hq_pos_r).mpr hq_sqrt
      have hc : ((Nat.floor (Real.sqrt Y) / q + 1 : ℕ) : ℝ) =
          ((Nat.floor (Real.sqrt Y) / q : ℕ) : ℝ) + 1 := by push_cast; rfl
      have h2_eq : 2 * Real.sqrt Y / (q : ℝ) =
          Real.sqrt Y / (q : ℝ) + Real.sqrt Y / (q : ℝ) := by ring
      rw [hc, h2_eq]
      linarith
    calc (SqSet.card : ℝ)
        ≤ (((Nat.floor (Real.sqrt Y) / q + 1) * (2 * q.divisors.card) : ℕ) : ℝ) := by
          exact_mod_cast hnat_le
      _ = ((Nat.floor (Real.sqrt Y) / q + 1 : ℕ) : ℝ) * (2 * (q.divisors.card : ℝ)) := by
          push_cast; ring
      _ ≤ (2 * Real.sqrt Y / (q : ℝ)) * (2 * (q.divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiv_r (by positivity)
      _ = 4 * Real.sqrt Y * ((q.divisors.card : ℝ) / (q : ℝ)) := by ring
  -- Bound `HighSet.card ≤ 2 * Y^(1 / 3) * (1 + ln Y)`
  have hHigh_card :
      (HighSet.card : ℝ) ≤ 2 * Y ^ (1 / 3 : ℝ) * (1 + Real.log Y) := by
    have h1 : HighSet.card ≤ HighGrid.card := Finset.card_image_le
    dsimp [HighGrid] at h1
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel] at h1
    have hsub_le : Nat.floor (2 * (1 + Real.log Y)) + 1 - 3 ≤ Nat.floor (2 * (1 + Real.log Y)) := by
      omega
    have h2 : HighSet.card ≤
        Nat.floor (Y ^ (1 / 3 : ℝ)) * Nat.floor (2 * (1 + Real.log Y)) :=
      le_trans h1 (Nat.mul_le_mul_left _ hsub_le)
    calc (HighSet.card : ℝ)
        ≤ ((Nat.floor (Y ^ (1 / 3 : ℝ)) * Nat.floor (2 * (1 + Real.log Y)) : ℕ) : ℝ) := by
          exact_mod_cast h2
      _ = ((Nat.floor (Y ^ (1 / 3 : ℝ)) : ℕ) : ℝ) *
            ((Nat.floor (2 * (1 + Real.log Y)) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (Y ^ (1 / 3 : ℝ)) * (2 * (1 + Real.log Y)) :=
          mul_le_mul
            (Nat.floor_le (Real.rpow_nonneg (le_of_lt hY_pos) _))
            (Nat.floor_le (by positivity))
            (Nat.cast_nonneg _)
            (Real.rpow_nonneg (le_of_lt hY_pos) _)
      _ = 2 * Y ^ (1 / 3 : ℝ) * (1 + Real.log Y) := by ring
  have hNP_card_r : (NP.card : ℝ) ≤ (SqSet.card : ℝ) + (HighSet.card : ℝ) := by
    have hcard_u : NP.card ≤ SqSet.card + HighSet.card :=
      le_trans (Finset.card_le_card hNP_sub) (Finset.card_union_le _ _)
    exact_mod_cast hcard_u
  have hlog_le_1log : Real.log Y ≤ 1 + Real.log Y := by linarith
  calc |mellendijkChebyPsi Y (a : ZMod q) - chebyshevThetaAP Y q a|
      ≤ (NP.card : ℝ) * Real.log Y := hdiff_le_card
    _ ≤ ((SqSet.card : ℝ) + (HighSet.card : ℝ)) * Real.log Y :=
        mul_le_mul_of_nonneg_right hNP_card_r (le_of_lt hlogY_pos)
    _ ≤ (4 * Real.sqrt Y * ((q.divisors.card : ℝ) / (q : ℝ)) +
          2 * Y ^ (1 / 3 : ℝ) * (1 + Real.log Y)) * Real.log Y :=
        mul_le_mul_of_nonneg_right (add_le_add hSq_card hHigh_card) (le_of_lt hlogY_pos)
    _ = 4 * Real.sqrt Y * Real.log Y * ((q.divisors.card : ℝ) / (q : ℝ)) +
          2 * Y ^ (1 / 3 : ℝ) * (1 + Real.log Y) * Real.log Y := by ring
    _ ≤ 4 * Real.sqrt Y * Real.log Y * ((q.divisors.card : ℝ) / (q : ℝ)) +
          2 * Y ^ (1 / 3 : ℝ) * (1 + Real.log Y) * (1 + Real.log Y) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hlog_le_1log
            (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hY_pos) _))
              (le_of_lt h1_log_pos)))
    _ = 4 * Real.sqrt Y * Real.log Y * ((q.divisors.card : ℝ) / (q : ℝ)) +
          2 * Y ^ (1 / 3 : ℝ) * (1 + Real.log Y) ^ 2 := by ring

/-- Summed prime-power discrepancy bound across arithmetic progressions up to `√Y`:
for every `Y ≥ 2` and `1 ≤ M` with `(M : ℝ) ≤ √Y`,
`∑_{1 ≤ q ≤ M} maxPsiSubThetaAP Y q ≤ 6 * Y^(5 / 6) * (1 + ln Y)^3`. -/
lemma sum_psi_sub_theta_AP_le {Y : ℝ} {M : ℕ}
    (hY : 2 ≤ Y) (hM1 : 1 ≤ M) (hM_le : (M : ℝ) ≤ Real.sqrt Y) :
    (∑ q ∈ Finset.Icc 1 M, maxPsiSubThetaAP Y q) ≤
      6 * Y ^ (5 / 6 : ℝ) * (1 + Real.log Y) ^ 3 := by
  have hY_pos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  have h1_log_pos : 0 < 1 + Real.log Y := by linarith
  have hM_log : Real.log (M : ℝ) ≤ Real.log Y :=
    Real.log_le_log (Nat.cast_pos.mpr hM1)
      (le_trans hM_le (by
        have h1 : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt (le_of_lt hY_pos)
        have h2 : (1 : ℝ) ≤ Real.sqrt Y := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hY1
        nlinarith))
  have hdiv_sum :
      (∑ q ∈ Finset.Icc 1 M, (q.divisors.card : ℝ) / (q : ℝ)) ≤ (1 + Real.log Y) ^ 2 :=
    le_trans (sum_divisors_card_div_le hM1)
      (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hM1)))
        (by linarith) 2)
  have hsqrt_le_56 : Real.sqrt Y ≤ Y ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hprod_56 : Real.sqrt Y * Y ^ (1 / 3 : ℝ) = Y ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY_pos]
    norm_num
  calc (∑ q ∈ Finset.Icc 1 M, maxPsiSubThetaAP Y q)
      ≤ ∑ q ∈ Finset.Icc 1 M,
          (4 * Real.sqrt Y * Real.log Y * ((q.divisors.card : ℝ) / (q : ℝ)) +
            2 * Y ^ (1 / 3 : ℝ) * (1 + Real.log Y) ^ 2) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rcases Finset.mem_Icc.mp hq with ⟨hq1, hqM⟩
        exact maxPsiSubThetaAP_le hY hq1 (le_trans (by exact_mod_cast hqM) hM_le)
    _ = (4 * Real.sqrt Y * Real.log Y) *
          (∑ q ∈ Finset.Icc 1 M, (q.divisors.card : ℝ) / (q : ℝ)) +
          (M : ℝ) * (2 * Y ^ (1 / 3 : ℝ) * (1 + Real.log Y) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ (4 * Y ^ (5 / 6 : ℝ) * (1 + Real.log Y)) * (1 + Real.log Y) ^ 2 +
          Real.sqrt Y * (2 * Y ^ (1 / 3 : ℝ) * (1 + Real.log Y) ^ 3) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul
            (mul_le_mul
              (mul_le_mul_of_nonneg_left hsqrt_le_56 (by norm_num))
              (by linarith : Real.log Y ≤ 1 + Real.log Y)
              (le_of_lt hlogY_pos)
              (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hY_pos) _)))
            hdiv_sum
            (Finset.sum_nonneg fun _ _ => by positivity)
            (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hY_pos) _))
              (le_of_lt h1_log_pos))
        · have h1_le_1log : (1 : ℝ) ≤ 1 + Real.log Y := by linarith
          have hpow23 : (1 + Real.log Y) ^ 2 ≤ (1 + Real.log Y) ^ 3 :=
            pow_le_pow_right₀ h1_le_1log (by omega)
          exact mul_le_mul hM_le
            (mul_le_mul_of_nonneg_left hpow23
              (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hY_pos) _)))
            (by positivity)
            (Real.sqrt_nonneg Y)
    _ = 4 * Y ^ (5 / 6 : ℝ) * (1 + Real.log Y) ^ 3 +
          2 * (Real.sqrt Y * Y ^ (1 / 3 : ℝ)) * (1 + Real.log Y) ^ 3 := by ring
    _ = 6 * Y ^ (5 / 6 : ℝ) * (1 + Real.log Y) ^ 3 := by rw [hprod_56]; ring

/-- **Exact Bridge from `MellendijkBombieriVinogradov` (`Challenge.bombieri_vinogradov`) to
`BombieriVinogradovTheorem`**:
Any proof of `Challenge.bombieri_vinogradov` (`MellendijkBombieriVinogradov`, phrased for von
Mangoldt `ψ(y; q, a)`) implies our unweighted prime-progression `BombieriVinogradovTheorem`
(`PrimeThetaDistributionLevel (1 / 2)`). -/
theorem bombieriVinogradov_of_mellendijk_chebyPsi
    (hMBV : MellendijkBombieriVinogradov) :
    BombieriVinogradovTheorem := by
  intro A hA_pos
  let A_nat : ℕ := Nat.ceil A + 1
  have hA_le : A ≤ (A_nat : ℝ) := by
    dsimp [A_nat]; push_cast; linarith [Nat.le_ceil A]
  let B : ℝ := ((A_nat + 3 : ℕ) : ℝ)
  have hB_nn : 0 ≤ B := Nat.cast_nonneg _
  obtain ⟨C_M, hC_M⟩ := hMBV A_nat
  obtain ⟨C_pow, hC_pow_pos, hC_pow_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow (B := A + 3) (by linarith) (by norm_num : (0 : ℝ) < 1 / 6)
  let C_tot : ℝ := max C_M 0 * (3 : ℝ) ^ A_nat + 6 * C_pow + 1
  have hC_tot_pos : 0 < C_tot := by
    dsimp [C_tot]
    have h1 : 0 ≤ max C_M 0 * (3 : ℝ) ^ A_nat := mul_nonneg (le_max_right _ _) (by positivity)
    linarith
  refine ⟨B, hB_nn, C_tot, hC_tot_pos, fun Y hY => ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  have h1_log_ge1 : 1 ≤ 1 + Real.log Y := by linarith
  have h1_log_pos : 0 < 1 + Real.log Y := by linarith
  let Q : ℝ := Y ^ (1 / 2 : ℝ) / (1 + Real.log Y) ^ B
  by_cases hQ1 : 1 ≤ Q
  · -- Nonempty modulus range `1 ≤ Q ≤ √Y / (ln Y)^(A_nat + 3)`
    have hQ_le_sqrt : Q ≤ Real.sqrt Y := by
      dsimp [Q]
      rw [← Real.sqrt_eq_rpow]
      exact div_le_self (Real.sqrt_nonneg Y) (Real.one_le_rpow h1_log_ge1 hB_nn)
    have hQ_le_mell : Q ≤ Real.sqrt Y / (Real.log Y) ^ (A_nat + 3) := by
      dsimp [Q, B]
      rw [← Real.sqrt_eq_rpow, Real.rpow_natCast]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg Y)
        (pow_pos hlogY_pos _)
        (pow_le_pow_left₀ (le_of_lt hlogY_pos) (by linarith) _)
    have hM1 : 1 ≤ Nat.floor Q := (Nat.one_le_floor_iff Q).mpr hQ1
    have hM_sqrt : ((Nat.floor Q : ℕ) : ℝ) ≤ Real.sqrt Y :=
      le_trans (Nat.floor_le (by linarith)) hQ_le_sqrt
    -- Pointwise triangle inequality for each `q ∈ Finset.Icc 1 ⌊Q⌋₊`
    have hpt_q : ∀ q ∈ Finset.Icc 1 (Nat.floor Q),
        maxChebyshevThetaAPError Y q ≤
          maxPsiSubThetaAP Y q +
            (⨆ y ∈ Set.Icc (1 : ℝ) Y, ⨆ u : (ZMod q)ˣ,
              |mellendijkChebyPsi y (u : ZMod q) - y / (Nat.totient q : ℝ)|) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      haveI : NeZero q := ⟨Nat.ne_of_gt hq1⟩
      unfold maxChebyshevThetaAPError maxPsiSubThetaAP
      rw [dif_pos hq1, dif_pos hq1]
      -- Establish `BddAbove` for the outer `ciSup` over `y : ℝ`!
      let UB : ℝ := (∑ n ∈ Finset.Ioc 0 (Nat.floor Y), ArithmeticFunction.vonMangoldt n) + Y
      have hUB_nn : 0 ≤ UB :=
        add_nonneg (Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          (le_of_lt hY_pos)
      have hbdd_inner : ∀ y ∈ Set.Icc (1 : ℝ) Y, ∀ u : (ZMod q)ˣ,
          |mellendijkChebyPsi y (u : ZMod q) - y / (Nat.totient q : ℝ)| ≤ UB := by
        intro y hy u
        have hy_nn : 0 ≤ y := le_trans zero_le_one hy.1
        have hpsi_nn : 0 ≤ mellendijkChebyPsi y (u : ZMod q) :=
          Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
        have hpsi_le : mellendijkChebyPsi y (u : ZMod q) ≤
            ∑ n ∈ Finset.Ioc 0 (Nat.floor Y), ArithmeticFunction.vonMangoldt n := by
          unfold mellendijkChebyPsi
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          intro n hn
          rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1 with ⟨hn0, hny⟩
          exact Finset.mem_Ioc.mpr ⟨hn0, le_trans hny (Nat.floor_mono hy.2)⟩
        have hmain_nn : 0 ≤ y / (Nat.totient q : ℝ) := div_nonneg hy_nn (Nat.cast_nonneg _)
        have hmain_le : y / (Nat.totient q : ℝ) ≤ Y :=
          le_trans (div_le_self hy_nn (by exact_mod_cast Nat.totient_pos.mpr hq1)) hy.2
        dsimp [UB]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hbdd_outer : BddAbove (Set.range fun y : ℝ =>
          ⨆ (_ : y ∈ Set.Icc (1 : ℝ) Y), ⨆ u : (ZMod q)ˣ,
            |mellendijkChebyPsi y (u : ZMod q) - y / (Nat.totient q : ℝ)|) := by
        refine ⟨UB, ?_⟩
        rintro _ ⟨y, rfl⟩
        by_cases hy : y ∈ Set.Icc (1 : ℝ) Y
        · haveI : Nonempty (y ∈ Set.Icc (1 : ℝ) Y) := ⟨hy⟩
          haveI : Nonempty (ZMod q)ˣ := inferInstance
          exact ciSup_le fun _ => ciSup_le fun u => hbdd_inner y hy u
        · simp [hy, hUB_nn]
      refine Finset.sup'_le _ _ fun a ha => ?_
      have ha_cop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
      let u_a : (ZMod q)ˣ := ZMod.unitOfCoprime a ha_cop
      have hu_coe : (u_a : ZMod q) = (a : ZMod q) := ZMod.coe_unitOfCoprime a ha_cop
      have htri :
          |chebyshevThetaAP Y q a - Y / (Nat.totient q : ℝ)| ≤
            |mellendijkChebyPsi Y (a : ZMod q) - chebyshevThetaAP Y q a| +
              |mellendijkChebyPsi Y (u_a : ZMod q) - Y / (Nat.totient q : ℝ)| := by
        rw [hu_coe]
        have h1 := abs_add_le
          (chebyshevThetaAP Y q a - mellendijkChebyPsi Y (a : ZMod q))
          (mellendijkChebyPsi Y (a : ZMod q) - Y / (Nat.totient q : ℝ))
        have h2 : (chebyshevThetaAP Y q a - mellendijkChebyPsi Y (a : ZMod q)) +
            (mellendijkChebyPsi Y (a : ZMod q) - Y / (Nat.totient q : ℝ)) =
            chebyshevThetaAP Y q a - Y / (Nat.totient q : ℝ) := by ring
        rw [h2, abs_sub_comm (chebyshevThetaAP Y q a) (mellendijkChebyPsi Y (a : ZMod q))] at h1
        exact h1
      have hle_diff :
          |mellendijkChebyPsi Y (a : ZMod q) - chebyshevThetaAP Y q a| ≤
            (coprimeResidueFinset q).sup' ⟨1, one_mem_coprimeResidueFinset hq1⟩
              (fun (b : ℕ) => |mellendijkChebyPsi Y (b : ZMod q) - chebyshevThetaAP Y q b|) :=
        Finset.le_sup'
          (f := fun (b : ℕ) => |mellendijkChebyPsi Y (b : ZMod q) - chebyshevThetaAP Y q b|) ha
      have hY_mem : Y ∈ Set.Icc (1 : ℝ) Y := ⟨hY1, le_rfl⟩
      have hle_sup_u :
          |mellendijkChebyPsi Y (u_a : ZMod q) - Y / (Nat.totient q : ℝ)| ≤
            ⨆ u : (ZMod q)ˣ,
              |mellendijkChebyPsi Y (u : ZMod q) - Y / (Nat.totient q : ℝ)| :=
        le_ciSup
          (f := fun u : (ZMod q)ˣ => |mellendijkChebyPsi Y (u : ZMod q) - Y / (Nat.totient q : ℝ)|)
          (Finite.bddAbove_range _) u_a
      have hle_sup_h :
          (⨆ u : (ZMod q)ˣ,
              |mellendijkChebyPsi Y (u : ZMod q) - Y / (Nat.totient q : ℝ)|) ≤
            ⨆ (_ : Y ∈ Set.Icc (1 : ℝ) Y), ⨆ u : (ZMod q)ˣ,
              |mellendijkChebyPsi Y (u : ZMod q) - Y / (Nat.totient q : ℝ)| := by
        exact le_ciSup
          (f := fun _ : Y ∈ Set.Icc (1 : ℝ) Y =>
            ⨆ u : (ZMod q)ˣ, |mellendijkChebyPsi Y (u : ZMod q) - Y / (Nat.totient q : ℝ)|)
          ⟨_, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ hY_mem
      have hle_sup_y :
          (⨆ (_ : Y ∈ Set.Icc (1 : ℝ) Y), ⨆ u : (ZMod q)ˣ,
              |mellendijkChebyPsi Y (u : ZMod q) - Y / (Nat.totient q : ℝ)|) ≤
            ⨆ y ∈ Set.Icc (1 : ℝ) Y, ⨆ u : (ZMod q)ˣ,
              |mellendijkChebyPsi y (u : ZMod q) - y / (Nat.totient q : ℝ)| :=
        le_ciSup
          (f := fun y : ℝ =>
            ⨆ (_ : y ∈ Set.Icc (1 : ℝ) Y), ⨆ u : (ZMod q)ˣ,
              |mellendijkChebyPsi y (u : ZMod q) - y / (Nat.totient q : ℝ)|)
          hbdd_outer Y
      linarith [htri, hle_diff, le_trans hle_sup_u (le_trans hle_sup_h hle_sup_y)]
    -- Combine `sum_psi_sub_theta_AP_le` and `hC_M Y hY Q hQ1 hQ_le_mell`!
    have h1_le_3log : 1 + Real.log Y ≤ 3 * Real.log Y := by
      have he : Real.exp 1 < (2 : ℝ) ^ 2 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hl := Real.log_lt_log (Real.exp_pos 1) he
      rw [Real.log_exp, Real.log_pow] at hl; push_cast at hl
      have hlog2Y : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
      linarith
    have hmell_bound :
        (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
          (⨆ y ∈ Set.Icc (1 : ℝ) Y, ⨆ u : (ZMod q)ˣ,
            |mellendijkChebyPsi y (u : ZMod q) - y / (Nat.totient q : ℝ)|)) ≤
          (max C_M 0 * (3 : ℝ) ^ A_nat) * Y / (1 + Real.log Y) ^ A := by
      have hraw := hC_M Y hY Q hQ1 hQ_le_mell
      have hCM_le : C_M * Y / (Real.log Y) ^ A_nat ≤ max C_M 0 * Y / (Real.log Y) ^ A_nat :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hY_pos))
          (pow_nonneg (le_of_lt hlogY_pos) _)
      have hpow_ratio :
          (1 + Real.log Y) ^ A ≤ (3 : ℝ) ^ A_nat * (Real.log Y) ^ A_nat := by
        calc (1 + Real.log Y) ^ A
            ≤ (1 + Real.log Y) ^ (A_nat : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1_log_ge1 hA_le
          _ = (1 + Real.log Y) ^ A_nat := Real.rpow_natCast _ _
          _ ≤ (3 * Real.log Y) ^ A_nat := pow_le_pow_left₀ (le_of_lt h1_log_pos) h1_le_3log _
          _ = (3 : ℝ) ^ A_nat * (Real.log Y) ^ A_nat := mul_pow _ _ _
      have hquot :
          max C_M 0 * Y / (Real.log Y) ^ A_nat ≤
            (max C_M 0 * (3 : ℝ) ^ A_nat) * Y / (1 + Real.log Y) ^ A := by
        rw [div_le_div_iff₀ (pow_pos hlogY_pos _) (Real.rpow_pos_of_pos h1_log_pos _)]
        calc max C_M 0 * Y * (1 + Real.log Y) ^ A
            ≤ max C_M 0 * Y * ((3 : ℝ) ^ A_nat * (Real.log Y) ^ A_nat) :=
              mul_le_mul_of_nonneg_left hpow_ratio
                (mul_nonneg (le_max_right _ _) (le_of_lt hY_pos))
          _ = (max C_M 0 * (3 : ℝ) ^ A_nat) * Y * (Real.log Y) ^ A_nat := by ring
      exact le_trans hraw (le_trans hCM_le hquot)
    have hpp_bound :
        6 * Y ^ (5 / 6 : ℝ) * (1 + Real.log Y) ^ 3 ≤
          (6 * C_pow) * Y / (1 + Real.log Y) ^ A := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos h1_log_pos _)]
      have hexp3 : (1 + Real.log Y) ^ 3 * (1 + Real.log Y) ^ A = (1 + Real.log Y) ^ (A + 3) := by
        rw [← Real.rpow_natCast (1 + Real.log Y) 3, ← Real.rpow_add h1_log_pos]
        congr 1; push_cast; ring
      have hY_split : Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ) = Y := by
        rw [← Real.rpow_add hY_pos, show (5 / 6 : ℝ) + 1 / 6 = 1 by norm_num, Real.rpow_one]
      calc 6 * Y ^ (5 / 6 : ℝ) * (1 + Real.log Y) ^ 3 * (1 + Real.log Y) ^ A
          = 6 * Y ^ (5 / 6 : ℝ) * ((1 + Real.log Y) ^ 3 * (1 + Real.log Y) ^ A) := by ring
        _ = 6 * Y ^ (5 / 6 : ℝ) * (1 + Real.log Y) ^ (A + 3) := by rw [hexp3]
        _ ≤ 6 * Y ^ (5 / 6 : ℝ) * (C_pow * Y ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hC_pow_bound Y hY1)
              (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hY_pos) _))
        _ = 6 * C_pow * (Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ)) := by ring
        _ = 6 * C_pow * Y := by rw [hY_split]
    calc (∑ q ∈ Finset.Icc 1 (Nat.floor Q), maxChebyshevThetaAPError Y q)
        ≤ (∑ q ∈ Finset.Icc 1 (Nat.floor Q), maxPsiSubThetaAP Y q) +
            (∑ q ∈ Finset.Icc 1 (Nat.floor Q),
              (⨆ y ∈ Set.Icc (1 : ℝ) Y, ⨆ u : (ZMod q)ˣ,
                |mellendijkChebyPsi y (u : ZMod q) - y / (Nat.totient q : ℝ)|)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hpt_q
      _ ≤ 6 * Y ^ (5 / 6 : ℝ) * (1 + Real.log Y) ^ 3 +
            (max C_M 0 * (3 : ℝ) ^ A_nat) * Y / (1 + Real.log Y) ^ A :=
          add_le_add (sum_psi_sub_theta_AP_le hY hM1 hM_sqrt) hmell_bound
      _ ≤ (6 * C_pow) * Y / (1 + Real.log Y) ^ A +
            (max C_M 0 * (3 : ℝ) ^ A_nat) * Y / (1 + Real.log Y) ^ A :=
          add_le_add hpp_bound le_rfl
      _ ≤ C_tot * Y / (1 + Real.log Y) ^ A := by
          dsimp [C_tot]
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by nlinarith)
            (le_of_lt (Real.rpow_pos_of_pos h1_log_pos _))
  · -- Empty modulus range `Q < 1 ⟹ Nat.floor Q = 0`
    push_neg at hQ1
    have hfl0 : Nat.floor Q = 0 := Nat.floor_eq_zero.mpr hQ1
    have hempty : Finset.Icc 1 (Nat.floor Q) = ∅ := by rw [hfl0]; decide
    rw [hempty, Finset.sum_empty]
    exact div_nonneg (mul_nonneg (le_of_lt hC_tot_pos) (le_of_lt hY_pos))
      (le_of_lt (Real.rpow_pos_of_pos h1_log_pos _))

/-- **Bounded Prime Gaps Directly from `MellendijkBombieriVinogradov` (`Challenge.bombieri_vinogradov`)**:
With **zero** other hypotheses, `MellendijkBombieriVinogradov → ∃ Δ : ℕ, BoundedPrimeGaps Δ`. -/
theorem exists_boundedPrimeGaps_of_mellendijkBombieriVinogradov
    (hMBV : MellendijkBombieriVinogradov) :
    ∃ Δ : ℕ, BoundedPrimeGaps Δ :=
  exists_boundedPrimeGaps_of_bombieriVinogradov (bombieriVinogradov_of_mellendijk_chebyPsi hMBV)

/-- **Arbitrary `r`-Prime Clusters (`∀ r ≥ 2`) Directly from `MellendijkBombieriVinogradov`**:
With **zero** other hypotheses, `MellendijkBombieriVinogradov → ∀ r ≥ 2, ∃ Δ, BoundedPrimeClusters r Δ`. -/
theorem boundedPrimeClusters_of_mellendijkBombieriVinogradov
    (hMBV : MellendijkBombieriVinogradov) (r : ℕ) (hr : 2 ≤ r) :
    ∃ Δ : ℕ, BoundedPrimeClusters r Δ :=
  boundedPrimeClusters_of_bombieriVinogradov (bombieriVinogradov_of_mellendijk_chebyPsi hMBV) r hr

/-!
## 2. Unconditional Proof of the Multiplicative Large Sieve Inequality (`C_LS = 10`)
-/

/-- Every Dirichlet character `χ : DirichletCharacter ℂ q` (`[NeZero q]`) maps units to the unit
circle (`Complex.normSq (χ a) = 1` if `IsUnit a`, and `0` otherwise). -/
lemma dirichletCharacter_normSq_apply {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    Complex.normSq (χ a) = if IsUnit a then 1 else 0 := by
  by_cases ha : IsUnit a
  · rw [if_pos ha]
    let m := Fintype.card (ZMod q)ˣ
    have hm_pos : 0 < m := Fintype.card_pos
    have hpow1 : (χ a) ^ m = 1 := by
      rcases ha with ⟨u, rfl⟩
      rw [← map_pow]
      have hu_pow : (u : ZMod q) ^ m = 1 := by
        rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
      rw [hu_pow, map_one]
    have hns_pow : (Complex.normSq (χ a)) ^ m = 1 := by
      rw [← map_pow, hpow1, map_one]
    have hns_nn : 0 ≤ Complex.normSq (χ a) := Complex.normSq_nonneg _
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (Complex.normSq (χ a)) ^ m < 1 ^ m := pow_lt_pow_left₀ hlt hns_nn (Nat.ne_of_gt hm_pos)
      rw [one_pow, hns_pow] at this; exact lt_irrefl _ this
    · have : (1 : ℝ) ^ m < (Complex.normSq (χ a)) ^ m :=
        pow_lt_pow_left₀ hgt zero_le_one (Nat.ne_of_gt hm_pos)
      rw [one_pow, hns_pow] at this; exact lt_irrefl _ this
  · rw [if_neg ha, MulChar.map_nonunit χ ha, map_zero]

/-- **Exact Gauss-Sum Norm-Squared Law for Primitive Dirichlet Characters**:
For **every** modulus `q ≥ 1` (`[NeZero q]`) and **every** primitive Dirichlet character
`χ : DirichletCharacter ℂ q`, `Complex.normSq (gaussSum χ ZMod.stdAddChar) = (q : ℝ)`. -/
theorem gaussSum_normSq_eq_of_isPrimitive {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    Complex.normSq (gaussSum χ ZMod.stdAddChar) = (q : ℝ) := by
  have hq_pos : 0 < q := NeZero.pos q
  have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
  -- Card of `{a : ZMod q | IsUnit a}` equals `Nat.totient q`
  have hcard_units :
      ((Finset.univ : Finset (ZMod q)).filter IsUnit).card = Nat.totient q := by
    rw [← ZMod.card_units_eq_totient q, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q))
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
      (fun _ _ _ _ h => Units.ext h)
      (fun a ha => ⟨(Finset.mem_filter.mp ha).2.unit, Finset.mem_univ _, IsUnit.unit_spec _⟩)
  -- Evaluate `S := ∑ a : ZMod q, Complex.normSq (gaussSum χ (ZMod.stdAddChar.mulShift a))` in two ways!
  -- Way 1: via `gaussSum_mulShift_of_isPrimitive`, `S = φ(q) * normSq (gaussSum χ stdAddChar)`
  have hway1 :
      (∑ a : ZMod q, Complex.normSq (gaussSum χ (ZMod.stdAddChar.mulShift a))) =
        (Nat.totient q : ℝ) * Complex.normSq (gaussSum χ ZMod.stdAddChar) := by
    have hpt : ∀ a : ZMod q,
        Complex.normSq (gaussSum χ (ZMod.stdAddChar.mulShift a)) =
          (if IsUnit a then (1 : ℝ) else 0) * Complex.normSq (gaussSum χ ZMod.stdAddChar) := by
      intro a
      rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ a, map_mul,
        dirichletCharacter_normSq_apply χ⁻¹ a]
    simp_rw [hpt, ← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, hcard_units,
      nsmul_eq_mul, mul_one]
  -- Way 2: expand `gaussSum` and sum `stdAddChar (a * (x - y))` via `AddChar.sum_mulShift`!
  have hstd_norm1 : ∀ z : ZMod q, Complex.normSq (ZMod.stdAddChar z) = 1 := by
    intro z
    rw [ZMod.stdAddChar_apply]
    have hnorm : ‖((ZMod.toCircle z : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  have hstd_conj : ∀ z : ZMod q, starRingEnd ℂ (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
    intro z
    have hmul1 : ZMod.stdAddChar z * ZMod.stdAddChar (-z) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have hconj_mul : ZMod.stdAddChar z * starRingEnd ℂ (ZMod.stdAddChar z) = 1 := by
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, hstd_norm1 z, Complex.ofReal_one]
    have hne : ZMod.stdAddChar z ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hmul1; exact zero_ne_one hmul1
    exact mul_left_cancel₀ hne (hconj_mul.trans hmul1.symm)
  have hway2_C :
      ((∑ a : ZMod q, Complex.normSq (gaussSum χ (ZMod.stdAddChar.mulShift a)) : ℝ) : ℂ) =
        ((Nat.totient q : ℝ) : ℂ) * (q : ℂ) := by
    rw [Complex.ofReal_sum]
    have hexp_a : ∀ a : ZMod q,
        (Complex.normSq (gaussSum χ (ZMod.stdAddChar.mulShift a)) : ℂ) =
          ∑ x : ZMod q, ∑ y : ZMod q,
            (χ x * starRingEnd ℂ (χ y)) * ZMod.stdAddChar (a * (x - y)) := by
      intro a
      rw [Complex.normSq_eq_conj_mul_self]
      change starRingEnd ℂ (∑ y : ZMod q, χ y * (ZMod.stdAddChar.mulShift a) y) *
          (∑ x : ZMod q, χ x * (ZMod.stdAddChar.mulShift a) x) = _
      rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [AddChar.mulShift_apply, map_mul, hstd_conj]
      have hadd : ZMod.stdAddChar (-(a * y)) * ZMod.stdAddChar (a * x) =
          ZMod.stdAddChar (a * (x - y)) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      calc (starRingEnd ℂ (χ y) * ZMod.stdAddChar (-(a * y))) * (χ x * ZMod.stdAddChar (a * x))
          = (χ x * starRingEnd ℂ (χ y)) *
              (ZMod.stdAddChar (-(a * y)) * ZMod.stdAddChar (a * x)) := by ring
        _ = (χ x * starRingEnd ℂ (χ y)) * ZMod.stdAddChar (a * (x - y)) := by rw [hadd]
    simp_rw [hexp_a]
    rw [Finset.sum_comm]
    have hswap2 :
        (∑ x : ZMod q, ∑ a : ZMod q, ∑ y : ZMod q,
          (χ x * starRingEnd ℂ (χ y)) * ZMod.stdAddChar (a * (x - y))) =
        ∑ x : ZMod q, ∑ y : ZMod q,
          (χ x * starRingEnd ℂ (χ y)) * (∑ a : ZMod q, ZMod.stdAddChar (a * (x - y))) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    rw [hswap2]
    have hinner_x : ∀ x : ZMod q,
        (∑ y : ZMod q, (χ x * starRingEnd ℂ (χ y)) *
          (∑ a : ZMod q, ZMod.stdAddChar (a * (x - y)))) =
        ((if IsUnit x then (1 : ℝ) else 0) : ℂ) * (q : ℂ) := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp only [sub_self, mul_zero, AddChar.map_zero_eq_one, Finset.sum_const,
          Finset.card_univ, ZMod.card q, nsmul_eq_mul, mul_one]
        congr 1
        rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, dirichletCharacter_normSq_apply χ x]
        split_ifs <;> simp
      · intro y _ hy_ne
        have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hy_ne.symm
        have hsum0 : (∑ a : ZMod q, ZMod.stdAddChar (a * (x - y))) = 0 := by
          rw [AddChar.sum_mulShift (x - y) (ZMod.isPrimitive_stdAddChar q), if_neg hsub_ne,
            Nat.cast_zero]
        rw [hsum0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ x) hnot
    simp_rw [hinner_x, ← Finset.sum_mul]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, hcard_units, nsmul_eq_mul, Complex.ofReal_one,
      mul_one, Complex.ofReal_natCast]
  have hway2 :
      (∑ a : ZMod q, Complex.normSq (gaussSum χ (ZMod.stdAddChar.mulShift a))) =
        (Nat.totient q : ℝ) * (q : ℝ) := by
    exact_mod_cast hway2_C
  exact mul_left_cancel₀ (ne_of_gt htot_pos) (hway1.symm.trans hway2)

/-- Periodic exponential `e(t) = exp(2 π i t)` on `ℝ`. -/
def addExp (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

lemma addExp_zero : addExp 0 = 1 := by
  unfold addExp; simp

lemma addExp_add (s t : ℝ) : addExp (s + t) = addExp s * addExp t := by
  unfold addExp
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma addExp_neg (t : ℝ) : addExp (-t) = starRingEnd ℂ (addExp t) := by
  unfold addExp
  have h1 : 2 * Real.pi * Complex.I * ((-t : ℝ) : ℂ) =
      starRingEnd ℂ (2 * Real.pi * Complex.I * (t : ℂ)) := by
    push_cast
    simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [h1, ← Complex.exp_conj]

lemma addExp_normSq (t : ℝ) : Complex.normSq (addExp t) = 1 := by
  have h : addExp t * starRingEnd ℂ (addExp t) = 1 := by
    rw [← addExp_neg, ← addExp_add, add_neg_cancel, addExp_zero]
  have h2 : (Complex.normSq (addExp t) : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]; exact h
  exact_mod_cast h2

/-- Fejér / Dirichlet geometric kernel bound on `(-1, 1) \ {0}` via Jordan's inequality
`Real.mul_le_sin`: for every `y : ℝ` with `0 < |y| < 1`, setting `d := min |y| (1 - |y|)`
(`0 < d ≤ 1 / 2`), for every `M : ℕ`,
`Complex.normSq (∑ m ∈ Finset.range M, addExp ((m : ℝ) * y)) ≤ 1 / (4 * d ^ 2)`. -/
lemma fejer_dirichlet_kernel_le {y : ℝ} (hy_pos : 0 < |y|) (hy_lt1 : |y| < 1) (M : ℕ) :
    let d := min |y| (1 - |y|)
    Complex.normSq (∑ m ∈ Finset.range M, addExp ((m : ℝ) * y)) ≤ 1 / (4 * d ^ 2) := by
  intro d
  have hd_pos : 0 < d := lt_min hy_pos (by linarith)
  have hd_half : d ≤ 1 / 2 := by
    by_cases h : |y| ≤ 1 / 2
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) (by linarith)
  -- Telescoping `(addExp y - 1) * ∑_{m < M} addExp (m * y) = addExp (M * y) - 1`
  have hgeom :
      (addExp y - 1) * (∑ m ∈ Finset.range M, addExp ((m : ℝ) * y)) =
        addExp ((M : ℝ) * y) - 1 := by
    induction M with
    | zero => simp [addExp_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hstep : (addExp y - 1) * addExp ((m : ℝ) * y) =
          addExp (((m + 1 : ℕ) : ℝ) * y) - addExp ((m : ℝ) * y) := by
        have hmul : addExp y * addExp ((m : ℝ) * y) = addExp (((m + 1 : ℕ) : ℝ) * y) := by
          rw [← addExp_add]; congr 1; push_cast; ring
        rw [sub_mul, one_mul, hmul]
      rw [hstep]; ring
  -- Bound `Complex.normSq (addExp ((M : ℝ) * y) - 1) ≤ 4`
  have htop_le4 : Complex.normSq (addExp ((M : ℝ) * y) - 1) ≤ 4 := by
    have hnorm1 : ‖addExp ((M : ℝ) * y)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, addExp_normSq, Real.sqrt_one]
    have htri : ‖addExp ((M : ℝ) * y) - 1‖ ≤ 2 := by
      calc ‖addExp ((M : ℝ) * y) - 1‖
          ≤ ‖addExp ((M : ℝ) * y)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [hnorm1, norm_one]
        _ = 2 := by norm_num
    rw [Complex.normSq_eq_norm_sq]
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) (by norm_num)
  -- Lower-bound `Complex.normSq (addExp y - 1) ≥ 16 * d ^ 2` via `Real.mul_le_sin`!
  have hbot_ge : 16 * d ^ 2 ≤ Complex.normSq (addExp y - 1) := by
    -- First note `Complex.normSq (addExp y - 1) = Complex.normSq (addExp |y| - 1)`
    have habs_eq : Complex.normSq (addExp y - 1) = Complex.normSq (addExp |y| - 1) := by
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0]
      · rw [abs_of_neg hy0, addExp_neg]
        have hconj : starRingEnd ℂ (addExp y) - 1 = starRingEnd ℂ (addExp y - 1) := by simp
        rw [hconj, Complex.normSq_conj]
    rw [habs_eq]
    -- Expand `addExp |y| - 1 = (cos(2π|y|) - 1) + i sin(2π|y|)`!
    have htrig_id : Complex.normSq (addExp |y| - 1) = 4 * (Real.sin (Real.pi * |y|)) ^ 2 := by
      unfold addExp
      have hexp_cs : Complex.exp (2 * Real.pi * Complex.I * ((|y| : ℝ) : ℂ)) =
          ((Real.cos (2 * Real.pi * |y|) : ℝ) : ℂ) +
            ((Real.sin (2 * Real.pi * |y|) : ℝ) : ℂ) * Complex.I := by
        have harg : 2 * Real.pi * Complex.I * ((|y| : ℝ) : ℂ) =
            ((2 * Real.pi * |y| : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [hexp_cs]
      have hre_im :
          (((Real.cos (2 * Real.pi * |y|) : ℝ) : ℂ) +
              ((Real.sin (2 * Real.pi * |y|) : ℝ) : ℂ) * Complex.I - 1) =
            ⟨Real.cos (2 * Real.pi * |y|) - 1, Real.sin (2 * Real.pi * |y|)⟩ := by
        apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
      rw [hre_im, Complex.normSq_mk]
      have hc2 : Real.cos (2 * Real.pi * |y|) =
          1 - 2 * (Real.sin (Real.pi * |y|)) ^ 2 := by
        have hdouble : 2 * Real.pi * |y| = 2 * (Real.pi * |y|) := by ring
        rw [hdouble, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (Real.pi * |y|)]
      have hs2 : Real.sin (2 * Real.pi * |y|) =
          2 * Real.sin (Real.pi * |y|) * Real.cos (Real.pi * |y|) := by
        have hdouble : 2 * Real.pi * |y| = 2 * (Real.pi * |y|) := by ring
        rw [hdouble, Real.sin_two_mul]
      have hpyth := Real.sin_sq_add_cos_sq (Real.pi * |y|)
      rw [hc2, hs2]
      calc (1 - 2 * Real.sin (Real.pi * |y|) ^ 2 - 1) *
              (1 - 2 * Real.sin (Real.pi * |y|) ^ 2 - 1) +
            2 * Real.sin (Real.pi * |y|) * Real.cos (Real.pi * |y|) *
              (2 * Real.sin (Real.pi * |y|) * Real.cos (Real.pi * |y|))
          = 4 * Real.sin (Real.pi * |y|) ^ 2 *
              (Real.sin (Real.pi * |y|) ^ 2 + Real.cos (Real.pi * |y|) ^ 2) := by ring
        _ = 4 * Real.sin (Real.pi * |y|) ^ 2 := by rw [hpyth, mul_one]
    rw [htrig_id]
    -- Show `Real.sin (Real.pi * |y|) = Real.sin (Real.pi * d)`!
    have hsin_d : Real.sin (Real.pi * |y|) = Real.sin (Real.pi * d) := by
      dsimp [d]
      by_cases hle : |y| ≤ 1 - |y|
      · rw [min_eq_left hle]
      · rw [min_eq_right (le_of_not_ge hle)]
        have hsupp : Real.pi * (1 - |y|) = Real.pi - Real.pi * |y| := by ring
        rw [hsupp, Real.sin_pi_sub]
    rw [hsin_d]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hjordan := Real.mul_le_sin
      (mul_nonneg (le_of_lt hpi_pos) (le_of_lt hd_pos))
      (by nlinarith : Real.pi * d ≤ Real.pi / 2)
    have hcancel : 2 / Real.pi * (Real.pi * d) = 2 * d := by
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
      field_simp
    rw [hcancel] at hjordan
    have hsq : (2 * d) ^ 2 ≤ (Real.sin (Real.pi * d)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hjordan 2
    nlinarith
  have hprod_ns :
      Complex.normSq (addExp y - 1) *
        Complex.normSq (∑ m ∈ Finset.range M, addExp ((m : ℝ) * y)) ≤ 4 := by
    rw [← map_mul, hgeom]; exact htop_le4
  have h16_pos : 0 < 16 * d ^ 2 := by positivity
  have hle_mul :
      (16 * d ^ 2) * Complex.normSq (∑ m ∈ Finset.range M, addExp ((m : ℝ) * y)) ≤ 4 :=
    le_trans (mul_le_mul_of_nonneg_right hbot_ge (Complex.normSq_nonneg _)) hprod_ns
  rw [le_div_iff₀ (by positivity : 0 < 4 * d ^ 2)]
  nlinarith

/-- Elementary Basel telescope `∑_{m = 1}^R 1 / m^2 ≤ 2`. -/
lemma sum_inv_sq_le_two (R : ℕ) :
    (∑ m ∈ Finset.Icc 1 R, (1 : ℝ) / ((m : ℝ) ^ 2)) ≤ 2 := by
  rcases Nat.eq_zero_or_pos R with rfl | hR_pos
  · simp
  · suffices hstrong : ∀ n : ℕ, 1 ≤ n →
        (∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / ((m : ℝ) ^ 2)) ≤ 2 - 1 / (n : ℝ) by
      have h := hstrong R hR_pos
      have hpos : 0 ≤ 1 / (R : ℝ) := by positivity
      linarith
    intro n hn
    induction n with
    | zero => omega
    | succ j ihj =>
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
      · norm_num
      · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1)]
        have hj1 := ihj hj_pos
        have hj_r : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_pos
        have hj1_r : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hstep : 1 / (((j + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
          rw [div_sub_div _ _ (ne_of_gt hj_r) (ne_of_gt hj1_r)]
          push_cast
          have hnum : 1 * ((j : ℝ) + 1) - (j : ℝ) * 1 = 1 := by ring
          rw [hnum]
          exact one_div_le_one_div_of_le (mul_pos hj_r (by linarith)) (by nlinarith)
        linarith

/-- **Unconditional Additive Large Sieve Inequality** (pure finite Fejér duality, zero calculus):
for any finite set `F_set : Finset ℝ` of points in `(0, 1]` satisfying circle `δ`-spacing
(`0 < δ ≤ 1`, `∀ x ∈ F_set, ∀ y ∈ F_set, x ≠ y → δ ≤ |x - y| ∧ |x - y| ≤ 1 - δ`), any integer
offset `H : ℤ`, any length `N ≥ 1`, and any complex coefficients `c : ℤ → ℂ`,
`∑_{x ∈ F_set} ‖∑_{n ∈ Ioc H (H + N)} c n * e(n * x)‖^2 ≤ 10 * (N + δ⁻¹) * ∑_{n ∈ Ioc H (H + N)} ‖c n‖^2`. -/
theorem additive_large_sieve_unconditional
    (F_set : Finset ℝ) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (_hF_in : ∀ x ∈ F_set, 0 < x ∧ x ≤ 1)
    (hF_sep : ∀ x ∈ F_set, ∀ y ∈ F_set, x ≠ y → δ ≤ |x - y| ∧ |x - y| ≤ 1 - δ)
    (H : ℤ) {N : ℕ} (hN : 0 < N) (c : ℤ → ℂ) :
    (∑ x ∈ F_set, ‖∑ n ∈ Finset.Ioc H (H + (N : ℤ)), c n * addExp ((n : ℝ) * x)‖ ^ 2) ≤
      10 * ((N : ℝ) + δ⁻¹) * (∑ n ∈ Finset.Ioc H (H + (N : ℤ)), ‖c n‖ ^ 2) := by
  let R := F_set.card
  rcases Nat.eq_zero_or_pos R with hR0 | hR_pos
  · have hempty : F_set = ∅ := Finset.card_eq_zero.mp hR0
    rw [hempty, Finset.sum_empty]
    exact mul_nonneg (mul_nonneg (by norm_num) (by positivity))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Order `F_set` via `ord : Fin R ≃o F_set`
  let ord : Fin R ≃o F_set := F_set.orderIsoOfFin rfl
  let y : Fin R → ℝ := fun i => (ord i : ℝ)
  -- Reindex `n ∈ Finset.Ioc H (H + N)` as `H + 1 + k` for `k ∈ Finset.range N`
  let a : ℕ → ℂ := fun k => c (H + 1 + (k : ℤ))
  have hshift_n : ∀ x : ℝ,
      ‖∑ n ∈ Finset.Ioc H (H + (N : ℤ)), c n * addExp ((n : ℝ) * x)‖ ^ 2 =
        Complex.normSq (∑ k ∈ Finset.range N, a k * addExp ((k : ℝ) * x)) := by
    intro x
    rw [← Complex.normSq_eq_norm_sq]
    have hbij :
        (∑ n ∈ Finset.Ioc H (H + (N : ℤ)), c n * addExp ((n : ℝ) * x)) =
          addExp (((H + 1 : ℤ) : ℝ) * x) *
            (∑ k ∈ Finset.range N, a k * addExp ((k : ℝ) * x)) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun (k : ℕ) _ => H + 1 + (k : ℤ)) ?_ ?_ ?_ ?_
      · intro k hk; dsimp only
        have hk_lt := Finset.mem_range.mp hk
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro k₁ _ k₂ _ h; dsimp only at h; omega
      · intro n hn
        rcases Finset.mem_Ioc.mp hn with ⟨h1, h2⟩
        refine ⟨(n - (H + 1)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only; omega
      · intro k _
        dsimp only [a]
        have hexp : addExp (((H + 1 + (k : ℤ) : ℤ) : ℝ) * x) =
            addExp (((H + 1 : ℤ) : ℝ) * x) * addExp ((k : ℝ) * x) := by
          rw [← addExp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
    rw [hbij, map_mul, addExp_normSq, one_mul]
  have hnorm_c_eq :
      (∑ n ∈ Finset.Ioc H (H + (N : ℤ)), ‖c n‖ ^ 2) =
        ∑ k ∈ Finset.range N, Complex.normSq (a k) := by
    symm
    refine Finset.sum_bij (fun (k : ℕ) _ => H + 1 + (k : ℤ)) ?_ ?_ ?_ ?_
    · intro k hk; dsimp only
      have hk_lt := Finset.mem_range.mp hk
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro k₁ _ k₂ _ h; dsimp only at h; omega
    · intro n hn
      rcases Finset.mem_Ioc.mp hn with ⟨h1, h2⟩
      exact ⟨(n - (H + 1)).toNat, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro k _; dsimp only [a]; exact Complex.normSq_eq_norm_sq _
  -- Reindex `∑ x ∈ F_set` over `i : Fin R` via `ord`
  have hsum_F_eq :
      (∑ x ∈ F_set, ‖∑ n ∈ Finset.Ioc H (H + (N : ℤ)), c n * addExp ((n : ℝ) * x)‖ ^ 2) =
        ∑ i : Fin R, Complex.normSq (∑ k ∈ Finset.range N, a k * addExp ((k : ℝ) * y i)) := by
    simp_rw [hshift_n]
    symm
    refine Finset.sum_bij (fun (i : Fin R) _ => y i)
      (fun i _ => (ord i).2)
      (fun i₁ _ i₂ _ h => ord.injective (Subtype.ext h))
      (fun x hx => ⟨ord.symm ⟨x, hx⟩, Finset.mem_univ _, by simp [y]⟩)
      (fun _ _ => rfl)
  rw [hsum_F_eq, hnorm_c_eq]
  -- Choose Fejér half-length `L := N + Nat.ceil δ⁻¹` (`L ≥ N ≥ 1`, `L ≥ δ⁻¹`, `(L : ℝ) ≤ N + 2 * δ⁻¹`)
  let L : ℕ := N + Nat.ceil δ⁻¹
  have hδ_inv_ge1 : 1 ≤ δ⁻¹ := one_le_inv₀ hδ_pos |>.mpr hδ_le1
  have hL_ge_N : N ≤ L := Nat.le_add_right N _
  have hL_pos : 0 < L := lt_of_lt_of_le hN hL_ge_N
  have hL_ge_inv : δ⁻¹ ≤ (L : ℝ) := by
    calc δ⁻¹ ≤ (Nat.ceil δ⁻¹ : ℝ) := Nat.le_ceil _
      _ ≤ ((N + Nat.ceil δ⁻¹ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left _ N
  have hL_le_bound : (L : ℝ) ≤ (N : ℝ) + 2 * δ⁻¹ := by
    have hc : (Nat.ceil δ⁻¹ : ℝ) < δ⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp [L]; push_cast; linarith
  -- Dual Fejér bound for ANY vector `u : Fin R → ℂ`:
  -- `∑_{k < N} normSq (∑_i u_i e(k y_i)) ≤ (4 * L + 2 * δ⁻¹) * ∑_i normSq (u_i)`!
  have hdual : ∀ u : Fin R → ℂ,
      (∑ k ∈ Finset.range N, Complex.normSq (∑ i : Fin R, u i * addExp ((k : ℝ) * y i))) ≤
        (4 * (L : ℝ) + 2 * δ⁻¹) * (∑ i : Fin R, Complex.normSq (u i)) := by
    intro u
    let V : ℤ → ℂ := fun k => ∑ i : Fin R, u i * addExp ((k : ℝ) * y i)
    -- Step 1: Injection `(k, m₁) ∈ range N ×ˢ range L ↦ (m₁, m₁ + k) ∈ range (2 L) ×ˢ range (2 L)`
    have hinj_sum :
        (L : ℝ) * (∑ k ∈ Finset.range N, Complex.normSq (V (k : ℤ))) ≤
          ∑ p ∈ Finset.range (2 * L) ×ˢ Finset.range (2 * L),
            Complex.normSq (V ((p.2 : ℤ) - (p.1 : ℤ))) := by
      let φ : ℕ × ℕ → ℕ × ℕ := fun km => (km.2, km.2 + km.1)
      have hφ_inj : Set.InjOn φ ((Finset.range N ×ˢ Finset.range L : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        rintro ⟨k₁, m₁⟩ _ ⟨k₂, m₂⟩ _ heq
        dsimp [φ] at heq
        have hm : m₁ = m₂ := congrArg Prod.fst heq
        have hk : m₁ + k₁ = m₂ + k₂ := congrArg Prod.snd heq
        exact Prod.ext (by omega) hm
      have hφ_sub : (Finset.range N ×ˢ Finset.range L).image φ ⊆
          Finset.range (2 * L) ×ˢ Finset.range (2 * L) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨⟨k, m₁⟩, hkm, rfl⟩
        rcases Finset.mem_product.mp hkm with ⟨hk, hm₁⟩
        have hk_lt := Finset.mem_range.mp hk
        have hm₁_lt := Finset.mem_range.mp hm₁
        dsimp only [φ]
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      have hlhs_eq :
          (L : ℝ) * (∑ k ∈ Finset.range N, Complex.normSq (V (k : ℤ))) =
            ∑ p ∈ (Finset.range N ×ˢ Finset.range L).image φ,
              Complex.normSq (V ((p.2 : ℤ) - (p.1 : ℤ))) := by
        rw [Finset.sum_image hφ_inj, Finset.sum_product]
        have hinner : ∀ k ∈ Finset.range N,
            (∑ m₁ ∈ Finset.range L, Complex.normSq (V (((m₁ + k : ℕ) : ℤ) - (m₁ : ℤ)))) =
              (L : ℝ) * Complex.normSq (V (k : ℤ)) := by
          intro k _
          have hpt : ∀ m₁ : ℕ, (((m₁ + k : ℕ) : ℤ) - (m₁ : ℤ)) = (k : ℤ) := fun m₁ => by push_cast; ring
          simp_rw [hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      rw [hlhs_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hφ_sub (fun _ _ _ => Complex.normSq_nonneg _)
    -- Step 2: Expand `∑_{p ∈ range(2L)^2} normSq(V(p.2 - p.1))` as the Hermitian Fejér bilinear form
    let K_2L : ℝ → ℝ := fun z =>
      Complex.normSq (∑ m ∈ Finset.range (2 * L), addExp ((m : ℝ) * z))
    have hfejer_id_C :
        ((∑ p ∈ Finset.range (2 * L) ×ˢ Finset.range (2 * L),
            Complex.normSq (V ((p.2 : ℤ) - (p.1 : ℤ))) : ℝ) : ℂ) =
          ∑ i : Fin R, ∑ j : Fin R,
            (u i * starRingEnd ℂ (u j)) *
              ((∑ m₂ ∈ Finset.range (2 * L), addExp ((m₂ : ℝ) * (y i - y j))) *
                starRingEnd ℂ (∑ m₁ ∈ Finset.range (2 * L), addExp ((m₁ : ℝ) * (y i - y j)))) := by
      rw [Complex.ofReal_sum, Finset.sum_product]
      have hpt_V : ∀ m₁ m₂ : ℕ,
          (Complex.normSq (V ((m₂ : ℤ) - (m₁ : ℤ))) : ℂ) =
            ∑ i : Fin R, ∑ j : Fin R,
              (u i * starRingEnd ℂ (u j)) *
                (addExp ((m₂ : ℝ) * (y i - y j)) *
                  starRingEnd ℂ (addExp ((m₁ : ℝ) * (y i - y j)))) := by
        intro m₁ m₂
        rw [Complex.normSq_eq_conj_mul_self]
        dsimp [V]
        rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, ← addExp_neg]
        have hexp_eq :
            addExp (-((((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * y j)) *
              addExp ((((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * y i) =
            addExp ((m₂ : ℝ) * (y i - y j)) * addExp (-((m₁ : ℝ) * (y i - y j))) := by
          rw [← addExp_add, ← addExp_add]; congr 1; push_cast; ring
        calc (starRingEnd ℂ (u j) * addExp (-((((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * y j))) *
                (u i * addExp ((((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * y i))
            = (u i * starRingEnd ℂ (u j)) *
                (addExp (-((((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * y j)) *
                  addExp ((((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * y i)) := by ring
          _ = (u i * starRingEnd ℂ (u j)) *
                (addExp ((m₂ : ℝ) * (y i - y j)) * addExp (-((m₁ : ℝ) * (y i - y j)))) := by
              rw [hexp_eq]
      simp_rw [hpt_V]
      -- Swap `(m₁, m₂)` inside `(i, j)`
      have hswap1 :
          (∑ m₁ ∈ Finset.range (2 * L), ∑ m₂ ∈ Finset.range (2 * L),
            ∑ i : Fin R, ∑ j : Fin R,
              (u i * starRingEnd ℂ (u j)) *
                (addExp ((m₂ : ℝ) * (y i - y j)) *
                  starRingEnd ℂ (addExp ((m₁ : ℝ) * (y i - y j))))) =
          ∑ i : Fin R, ∑ j : Fin R,
            ∑ m₁ ∈ Finset.range (2 * L), ∑ m₂ ∈ Finset.range (2 * L),
              (u i * starRingEnd ℂ (u j)) *
                (addExp ((m₂ : ℝ) * (y i - y j)) *
                  starRingEnd ℂ (addExp ((m₁ : ℝ) * (y i - y j)))) := by
        rw [Finset.sum_comm]
        calc _ = ∑ m₂ ∈ Finset.range (2 * L), ∑ i : Fin R, ∑ m₁ ∈ Finset.range (2 * L),
              ∑ j : Fin R, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i : Fin R, ∑ m₂ ∈ Finset.range (2 * L), ∑ m₁ ∈ Finset.range (2 * L),
              ∑ j : Fin R, _ := Finset.sum_comm
          _ = ∑ i : Fin R, ∑ m₁ ∈ Finset.range (2 * L), ∑ m₂ ∈ Finset.range (2 * L),
              ∑ j : Fin R, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i : Fin R, ∑ m₁ ∈ Finset.range (2 * L), ∑ j : Fin R,
              ∑ m₂ ∈ Finset.range (2 * L), _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap1]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
    -- Take `‖·‖` / real parts and apply Schur's bound `2 ‖u_i‖ ‖u_j‖ ≤ normSq u_i + normSq u_j`
    have hschur :
        (∑ p ∈ Finset.range (2 * L) ×ˢ Finset.range (2 * L),
          Complex.normSq (V ((p.2 : ℤ) - (p.1 : ℤ)))) ≤
        ∑ i : Fin R, ∑ j : Fin R,
          ((Complex.normSq (u i) + Complex.normSq (u j)) / 2) * K_2L (y i - y j) := by
      have hnorm_lhs :
          (∑ p ∈ Finset.range (2 * L) ×ˢ Finset.range (2 * L),
            Complex.normSq (V ((p.2 : ℤ) - (p.1 : ℤ)))) =
          ‖((∑ p ∈ Finset.range (2 * L) ×ˢ Finset.range (2 * L),
              Complex.normSq (V ((p.2 : ℤ) - (p.1 : ℤ))) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg
          (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)]
      rw [hnorm_lhs, hfejer_id_C]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      have hK_eq :
          ‖∑ m ∈ Finset.range (2 * L), addExp ((m : ℝ) * (y i - y j))‖ *
            ‖∑ m ∈ Finset.range (2 * L), addExp ((m : ℝ) * (y i - y j))‖ =
          K_2L (y i - y j) := by
        dsimp [K_2L]
        rw [Complex.normSq_eq_norm_sq, sq]
      rw [hK_eq]
      have hK_nn : 0 ≤ K_2L (y i - y j) := Complex.normSq_nonneg _
      have hamgm : ‖u i‖ * ‖u j‖ ≤ (Complex.normSq (u i) + Complex.normSq (u j)) / 2 := by
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        nlinarith [sq_nonneg (‖u i‖ - ‖u j‖)]
      exact mul_le_mul_of_nonneg_right hamgm hK_nn
    -- Note `K_2L (-z) = K_2L z`, so the symmetric Schur sum equals `∑_i normSq(u i) * (∑_j K_2L (y i - y j))`
    have hK_symm : ∀ z : ℝ, K_2L (-z) = K_2L z := by
      intro z
      dsimp [K_2L]
      have hconj : (∑ m ∈ Finset.range (2 * L), addExp ((m : ℝ) * (-z))) =
          starRingEnd ℂ (∑ m ∈ Finset.range (2 * L), addExp ((m : ℝ) * z)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hneg : (m : ℝ) * (-z) = -((m : ℝ) * z) := by ring
        rw [hneg, addExp_neg]
      rw [hconj, Complex.normSq_conj]
    have hschur_symm :
        (∑ i : Fin R, ∑ j : Fin R,
          ((Complex.normSq (u i) + Complex.normSq (u j)) / 2) * K_2L (y i - y j)) =
        ∑ i : Fin R, Complex.normSq (u i) * (∑ j : Fin R, K_2L (y i - y j)) := by
      have hsplit :
          (∑ i : Fin R, ∑ j : Fin R,
            ((Complex.normSq (u i) + Complex.normSq (u j)) / 2) * K_2L (y i - y j)) =
          (1 / 2 : ℝ) * (∑ i : Fin R, ∑ j : Fin R, Complex.normSq (u i) * K_2L (y i - y j)) +
            (1 / 2 : ℝ) * (∑ i : Fin R, ∑ j : Fin R, Complex.normSq (u j) * K_2L (y i - y j)) := by
        have hpt : ∀ (i j : Fin R),
            ((Complex.normSq (u i) + Complex.normSq (u j)) / 2) * K_2L (y i - y j) =
              (1 / 2 : ℝ) * (Complex.normSq (u i) * K_2L (y i - y j)) +
                (1 / 2 : ℝ) * (Complex.normSq (u j) * K_2L (y i - y j)) :=
          fun _ _ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsecond :
          (∑ i : Fin R, ∑ j : Fin R, Complex.normSq (u j) * K_2L (y i - y j)) =
            ∑ i : Fin R, ∑ j : Fin R, Complex.normSq (u i) * K_2L (y i - y j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hneg : y i - y j = -(y j - y i) := by ring
        rw [hneg, hK_symm]
      rw [hsplit, hsecond]
      have hhalf :
          (1 / 2 : ℝ) * (∑ i : Fin R, ∑ j : Fin R, Complex.normSq (u i) * K_2L (y i - y j)) +
            (1 / 2 : ℝ) * (∑ i : Fin R, ∑ j : Fin R, Complex.normSq (u i) * K_2L (y i - y j)) =
          ∑ i : Fin R, ∑ j : Fin R, Complex.normSq (u i) * K_2L (y i - y j) := by ring
      rw [hhalf]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    -- Step 3: Bound `∑_j K_2L (y i - y j) ≤ 4 * L^2 + 2 / δ^2` for every fixed `i : Fin R`!
    -- First establish ordered spacing: for `a < b` in `Fin R`, `(b.1 - a.1) * δ ≤ y b - y a`
    -- and `y b - y a ≤ 1 - (R - (b.1 - a.1)) * δ`!
    have hadj_sep : ∀ m : ℕ, (hm : m + 1 < R) →
        δ ≤ y ⟨m + 1, hm⟩ - y ⟨m, Nat.lt_of_succ_lt hm⟩ := by
      intro m hm
      have hlt : y ⟨m, Nat.lt_of_succ_lt hm⟩ < y ⟨m + 1, hm⟩ :=
        ord.strictMono (by show (⟨m, _⟩ : Fin R) < ⟨m + 1, hm⟩; exact Nat.lt_succ_self m)
      have hne : y ⟨m + 1, hm⟩ ≠ y ⟨m, Nat.lt_of_succ_lt hm⟩ := ne_of_gt hlt
      have hsep := (hF_sep _ (ord ⟨m + 1, hm⟩).2 _ (ord ⟨m, _⟩).2 hne).1
      rwa [abs_of_pos (sub_pos.mpr hlt)] at hsep
    have hord_gap_lo : ∀ (a b : Fin R), a.1 ≤ b.1 →
        ((b.1 - a.1 : ℕ) : ℝ) * δ ≤ y b - y a := by
      intro a b hab
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
      have hrec : ∀ t : ℕ, (ht : a.1 + t < R) →
          (t : ℝ) * δ ≤ y ⟨a.1 + t, ht⟩ - y a := by
        intro t
        induction t with
        | zero =>
          intro ht
          have h0 : (⟨a.1 + 0, ht⟩ : Fin R) = a := Fin.ext (Nat.add_zero _)
          rw [h0]; simp
        | succ t iht =>
          intro ht
          have ht0 : a.1 + t < R := Nat.lt_of_succ_lt ht
          have h1 := iht ht0
          have h2 := hadj_sep (a.1 + t) ht
          have hidx : (⟨a.1 + (t + 1), ht⟩ : Fin R) = ⟨a.1 + t + 1, by omega⟩ :=
            Fin.ext (show a.1 + (t + 1) = a.1 + t + 1 by omega)
          rw [hidx]
          push_cast
          linarith
      have hfin : (⟨a.1 + k, hk ▸ b.2⟩ : Fin R) = b := Fin.ext hk.symm
      have hr := hrec k (hk ▸ b.2)
      rw [hfin] at hr
      have hsub : b.1 - a.1 = k := by omega
      rwa [hsub]
    have hord_gap_hi : ∀ (a b : Fin R), a.1 < b.1 →
        y b - y a ≤ 1 - ((R - (b.1 - a.1) : ℕ) : ℝ) * δ := by
      intro a b hab
      have h0_lt_last : (0 : ℕ) < R - 1 := by have := b.2; omega
      let i_first : Fin R := ⟨0, hR_pos⟩
      let i_last : Fin R := ⟨R - 1, Nat.sub_lt hR_pos one_pos⟩
      have hfl_lt : y i_first < y i_last :=
        ord.strictMono (by show i_first < i_last; exact h0_lt_last)
      have hwrap : y i_last - y i_first ≤ 1 - δ := by
        have hsep := (hF_sep _ (ord i_last).2 _ (ord i_first).2 (ne_of_gt hfl_lt)).2
        rwa [abs_of_pos (sub_pos.mpr hfl_lt)] at hsep
      have hleft := hord_gap_lo i_first a (Nat.zero_le _)
      have hright := hord_gap_lo b i_last (by dsimp [i_last]; have := b.2; omega)
      dsimp [i_first, i_last] at hleft hright hwrap
      have hnat_sum : (a.1 : ℝ) + (((R - 1) - b.1 : ℕ) : ℝ) + 1 =
          ((R - (b.1 - a.1) : ℕ) : ℝ) := by
        have := b.2
        have h1 : a.1 + (R - 1 - b.1) + 1 = R - (b.1 - a.1) := by omega
        exact_mod_cast h1
      linarith [hwrap, hleft, hright,
        show ((a.1 : ℝ) + (((R - 1) - b.1 : ℕ) : ℝ) + 1) * δ =
          ((R - (b.1 - a.1) : ℕ) : ℝ) * δ by rw [hnat_sum]]
    have hrow_sum : ∀ i : Fin R,
        (∑ j : Fin R, K_2L (y i - y j)) ≤ 4 * (L : ℝ) ^ 2 + 2 / (δ ^ 2) := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      -- Diagonal `j = i`: `K_2L 0 = (2 * L)^2 = 4 * L^2`
      have hdiag : K_2L (y i - y i) = 4 * (L : ℝ) ^ 2 := by
        dsimp [K_2L]
        simp only [sub_self, mul_zero, addExp_zero, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one, Complex.normSq_natCast]
        push_cast; ring
      rw [hdiag]
      refine add_le_add le_rfl ?_
      -- Off-diagonal `j ∈ Finset.univ.erase i`: group by `m(j) = min |i - j| (R - |i - j|) ∈ Icc 1 R`!
      let distIdx : Fin R → ℕ := fun j =>
        let diff := if i.1 ≤ j.1 then j.1 - i.1 else i.1 - j.1
        min diff (R - diff)
      have hpt_off : ∀ j ∈ Finset.univ.erase i,
          K_2L (y i - y j) ≤ (1 / (4 * δ ^ 2)) * ((1 : ℝ) / ((distIdx j : ℝ) ^ 2)) := by
        intro j hj
        have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
        have hy_ne : y i ≠ y j := fun h => hj_ne (ord.injective (Subtype.ext h)).symm
        have hsep := hF_sep _ (ord i).2 _ (ord j).2 hy_ne
        have hy_pos : 0 < |y i - y j| := lt_of_lt_of_le hδ_pos hsep.1
        have hy_lt1 : |y i - y j| < 1 := lt_of_le_of_lt hsep.2 (by linarith)
        have hK_le := fejer_dirichlet_kernel_le hy_pos hy_lt1 (2 * L)
        dsimp only at hK_le
        -- Show `(distIdx j : ℝ) * δ ≤ min |y i - y j| (1 - |y i - y j|)` and `1 ≤ distIdx j`!
        have hm_pos : 1 ≤ distIdx j := by
          dsimp [distIdx]
          have hij_ne : i.1 ≠ j.1 := fun h => hj_ne (Fin.ext h.symm)
          have := i.2; have := j.2
          split_ifs <;> omega
        have hm_le_d : ((distIdx j : ℝ) * δ) ≤ min |y i - y j| (1 - |y i - y j|) := by
          dsimp [distIdx]
          rcases lt_or_gt_of_ne (fun h : i.1 = j.1 => hj_ne (Fin.ext h.symm)) with hij | hji
          · rw [if_pos (le_of_lt hij)]
            have hlt_y : y i < y j := ord.strictMono hij
            have habs : |y i - y j| = y j - y i := by
              rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt_y)]
            rw [habs]
            have hlo := hord_gap_lo i j (le_of_lt hij)
            have hhi := hord_gap_hi i j hij
            refine le_min ?_ ?_
            · exact le_trans (mul_le_mul_of_nonneg_right
                (by exact_mod_cast Nat.min_le_left _ _) (le_of_lt hδ_pos)) hlo
            · have h1 : ((R - (j.1 - i.1) : ℕ) : ℝ) * δ ≤ 1 - (y j - y i) := by linarith
              exact le_trans (mul_le_mul_of_nonneg_right
                (by exact_mod_cast Nat.min_le_right _ _) (le_of_lt hδ_pos)) h1
          · rw [if_neg (not_le.mpr hji)]
            have hlt_y : y j < y i := ord.strictMono hji
            have habs : |y i - y j| = y i - y j := abs_of_pos (sub_pos.mpr hlt_y)
            rw [habs]
            have hlo := hord_gap_lo j i (le_of_lt hji)
            have hhi := hord_gap_hi j i hji
            refine le_min ?_ ?_
            · exact le_trans (mul_le_mul_of_nonneg_right
                (by exact_mod_cast Nat.min_le_left _ _) (le_of_lt hδ_pos)) hlo
            · have h1 : ((R - (i.1 - j.1) : ℕ) : ℝ) * δ ≤ 1 - (y i - y j) := by linarith
              exact le_trans (mul_le_mul_of_nonneg_right
                (by exact_mod_cast Nat.min_le_right _ _) (le_of_lt hδ_pos)) h1
        have hmδ_pos : 0 < (distIdx j : ℝ) * δ :=
          mul_pos (Nat.cast_pos.mpr hm_pos) hδ_pos
        have hsq_le : 4 * ((distIdx j : ℝ) * δ) ^ 2 ≤
            4 * (min |y i - y j| (1 - |y i - y j|)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hmδ_pos) hm_le_d 2) (by norm_num)
        calc K_2L (y i - y j)
            ≤ 1 / (4 * (min |y i - y j| (1 - |y i - y j|)) ^ 2) := hK_le
          _ ≤ 1 / (4 * ((distIdx j : ℝ) * δ) ^ 2) :=
              one_div_le_one_div_of_le (by positivity) hsq_le
          _ = (1 / (4 * δ ^ 2)) * ((1 : ℝ) / ((distIdx j : ℝ) ^ 2)) := by ring
      -- For each `m ∈ Finset.Icc 1 R`, at most `4` indices `j ∈ univ.erase i` have `distIdx j = m`!
      have hfiber_le4 : ∀ m ∈ Finset.Icc 1 R,
          ((Finset.univ.erase i).filter (fun j => distIdx j = m)).card ≤ 4 := by
        intro m _
        let F_m := (Finset.univ.erase i).filter (fun j => distIdx j = m)
        -- Map `j ∈ F_m` into `Fin 4` according to `(i.1 ≤ j.1, diff = m)`!
        let quadIdx : Fin R → Fin 4 := fun j =>
          if i.1 ≤ j.1 then
            if j.1 - i.1 = m then 0 else 1
          else
            if i.1 - j.1 = m then 2 else 3
        have hinj4 : Set.InjOn quadIdx (F_m : Set (Fin R)) := by
          intro a ha b hb heq
          dsimp only [quadIdx] at heq
          have ha_m : distIdx a = m := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          have hb_m : distIdx b = m := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          have := a.2; have := b.2; have := i.2
          dsimp [distIdx] at ha_m hb_m
          by_cases hai : i.1 ≤ a.1 <;> by_cases hbi : i.1 ≤ b.1
          · rw [if_pos hai] at ha_m heq
            rw [if_pos hbi] at hb_m heq
            by_cases ham : a.1 - i.1 = m <;> by_cases hbm : b.1 - i.1 = m
            · exact Fin.ext (by omega)
            · rw [if_pos ham, if_neg hbm] at heq; exact absurd heq (by decide)
            · rw [if_neg ham, if_pos hbm] at heq; exact absurd heq (by decide)
            · have haR : R - (a.1 - i.1) = m := by omega
              have hbR : R - (b.1 - i.1) = m := by omega
              exact Fin.ext (by omega)
          · rw [if_pos hai] at heq; rw [if_neg hbi] at heq
            split_ifs at heq <;> exact absurd heq (by decide)
          · rw [if_neg hai] at heq; rw [if_pos hbi] at heq
            split_ifs at heq <;> exact absurd heq (by decide)
          · rw [if_neg hai] at ha_m heq
            rw [if_neg hbi] at hb_m heq
            by_cases ham : i.1 - a.1 = m <;> by_cases hbm : i.1 - b.1 = m
            · exact Fin.ext (by omega)
            · rw [if_pos ham, if_neg hbm] at heq; exact absurd heq (by decide)
            · rw [if_neg ham, if_pos hbm] at heq; exact absurd heq (by decide)
            · have haR : R - (i.1 - a.1) = m := by omega
              have hbR : R - (i.1 - b.1) = m := by omega
              exact Fin.ext (by omega)
        have hcard := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 4))) quadIdx
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj4
        simpa using hcard
      have hgroup :
          (∑ j ∈ Finset.univ.erase i, (1 : ℝ) / ((distIdx j : ℝ) ^ 2)) ≤
            4 * (∑ m ∈ Finset.Icc 1 R, (1 : ℝ) / ((m : ℝ) ^ 2)) := by
        have hpart :
            (Finset.univ.erase i) =
              (Finset.Icc 1 R).biUnion (fun m => (Finset.univ.erase i).filter (fun j => distIdx j = m)) := by
          ext j
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨fun hj => ⟨distIdx j, ?_, hj, rfl⟩, fun ⟨_, _, hj, _⟩ => hj⟩
          dsimp [distIdx]
          have hj_ne : i.1 ≠ j.1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h.symm)
          have := i.2; have := j.2
          split_ifs <;> omega
        conv_lhs => rw [hpart]
        rw [Finset.sum_biUnion (fun m₁ _ m₂ _ hne =>
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have hcongr :
            (∑ j ∈ (Finset.univ.erase i).filter (fun j => distIdx j = m),
              (1 : ℝ) / ((distIdx j : ℝ) ^ 2)) =
            (((Finset.univ.erase i).filter (fun j => distIdx j = m)).card : ℝ) *
              ((1 : ℝ) / ((m : ℝ) ^ 2)) := by
          rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
            Finset.sum_const, nsmul_eq_mul]
        rw [hcongr]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber_le4 m hm) (by positivity)
      calc (∑ j ∈ Finset.univ.erase i, K_2L (y i - y j))
          ≤ ∑ j ∈ Finset.univ.erase i,
              (1 / (4 * δ ^ 2)) * ((1 : ℝ) / ((distIdx j : ℝ) ^ 2)) :=
            Finset.sum_le_sum hpt_off
        _ = (1 / (4 * δ ^ 2)) * (∑ j ∈ Finset.univ.erase i, (1 : ℝ) / ((distIdx j : ℝ) ^ 2)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / (4 * δ ^ 2)) * (4 * (∑ m ∈ Finset.Icc 1 R, (1 : ℝ) / ((m : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left hgroup (by positivity)
        _ ≤ (1 / (4 * δ ^ 2)) * (4 * 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (sum_inv_sq_le_two R) (by norm_num))
              (by positivity)
        _ = 2 / (δ ^ 2) := by ring
    -- Divide by `L > 0` and use `L ≥ δ⁻¹`!
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hmul_L :
        (L : ℝ) * (∑ k ∈ Finset.range N, Complex.normSq (V (k : ℤ))) ≤
          (4 * (L : ℝ) ^ 2 + 2 / (δ ^ 2)) * (∑ i : Fin R, Complex.normSq (u i)) := by
      calc (L : ℝ) * (∑ k ∈ Finset.range N, Complex.normSq (V (k : ℤ)))
          ≤ ∑ i : Fin R, Complex.normSq (u i) * (∑ j : Fin R, K_2L (y i - y j)) :=
            le_trans hinj_sum (hschur_symm ▸ hschur)
        _ ≤ ∑ i : Fin R, Complex.normSq (u i) * (4 * (L : ℝ) ^ 2 + 2 / (δ ^ 2)) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hrow_sum i) (Complex.normSq_nonneg _)
        _ = (4 * (L : ℝ) ^ 2 + 2 / (δ ^ 2)) * (∑ i : Fin R, Complex.normSq (u i)) := by
            rw [← Finset.sum_mul, mul_comm]
    have hquot :
        (4 * (L : ℝ) ^ 2 + 2 / (δ ^ 2)) / (L : ℝ) ≤ 4 * (L : ℝ) + 2 * δ⁻¹ := by
      have h1 : (4 * (L : ℝ) ^ 2 + 2 / (δ ^ 2)) / (L : ℝ) =
          4 * (L : ℝ) + 2 / ((L : ℝ) * δ ^ 2) := by
        have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos_r
        have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
        field_simp
      rw [h1]
      have h2 : δ ≤ (L : ℝ) * δ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hL_ge_inv (sq_nonneg δ)
        have hcancel : δ⁻¹ * δ ^ 2 = δ := by
          have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
          field_simp
        rwa [hcancel] at hm
      have hdiv_le : 2 / ((L : ℝ) * δ ^ 2) ≤ 2 * δ⁻¹ := by
        calc 2 / ((L : ℝ) * δ ^ 2) ≤ 2 / δ :=
              div_le_div_of_nonneg_left (by norm_num) hδ_pos h2
          _ = 2 * δ⁻¹ := div_eq_mul_inv 2 δ
      linarith
    have hdiv := (le_div_iff₀' hL_pos_r).mpr hmul_L
    calc (∑ k ∈ Finset.range N, Complex.normSq (V (k : ℤ)))
        ≤ ((4 * (L : ℝ) ^ 2 + 2 / (δ ^ 2)) * (∑ i : Fin R, Complex.normSq (u i))) / (L : ℝ) := hdiv
      _ = ((4 * (L : ℝ) ^ 2 + 2 / (δ ^ 2)) / (L : ℝ)) * (∑ i : Fin R, Complex.normSq (u i)) :=
          mul_div_right_comm _ _ _
      _ ≤ (4 * (L : ℝ) + 2 * δ⁻¹) * (∑ i : Fin R, Complex.normSq (u i)) :=
          mul_le_mul_of_nonneg_right hquot (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  -- Step 4: Duality (`u i := starRingEnd ℂ (∑_{k < N} a k * addExp (k * y i))`) via Cauchy–Schwarz!
  let S_vec : Fin R → ℂ := fun i => ∑ k ∈ Finset.range N, a k * addExp ((k : ℝ) * y i)
  let u₀ : Fin R → ℂ := fun i => starRingEnd ℂ (S_vec i)
  by_cases hS0 : (∑ i : Fin R, Complex.normSq (S_vec i)) = 0
  · rw [hS0]
    exact mul_nonneg (mul_nonneg (by norm_num) (by positivity))
      (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  · have hS_pos : 0 < ∑ i : Fin R, Complex.normSq (S_vec i) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Ne.symm hS0)
    -- Swap `∑_i u₀ i * S_vec i = ∑_k a k * (∑_i u₀ i * addExp (k * y i))`
    have hpair_C :
        ((∑ i : Fin R, Complex.normSq (S_vec i) : ℝ) : ℂ) =
          ∑ k ∈ Finset.range N, a k * (∑ i : Fin R, u₀ i * addExp ((k : ℝ) * y i)) := by
      rw [Complex.ofReal_sum]
      have h1 : ∀ i : Fin R, (Complex.normSq (S_vec i) : ℂ) = u₀ i * S_vec i :=
        fun i => @Complex.normSq_eq_conj_mul_self (S_vec i)
      simp_rw [h1]
      dsimp [S_vec]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Finset.sum_congr rfl fun i _ => by ring
    -- Cauchy–Schwarz on `Finset.range N`
    have hcs :
        (∑ i : Fin R, Complex.normSq (S_vec i)) ^ 2 ≤
          (∑ k ∈ Finset.range N, Complex.normSq (a k)) *
            (∑ k ∈ Finset.range N,
              Complex.normSq (∑ i : Fin R, u₀ i * addExp ((k : ℝ) * y i))) := by
      have hnorm_eq :
          (∑ i : Fin R, Complex.normSq (S_vec i)) =
            ‖((∑ i : Fin R, Complex.normSq (S_vec i) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hS_pos)]
      have h1 :
          (∑ i : Fin R, Complex.normSq (S_vec i)) ≤
            ∑ k ∈ Finset.range N,
              ‖a k‖ * ‖∑ i : Fin R, u₀ i * addExp ((k : ℝ) * y i)‖ := by
        rw [hnorm_eq, hpair_C]
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_mul]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun k => ‖a k‖) (fun k => ‖∑ i : Fin R, u₀ i * addExp ((k : ℝ) * y i)‖)
      have hsq1 : (∑ i : Fin R, Complex.normSq (S_vec i)) ^ 2 ≤
          (∑ k ∈ Finset.range N, ‖a k‖ * ‖∑ i : Fin R, u₀ i * addExp ((k : ℝ) * y i)‖) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hS_pos) h1 2
      simp_rw [← Complex.normSq_eq_norm_sq] at h2
      exact le_trans hsq1 h2
    have hu₀_ns : (∑ i : Fin R, Complex.normSq (u₀ i)) = ∑ i : Fin R, Complex.normSq (S_vec i) :=
      Finset.sum_congr rfl fun i _ => Complex.normSq_conj (S_vec i)
    have hcomb :
        (∑ i : Fin R, Complex.normSq (S_vec i)) ^ 2 ≤
          ((4 * (L : ℝ) + 2 * δ⁻¹) * (∑ k ∈ Finset.range N, Complex.normSq (a k))) *
            (∑ i : Fin R, Complex.normSq (S_vec i)) := by
      have hd := hdual u₀
      rw [hu₀_ns] at hd
      calc (∑ i : Fin R, Complex.normSq (S_vec i)) ^ 2
          ≤ (∑ k ∈ Finset.range N, Complex.normSq (a k)) *
              ((4 * (L : ℝ) + 2 * δ⁻¹) * (∑ i : Fin R, Complex.normSq (S_vec i))) :=
            le_trans hcs (mul_le_mul_of_nonneg_left hd
              (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))
        _ = ((4 * (L : ℝ) + 2 * δ⁻¹) * (∑ k ∈ Finset.range N, Complex.normSq (a k))) *
              (∑ i : Fin R, Complex.normSq (S_vec i)) := by ring
    have hcancel :
        (∑ i : Fin R, Complex.normSq (S_vec i)) ≤
          (4 * (L : ℝ) + 2 * δ⁻¹) * (∑ k ∈ Finset.range N, Complex.normSq (a k)) := by
      rw [sq] at hcomb
      exact le_of_mul_le_mul_right hcomb hS_pos
    have hconst_10 : 4 * (L : ℝ) + 2 * δ⁻¹ ≤ 10 * ((N : ℝ) + δ⁻¹) := by
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith [hL_le_bound]
    exact le_trans hcancel
      (mul_le_mul_of_nonneg_right hconst_10 (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))

/-- **Unconditional Multiplicative Large Sieve Inequality**
(discharging `large_sieve` from `amellendijk/lean-bombieri-vinogradov` upstream `Challenge` module
unconditionally as a theorem with explicit constant `C_LS = 10`, zero assumed postulates):
for every `Q ≥ 1`, `H ∈ ℤ`, `N ≥ 1`, and `c : ℤ → ℂ`,
`∑_{0 < q ≤ ⌊Q⌋} ∑_{χ mod q, χ.IsPrimitive} (q / φ(q)) * ‖∑_{H < n ≤ H + N} c n * χ n‖^2 ≤
  10 * (N + Q^2) * ∑_{H < n ≤ H + N} ‖c n‖^2`. -/
theorem mellendijk_large_sieve_unconditional
    (Q : ℝ) (hQ : 1 ≤ Q) (H : ℤ) (N : ℕ) (hN : 0 < N) (c : ℤ → ℂ) :
    (∑ q ∈ Finset.Ioc 0 (Nat.floor Q),
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          DirichletCharacter.IsPrimitive,
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          ‖∑ n ∈ Finset.Ioc H (H + (N : ℤ)), c n * χ (n : ZMod q)‖ ^ 2) ≤
    10 * ((N : ℝ) + Q ^ 2) * (∑ n ∈ Finset.Ioc H (H + (N : ℤ)), ‖c n‖ ^ 2) := by
  -- Step 1: For each `q ≥ 1`, relate the primitive character sum to reduced additive phases `a / q`
  have hchar_to_farey : ∀ q ∈ Finset.Ioc 0 (Nat.floor Q),
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          DirichletCharacter.IsPrimitive,
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          ‖∑ n ∈ Finset.Ioc H (H + (N : ℤ)), c n * χ (n : ZMod q)‖ ^ 2) ≤
      ∑ a ∈ coprimeResidueFinset q,
        ‖∑ n ∈ Finset.Ioc H (H + (N : ℤ)), c n * addExp ((n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2 := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Ioc.mp hq).1
    haveI : NeZero q := ⟨Nat.ne_of_gt hq1⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    let S_a : (ZMod q)ˣ → ℂ := fun u =>
      ∑ n ∈ Finset.Ioc H (H + (N : ℤ)), c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))
    -- For every primitive `χ`, `χ⁻¹` is also primitive! Wait: we don't even need `χ⁻¹.IsPrimitive`:
    -- Apply `gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ (n : ZMod q)`:
    -- `gaussSum χ (stdAddChar.mulShift n) = χ⁻¹ n * gaussSum χ stdAddChar`!
    -- Even better: for `χ` primitive, let's check `(χ n) * gaussSum χ⁻¹ stdAddChar` OR apply
    -- `gaussSum_mulShift_of_isPrimitive` directly to `χ` and then reindex `χ ↦ χ⁻¹`?
    -- NO! Even simpler: apply `gaussSum_mulShift_of_isPrimitive` to `χ` at `(-n : ZMod q)` with `stdAddChar`
    -- AND conjugate?! Look:
    -- `gaussSum χ (stdAddChar.mulShift n) = χ⁻¹ n * gaussSum χ stdAddChar`.
    -- Take complex conjugate (`starRingEnd ℂ`) of BOTH sides!
    -- For EVERY `z : ZMod q`, `starRingEnd ℂ (χ⁻¹ z) = χ z`! (Let's check: if `IsUnit z`, `χ⁻¹ z = (χ z)⁻¹ = conj (χ z)`, so `conj (χ⁻¹ z) = χ z`; if `¬ IsUnit z`, both `χ⁻¹ z = 0` and `χ z = 0`!)
    -- Therefore:
    -- `χ n * starRingEnd ℂ (gaussSum χ stdAddChar) = ∑ u : (ZMod q)ˣ, starRingEnd ℂ (χ u) * conj (stdAddChar (n * u))`!
    -- Replace `u` by `-u` in the unit sum (`conj (stdAddChar (n * (-u))) = stdAddChar (u * n)`)!
    -- ZERO need to prove `χ⁻¹.IsPrimitive`!!
    have hconj_inv : ∀ (χ : DirichletCharacter ℂ q) (z : ZMod q),
        starRingEnd ℂ (χ⁻¹ z) = χ z := by
      intro χ z
      by_cases hz : IsUnit z
      · rw [MulChar.inv_apply_eq_inv']
        have hns1 : Complex.normSq (χ z) = 1 := by
          rw [dirichletCharacter_normSq_apply, if_pos hz]
        have hinv_eq : (χ z)⁻¹ = starRingEnd ℂ (χ z) := by
          have hmul : χ z * starRingEnd ℂ (χ z) = 1 := by
            rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, hns1, Complex.ofReal_one]
          have hne : χ z ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
          exact inv_eq_of_mul_eq_one_right hmul
        rw [hinv_eq, RingHomCompTriple.comp_apply, RingHom.id_apply]
      · rw [MulChar.map_nonunit χ⁻¹ hz, MulChar.map_nonunit χ hz, map_zero]
    have hstd_conj : ∀ z : ZMod q, starRingEnd ℂ (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
      intro z
      have hmul1 : ZMod.stdAddChar z * ZMod.stdAddChar (-z) = 1 := by
        rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      have hnorm1 : Complex.normSq (ZMod.stdAddChar z) = 1 := by
        rw [ZMod.stdAddChar_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
      have hconj_mul : ZMod.stdAddChar z * starRingEnd ℂ (ZMod.stdAddChar z) = 1 := by
        rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, hnorm1, Complex.ofReal_one]
      have hne : ZMod.stdAddChar z ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hmul1; exact zero_ne_one hmul1
      exact mul_left_cancel₀ hne (hconj_mul.trans hmul1.symm)
    have hprim_id : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        DirichletCharacter.IsPrimitive,
        (q : ℝ) * ‖∑ n ∈ Finset.Ioc H (H + (N : ℤ)), c n * χ (n : ZMod q)‖ ^ 2 =
          Complex.normSq (∑ u : (ZMod q)ˣ, starRingEnd ℂ (χ (-u : ZMod q)) * S_a u) := by
      intro χ hχ_mem
      have hχ : χ.IsPrimitive := (Finset.mem_filter.mp hχ_mem).2
      -- Pointwise for every `n : ℤ`: `χ (n : ZMod q) * conj(τ(χ)) = ∑ u : (ZMod q)ˣ, conj(χ(-u)) * stdAddChar(u * n)`
      have hpt_n : ∀ n : ℤ,
          χ (n : ZMod q) * starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) =
            ∑ u : (ZMod q)ˣ,
              starRingEnd ℂ (χ (-u : ZMod q)) * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q)) := by
        intro n
        have hg := congrArg (starRingEnd ℂ)
          (gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ (n : ZMod q))
        rw [map_mul, hconj_inv] at hg
        rw [← hg]
        change starRingEnd ℂ (∑ x : ZMod q, χ x * (ZMod.stdAddChar.mulShift (n : ZMod q)) x) = _
        rw [map_sum]
        -- Drop non-units from `∑ x : ZMod q` and reindex `x = (-u : ZMod q)`!
        have hdrop :
            (∑ x : ZMod q, starRingEnd ℂ (χ x * (ZMod.stdAddChar.mulShift (n : ZMod q)) x)) =
              ∑ v : (ZMod q)ˣ,
                starRingEnd ℂ (χ (v : ZMod q)) * ZMod.stdAddChar (-((n : ZMod q) * (v : ZMod q))) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ IsUnit
            (fun x : ZMod q => starRingEnd ℂ (χ x * (ZMod.stdAddChar.mulShift (n : ZMod q)) x))]
          have hzero :
              (∑ x ∈ (Finset.univ : Finset (ZMod q)).filter (fun x => ¬ IsUnit x),
                starRingEnd ℂ (χ x * (ZMod.stdAddChar.mulShift (n : ZMod q)) x)) = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            rw [MulChar.map_nonunit χ (Finset.mem_filter.mp hx).2, zero_mul, map_zero]
          rw [hzero, add_zero]
          symm
          refine Finset.sum_bij (fun (v : (ZMod q)ˣ) _ => (v : ZMod q))
            (fun v _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isUnit⟩)
            (fun _ _ _ _ h => Units.ext h)
            (fun x hx => ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _, IsUnit.unit_spec _⟩)
            (fun v _ => by simp [AddChar.mulShift_apply, map_mul, hstd_conj])
        rw [hdrop]
        -- Reindex `v = -u` on `(ZMod q)ˣ`
        refine Finset.sum_bij (fun (v : (ZMod q)ˣ) _ => -v)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => neg_inj.mp h)
          (fun u _ => ⟨-u, Finset.mem_univ _, neg_neg u⟩)
          (fun v _ => ?_)
        have hneg_val : ((-v : (ZMod q)ˣ) : ZMod q) = -(v : ZMod q) := Units.val_neg v
        rw [hneg_val, neg_neg]
        congr 2; ring
      -- Multiply by `c n` and sum over `n`!
      have hsum_n :
          (∑ n ∈ Finset.Ioc H (H + (N : ℤ)), c n * χ (n : ZMod q)) *
              starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) =
            ∑ u : (ZMod q)ˣ, starRingEnd ℂ (χ (-u : ZMod q)) * S_a u := by
        rw [Finset.sum_mul]
        simp_rw [mul_assoc, hpt_n, Finset.mul_sum]
        rw [Finset.sum_comm]
        dsimp [S_a]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [← hsum_n, map_mul, Complex.normSq_conj, gaussSum_normSq_eq_of_isPrimitive hχ,
        Complex.normSq_eq_norm_sq, mul_comm]
    -- Sum over all `χ` (extending from `filter IsPrimitive` to all `DirichletCharacter ℂ q`)
    -- and apply character orthogonality `DirichletCharacter.sum_char_inv_mul_char_eq`!
    have hconj_unit : ∀ (χ : DirichletCharacter ℂ q) {z : ZMod q},
        IsUnit z → (starRingEnd ℂ) (χ z) = χ z⁻¹ := by
      intro χ z hz
      have hnsq1 : Complex.normSq (χ z) = 1 := by
        rw [dirichletCharacter_normSq_apply, if_pos hz]
      have hconj_mul : (starRingEnd ℂ) (χ z) * χ z = 1 := by
        rw [← Complex.normSq_eq_conj_mul_self, hnsq1, Complex.ofReal_one]
      have hinv_mul : χ z⁻¹ * χ z = 1 := by
        rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hz z).mpr rfl, map_one]
      have hχ_ne : χ z ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hconj_mul; exact zero_ne_one hconj_mul
      exact mul_right_cancel₀ hχ_ne (hconj_mul.trans hinv_mul.symm)
    have horth_C :
        (∑ χ : DirichletCharacter ℂ q,
          (Complex.normSq (∑ u : (ZMod q)ˣ, starRingEnd ℂ (χ (-u : ZMod q)) * S_a u) : ℂ)) =
        ((Nat.totient q : ℝ) : ℂ) * (∑ u : (ZMod q)ˣ, (Complex.normSq (S_a u) : ℂ)) := by
      have hexp2 : ∀ χ : DirichletCharacter ℂ q,
          (Complex.normSq (∑ u : (ZMod q)ˣ, starRingEnd ℂ (χ (-u : ZMod q)) * S_a u) : ℂ) =
            ∑ u₁ : (ZMod q)ˣ, ∑ u₂ : (ZMod q)ˣ,
              (starRingEnd ℂ (S_a u₁) * S_a u₂) *
                (χ ((-u₂ : ZMod q))⁻¹ * χ (-u₁ : ZMod q)) := by
        intro χ
        rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        have hu₂_u : IsUnit (-u₂ : ZMod q) := (-u₂).isUnit
        rw [hconj_unit χ hu₂_u]
        ring
      simp_rw [hexp2]
      rw [Finset.sum_comm]
      have hswap2 :
          (∑ u₁ : (ZMod q)ˣ, ∑ χ : DirichletCharacter ℂ q, ∑ u₂ : (ZMod q)ˣ,
            (starRingEnd ℂ (S_a u₁) * S_a u₂) *
              (χ ((-u₂ : ZMod q))⁻¹ * χ (-u₁ : ZMod q))) =
          ∑ u₁ : (ZMod q)ˣ, ∑ u₂ : (ZMod q)ˣ,
            (starRingEnd ℂ (S_a u₁) * S_a u₂) *
              (∑ χ : DirichletCharacter ℂ q, χ ((-u₂ : ZMod q))⁻¹ * χ (-u₁ : ZMod q)) := by
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      rw [hswap2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.sum_eq_single u₁]
      · have hu₁_u : IsUnit (-u₁ : ZMod q) := (-u₁).isUnit
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu₁_u (-u₁ : ZMod q), if_pos rfl,
          Complex.normSq_eq_conj_mul_self]
        push_cast; ring
      · intro u₂ _ hu_ne
        have hu₂_u : IsUnit (-u₂ : ZMod q) := (-u₂).isUnit
        have hneg_ne : (-u₂ : ZMod q) ≠ (-u₁ : ZMod q) := fun h =>
          hu_ne (Units.ext (neg_inj.mp h))
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu₂_u (-u₁ : ZMod q),
          if_neg hneg_ne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ u₁) hnot
    have horth_R :
        (∑ χ : DirichletCharacter ℂ q,
          Complex.normSq (∑ u : (ZMod q)ˣ, starRingEnd ℂ (χ (-u : ZMod q)) * S_a u)) =
        (Nat.totient q : ℝ) * (∑ u : (ZMod q)ˣ, Complex.normSq (S_a u)) := by
      exact_mod_cast horth_C
    -- Match `∑ u : (ZMod q)ˣ, Complex.normSq (S_a u)` with `∑ a ∈ coprimeResidueFinset q`!
    have hfarey_match :
        (∑ u : (ZMod q)ˣ, Complex.normSq (S_a u)) =
          ∑ a ∈ coprimeResidueFinset q,
            ‖∑ n ∈ Finset.Ioc H (H + (N : ℤ)), c n * addExp ((n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2 := by
      symm
      refine Finset.sum_bij
        (fun a ha => ZMod.unitOfCoprime a (Finset.mem_filter.mp ha).2)
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ ha₁ a₂ ha₂ heq => by
          have hv : ((ZMod.unitOfCoprime a₁ (Finset.mem_filter.mp ha₁).2 : (ZMod q)ˣ) : ZMod q) =
              ((ZMod.unitOfCoprime a₂ (Finset.mem_filter.mp ha₂).2 : (ZMod q)ˣ) : ZMod q) :=
            congrArg Units.val heq
          simp only [ZMod.coe_unitOfCoprime] at hv
          rcases Finset.mem_Icc.mp (Finset.mem_filter.mp ha₁).1 with ⟨h1_lo, h1_hi⟩
          rcases Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂).1 with ⟨h2_lo, h2_hi⟩
          rcases eq_or_lt_of_le hq1 with rfl | hq2
          · omega
          · have hcop1 := (Finset.mem_filter.mp ha₁).2
            have hcop2 := (Finset.mem_filter.mp ha₂).2
            have hlt1 : a₁ < q := lt_of_le_of_ne h1_hi (fun h => by
              subst h; rw [Nat.coprime_self] at hcop1; omega)
            have hlt2 : a₂ < q := lt_of_le_of_ne h2_hi (fun h => by
              subst h; rw [Nat.coprime_self] at hcop2; omega)
            have hmod : a₁ % q = a₂ % q := (ZMod.natCast_eq_natCast_iff' a₁ a₂ q).mp hv
            rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod)
        (fun u _ => by
          rcases eq_or_lt_of_le hq1 with rfl | hq2
          · refine ⟨1, one_mem_coprimeResidueFinset le_rfl, Subsingleton.elim _ _⟩
          · let a := (u : ZMod q).val
            have ha_cop : Nat.Coprime a q :=
              (ZMod.isUnit_iff_coprime a q).mp (by simp [a])
            have ha_pos : 1 ≤ a := by
              by_contra h0
              have ha0 : a = 0 := by omega
              rw [ha0, Nat.coprime_zero_left] at ha_cop
              omega
            have ha_mem : a ∈ coprimeResidueFinset q :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, le_of_lt (ZMod.val_lt _)⟩, ha_cop⟩
            refine ⟨a, ha_mem, Units.ext ?_⟩
            simp [a, ZMod.coe_unitOfCoprime])
        (fun a ha => by
          rw [Complex.normSq_eq_norm_sq]
          suffices hsum_eq :
              (∑ n ∈ Finset.Ioc H (H + (N : ℤ)), c n * addExp ((n : ℝ) * ((a : ℝ) / (q : ℝ)))) =
                S_a (ZMod.unitOfCoprime a (Finset.mem_filter.mp ha).2) by
            rw [hsum_eq]
          dsimp [S_a]
          refine Finset.sum_congr rfl fun n _ => ?_
          congr 1
          have hcast : ((a : ZMod q) * (n : ZMod q)) = ((((a : ℤ) * n : ℤ) : ZMod q)) := by
            push_cast; rfl
          rw [hcast, ZMod.stdAddChar_coe]
          unfold addExp
          congr 1; push_cast; ring)
    -- Put `hprim_id`, `horth_R`, and `hfarey_match` together!
    have hmul_tot :
        (Nat.totient q : ℝ) *
          (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
              DirichletCharacter.IsPrimitive,
            ((q : ℝ) / (Nat.totient q : ℝ)) *
              ‖∑ n ∈ Finset.Ioc H (H + (N : ℤ)), c n * χ (n : ZMod q)‖ ^ 2) =
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive,
          Complex.normSq (∑ u : (ZMod q)ˣ, starRingEnd ℂ (χ (-u : ZMod q)) * S_a u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ hχ => ?_
      rw [← hprim_id χ hχ]
      have hne : (Nat.totient q : ℝ) ≠ 0 := ne_of_gt htot_pos
      field_simp
    have hsub_prim :
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive,
          Complex.normSq (∑ u : (ZMod q)ˣ, starRingEnd ℂ (χ (-u : ZMod q)) * S_a u)) ≤
        ∑ χ : DirichletCharacter ℂ q,
          Complex.normSq (∑ u : (ZMod q)ˣ, starRingEnd ℂ (χ (-u : ZMod q)) * S_a u) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Complex.normSq_nonneg _)
    rw [horth_R, hfarey_match] at hsub_prim
    rw [← hmul_tot] at hsub_prim
    exact le_of_mul_le_mul_left hsub_prim htot_pos
  -- Step 2: Inject the Sigma set of Farey pairs `(q, a)` into `F_set : Finset ℝ` with `δ = 1 / Q^2`!
  let FareyPairs := (Finset.Ioc 0 (Nat.floor Q)).sigma coprimeResidueFinset
  let fareyVal : (Σ _q : ℕ, ℕ) → ℝ := fun qa => (qa.2 : ℝ) / (qa.1 : ℝ)
  have hfarey_inj : Set.InjOn fareyVal (FareyPairs : Set (Σ _q : ℕ, ℕ)) := by
    rintro ⟨q₁, a₁⟩ h₁ ⟨q₂, a₂⟩ h₂ heq
    dsimp [fareyVal] at heq
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp h₁) with ⟨hq₁, ha₁⟩
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp h₂) with ⟨hq₂, ha₂⟩
    have hq₁_pos : 0 < q₁ := (Finset.mem_Ioc.mp hq₁).1
    have hq₂_pos : 0 < q₂ := (Finset.mem_Ioc.mp hq₂).1
    have hq₁_ne : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq₁_pos)
    have hq₂_ne : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq₂_pos)
    have hcross_r : (a₁ : ℝ) * (q₂ : ℝ) = (a₂ : ℝ) * (q₁ : ℝ) :=
      (div_eq_div_iff hq₁_ne hq₂_ne).mp heq
    have hcross : a₁ * q₂ = a₂ * q₁ := by exact_mod_cast hcross_r
    have hcop₁ : Nat.Coprime a₁ q₁ := (Finset.mem_filter.mp ha₁).2
    have hcop₂ : Nat.Coprime a₂ q₂ := (Finset.mem_filter.mp ha₂).2
    have hd12 : q₁ ∣ q₂ := hcop₁.symm.dvd_of_dvd_mul_left ⟨a₂, by linarith⟩
    have hd21 : q₂ ∣ q₁ := hcop₂.symm.dvd_of_dvd_mul_left ⟨a₁, by linarith⟩
    have hq_eq : q₁ = q₂ := Nat.dvd_antisymm hd12 hd21
    subst hq_eq
    have ha_eq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right hq₁_pos hcross
    subst ha_eq; rfl
  let F_set : Finset ℝ := FareyPairs.image fareyVal
  let δ : ℝ := 1 / (Q ^ 2)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le1 : δ ≤ 1 := by
    dsimp [δ]
    exact div_le_one_of_le₀ (by nlinarith : (1 : ℝ) ≤ Q ^ 2) (sq_nonneg Q)
  have hF_in : ∀ x ∈ F_set, 0 < x ∧ x ≤ 1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨q, a⟩, hqa, rfl⟩
    rcases Finset.mem_sigma.mp hqa with ⟨hq, ha⟩
    have hq_pos : 0 < q := (Finset.mem_Ioc.mp hq).1
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1 with ⟨ha1, haq⟩
    dsimp [fareyVal]
    exact ⟨div_pos (Nat.cast_pos.mpr ha1) (Nat.cast_pos.mpr hq_pos),
      (div_le_one (Nat.cast_pos.mpr hq_pos)).mpr (by exact_mod_cast haq)⟩
  have hF_sep : ∀ x ∈ F_set, ∀ y ∈ F_set, x ≠ y → δ ≤ |x - y| ∧ |x - y| ≤ 1 - δ := by
    intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨⟨q₁, a₁⟩, h₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨⟨q₂, a₂⟩, h₂, rfl⟩
    rcases Finset.mem_sigma.mp h₁ with ⟨hq₁, ha₁⟩
    rcases Finset.mem_sigma.mp h₂ with ⟨hq₂, ha₂⟩
    have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hq₁).1
    have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hq₂).1
    have hq₁_Q : (q₁ : ℝ) ≤ Q :=
      le_trans (by exact_mod_cast (Finset.mem_Ioc.mp hq₁).2) (Nat.floor_le (by linarith))
    have hq₂_Q : (q₂ : ℝ) ≤ Q :=
      le_trans (by exact_mod_cast (Finset.mem_Ioc.mp hq₂).2) (Nat.floor_le (by linarith))
    dsimp [fareyVal] at hne ⊢
    refine ⟨?_, ?_⟩
    · -- `|(a₁ : ℝ)/q₁ - (a₂ : ℝ)/q₂| = |(a₁ * q₂ - a₂ * q₁ : ℤ)| / (q₁ * q₂) ≥ 1 / Q^2`
      have hdiff_eq :
          (a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ) =
            (((a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ) : ℤ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
        rw [div_sub_div (a₁ : ℝ) (a₂ : ℝ) (ne_of_gt hq₁_pos) (ne_of_gt hq₂_pos)]
        push_cast; ring
      have hint_ne : ((a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ)) ≠ 0 := by
        intro h0
        apply hne
        have hsub0 : (a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ) = 0 := by
          rw [hdiff_eq, h0, Int.cast_zero, zero_div]
        linarith
      have habs_ge1 : (1 : ℝ) ≤ |(((a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ) : ℤ) : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |(a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ)| :=
          Int.one_le_abs hint_ne
        exact_mod_cast h1
      rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
      calc δ = 1 / (Q * Q) := by dsimp [δ]; ring
        _ ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) :=
            one_div_le_one_div_of_le (mul_pos hq₁_pos hq₂_pos)
              (mul_le_mul hq₁_Q hq₂_Q (le_of_lt hq₂_pos) (by linarith))
        _ ≤ |(((a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ) : ℤ) : ℝ)| / ((q₁ : ℝ) * (q₂ : ℝ)) :=
            div_le_div_of_nonneg_right habs_ge1 (le_of_lt (mul_pos hq₁_pos hq₂_pos))
    · -- Both `x, y ∈ [δ, 1]`, so `|x - y| ≤ 1 - δ`!
      have hx_lo : δ ≤ (a₁ : ℝ) / (q₁ : ℝ) := by
        have ha₁_ge1 : (1 : ℝ) ≤ (a₁ : ℝ) :=
          by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₁).1).1
        calc δ = 1 / (Q * Q) := by dsimp [δ]; ring
          _ ≤ 1 / ((q₁ : ℝ) * 1) :=
              one_div_le_one_div_of_le (by linarith)
                (mul_le_mul hq₁_Q hQ zero_le_one (by linarith))
          _ = 1 / (q₁ : ℝ) := by ring
          _ ≤ (a₁ : ℝ) / (q₁ : ℝ) := div_le_div_of_nonneg_right ha₁_ge1 (le_of_lt hq₁_pos)
      have hy_lo : δ ≤ (a₂ : ℝ) / (q₂ : ℝ) := by
        have ha₂_ge1 : (1 : ℝ) ≤ (a₂ : ℝ) :=
          by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂).1).1
        calc δ = 1 / (Q * Q) := by dsimp [δ]; ring
          _ ≤ 1 / ((q₂ : ℝ) * 1) :=
              one_div_le_one_div_of_le (by linarith)
                (mul_le_mul hq₂_Q hQ zero_le_one (by linarith))
          _ = 1 / (q₂ : ℝ) := by ring
          _ ≤ (a₂ : ℝ) / (q₂ : ℝ) := div_le_div_of_nonneg_right ha₂_ge1 (le_of_lt hq₂_pos)
      have hx_hi : (a₁ : ℝ) / (q₁ : ℝ) ≤ 1 :=
        (div_le_one hq₁_pos).mpr
          (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₁).1).2)
      have hy_hi : (a₂ : ℝ) / (q₂ : ℝ) ≤ 1 :=
        (div_le_one hq₂_pos).mpr
          (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂).1).2)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hadd := additive_large_sieve_unconditional F_set hδ_pos hδ_le1 hF_in hF_sep H hN c
  have hδ_inv_eq : δ⁻¹ = Q ^ 2 := by dsimp [δ]; simp
  rw [hδ_inv_eq] at hadd
  have hsum_farey_eq :
      (∑ q ∈ Finset.Ioc 0 (Nat.floor Q), ∑ a ∈ coprimeResidueFinset q,
        ‖∑ n ∈ Finset.Ioc H (H + (N : ℤ)), c n * addExp ((n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ^ 2) =
      ∑ x ∈ F_set, ‖∑ n ∈ Finset.Ioc H (H + (N : ℤ)), c n * addExp ((n : ℝ) * x)‖ ^ 2 := by
    dsimp [F_set, FareyPairs]
    rw [Finset.sum_image hfarey_inj, Finset.sum_sigma']
  exact le_trans (le_trans (Finset.sum_le_sum hchar_to_farey) (le_of_eq hsum_farey_eq)) hadd

/-!
## 3. Unclipped `0 < θ ≤ 1` Maynard–Tao Sieve Transfer, `Δ = 294` under `ElliottHalberstamConjecture`, and the `k = 2` Selberg Parity-Barrier No-Go Theorem
-/

/-- **Unclipped `0 < θ ≤ 1` Asymptotic `W`-Tricked Maynard–Tao Sieve Transfer**:
Removing the `θ ≤ 1 / 2` clipping from `maynard_asymptotic_wTrick_transfer_of_primeThetaDistributionLevel`,
for **every** level of distribution `0 < θ ≤ 1` (`PrimeThetaDistributionLevel θ`), **every**
margin `0 < ε < θ / 2`, **every** admissible `k`-tuple `h` (`2 ≤ k`), and **every** simplex step
profile `(x, g)` (`1 ≤ L`, `IsSimplexPartition L T x`, `∀ j, 0 ≤ g j`,
`0 < maynardBoxRayleighQuotient k L x g`), there exist fixed pre-sieve parameters `w, W, b₀, X₀`
independent of `X` such that for all `X ≥ X₀`, `R := Nat.floor ((X : ℝ) ^ (θ / 2 - ε / 4))` and
`lam := maynardSimplexLambda k L R W x g` satisfy `(R : ℝ)^2 ≤ (X : ℝ)^θ`, `R^2 < X`, positive
progression mass, and the unclipped discrete Rayleigh lower bound
`((θ / 2 - ε) * maynardBoxRayleighQuotient k L x g) * S₁ ≤ S₂`. -/
theorem maynard_asymptotic_wTrick_transfer_unclipped
    {k L : ℕ} {θ ε T : ℝ} {h : Fin k → ℕ} {x : Fin (L + 1) → ℝ} {g : Fin L → ℝ}
    (hk : 2 ≤ k) (hL : 1 ≤ L)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (hε_pos : 0 < ε) (hε_lt : ε < θ / 2)
    (hadm : IsAdmissibleTuple k h)
    (hx : IsSimplexPartition L T x) (hg_nn : ∀ j : Fin L, 0 ≤ g j)
    (hM_pos : 0 < maynardBoxRayleighQuotient k L x g)
    (hDist : PrimeThetaDistributionLevel θ) :
    ∃ (w W b₀ X₀ : ℕ),
      W = (∏ p ∈ (Finset.Icc 2 w).filter Nat.Prime, p) ∧
      4 ≤ X₀ ∧
      (∀ m : ℕ, ∀ p ∈ (Finset.Icc 2 w).filter Nat.Prime, ∀ i : Fin k,
        ¬ (p ∣ (W * m + b₀ + h i))) ∧
      ∀ X : ℕ, X₀ ≤ X →
        ∃ (R : ℕ) (lam : (Fin k → ℕ) → ℝ),
          (R : ℝ) ^ 2 ≤ (X : ℝ) ^ θ ∧
          R ^ 2 < X ∧
          0 < (∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀)) ∧
          ((θ / 2 - ε) * maynardBoxRayleighQuotient k L x g) *
              (∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀)) ≤
            ∑ m ∈ Finset.Icc X (2 * X),
              maynardTupleWeight k R h lam (W * m + b₀) *
                (∑ i : Fin k, if Nat.Prime (W * m + b₀ + h i) then (1 : ℝ) else 0) := by
  have hk1 : 1 ≤ k := by omega
  rcases maynardBoxIntegral_pos_of_rayleigh_pos hx hM_pos with ⟨hI_pos, hJ_pos⟩
  let I_k := maynardBoxIntegralI k L x g
  let J_k := maynardBoxIntegralJ k L x g
  let M_k := maynardBoxRayleighQuotient k L x g
  let G := ∑ j : Fin L, g j
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun j _ => hg_nn j
  -- Step 1: Rungs `c₃ = θ / 2 - ε < c₂ < c₁ < c < θ / 2`, with `2 * c = θ - ε / 2 ≤ 1 - ε / 2`!
  let c : ℝ := θ / 2 - ε / 4
  let c₁ : ℝ := θ / 2 - ε / 2
  let c₂ : ℝ := θ / 2 - (3 / 4) * ε
  let c₃ : ℝ := θ / 2 - ε
  have hc₃_pos : 0 < c₃ := by dsimp [c₃]; linarith only [hε_lt]
  have hc₂_gt : c₃ < c₂ := by dsimp [c₂, c₃]; linarith only [hε_pos]
  have hc₁_gt : c₂ < c₁ := by dsimp [c₁, c₂]; linarith only [hε_pos]
  have hc_gt : c₁ < c := by dsimp [c, c₁]; linarith only [hε_pos]
  have hc_pos : 0 < c := lt_trans (lt_trans (lt_trans hc₃_pos hc₂_gt) hc₁_gt) hc_gt
  have h2c_le_θ : 2 * c ≤ θ := by dsimp [c]; linarith only [hε_pos]
  have h2c_le_sub : 2 * c ≤ 1 - ε / 2 := by dsimp [c]; linarith only [hθ_le]
  let ρ : ℝ := ε / (4 * θ)
  have hρ_pos : 0 < ρ := div_pos hε_pos (by linarith only [hθ_pos])
  have hρ_lt : ρ < 1 / 8 := by
    dsimp [ρ]
    rw [div_lt_div_iff₀ (by linarith only [hθ_pos]) (by norm_num)]
    linarith only [hε_lt]
  have hc₂_le_c₁ρ : c₂ ≤ c₁ * (1 - 2 * ρ) := by
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ_pos
    have hid : c₁ * (1 - 2 * ρ) - c₂ = ε ^ 2 / (4 * θ) := by
      dsimp [c₁, c₂, ρ]; field_simp; ring
    have hsq_pos : 0 ≤ ε ^ 2 / (4 * θ) := div_nonneg (sq_nonneg ε) (by linarith only [hθ_pos])
    linarith only [hid, hsq_pos]
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := min (1 / (4 * ((k + 1 : ℕ) : ℝ))) (ρ / (4 * ((k + 1 : ℕ) : ℝ)))
  have hδ_pos : 0 < δ :=
    lt_min (div_pos one_pos (by linarith only [hk1_pos]))
      (div_pos hρ_pos (by linarith only [hk1_pos]))
  have hk1δ : ((k + 1 : ℕ) : ℝ) * δ ≤ ρ / 4 := by
    calc ((k + 1 : ℕ) : ℝ) * δ
        ≤ ((k + 1 : ℕ) : ℝ) * (ρ / (4 * ((k + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hk1_pos)
      _ = ρ / 4 := by have hne := ne_of_gt hk1_pos; field_simp
  -- Step 2: Fix `w`, `W`, and `b₀ < W` independent of `X`
  let h_sup : ℕ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ h
  let w_req₁ : ℝ := (4 * (k : ℝ) ^ 2) ^ 2
  let w_req₂ : ℝ := ((6 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k * G ^ (2 * k)) / ((ρ / 4) * I_k)) ^ 2
  let w_req₃ : ℝ := (((k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k + 5) * G ^ (2 * k)) / ((ρ / 4) * J_k)) ^ 2
  obtain ⟨w_raw, hw_raw⟩ := exists_nat_gt
    (max (max (7 : ℝ) (h_sup : ℝ)) (max w_req₁ (max w_req₂ w_req₃)))
  let w : ℕ := max w_raw (max 7 h_sup)
  have hw7 : 7 ≤ w := le_trans (le_max_left 7 h_sup) (le_max_right w_raw _)
  have hdiam : ∀ i : Fin k, h i ≤ w := fun i =>
    le_trans (Finset.le_sup' h (Finset.mem_univ i))
      (le_trans (le_max_right 7 h_sup) (le_max_right w_raw _))
  have hw_gt_reqs : max w_req₁ (max w_req₂ w_req₃) < (w : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _)
      (lt_of_lt_of_le hw_raw (by exact_mod_cast le_max_left w_raw (max 7 h_sup)))
  have hw_sqrt_pos : 0 < Real.sqrt (w : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hkw : 2 * (k : ℝ) ^ 2 / Real.sqrt (w : ℝ) ≤ 1 / 2 := by
    have h1 : (4 * (k : ℝ) ^ 2) ^ 2 ≤ (w : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_max_left _ _) hw_gt_reqs)
    have h2 : 4 * (k : ℝ) ^ 2 ≤ Real.sqrt (w : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * (k : ℝ) ^ 2)]
      exact Real.sqrt_le_sqrt h1
    rw [div_le_iff₀ hw_sqrt_pos]
    linarith only [h2]
  have hw_I :
      (6 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k * G ^ (2 * k)) / Real.sqrt (w : ℝ) ≤ (ρ / 4) * I_k := by
    have hden_pos : 0 < (ρ / 4) * I_k := mul_pos (by linarith only [hρ_pos]) hI_pos
    have h1 : w_req₂ ≤ (w : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hw_gt_reqs)
    have hnum_nn : 0 ≤ 6 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k * G ^ (2 * k) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (by norm_num) _))
        (pow_nonneg hG_nn _)
    have h2 : (6 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k * G ^ (2 * k)) / ((ρ / 4) * I_k) ≤ Real.sqrt (w : ℝ) := by
      rw [← Real.sqrt_sq (div_nonneg hnum_nn (le_of_lt hden_pos))]
      exact Real.sqrt_le_sqrt h1
    rw [div_le_iff₀ hw_sqrt_pos]
    have h3 := (div_le_iff₀ hden_pos).mp h2
    linarith only [h3, mul_comm ((ρ / 4) * I_k) (Real.sqrt (w : ℝ))]
  have hw_J :
      ((k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k + 5) * G ^ (2 * k)) / Real.sqrt (w : ℝ) ≤ (ρ / 4) * J_k := by
    have hden_pos : 0 < (ρ / 4) * J_k := mul_pos (by linarith only [hρ_pos]) hJ_pos
    have h1 : w_req₃ ≤ (w : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hw_gt_reqs)
    have hnum_nn : 0 ≤ (k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k + 5) * G ^ (2 * k) :=
      mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg k) 3) (pow_nonneg (by norm_num) _))
        (pow_nonneg hG_nn _)
    have h2 : ((k : ℝ) ^ 3 * (2 : ℝ) ^ (2 * k + 5) * G ^ (2 * k)) / ((ρ / 4) * J_k) ≤
        Real.sqrt (w : ℝ) := by
      rw [← Real.sqrt_sq (div_nonneg hnum_nn (le_of_lt hden_pos))]
      exact Real.sqrt_le_sqrt h1
    rw [div_le_iff₀ hw_sqrt_pos]
    have h3 := (div_le_iff₀ hden_pos).mp h2
    linarith only [h3, mul_comm ((ρ / 4) * J_k) (Real.sqrt (w : ℝ))]
  let P_w := (Finset.Icc 2 w).filter Nat.Prime
  let W : ℕ := ∏ p ∈ P_w, p
  have hP_w_pr : ∀ p ∈ P_w, Nat.Prime p := fun _ hp => (Finset.mem_filter.mp hp).2
  obtain ⟨_, b₀, hb₀_lt, havoid⟩ := exists_wTrick_admissible_progression hadm P_w hP_w_pr
  have hW_pos : 1 ≤ W :=
    Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (hP_w_pr p hp).pos)
  have h2_dvd_W : 2 ∣ W :=
    Finset.dvd_prod_of_mem (fun p => p)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩)
  have hW_ge2 : 2 ≤ W := Nat.le_of_dvd hW_pos h2_dvd_W
  -- Step 3: Invoke `PrimeThetaDistributionLevel θ` at `A_nat = 2 ^ (4 * k) + 8 * k + 6`
  let A_nat : ℕ := 2 ^ (4 * k) + 8 * k + 6
  have hA_pos : (0 : ℝ) < (A_nat : ℝ) :=
    Nat.cast_pos.mpr (Nat.add_pos_right (2 ^ (4 * k) + 8 * k) (by omega))
  obtain ⟨B_BV, hB_nn, C_BV, hC_pos, hBV_all⟩ := hDist (A_nat : ℝ) hA_pos
  obtain ⟨C_B, hCB_pos, hCB_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow hB_nn (by linarith only [hε_pos] : 0 < ε / 4)
  obtain ⟨C_L1, hCL1_pos, hCL1_bound⟩ :=
    one_add_log_rpow_le_const_mul_rpow (B := ((6 * k : ℕ) : ℝ)) (Nat.cast_nonneg _)
      (by linarith only [hε_pos] : 0 < ε / 4)
  -- Step 4: Assemble master threshold `L_thresh` with `ε / 4` and `ε / 2` margins (unclipped up to `θ = 1`)!
  have htotW_ratio_pos : 0 < (Nat.totient W : ℝ) / (W : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hW_pos)) (Nat.cast_pos.mpr hW_pos)
  have hw_min_pos : 0 < simplexMinBinWidth hL x := (simplexMinBinWidth_bounds hL hx).1
  let M_req : ℝ :=
    max 1 (max (totientAsymptoticConst W)
      ((2 * totientAsymptoticConst W) / (δ * simplexMinBinWidth hL x)))
  let L_req_M : ℝ :=
    (M_req / ((Nat.totient W : ℝ) / (W : ℝ)) + Real.log 2) / c
  let L_req_c₁ : ℝ :=
    (Real.log 2 + c₁ * Real.log (4 * (W : ℝ))) / (ε / 4)
  let K_mod : ℝ := (W : ℝ) * C_B * (4 * (W : ℝ)) ^ (ε / 4)
  have hK_mod_pos : 0 < K_mod :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hW_pos) hCB_pos)
      (Real.rpow_pos_of_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hW_pos)) _)
  let L_req_mod : ℝ := Real.log K_mod / (ε / 4)
  let η₁ : ℝ := min (1 / 2) ((c₂ - c₃) / (4 * (c₃ + 1)))
  have hη₁_pos : 0 < η₁ :=
    lt_min (by norm_num)
      (div_pos (by linarith only [hc₂_gt]) (by linarith only [hc₃_pos]))
  let K_S1 : ℝ :=
    (2 * (G ^ (2 * k) + 1) * (2 : ℝ) ^ (4 * k) * C_L1) / (η₁ * ((1 / 2) * I_k))
  have hKS1_pos : 0 < K_S1 :=
    div_pos
      (mul_pos (mul_pos (mul_pos (by norm_num)
        (add_pos_of_nonneg_of_pos (pow_nonneg hG_nn (2 * k)) zero_lt_one))
        (pow_pos (by norm_num) _)) hCL1_pos)
      (mul_pos hη₁_pos (mul_pos (by norm_num) hI_pos))
  let L_req_S1 : ℝ := max (Real.log K_S1 / (ε / 4)) (Real.log 2 / (ε / 2))
  let K_E2 : ℝ := 30 * ((2 : ℝ) ^ (4 * k)) * (G ^ (2 * k)) * Real.sqrt (C_BV * (W : ℝ))
  let L_req_S2 : ℝ :=
    ((k : ℝ) * K_E2) / (((c₂ - c₃) / 2) * M_k * ((1 / 2) * I_k))
  let L_req_aux : ℝ := max (totientAsymptoticConst 1) (Real.log (4 * (W : ℝ)))
  let L_thresh : ℝ :=
    max (max L_req_M L_req_c₁) (max (max L_req_mod L_req_S1) (max L_req_S2 L_req_aux))
  obtain ⟨X₀_raw, hX₀_raw⟩ :=
    exists_nat_gt (max ((max 4 w : ℕ) : ℝ) (Real.exp L_thresh))
  let X₀ : ℕ := max X₀_raw (max 4 w)
  have hX₀4 : 4 ≤ X₀ := le_trans (le_max_left 4 w) (le_max_right X₀_raw _)
  refine ⟨w, W, b₀, X₀, rfl, hX₀4, havoid, fun X hX_ge => ?_⟩
  have hX4 : 4 ≤ X := le_trans hX₀4 hX_ge
  have hw_le_X : w ≤ X :=
    le_trans (le_trans (le_max_right 4 w) (le_max_right X₀_raw _)) hX_ge
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_gt : L_thresh < Real.log (X : ℝ) := by
    have hexp_lt : Real.exp L_thresh < (X : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _)
        (lt_of_lt_of_le hX₀_raw (by exact_mod_cast le_trans (le_max_left X₀_raw _) hX_ge))
    rw [← Real.log_exp L_thresh]
    exact Real.log_lt_log (Real.exp_pos L_thresh) hexp_lt
  have hL_M : L_req_M ≤ Real.log (X : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlogX_gt)
  have hL_c₁ : L_req_c₁ ≤ Real.log (X : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlogX_gt)
  have hL_mod : L_req_mod ≤ Real.log (X : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hlogX_gt)
  have hL_S1 : L_req_S1 ≤ Real.log (X : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hlogX_gt)
  have hL_S2 : L_req_S2 ≤ Real.log (X : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hlogX_gt)
  have hL_aux : L_req_aux ≤ Real.log (X : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hlogX_gt)
  let R : ℕ := Nat.floor ((X : ℝ) ^ c)
  let lam := maynardSimplexLambda k L R W x g
  have hX_eps2_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ (ε / 2) := by
    have h1 : Real.log 2 / (ε / 2) ≤ Real.log (X : ℝ) :=
      le_trans (le_max_right _ _) hL_S1
    have h2 : Real.log 2 ≤ Real.log (X : ℝ) * (ε / 2) :=
      (div_le_iff₀ (by linarith only [hε_pos] : 0 < ε / 2)).mp h1
    conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [Real.rpow_def_of_pos hX_pos]
    exact Real.exp_le_exp.mpr h2
  have hR_le_Xc : (R : ℝ) ≤ (X : ℝ) ^ c :=
    Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hX_pos c))
  have hR2_le_sub : (R : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 - ε / 2) := by
    calc (R : ℝ) ^ 2 ≤ ((X : ℝ) ^ c) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le_Xc 2
      _ = (X : ℝ) ^ (c * (2 : ℝ)) := by
          rw [← Real.rpow_natCast ((X : ℝ) ^ c) 2, ← Real.rpow_mul (le_of_lt hX_pos)]
          norm_num
      _ ≤ (X : ℝ) ^ (1 - ε / 2) :=
          Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [h2c_le_sub])
  have hR2_lt : R ^ 2 < X := by
    have h2R2_le_X : 2 * ((R : ℝ) ^ 2) ≤ (X : ℝ) := by
      calc 2 * ((R : ℝ) ^ 2)
          ≤ (X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (1 - ε / 2) :=
            mul_le_mul hX_eps2_ge2 hR2_le_sub (sq_nonneg _)
              (le_of_lt (Real.rpow_pos_of_pos hX_pos _))
        _ = (X : ℝ) ^ ((ε / 2) + (1 - ε / 2)) := (Real.rpow_add hX_pos _ _).symm
        _ = (X : ℝ) := by
            have he1 : (ε / 2) + (1 - ε / 2) = 1 := by ring
            rw [he1, Real.rpow_one]
    have hX4_r : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
    have hR2_nn : (0 : ℝ) ≤ (R : ℝ) ^ 2 := sq_nonneg _
    have hlt_r : ((R ^ 2 : ℕ) : ℝ) < (X : ℝ) := by
      rw [Nat.cast_pow]
      linarith only [h2R2_le_X, hX4_r, hR2_nn]
    exact Nat.cast_lt.mp hlt_r
  refine ⟨R, lam, ?_, hR2_lt, ?_⟩
  · calc (R : ℝ) ^ 2 ≤ ((X : ℝ) ^ c) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le_Xc 2
      _ = (X : ℝ) ^ (c * (2 : ℝ)) := by
          rw [← Real.rpow_natCast ((X : ℝ) ^ c) 2, ← Real.rpow_mul (le_of_lt hX_pos)]
          norm_num
      _ ≤ (X : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [h2c_le_θ])
  · have hc_logX : M_req / ((Nat.totient W : ℝ) / (W : ℝ)) + Real.log 2 ≤ c * Real.log (X : ℝ) := by
      have h1 := (div_le_iff₀ hc_pos).mp hL_M
      linarith only [h1, mul_comm (Real.log (X : ℝ)) c]
    have hMreq_ge1 : 1 ≤ M_req := le_max_left 1 _
    have hXc_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ c := by
      have hlog2_le : Real.log 2 ≤ Real.log (X : ℝ) * c := by
        have hpos_q : 0 ≤ M_req / ((Nat.totient W : ℝ) / (W : ℝ)) :=
          div_nonneg (le_trans zero_le_one hMreq_ge1) (le_of_lt htotW_ratio_pos)
        linarith only [hc_logX, hpos_q, mul_comm c (Real.log (X : ℝ))]
      rw [Real.rpow_def_of_pos hX_pos, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr hlog2_le
    have hR_ge1 : 1 ≤ R := by
      dsimp [R]
      exact (Nat.one_le_floor_iff ((X : ℝ) ^ c)).mpr (le_trans (by norm_num) hXc_ge2)
    have hR_half_Xc : (1 / 2) * (X : ℝ) ^ c ≤ (R : ℝ) := by
      have hlt : (X : ℝ) ^ c - 1 < (R : ℝ) := Nat.sub_one_lt_floor ((X : ℝ) ^ c)
      linarith only [hlt, hXc_ge2]
    have hlogR_lo : c * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (R : ℝ) := by
      have hhalf_pos : 0 < (1 / 2 : ℝ) * (X : ℝ) ^ c :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos hX_pos c)
      have h1 := Real.log_le_log hhalf_pos hR_half_Xc
      rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hX_pos c)),
        Real.log_rpow hX_pos c, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h1
      linarith only [h1]
    let M_log : ℝ := ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log (R : ℝ)
    have hM_ge_req : M_req ≤ M_log := by
      have h1 : M_req / ((Nat.totient W : ℝ) / (W : ℝ)) ≤ Real.log (R : ℝ) := by
        linarith only [hc_logX, hlogR_lo]
      have h2 := (div_le_iff₀ htotW_ratio_pos).mp h1
      dsimp [M_log]
      linarith only [h2, mul_comm (Real.log (R : ℝ)) ((Nat.totient W : ℝ) / (W : ℝ))]
    have hM_ge_one : 1 ≤ M_log := le_trans (le_max_left 1 _) hM_ge_req
    have hM_ge_const : totientAsymptoticConst W ≤ M_log :=
      le_trans (le_trans (le_max_left _ _) (le_max_right 1 _)) hM_ge_req
    have hδ_bin : 2 * totientAsymptoticConst W ≤ δ * M_log * simplexMinBinWidth hL x := by
      have h1 : (2 * totientAsymptoticConst W) / (δ * simplexMinBinWidth hL x) ≤ M_log :=
        le_trans (le_trans (le_max_right _ _) (le_max_right 1 _)) hM_ge_req
      have h2 := (div_le_iff₀ (mul_pos hδ_pos hw_min_pos)).mp h1
      linarith only [h2, show M_log * (δ * simplexMinBinWidth hL x) =
        δ * M_log * simplexMinBinWidth hL x by ring]
    rcases maynard_singleScale_s1_s2_rayleigh_bound hk1 hL hR_ge1 hw7 rfl hkw hx hg_nn
      hI_pos hJ_pos hρ_pos hρ_lt hδ_pos hk1δ hδ_bin hM_ge_const hM_ge_one hw_I hw_J with
      ⟨hQ1_half, hQ2_vs_Q1⟩
    let Q₁ := maynardS1QuadraticForm k R W lam
    have hQ1_pos : 0 < Q₁ := lt_of_lt_of_le (mul_pos (by norm_num) hI_pos) hQ1_half
    have hXQ1_pos : 0 < (X : ℝ) * Q₁ := mul_pos hX_pos hQ1_pos
    have hsupp : ∀ d : Fin k → ℕ, d ∉ maynardSupportSet k R W → lam d = 0 := by
      intro d hd; unfold lam maynardSimplexLambda; exact if_neg hd
    have hs1_approx := abs_le.mp
      (maynard_s1_interval_approx hadm.1 hdiam havoid hsupp (X := X))
    let S₁_sum := ∑ m ∈ Finset.Icc X (2 * X), maynardTupleWeight k R h lam (W * m + b₀)
    let L_X : ℝ := 1 + Real.log (X : ℝ)
    have hLX_pos : 0 < L_X :=
      add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hX_ge1)
    have hC1_le_LX : totientAsymptoticConst 1 ≤ L_X := by
      have h1 : totientAsymptoticConst 1 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hL_aux
      dsimp [L_X]; linarith only [h1]
    have hlogW_le_LX : Real.log (4 * (W : ℝ)) ≤ L_X := by
      have h1 : Real.log (4 * (W : ℝ)) ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hL_aux
      dsimp [L_X]; linarith only [h1]
    have hErr1_le : 2 * (∑ d ∈ maynardSupportSet k R W, |lam d|) ^ 2 ≤ η₁ * ((X : ℝ) * Q₁) := by
      have hR_le_X : (R : ℝ) ≤ (X : ℝ) := by
        have h1 : R ≤ R ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right R hR_ge1
        exact_mod_cast le_trans h1 (le_of_lt hR2_lt)
      have hlogR_le : Real.log (R : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hR_ge1) hR_le_X
      have h1R_le : 1 + Real.log (R : ℝ) ≤ L_X := by dsimp [L_X]; linarith only [hlogR_le]
      have hCR_le : totientAsymptoticConst 1 + Real.log (R : ℝ) ≤ 2 * L_X := by
        dsimp [L_X]; linarith only [hC1_le_LX, hlogR_le]
      have h1Rk : (1 + Real.log (R : ℝ)) ^ k ≤ L_X ^ k :=
        pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hR_ge1))) h1R_le k
      have hcard_LX : ((maynardSupportSet k R W).card : ℝ) ≤ (R : ℝ) * L_X ^ k :=
        le_trans (card_maynardSupportSet_le (k := k) (W := W) hR_ge1)
          (mul_le_mul_of_nonneg_left h1Rk (Nat.cast_nonneg R))
      have hsum_lam :
          (∑ d ∈ maynardSupportSet k R W, |lam d|) ≤
            G ^ k * (2 : ℝ) ^ (2 * k) * (R : ℝ) * L_X ^ (3 * k) := by
        calc (∑ d ∈ maynardSupportSet k R W, |lam d|)
            ≤ ∑ _d ∈ maynardSupportSet k R W,
                (G ^ k * (totientAsymptoticConst 1 + Real.log (R : ℝ)) ^ (2 * k)) :=
              Finset.sum_le_sum fun d _ => abs_maynardSimplexLambda_le hR_ge1 hx hg_nn d
          _ = ((maynardSupportSet k R W).card : ℝ) *
                (G ^ k * (totientAsymptoticConst 1 + Real.log (R : ℝ)) ^ (2 * k)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((R : ℝ) * L_X ^ k) * (G ^ k * (2 * L_X) ^ (2 * k)) :=
              mul_le_mul hcard_LX
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀
                    (add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl))
                      (Real.log_nonneg (by exact_mod_cast hR_ge1)))
                    hCR_le (2 * k))
                  (pow_nonneg hG_nn k))
                (mul_nonneg (pow_nonneg hG_nn k)
                  (pow_nonneg (add_nonneg (le_of_lt (totientAsymptoticConst_pos le_rfl))
                    (Real.log_nonneg (by exact_mod_cast hR_ge1))) _))
                (mul_nonneg (Nat.cast_nonneg R) (pow_nonneg (le_of_lt hLX_pos) k))
          _ = G ^ k * (2 : ℝ) ^ (2 * k) * (R : ℝ) * (L_X ^ k * L_X ^ (2 * k)) := by
              rw [mul_pow]; ring
          _ = G ^ k * (2 : ℝ) ^ (2 * k) * (R : ℝ) * L_X ^ (3 * k) := by
              have hk3 : k + 2 * k = 3 * k := by omega
              rw [← pow_add, hk3]
      have hsq_lam :
          2 * (∑ d ∈ maynardSupportSet k R W, |lam d|) ^ 2 ≤
            2 * (G ^ (2 * k) + 1) * (2 : ℝ) ^ (4 * k) * ((R : ℝ) ^ 2 * L_X ^ (6 * k)) := by
        have h1 : (∑ d ∈ maynardSupportSet k R W, |lam d|) ^ 2 ≤
            (G ^ k * (2 : ℝ) ^ (2 * k) * (R : ℝ) * L_X ^ (3 * k)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum_lam 2
        have h2 : (G ^ k * (2 : ℝ) ^ (2 * k) * (R : ℝ) * L_X ^ (3 * k)) ^ 2 =
            G ^ (2 * k) * (2 : ℝ) ^ (4 * k) * ((R : ℝ) ^ 2 * L_X ^ (6 * k)) := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          have e1 : k * 2 = 2 * k := by omega
          have e2 : 2 * k * 2 = 4 * k := by omega
          have e3 : 3 * k * 2 = 6 * k := by omega
          rw [e1, e2, e3]; ring
        have h3 : G ^ (2 * k) ≤ G ^ (2 * k) + 1 := le_add_of_nonneg_right zero_le_one
        have hfac_nn : 0 ≤ (2 : ℝ) ^ (4 * k) * ((R : ℝ) ^ 2 * L_X ^ (6 * k)) :=
          mul_nonneg (pow_nonneg (by norm_num) _)
            (mul_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hLX_pos) _))
        have h4 := mul_le_mul_of_nonneg_right h3 hfac_nn
        rw [h2] at h1
        linarith only [h1, h4]
      have hLX_6k : L_X ^ (6 * k) ≤ C_L1 * (X : ℝ) ^ (ε / 4) := by
        have h := hCL1_bound (X : ℝ) hX_ge1
        rwa [Real.rpow_natCast] at h
      have hR2_LX : (R : ℝ) ^ 2 * L_X ^ (6 * k) ≤ C_L1 * (X : ℝ) ^ (1 - ε / 4) := by
        calc (R : ℝ) ^ 2 * L_X ^ (6 * k)
            ≤ (X : ℝ) ^ (1 - ε / 2) * (C_L1 * (X : ℝ) ^ (ε / 4)) :=
              mul_le_mul hR2_le_sub hLX_6k (pow_nonneg (le_of_lt hLX_pos) _)
                (le_of_lt (Real.rpow_pos_of_pos hX_pos _))
          _ = C_L1 * ((X : ℝ) ^ (1 - ε / 2) * (X : ℝ) ^ (ε / 4)) := by ring
          _ = C_L1 * (X : ℝ) ^ (1 - ε / 4) := by
              rw [← Real.rpow_add hX_pos]; congr 1; ring
      have hKS1_le : K_S1 ≤ (X : ℝ) ^ (ε / 4) := by
        have h1 : Real.log K_S1 / (ε / 4) ≤ Real.log (X : ℝ) :=
          le_trans (le_max_left _ _) hL_S1
        have hlogK : Real.log K_S1 ≤ Real.log (X : ℝ) * (ε / 4) :=
          (div_le_iff₀ (by linarith only [hε_pos] : 0 < ε / 4)).mp h1
        rw [Real.rpow_def_of_pos hX_pos, ← Real.exp_log hKS1_pos]
        exact Real.exp_le_exp.mpr hlogK
      have hKS1_X : K_S1 * (X : ℝ) ^ (1 - ε / 4) ≤ (X : ℝ) := by
        calc K_S1 * (X : ℝ) ^ (1 - ε / 4)
            ≤ (X : ℝ) ^ (ε / 4) * (X : ℝ) ^ (1 - ε / 4) :=
              mul_le_mul_of_nonneg_right hKS1_le (le_of_lt (Real.rpow_pos_of_pos hX_pos _))
          _ = (X : ℝ) ^ ((ε / 4) + (1 - ε / 4)) := (Real.rpow_add hX_pos _ _).symm
          _ = (X : ℝ) := by
              have he1 : (ε / 4) + (1 - ε / 4) = 1 := by ring
              rw [he1, Real.rpow_one]
      have hK_def :
          2 * (G ^ (2 * k) + 1) * (2 : ℝ) ^ (4 * k) * C_L1 =
            (η₁ * ((1 / 2) * I_k)) * K_S1 := by
        have hne : η₁ * ((1 / 2) * I_k) ≠ 0 :=
          ne_of_gt (mul_pos hη₁_pos (mul_pos (by norm_num) hI_pos))
        exact (mul_div_cancel₀ _ hne).symm
      calc 2 * (∑ d ∈ maynardSupportSet k R W, |lam d|) ^ 2
          ≤ 2 * (G ^ (2 * k) + 1) * (2 : ℝ) ^ (4 * k) * ((R : ℝ) ^ 2 * L_X ^ (6 * k)) := hsq_lam
        _ ≤ 2 * (G ^ (2 * k) + 1) * (2 : ℝ) ^ (4 * k) * (C_L1 * (X : ℝ) ^ (1 - ε / 4)) :=
            mul_le_mul_of_nonneg_left hR2_LX
              (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (pow_nonneg hG_nn (2 * k)) zero_le_one))
                (pow_nonneg (by norm_num) _))
        _ = (2 * (G ^ (2 * k) + 1) * (2 : ℝ) ^ (4 * k) * C_L1) * (X : ℝ) ^ (1 - ε / 4) := by ring
        _ = (η₁ * ((1 / 2) * I_k)) * (K_S1 * (X : ℝ) ^ (1 - ε / 4)) := by rw [hK_def]; ring
        _ ≤ (η₁ * ((1 / 2) * I_k)) * (X : ℝ) :=
            mul_le_mul_of_nonneg_left hKS1_X
              (mul_nonneg (le_of_lt hη₁_pos) (mul_nonneg (by norm_num) (le_of_lt hI_pos)))
        _ = η₁ * ((X : ℝ) * ((1 / 2) * I_k)) := by ring
        _ ≤ η₁ * ((X : ℝ) * Q₁) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ1_half (le_of_lt hX_pos))
              (le_of_lt hη₁_pos)
    have hS1_lo : (1 - η₁) * ((X : ℝ) * Q₁) ≤ S₁_sum := by
      have h1 := hs1_approx.1
      change -(2 * (∑ d ∈ maynardSupportSet k R W, |lam d|) ^ 2) ≤ S₁_sum - (X : ℝ) * Q₁ at h1
      linarith only [h1, hErr1_le,
        show (1 - η₁) * ((X : ℝ) * Q₁) = (X : ℝ) * Q₁ - η₁ * ((X : ℝ) * Q₁) by ring]
    have hS1_hi : S₁_sum ≤ (1 + η₁) * ((X : ℝ) * Q₁) := by
      have h2 := hs1_approx.2
      change S₁_sum - (X : ℝ) * Q₁ ≤ 2 * (∑ d ∈ maynardSupportSet k R W, |lam d|) ^ 2 at h2
      linarith only [h2, hErr1_le,
        show (1 + η₁) * ((X : ℝ) * Q₁) = (X : ℝ) * Q₁ + η₁ * ((X : ℝ) * Q₁) by ring]
    have hS1_pos : 0 < S₁_sum := by
      have hη₁_half : η₁ ≤ 1 / 2 := min_le_left _ _
      have hhalf_le : (1 / 2) * ((X : ℝ) * Q₁) ≤ (1 - η₁) * ((X : ℝ) * Q₁) :=
        mul_le_mul_of_nonneg_right (by linarith only [hη₁_half]) (le_of_lt hXQ1_pos)
      exact lt_of_lt_of_le (mul_pos (by norm_num) hXQ1_pos) (le_trans hhalf_le hS1_lo)
    have hBV_at_Y : ∀ Y : ℝ, (X : ℝ) ≤ Y → Y ≤ 4 * (W : ℝ) * (X : ℝ) →
        (∑ q ∈ Finset.Icc 1 (W * R ^ 2), maxChebyshevThetaAPError Y q) ≤
          C_BV * Y / (1 + Real.log Y) ^ A_nat := by
      intro Y hXY hY4WX
      have hY_ge2 : (2 : ℝ) ≤ Y := le_trans (by exact_mod_cast (by omega : 2 ≤ X)) hXY
      have hY_ge1 : (1 : ℝ) ≤ Y := le_trans (by norm_num) hY_ge2
      have h4W_pos : (0 : ℝ) < 4 * (W : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hW_pos)
      have hlogY_B : (1 + Real.log Y) ^ B_BV ≤ C_B * (4 * (W : ℝ)) ^ (ε / 4) * (X : ℝ) ^ (ε / 4) := by
        calc (1 + Real.log Y) ^ B_BV
            ≤ C_B * Y ^ (ε / 4) := hCB_bound Y hY_ge1
          _ ≤ C_B * (4 * (W : ℝ) * (X : ℝ)) ^ (ε / 4) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (le_trans zero_le_one hY_ge1) hY4WX (by linarith only [hε_pos]))
                (le_of_lt hCB_pos)
          _ = C_B * (4 * (W : ℝ)) ^ (ε / 4) * (X : ℝ) ^ (ε / 4) := by
              rw [Real.mul_rpow (le_of_lt h4W_pos) (le_of_lt hX_pos)]; ring
      have hR2_2c : (R : ℝ) ^ 2 ≤ (X : ℝ) ^ (θ - ε / 2) := by
        calc (R : ℝ) ^ 2 ≤ ((X : ℝ) ^ c) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le_Xc 2
          _ = (X : ℝ) ^ (c * (2 : ℝ)) := by
              rw [← Real.rpow_natCast ((X : ℝ) ^ c) 2, ← Real.rpow_mul (le_of_lt hX_pos)]; norm_num
          _ = (X : ℝ) ^ (θ - ε / 2) := by congr 1; dsimp [c]; ring
      have hKmod_le : K_mod ≤ (X : ℝ) ^ (ε / 4) := by
        have hlogK : Real.log K_mod ≤ Real.log (X : ℝ) * (ε / 4) := by
          have h1 := (div_le_iff₀ (by linarith only [hε_pos] : 0 < ε / 4)).mp hL_mod
          linarith only [h1]
        rw [Real.rpow_def_of_pos hX_pos, ← Real.exp_log hK_mod_pos]
        exact Real.exp_le_exp.mpr hlogK
      have hWR2_prod : ((W * R ^ 2 : ℕ) : ℝ) * (1 + Real.log Y) ^ B_BV ≤ Y ^ θ := by
        have hcast : ((W * R ^ 2 : ℕ) : ℝ) = (W : ℝ) * (R : ℝ) ^ 2 := by push_cast; rfl
        rw [hcast]
        calc (W : ℝ) * (R : ℝ) ^ 2 * (1 + Real.log Y) ^ B_BV
            ≤ ((W : ℝ) * (X : ℝ) ^ (θ - ε / 2)) *
                (C_B * (4 * (W : ℝ)) ^ (ε / 4) * (X : ℝ) ^ (ε / 4)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hR2_2c (Nat.cast_nonneg W)) hlogY_B
                (Real.rpow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hY_ge1)) _)
                (mul_nonneg (Nat.cast_nonneg W) (le_of_lt (Real.rpow_pos_of_pos hX_pos _)))
          _ = K_mod * ((X : ℝ) ^ (θ - ε / 2) * (X : ℝ) ^ (ε / 4)) := by dsimp [K_mod]; ring
          _ = K_mod * (X : ℝ) ^ (θ - ε / 4) := by
              rw [← Real.rpow_add hX_pos]; congr 2; ring
          _ ≤ (X : ℝ) ^ (ε / 4) * (X : ℝ) ^ (θ - ε / 4) :=
              mul_le_mul_of_nonneg_right hKmod_le (le_of_lt (Real.rpow_pos_of_pos hX_pos _))
          _ = (X : ℝ) ^ θ := by rw [← Real.rpow_add hX_pos]; congr 1; ring
          _ ≤ Y ^ θ := Real.rpow_le_rpow (le_of_lt hX_pos) hXY (le_of_lt hθ_pos)
      have hlogY_B_pos : 0 < (1 + Real.log Y) ^ B_BV :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Real.log_nonneg hY_ge1))) _
      have hWR2_div : ((W * R ^ 2 : ℕ) : ℝ) ≤ Y ^ θ / (1 + Real.log Y) ^ B_BV :=
        (le_div_iff₀ hlogY_B_pos).mpr hWR2_prod
      have hWR2_fl : W * R ^ 2 ≤ Nat.floor (Y ^ θ / (1 + Real.log Y) ^ B_BV) :=
        Nat.le_floor hWR2_div
      have hsub_q : Finset.Icc 1 (W * R ^ 2) ⊆
          Finset.Icc 1 (Nat.floor (Y ^ θ / (1 + Real.log Y) ^ B_BV)) :=
        fun q hq => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, le_trans (Finset.mem_Icc.mp hq).2 hWR2_fl⟩
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_q
        (fun q _ _ => maxChebyshevThetaAPError_nonneg Y q)
      have h2 := hBV_all Y hY_ge2
      rw [Real.rpow_natCast] at h2
      exact le_trans h1 h2
    let S₂_log : Fin k → ℝ := fun m₀ =>
      ∑ m ∈ Finset.Icc X (2 * X),
        maynardTupleWeight k R h lam (W * m + b₀) *
          (if Nat.Prime (W * m + b₀ + h m₀) then
            Real.log ((W * m + b₀ + h m₀ : ℕ) : ℝ)
          else 0)
    have hs2_coord_lo : ∀ m₀ : Fin k,
        (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) * maynardS2CoordQuadraticForm k R W m₀ lam -
          K_E2 * (X : ℝ) / L_X ≤ S₂_log m₀ := by
      intro m₀
      have hWX : 2 * X ≤ W * X := Nat.mul_le_mul_right X hW_ge2
      have h2WX : 2 * W * X = 2 * (W * X) := by ring
      have h4WX : 4 * W * X = 4 * (W * X) := by ring
      have hhm : h m₀ ≤ X := le_trans (hdiam m₀) hw_le_X
      have hhm_WX : h m₀ ≤ W * X := le_trans hhm (by omega)
      have hb_WX : b₀ ≤ W * X := le_trans (le_of_lt hb₀_lt) (Nat.le_mul_of_pos_right W (by omega))
      have hY1_lo : (X : ℝ) ≤ ((W * X + b₀ + h m₀ - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : X ≤ W * X + b₀ + h m₀ - 1)
      have hY1_hi : ((W * X + b₀ + h m₀ - 1 : ℕ) : ℝ) ≤ 4 * (W : ℝ) * (X : ℝ) := by
        calc ((W * X + b₀ + h m₀ - 1 : ℕ) : ℝ)
            ≤ ((4 * W * X : ℕ) : ℝ) := by exact_mod_cast (by omega : W * X + b₀ + h m₀ - 1 ≤ 4 * W * X)
          _ = 4 * (W : ℝ) * (X : ℝ) := by push_cast; ring
      have hY2_lo : (X : ℝ) ≤ ((2 * W * X + b₀ + h m₀ : ℕ) : ℝ) := by
        exact_mod_cast (by omega : X ≤ 2 * W * X + b₀ + h m₀)
      have hY2_hi : ((2 * W * X + b₀ + h m₀ : ℕ) : ℝ) ≤ 4 * (W : ℝ) * (X : ℝ) := by
        calc ((2 * W * X + b₀ + h m₀ : ℕ) : ℝ)
            ≤ ((4 * W * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * W * X + b₀ + h m₀ ≤ 4 * W * X)
          _ = 4 * (W : ℝ) * (X : ℝ) := by push_cast; ring
      have hdisc1 := (abs_le.mp (maynard_singleScale_s2_progression_discrepancy_le m₀
        hR_ge1 hX4 hw7 hw_le_X hb₀_lt hR2_lt rfl hadm.1 hdiam havoid hx hg_nn hC_pos
        hC1_le_LX hlogW_le_LX
        (hBV_at_Y _ hY2_lo hY2_hi) (hBV_at_Y _ hY1_lo hY1_hi))).1
      change -(K_E2 * (X : ℝ) / L_X) ≤ S₂_log m₀ -
        (((W * X + 1 : ℕ) : ℝ) / (Nat.totient W : ℝ)) * maynardS2CoordQuadraticForm k R W m₀ lam at hdisc1
      linarith only [hdisc1]
    have hlogR_c₁ : c₁ * Real.log ((4 * W * X : ℕ) : ℝ) ≤ Real.log (R : ℝ) := by
      have h4W_pos : (0 : ℝ) < 4 * (W : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hW_pos)
      have hcast_4WX : ((4 * W * X : ℕ) : ℝ) = (4 * (W : ℝ)) * (X : ℝ) := by push_cast; ring
      rw [hcast_4WX, Real.log_mul (ne_of_gt h4W_pos) (ne_of_gt hX_pos)]
      have h1 := (div_le_iff₀ (by linarith only [hε_pos] : 0 < ε / 4)).mp hL_c₁
      have hc_sub : c - c₁ = ε / 4 := by dsimp [c, c₁]; ring
      linarith only [hlogR_lo, h1, hc_sub,
        show Real.log (X : ℝ) * (ε / 4) = (c - c₁) * Real.log (X : ℝ) by rw [hc_sub]; ring,
        show c₁ * (Real.log (4 * (W : ℝ)) + Real.log (X : ℝ)) =
          c₁ * Real.log (4 * (W : ℝ)) + c₁ * Real.log (X : ℝ) by ring]
    have hKE2_nn : 0 ≤ K_E2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
        (pow_nonneg hG_nn _)) (Real.sqrt_nonneg _)
    have hLS2_LX : L_req_S2 ≤ L_X := by dsimp [L_X]; linarith only [hL_S2]
    have hrayleigh :
        ((θ / 2 - ε) * M_k) * S₁_sum ≤
          ∑ m ∈ Finset.Icc X (2 * X),
            maynardTupleWeight k R h lam (W * m + b₀) *
              (∑ i : Fin k, if Nat.Prime (W * m + b₀ + h i) then (1 : ℝ) else 0) :=
      maynard_s2_prime_rayleigh_from_coord_bounds
        hX4 hw_le_X hW_pos hW_ge2 hb₀_lt hR_ge1 hdiam
        hc₃_pos hc₂_gt hη₁_pos (min_le_right _ _) hρ_lt hc₂_le_c₁ρ
        hM_pos hI_pos hQ1_half hKE2_nn hLX_pos hLS2_LX hlogR_c₁
        hQ2_vs_Q1 hS1_hi hs2_coord_lo
    exact ⟨hS1_pos, hrayleigh⟩

/-- **Unclipped `0 < θ ≤ 1` Tuple-Level Maynard–Tao Prime-Cluster Theorem**:
Whenever `PrimeThetaDistributionLevel θ` holds for `0 < θ ≤ 1` and a simplex box profile `(x, g)`
satisfies the unclipped Maynard–Tao threshold
`((r - 1 : ℕ) : ℝ) < (θ / 2) * maynardBoxRayleighQuotient k L x g`
(with **no** clipping of `θ` at `1 / 2`), every admissible `k`-tuple `h` of diameter `≤ Δ`
contains `r`-prime clusters infinitely often (`BoundedPrimeClusters r Δ`). -/
theorem boundedPrimeClusters_of_primeThetaDistributionLevel_unclipped
    {r k L Δ : ℕ} {θ T : ℝ} {h : Fin k → ℕ} {x : Fin (L + 1) → ℝ} {g : Fin L → ℝ}
    (hr : 2 ≤ r) (hkr : r ≤ k) (hL : 1 ≤ L)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) (hDist : PrimeThetaDistributionLevel θ)
    (hadm : IsAdmissibleTuple k h) (hdiam : ∀ i j : Fin k, h i ≤ h j + Δ)
    (hx : IsSimplexPartition L T x) (hg_nn : ∀ j : Fin L, 0 ≤ g j)
    (hRay : ((r - 1 : ℕ) : ℝ) < (θ / 2) * maynardBoxRayleighQuotient k L x g) :
    BoundedPrimeClusters r Δ := by
  let M_k := maynardBoxRayleighQuotient k L x g
  have hM_pos : 0 < M_k := by
    by_contra hle
    push_neg at hle
    have hprod_le0 : (θ / 2) * M_k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hθ_pos]) hle
    have hrm1_nn : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith only [hRay, hprod_le0, hrm1_nn]
  let ε : ℝ := min (θ / 4) (((θ / 2) * M_k - ((r - 1 : ℕ) : ℝ)) / (2 * M_k))
  have hε_pos : 0 < ε :=
    lt_min (by linarith only [hθ_pos])
      (div_pos (sub_pos.mpr hRay) (by linarith only [hM_pos]))
  have hε_lt : ε < θ / 2 :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith only [hθ_pos])
  have hgain_gt : ((r - 1 : ℕ) : ℝ) < (θ / 2 - ε) * M_k := by
    have h1 : ε ≤ ((θ / 2) * M_k - ((r - 1 : ℕ) : ℝ)) / (2 * M_k) := min_le_right _ _
    have h2 : ε * M_k ≤ ((θ / 2) * M_k - ((r - 1 : ℕ) : ℝ)) / 2 := by
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt hM_pos)
      have hne : M_k ≠ 0 := ne_of_gt hM_pos
      have hsimpl : (((θ / 2) * M_k - ((r - 1 : ℕ) : ℝ)) / (2 * M_k)) * M_k =
          ((θ / 2) * M_k - ((r - 1 : ℕ) : ℝ)) / 2 := by field_simp
      rwa [hsimpl] at hm
    linarith only [hRay, h2, show (θ / 2 - ε) * M_k = (θ / 2) * M_k - ε * M_k by ring]
  obtain ⟨w, W, b₀, X₀, hW_eq, hX₀4, _havoid, hAsymp⟩ :=
    maynard_asymptotic_wTrick_transfer_unclipped
      (le_trans hr hkr) hL hθ_pos hθ_le hε_pos hε_lt hadm hx hg_nn hM_pos hDist
  have hW_pos : 1 ≤ W := by
    rw [hW_eq]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  exact boundedPrimeClusters_of_asymptotic_wTrick_rayleigh (w := w) hr hkr hW_pos hX₀4
    hgain_gt hadm.1 hdiam
    (fun X hX => by
      obtain ⟨R, lam, _, _, hpos, hray⟩ := hAsymp X hX
      exact ⟨R, lam, hpos, hray⟩)

/-- **Unweighted Elliott–Halberstam Conjecture** (`∀ 0 < θ < 1, PrimeThetaDistributionLevel θ`):
primes in coprime arithmetic progressions equidistribute on average up to `Y^θ / (1 + ln Y)^B` for
every exponent `0 < θ < 1`. -/
def ElliottHalberstamConjecture : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → PrimeThetaDistributionLevel θ

/-- Pure-integer numerator grid (`D = 10^7`, `T = 1500000 / 10^7 = 3 / 20`) for the `30`-bin
Maynard–Tao simplex step profile achieving `M_{55}(F) > 2.0118 > 201 / 100 > 2`. -/
def maynard30GridNat : Fin 31 → ℕ :=
  ![0, 18904, 21981, 25559, 29720, 34558, 40184, 46726, 54332, 63177, 73462, 85420, 99326,
    115495, 134297, 156159, 181581, 211140, 245512, 285479, 331952, 385991, 448827, 521892,
    606851, 705641, 820512, 954084, 1109400, 1290000, 1500000]

/-- Pure-integer positive step weights on the `30` subintervals of `[0, 3 / 20]`. -/
def maynard30StepNat : Fin 30 → ℕ :=
  ![2570430, 2382030, 2194956, 2011263, 1832912, 1661571, 1498666, 1345316, 1202255, 1069954,
    948587, 838040, 738035, 648101, 567669, 496078, 432638, 376631, 327355, 284130, 246311,
    213298, 184539, 159528, 137809, 118975, 102661, 88543, 76336, 65789]

/-- Exact computable integer moment certificates for `maynard30GridNat` and `maynard30StepNat`. -/
lemma maynard30_nat_certificates :
    maynard30GridNat 0 = 0 ∧
    maynard30GridNat (Fin.last 30) = 1500000 ∧
    (∀ i j : Fin 31, i < j → maynard30GridNat i < maynard30GridNat j) ∧
    (∀ j : Fin 30, 0 < maynard30StepNat j) ∧
    (∑ j : Fin 30, (maynard30GridNat j.succ - maynard30GridNat j.castSucc) * maynard30StepNat j) =
      392290905981 ∧
    (∑ j : Fin 30, (maynard30GridNat j.succ - maynard30GridNat j.castSucc) *
        (maynard30StepNat j) ^ 2) = 349086102640781895 ∧
    (∑ j : Fin 30, (maynard30GridNat j.succ - maynard30GridNat j.castSucc) *
        (maynard30StepNat j) ^ 2 * maynard30GridNat j.succ) = 32247378774168703136776 ∧
    (∑ j : Fin 30, (maynard30GridNat j.succ - maynard30GridNat j.castSucc) *
        (maynard30StepNat j) ^ 2 * (maynard30GridNat j.succ) ^ 2) =
      13570475725231943432551976262 := by
  decide

/-- Normalized real partition `[0, 3 / 20]` (`L = 30`) corresponding to `maynard30GridNat / 10^7`. -/
def maynard30Grid (i : Fin 31) : ℝ :=
  (maynard30GridNat i : ℝ) / 10000000

/-- Real positive `30`-bin step profile corresponding to `maynard30StepNat`. -/
def maynard30Step (j : Fin 30) : ℝ :=
  (maynard30StepNat j : ℝ)

/-- **Unconditional Elliott–Halberstam `k = 55` Simplex Certificate (`M_{55}(F) > 201 / 100 > 2`)**:
The explicit `30`-bin step profile `(maynard30Grid, maynard30Step)` forms a valid simplex partition
of `[0, 3 / 20] ⊂ [0, 1]` whose `55`-dimensional Maynard–Tao simplex Rayleigh quotient satisfies
`2 < 201 / 100 < maynardBoxRayleighQuotient 55 30 maynard30Grid maynard30Step`, strictly beating the
Elliott–Halberstam (`θ → 1⁻`) barrier `2 / θ = 2` unconditionally. -/
theorem maynardBoxRayleigh_exceeds_two_at_55 :
    IsSimplexPartition 30 (3 / 20 : ℝ) maynard30Grid ∧
    (∀ j : Fin 30, 0 < maynard30Step j) ∧
    (201 : ℝ) / 100 < maynardBoxRayleighQuotient 55 30 maynard30Grid maynard30Step ∧
    (2 : ℝ) < maynardBoxRayleighQuotient 55 30 maynard30Grid maynard30Step := by
  rcases maynard30_nat_certificates with
    ⟨hx0_nat, hxL_nat, hmono_nat, hstep_nat, hS1_nat, hS2_nat, hM1_nat, hM2_nat⟩
  have hpart : IsSimplexPartition 30 (3 / 20 : ℝ) maynard30Grid := by
    refine ⟨by norm_num, by norm_num, ?_, ?_, fun i j hij => ?_⟩
    · simp [maynard30Grid, hx0_nat]
    · simp only [maynard30Grid, hxL_nat]
      norm_num
    · unfold maynard30Grid
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (hmono_nat i j hij)) (by norm_num)
  have hstep_pos : ∀ j : Fin 30, 0 < maynard30Step j :=
    fun j => Nat.cast_pos.mpr (hstep_nat j)
  have hw_eq : ∀ j : Fin 30,
      simplexBinWidth maynard30Grid j =
        ((maynard30GridNat j.succ - maynard30GridNat j.castSucc : ℕ) : ℝ) / 10000000 := by
    intro j
    unfold simplexBinWidth maynard30Grid
    have hle : maynard30GridNat j.castSucc ≤ maynard30GridNat j.succ :=
      le_of_lt (hmono_nat j.castSucc j.succ Fin.castSucc_lt_succ)
    rw [Nat.cast_sub hle]
    ring
  have hS1_r : (∑ j : Fin 30, simplexBinWidth maynard30Grid j * maynard30Step j) =
      (392290905981 : ℝ) / 10000000 := by
    have h1 : (∑ j : Fin 30, simplexBinWidth maynard30Grid j * maynard30Step j) =
        (∑ j : Fin 30,
          (((maynard30GridNat j.succ - maynard30GridNat j.castSucc) *
            maynard30StepNat j : ℕ) : ℝ)) / 10000000 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw_eq j]; unfold maynard30Step; push_cast; ring
    rw [h1, ← Nat.cast_sum, hS1_nat]; norm_num
  have hS2_r : (∑ j : Fin 30, simplexBinWidth maynard30Grid j * (maynard30Step j) ^ 2) =
      (349086102640781895 : ℝ) / 10000000 := by
    have h1 : (∑ j : Fin 30, simplexBinWidth maynard30Grid j * (maynard30Step j) ^ 2) =
        (∑ j : Fin 30,
          (((maynard30GridNat j.succ - maynard30GridNat j.castSucc) *
            (maynard30StepNat j) ^ 2 : ℕ) : ℝ)) / 10000000 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw_eq j]; unfold maynard30Step; push_cast; ring
    rw [h1, ← Nat.cast_sum, hS2_nat]; norm_num
  have hM1_r :
      (∑ j : Fin 30, simplexBinWidth maynard30Grid j * (maynard30Step j) ^ 2 *
        maynard30Grid j.succ) = (32247378774168703136776 : ℝ) / (10000000 ^ 2) := by
    have h1 :
        (∑ j : Fin 30, simplexBinWidth maynard30Grid j * (maynard30Step j) ^ 2 *
          maynard30Grid j.succ) =
        (∑ j : Fin 30,
          (((maynard30GridNat j.succ - maynard30GridNat j.castSucc) *
            (maynard30StepNat j) ^ 2 * maynard30GridNat j.succ : ℕ) : ℝ)) / (10000000 ^ 2) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw_eq j]; unfold maynard30Step maynard30Grid; push_cast; ring
    rw [h1, ← Nat.cast_sum, hM1_nat]; norm_num
  have hM2_r :
      (∑ j : Fin 30, simplexBinWidth maynard30Grid j * (maynard30Step j) ^ 2 *
        (maynard30Grid j.succ) ^ 2) =
      (13570475725231943432551976262 : ℝ) / (10000000 ^ 3) := by
    have h1 :
        (∑ j : Fin 30, simplexBinWidth maynard30Grid j * (maynard30Step j) ^ 2 *
          (maynard30Grid j.succ) ^ 2) =
        (∑ j : Fin 30,
          (((maynard30GridNat j.succ - maynard30GridNat j.castSucc) *
            (maynard30StepNat j) ^ 2 * (maynard30GridNat j.succ) ^ 2 : ℕ) : ℝ)) /
          (10000000 ^ 3) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw_eq j]; unfold maynard30Step maynard30Grid; push_cast; ring
    rw [h1, ← Nat.cast_sum, hM2_nat]; norm_num
  have hmean :
      ((55 - 1 : ℕ) : ℝ) *
        ((∑ j : Fin 30, simplexBinWidth maynard30Grid j * (maynard30Step j) ^ 2 *
            maynard30Grid j.succ) /
          (∑ j : Fin 30, simplexBinWidth maynard30Grid j * (maynard30Step j) ^ 2)) <
        1 - (3 / 20 : ℝ) := by
    rw [hM1_r, hS2_r]
    norm_num
  have hcheb := maynardBoxRayleigh_chebyshev_lower_bound
    (k := 55) (L := 30) (T := (3 / 20 : ℝ))
    (by omega) (by omega) hpart hstep_pos hmean
  dsimp only at hcheb
  rw [hS1_r, hS2_r, hM1_r, hM2_r] at hcheb
  have hgt_201 :
      (201 : ℝ) / 100 <
        (55 : ℝ) *
          (((392290905981 : ℝ) / 10000000) ^ 2 / ((349086102640781895 : ℝ) / 10000000)) *
          (1 - (((55 - 1 : ℕ) : ℝ) *
              (((13570475725231943432551976262 : ℝ) / (10000000 ^ 3)) /
                ((349086102640781895 : ℝ) / 10000000))) /
            (1 - (3 / 20 : ℝ) - ((55 - 1 : ℕ) : ℝ) *
              (((32247378774168703136776 : ℝ) / (10000000 ^ 2)) /
                ((349086102640781895 : ℝ) / 10000000))) ^ 2) := by
    norm_num
  have hM_gt : (201 : ℝ) / 100 < maynardBoxRayleighQuotient 55 30 maynard30Grid maynard30Step :=
    lt_of_lt_of_le hgt_201 hcheb
  exact ⟨hpart, hstep_pos, hM_gt, lt_trans (by norm_num) hM_gt⟩

/-- **Concrete `θ > 1 / 2` Gap Compression (`Δ = 294` on `admissible55Primes` for `θ > 200 / 201`)**:
Pushing `PrimeThetaDistributionLevel θ` into the high-exponent regime `(200 : ℝ) / 201 < θ ≤ 1`
compresses our proven bounded prime gap bound down to `BoundedPrimeGaps 294` on the explicit
`55`-tuple `admissible55Primes` (`[59, 61, …, 353]`). -/
theorem boundedPrimeGaps_294_of_theta_gt_200_div_201
    {θ : ℝ} (hθ_gt : (200 : ℝ) / 201 < θ) (hθ_le : θ ≤ 1)
    (hDist : PrimeThetaDistributionLevel θ) :
    BoundedPrimeGaps 294 := by
  rcases admissible55Primes_properties with ⟨_, hadm, hdiam⟩
  rcases maynardBoxRayleigh_exceeds_two_at_55 with ⟨hpart, hstep_pos, hgt201, _⟩
  have hθ_pos : 0 < θ := lt_trans (by norm_num) hθ_gt
  have hRay : ((2 - 1 : ℕ) : ℝ) <
      (θ / 2) * maynardBoxRayleighQuotient 55 30 maynard30Grid maynard30Step := by
    have hM_pos : 0 < maynardBoxRayleighQuotient 55 30 maynard30Grid maynard30Step :=
      lt_trans (by norm_num) hgt201
    calc ((2 - 1 : ℕ) : ℝ) = ((200 : ℝ) / 201 / 2) * ((201 : ℝ) / 100) := by norm_num
      _ < (θ / 2) * maynardBoxRayleighQuotient 55 30 maynard30Grid maynard30Step :=
          mul_lt_mul (by linarith) (le_of_lt hgt201) (by norm_num) (by linarith)
  have hclust : BoundedPrimeClusters 2 294 :=
    boundedPrimeClusters_of_primeThetaDistributionLevel_unclipped
      le_rfl (by omega) (by omega) hθ_pos hθ_le hDist hadm hdiam
      hpart (fun j => le_of_lt (hstep_pos j)) hRay
  exact (boundedPrimeClusters_two_iff_boundedPrimeGaps 294).mp hclust

/-- **`ElliottHalberstamConjecture → BoundedPrimeGaps 294`**:
Under `ElliottHalberstamConjecture` (taking `θ = 401 / 402 ∈ (200 / 201, 1)`), infinitely many
pairs of primes differ by at most `294`. -/
theorem boundedPrimeGaps_294_of_elliottHalberstam
    (hEH : ElliottHalberstamConjecture) :
    BoundedPrimeGaps 294 :=
  boundedPrimeGaps_294_of_theta_gt_200_div_201
    (θ := (401 : ℝ) / 402) (by norm_num) (by norm_num)
    (hEH ((401 : ℝ) / 402) (by norm_num) (by norm_num))

/-- **Universal Simplex Dimensionality Ceiling (`M_k(F) ≤ k · T < k`)**:
For **every** dimension `k ≥ 1`, bin count `L : ℕ`, simplex partition `hx : IsSimplexPartition L T x`
(`0 < T < 1`), and step profile `g : Fin L → ℝ`:
1. Every coordinate marginal integral satisfies
   `maynardBoxIntegralJCoord k L x g m₀ ≤ T * maynardBoxIntegralI k L x g`;
2. The total numerator integral satisfies
   `maynardBoxIntegralJ k L x g ≤ (k : ℝ) * T * maynardBoxIntegralI k L x g`;
3. For **all** `(L, T, x, g)` with `IsSimplexPartition L T x` (whether `I_k > 0` or `I_k = 0`),
   `maynardBoxRayleighQuotient k L x g ≤ (k : ℝ) * T` and strictly
   `maynardBoxRayleighQuotient k L x g < (k : ℝ)`. -/
theorem maynardBoxRayleighQuotient_lt_dim
    {k L : ℕ} {T : ℝ} {x : Fin (L + 1) → ℝ} (hk : 1 ≤ k)
    (hx : IsSimplexPartition L T x) (g : Fin L → ℝ) :
    (∀ m₀ : Fin k, maynardBoxIntegralJCoord k L x g m₀ ≤ T * maynardBoxIntegralI k L x g) ∧
    maynardBoxIntegralJ k L x g ≤ (k : ℝ) * T * maynardBoxIntegralI k L x g ∧
    maynardBoxRayleighQuotient k L x g ≤ (k : ℝ) * T ∧
    maynardBoxRayleighQuotient k L x g < (k : ℝ) := by
  have hT_pos : 0 < T := hx.1
  have hT_lt1 : T < 1 := hx.2.1
  -- Total bin-width sum `∑ a₀ : Fin L, simplexBinWidth x a₀ = T`
  have hsum_w : (∑ a₀ : Fin L, simplexBinWidth x a₀) = T := by
    let f : ℕ → ℝ := fun i => if h : i < L + 1 then x ⟨i, h⟩ else 0
    have hbij : (∑ a₀ : Fin L, simplexBinWidth x a₀) =
        ∑ i ∈ Finset.range L, (f (i + 1) - f i) := by
      refine Finset.sum_bij (fun a₀ _ => a₀.1) (fun a₀ _ => Finset.mem_range.mpr a₀.2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun i hi => ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩)
        (fun a₀ _ => ?_)
      dsimp only [simplexBinWidth, f]
      have h1 : a₀.1 + 1 < L + 1 := Nat.succ_lt_succ a₀.2
      have h2 : a₀.1 < L + 1 := Nat.lt_succ_of_lt a₀.2
      rw [dif_pos h1, dif_pos h2]
      rfl
    rw [hbij, Finset.sum_range_sub f L]
    dsimp [f]
    rw [dif_pos (Nat.lt_succ_self L)]
    have hlast : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L := rfl
    rw [hlast, hx.2.2.2.1, hx.2.2.1, sub_zero]
  -- Coordinatewise Cauchy–Schwarz bound `J_k^{(m₀)}(F) ≤ T * I_k(F)`
  have hcoord : ∀ m₀ : Fin k,
      maynardBoxIntegralJCoord k L x g m₀ ≤ T * maynardBoxIntegralI k L x g := by
    intro m₀
    have hI_split :
        maynardBoxIntegralI k L x g =
          ∑ b : {i : Fin k // i ≠ m₀} → Fin L,
            (∏ r : {i : Fin k // i ≠ m₀}, simplexBinWidth x (b r)) *
              (∑ a₀ : Fin L,
                if x a₀.succ + (∑ r : {i : Fin k // i ≠ m₀}, x (b r).succ) ≤ 1 then
                  (simplexBinWidth x a₀ * (g a₀) ^ 2) *
                    ((∏ r : {i : Fin k // i ≠ m₀}, g (b r)) ^ 2)
                else 0) := by
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type (f := fun p : (({i : Fin k // i ≠ m₀} → Fin L) × Fin L) =>
        (∏ r : {i : Fin k // i ≠ m₀}, simplexBinWidth x (p.1 r)) *
          if x p.2.succ + (∑ r : {i : Fin k // i ≠ m₀}, x (p.1 r).succ) ≤ 1 then
            (simplexBinWidth x p.2 * (g p.2) ^ 2) *
              ((∏ r : {i : Fin k // i ≠ m₀}, g (p.1 r)) ^ 2)
          else 0)]
      unfold maynardBoxIntegralI
      symm
      refine Finset.sum_bij
        (fun (p : ({i : Fin k // i ≠ m₀} → Fin L) × Fin L) _ j =>
          if h : j = m₀ then p.2 else p.1 ⟨j, h⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ _ p₂ _ heq => by
          apply Prod.ext
          · funext r
            have hj := congrFun heq r.1
            dsimp only at hj
            rwa [dif_neg r.2, dif_neg r.2] at hj
          · have hm := congrFun heq m₀
            dsimp only at hm
            rwa [dif_pos rfl, dif_pos rfl] at hm)
        (fun a _ => by
          refine ⟨(fun r => a r.1, a m₀), Finset.mem_univ _, ?_⟩
          funext j
          dsimp only
          by_cases h : j = m₀
          · rw [dif_pos h, h]
          · rw [dif_neg h])
        (fun p _ => by
          let a : Fin k → Fin L := fun j => if h : j = m₀ then p.2 else p.1 ⟨j, h⟩
          have hsum_x :
              (∑ j : Fin k, x (a j).succ) =
                x p.2.succ + ∑ r : {i : Fin k // i ≠ m₀}, x (p.1 r).succ := by
            rw [← Finset.add_sum_erase Finset.univ (fun j : Fin k => x (a j).succ)
              (Finset.mem_univ m₀)]
            have hm : x (a m₀).succ = x p.2.succ := by dsimp [a]; rw [dif_pos rfl]
            have her :
                (∑ j ∈ Finset.univ.erase m₀, x (a j).succ) =
                  ∑ r : {i : Fin k // i ≠ m₀}, x (p.1 r).succ := by
              refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
                (fun j hj => by dsimp [a]; rw [dif_neg (Finset.mem_erase.mp hj).1])
            rw [hm, her]
          have hprod_wg :
              (∏ j : Fin k, simplexBinWidth x (a j) * (g (a j)) ^ 2) =
                (∏ r : {i : Fin k // i ≠ m₀}, simplexBinWidth x (p.1 r)) *
                  ((simplexBinWidth x p.2 * (g p.2) ^ 2) *
                    ((∏ r : {i : Fin k // i ≠ m₀}, g (p.1 r)) ^ 2)) := by
            rw [← Finset.mul_prod_erase Finset.univ
              (fun j : Fin k => simplexBinWidth x (a j) * (g (a j)) ^ 2) (Finset.mem_univ m₀)]
            have hm : simplexBinWidth x (a m₀) * (g (a m₀)) ^ 2 =
                simplexBinWidth x p.2 * (g p.2) ^ 2 := by dsimp [a]; rw [dif_pos rfl]
            have her :
                (∏ j ∈ Finset.univ.erase m₀, simplexBinWidth x (a j) * (g (a j)) ^ 2) =
                  ∏ r : {i : Fin k // i ≠ m₀}, (simplexBinWidth x (p.1 r) * (g (p.1 r)) ^ 2) := by
              refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
                (fun j hj => by dsimp [a]; rw [dif_neg (Finset.mem_erase.mp hj).1])
            rw [hm, her, Finset.prod_mul_distrib, Finset.prod_pow]
            ring
          change _ = if (∑ j : Fin k, x (a j).succ) ≤ 1 then
            ∏ j : Fin k, simplexBinWidth x (a j) * (g (a j)) ^ 2 else 0
          rw [hsum_x, hprod_wg]
          split_ifs <;> ring)
    rw [hI_split, Finset.mul_sum]
    unfold maynardBoxIntegralJCoord
    refine Finset.sum_le_sum fun b _ => ?_
    let u : Fin L → ℝ := fun a₀ => Real.sqrt (simplexBinWidth x a₀)
    let v : Fin L → ℝ := fun a₀ =>
      if x a₀.succ + (∑ r : {i : Fin k // i ≠ m₀}, x (b r).succ) ≤ 1 then
        Real.sqrt (simplexBinWidth x a₀) * (g a₀ * ∏ r : {i : Fin k // i ≠ m₀}, g (b r))
      else 0
    have huv_eq : ∀ a₀ : Fin L,
        (if x a₀.succ + (∑ r : {i : Fin k // i ≠ m₀}, x (b r).succ) ≤ 1 then
          simplexBinWidth x a₀ * (g a₀ * ∏ r : {i : Fin k // i ≠ m₀}, g (b r))
        else 0) = u a₀ * v a₀ := by
      intro a₀
      dsimp [u, v]
      split_ifs
      · have hw_nn : 0 ≤ simplexBinWidth x a₀ := le_of_lt (simplexBinWidth_pos hx a₀)
        calc simplexBinWidth x a₀ * (g a₀ * ∏ r : {i : Fin k // i ≠ m₀}, g (b r))
            = (Real.sqrt (simplexBinWidth x a₀) * Real.sqrt (simplexBinWidth x a₀)) *
                (g a₀ * ∏ r : {i : Fin k // i ≠ m₀}, g (b r)) := by
              rw [Real.mul_self_sqrt hw_nn]
          _ = Real.sqrt (simplexBinWidth x a₀) *
                (Real.sqrt (simplexBinWidth x a₀) *
                  (g a₀ * ∏ r : {i : Fin k // i ≠ m₀}, g (b r))) := by ring
      · ring
    have hu_sq : (∑ a₀ : Fin L, (u a₀) ^ 2) = T := by
      have hpt : ∀ a₀ : Fin L, (u a₀) ^ 2 = simplexBinWidth x a₀ := fun a₀ =>
        Real.sq_sqrt (le_of_lt (simplexBinWidth_pos hx a₀))
      simp_rw [hpt]
      exact hsum_w
    have hv_sq : ∀ a₀ : Fin L,
        (v a₀) ^ 2 =
          if x a₀.succ + (∑ r : {i : Fin k // i ≠ m₀}, x (b r).succ) ≤ 1 then
            (simplexBinWidth x a₀ * (g a₀) ^ 2) *
              ((∏ r : {i : Fin k // i ≠ m₀}, g (b r)) ^ 2)
          else 0 := by
      intro a₀
      dsimp [v]
      split_ifs
      · have hw_nn : 0 ≤ simplexBinWidth x a₀ := le_of_lt (simplexBinWidth_pos hx a₀)
        calc (Real.sqrt (simplexBinWidth x a₀) *
                (g a₀ * ∏ r : {i : Fin k // i ≠ m₀}, g (b r))) ^ 2
            = (Real.sqrt (simplexBinWidth x a₀)) ^ 2 *
                ((g a₀) ^ 2 * (∏ r : {i : Fin k // i ≠ m₀}, g (b r)) ^ 2) := by ring
          _ = (simplexBinWidth x a₀ * (g a₀) ^ 2) *
                ((∏ r : {i : Fin k // i ≠ m₀}, g (b r)) ^ 2) := by
              rw [Real.sq_sqrt hw_nn]; ring
      · norm_num
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L)) u v
    simp_rw [← huv_eq] at hcs
    rw [hu_sq] at hcs
    simp_rw [hv_sq] at hcs
    have hwb_nn : 0 ≤ ∏ r : {i : Fin k // i ≠ m₀}, simplexBinWidth x (b r) :=
      Finset.prod_nonneg fun r _ => le_of_lt (simplexBinWidth_pos hx (b r))
    calc (∏ r : {i : Fin k // i ≠ m₀}, simplexBinWidth x (b r)) *
          (∑ a₀ : Fin L,
            if x a₀.succ + (∑ r : {i : Fin k // i ≠ m₀}, x (b r).succ) ≤ 1 then
              simplexBinWidth x a₀ * (g a₀ * ∏ r : {i : Fin k // i ≠ m₀}, g (b r))
            else 0) ^ 2
        ≤ (∏ r : {i : Fin k // i ≠ m₀}, simplexBinWidth x (b r)) *
            (T * ∑ a₀ : Fin L,
              if x a₀.succ + (∑ r : {i : Fin k // i ≠ m₀}, x (b r).succ) ≤ 1 then
                (simplexBinWidth x a₀ * (g a₀) ^ 2) *
                  ((∏ r : {i : Fin k // i ≠ m₀}, g (b r)) ^ 2)
              else 0) :=
          mul_le_mul_of_nonneg_left hcs hwb_nn
      _ = T * ((∏ r : {i : Fin k // i ≠ m₀}, simplexBinWidth x (b r)) *
            (∑ a₀ : Fin L,
              if x a₀.succ + (∑ r : {i : Fin k // i ≠ m₀}, x (b r).succ) ≤ 1 then
                (simplexBinWidth x a₀ * (g a₀) ^ 2) *
                  ((∏ r : {i : Fin k // i ≠ m₀}, g (b r)) ^ 2)
              else 0)) := by ring
  have hJ_le : maynardBoxIntegralJ k L x g ≤ (k : ℝ) * T * maynardBoxIntegralI k L x g := by
    unfold maynardBoxIntegralJ
    calc (∑ m₀ : Fin k, maynardBoxIntegralJCoord k L x g m₀)
        ≤ ∑ _m₀ : Fin k, (T * maynardBoxIntegralI k L x g) :=
          Finset.sum_le_sum fun m₀ _ => hcoord m₀
      _ = (k : ℝ) * T * maynardBoxIntegralI k L x g := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hI_nn : 0 ≤ maynardBoxIntegralI k L x g := by
    unfold maynardBoxIntegralI
    refine Finset.sum_nonneg fun a _ => ?_
    split_ifs
    · exact Finset.prod_nonneg fun i _ =>
        mul_nonneg (le_of_lt (simplexBinWidth_pos hx (a i))) (sq_nonneg _)
    · exact le_rfl
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hM_le_kT : maynardBoxRayleighQuotient k L x g ≤ (k : ℝ) * T := by
    unfold maynardBoxRayleighQuotient
    rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
    · rw [← hI0, div_zero]
      exact mul_nonneg (le_of_lt hk_pos) (le_of_lt hT_pos)
    · exact (div_le_iff₀ hI_pos).mpr hJ_le
  have hkT_lt : (k : ℝ) * T < (k : ℝ) := by
    calc (k : ℝ) * T < (k : ℝ) * 1 := mul_lt_mul_of_pos_left hT_lt1 hk_pos
      _ = (k : ℝ) := mul_one _
  exact ⟨hcoord, hJ_le, hM_le_kT, lt_of_le_of_lt hM_le_kT hkT_lt⟩

/-- **The `k = 2` Selberg Parity-Barrier No-Go Theorem & the `θ = 0.5 + 10⁻²⁴` Dichotomy**:
1. **Unweighted `PrimeThetaDistributionLevel θ` / Maynard–Tao `k = 2` Parity Barrier**:
   For **every** bin count `L : ℕ`, **every** simplex partition `hx : IsSimplexPartition L T x`
   (`0 < T < 1`), and **every** step profile `g : Fin L → ℝ`, the `2`-tuple Maynard–Tao Rayleigh
   quotient satisfies `maynardBoxRayleighQuotient 2 L x g < 2` strictly, so for **every**
   `0 < θ ≤ 1` (specifically including `θ = 500000000000000000000001 / 1000000000000000000000000`
   and even `θ = 1`), `(θ / 2) * maynardBoxRayleighQuotient 2 L x g < 1` strictly fails to reach
   the `r - 1 = 1` threshold for Twin Primes (`k = 2`).
2. **Rough-Survivor `ElliottHalberstamShtukaDispersion` at `θ = 0.5 + 10⁻²⁴`**:
   By contrast, assuming our shifted twin-rough-survivor dispersion hypothesis
   `ElliottHalberstamShtukaDispersion (500000000000000000000001 / 1000000000000000000000000) C_M`
   (`C_M > 0`) **does** imply `TwinPrimeConjecture`, because conditioning on joint rough survivors
   `z < n.minFac ∧ z < (n + 2).minFac` at `z ≈ √X / 2` builds parity-breaking shifted-convolution
   control of semiprimes `p₁ p₂ + 2` directly into the hypothesis. -/
theorem maynard_twoTuple_parity_barrier_no_go :
    (∀ {L : ℕ} {T : ℝ} {x : Fin (L + 1) → ℝ},
      IsSimplexPartition L T x → ∀ (g : Fin L → ℝ),
      maynardBoxRayleighQuotient 2 L x g < 2 ∧
      (∀ θ : ℝ, 0 < θ → θ ≤ 1 → (θ / 2) * maynardBoxRayleighQuotient 2 L x g < 1) ∧
      (((500000000000000000000001 : ℝ) / 1000000000000000000000000) / 2) *
          maynardBoxRayleighQuotient 2 L x g < 1 ∧
      ((1 : ℝ) / 2) * maynardBoxRayleighQuotient 2 L x g < 1) ∧
    (∀ {C_M : ℝ}, 0 < C_M →
      ElliottHalberstamShtukaDispersion
        ((500000000000000000000001 : ℝ) / 1000000000000000000000000) C_M →
      TwinPrimeConjecture) := by
  refine ⟨fun {L T x} hx g => ?_, fun {C_M} hCM hDisp => ?_⟩
  · have hlt2 : maynardBoxRayleighQuotient 2 L x g < 2 := by
      simpa using (maynardBoxRayleighQuotient_lt_dim (k := 2) (by omega) hx g).2.2.2
    have hall : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → (θ / 2) * maynardBoxRayleighQuotient 2 L x g < 1 := by
      intro θ hθ_pos hθ_le
      calc (θ / 2) * maynardBoxRayleighQuotient 2 L x g
          < (θ / 2) * 2 := mul_lt_mul_of_pos_left hlt2 (by linarith)
        _ = θ := by ring
        _ ≤ 1 := hθ_le
    exact ⟨hlt2, hall,
      hall ((500000000000000000000001 : ℝ) / 1000000000000000000000000) (by norm_num) (by norm_num),
      hall 1 (by norm_num) le_rfl⟩
  · exact twinPrimeConjecture_of_elliottHalberstam_shtuka_dispersion (by norm_num) hCM hDisp

end

end F1.ThetaLinkModel

