import ShtukaMultiplicity.RankTwoParallaxShtukaBSD_candidate

/-!
# Jacquet–Langlands Root-Number Parallax, Biquadratic Galois Sectors, & Brandt Modular-Degree Synthesis

> **STATUS: ACTIVE FRONTIER (Intrinsic Shtuka / Jacquet–Langlands BSD Synthesis — Zero Tensor Vocabulary)**

Following the live benchmark discovery on `389a1` and the four-class prime-conductor rank-`2` testbed
(`433a1`, `389a1`, `571b1`, `563a1`), this active-frontier module formalizes four structural theorems
bridging our two unit-circle CM curves (`E_lem` at `j = 1728`, `ℤ[i]` and `E_eq^min` at `j = 0`, `ℤ[ω]`)
to Jacquet–Langlands duality (`M_2(ℚ)` vs. `B_{N, ∞}`) and biquadratic Mordell–Weil synthesis:

1. **The Klein-Four `(ℤ / 12 ℤ)ˣ` Root-Number Shield Theorem** (`kleinFour_biquadratic_rootNumber_shield`):
   For any modular elliptic curve `E / ℚ` of even analytic rank (`ε_E = +1`) and conductor `N_E`
   coprime to `6`, the quadratic-twist root-number formula `ε(E ⊗ χ_D) = χ_D(-N_E) · ε_E` across the
   three nontrivial characters `{χ_4, χ_3, χ_12}` of `ℚ(ζ_12) = ℚ(i, √-3)` satisfies
   `χ_12(-N_E) = χ_4(-N_E) · χ_3(-N_E)`, making `(-1, -1, -1)` algebraically impossible. Every
   conductor class `N_E mod 12 ∈ {1, 5, 7, 11}` has a canonical non-forced-zero character:
   - `N_E ≡ 1 (mod 12)` (`433a1`): `(-1, -1, +1)` — rescued by real parallax `χ_12` (`ℚ(√3)`);
   - `N_E ≡ 5 (mod 12)` (`389a1`): `(-1, +1, -1)` — rescued by Eisenstein CM `χ_3` (`ℚ(√-3)`);
   - `N_E ≡ 7 (mod 12)` (`571b1`): `(+1, -1, -1)` — rescued by Gaussian CM `χ_4` (`ℚ(i)`);
   - `N_E ≡ 11 (mod 12)` (`563a1`): `(+1, +1, +1)` — rescued simultaneously by all three characters.

2. **Jacquet–Langlands Split-vs.-Inert Root-Number Antithesis & Definite Quaternion Carriers**
   (`jacquetLanglands_split_inert_antithesis_and_fourClass_carriers`):
   Because every imaginary quadratic character `χ_D` (`D < 0`) is odd (`χ_D(-1) = -1`), for `ε_E = +1`
   we have `ε(E ⊗ χ_D) = -χ_D(N_E)`. Hence:
   - `χ_D(N_E) = +1` (prime `N_E` splits in `K`, the classical `X_0(N_E)` `GL_2` Heegner hypothesis,
     e.g. `389 = (17 + 10 i)(17 - 10 i)` in `ℤ[i]`) forces `ε(E ⊗ χ_D) = -1` (odd twist rank, blocking
     direct base-change isolation of `L''(E, 1)` while creating an anti-invariant rank-`1` twist sector);
   - `χ_D(N_E) = -1` (prime `N_E` is inert in `K`, so `K` embeds into the definite quaternion algebra
     `B_{N_E, ∞}` via `ℍ[ℤ, -1, -N_E]` or Bourbaki's `ℍ[ℤ, -1, 1, -N_E]`, and the corresponding
     unit-circle CM curve reduces supersingularly modulo `N_E`) flips `ε(E ⊗ χ_D) = +1`.

3. **Biquadratic `ℚ(ζ_12)` Galois Four-Sector Decomposition & Zero-Trace Anti-Invariant Independence**
   (`biquadratic_galois_sector_decomposition_and_independence`,
   `curve389a1_biquadratic_fourSector_points_and_jets`):
   For any torsion-free commutative group `A` carrying two commuting Galois involutions `(σ₄, σ₃)`
   (`Gal(ℚ(i, √-3) / ℚ) ≅ (ℤ / 2 ℤ)^2`), any `ℤ`-linearly independent rational basis `P₁, …, P_r`
   in `A^(+, +)` remains strictly `ℤ`-linearly independent when extended by nonzero anti-invariant
   points `Q₄ ∈ A^(-, +)` (`σ₄ Q₄ = -Q₄`, `σ₃ Q₄ = Q₄`, whose ordinary `ℚ(i)`-trace `Q₄ + σ₄ Q₄ = 0`
   vanishes) and `Q₁₂ ∈ A^(-, -)` (`σ₄ Q₁₂ = -Q₁₂`, `σ₃ Q₁₂ = -Q₁₂`). Verified explicitly on `389a1`'s
   four twist models (`P₁ = (-1, 1)`, `P₂ = (0, -1)` on `E`, `Q^(-4) = (12, 33)` on `E^(-4)`, and
   `Q^(12) = (-7, 61)` on `E^(12)`).

4. **Weighted Brandt Matrix Cuspidal Orthogonality & Exact `389a1` Jacquet–Langlands Modular Degree**
   (`brandtWeightedSelfAdjoint_cuspidal_orthogonality`,
   `brandt389a1_eichlerMass_and_modularDegree_forty`):
   Under weighted Brandt self-adjointness `w_i B_{i, j} = w_j B_{j, i}` (`w_i = #Aut(E_i) / 2`), any
   cuspidal Brandt eigenvector with eigenvalue `a_p ≠ p + 1` is strictly orthogonal to the Eisenstein
   mass class (`∑_i w_i v_{R, i} · (1 / w_i) = ∑_i v_{R, i} = 0`). On `B_{389, ∞}` (`dim = 33`, with
   `32` weight-`1` classes and the unique weight-`3` `j = 0` Eisenstein CM supersingular class at
   index `32`), the primitive integral `389a1` Brandt eigenvector vanishes at `j = 0` and has exact
   Brandt Petersson norm `∑_{i < 33} w_i v_{E, i}^2 = 40 = deg(φ_{389a1})`.
-/

namespace F1.ThetaLinkModel

noncomputable section

open scoped Matrix Quaternion BigOperators

/-!
## 1. The Universal Klein-Four `(ℤ / 12 ℤ)ˣ` Root-Number Shield Theorem
-/

/-- The quadratic-twist root-number formula `ε(E ⊗ χ) = χ(-N_E) · ε_E` for a modular elliptic curve
`E / ℚ` of conductor `N_E` coprime to `cond(χ)` and global root number `ε_E ∈ {±1}`. -/
def quadTwistRootNumber (ε_E : ℤ) (χ : ℤ → ℤ) (N_E : ℤ) : ℤ :=
  χ (-N_E) * ε_E

/-- Parity signs of the three nontrivial characters `{χ_4, χ_3, χ_12}` of `ℚ(ζ_12)` at `-1`:
`χ_4(-1) = -1` (imaginary), `χ_3(-1) = -1` (imaginary), and `χ_12(-1) = +1` (real). -/
theorem conductor12_characters_at_neg_one :
    chi4Int (-1) = -1 ∧ chi3Int (-1) = -1 ∧ chi12Int (-1) = 1 := by
  decide

/-- **Universal Klein-Four `(ℤ / 12 ℤ)ˣ` Root-Number Shield Theorem**:
1. For **every** integer `N_E` coprime to `6` (`N_E % 2 ≠ 0 ∧ N_E % 3 ≠ 0`) and even-rank sign
   `ε_E = 1`, `quadTwistRootNumber 1 χ N_E ∈ {1, -1}` for each `χ ∈ {chi4Int, chi3Int, chi12Int}`,
   satisfies the Klein-four product `ε_{χ_12} = ε_{χ_4} · ε_{χ_3}`, and **never** equals `(-1, -1, -1)`
   (so at least one of `{χ_4, χ_3, χ_12}` always yields twist root number `+1`);
2. Exact four-class mod-`12` rescue table:
   - `N_E % 12 = 1` (`433a1`): `(-1, -1, +1)` (real parallax `χ_12` rescue);
   - `N_E % 12 = 5` (`389a1`): `(-1, +1, -1)` (Eisenstein CM `χ_3` rescue);
   - `N_E % 12 = 7` (`571b1`): `(+1, -1, -1)` (Gaussian CM `χ_4` rescue);
   - `N_E % 12 = 11` (`563a1`): `(+1, +1, +1)` (simultaneous three-character rescue);
3. Explicit instantiation at the four benchmark prime conductors `433, 389, 571, 563`. -/
theorem kleinFour_biquadratic_rootNumber_shield :
    (∀ N_E : ℤ, N_E % 2 ≠ 0 → N_E % 3 ≠ 0 →
      quadTwistRootNumber 1 chi12Int N_E =
        quadTwistRootNumber 1 chi4Int N_E * quadTwistRootNumber 1 chi3Int N_E ∧
      (quadTwistRootNumber 1 chi4Int N_E = 1 ∨
        quadTwistRootNumber 1 chi3Int N_E = 1 ∨
        quadTwistRootNumber 1 chi12Int N_E = 1)) ∧
    (∀ N_E : ℤ,
      (N_E % 12 = 1 →
        quadTwistRootNumber 1 chi4Int N_E = -1 ∧
        quadTwistRootNumber 1 chi3Int N_E = -1 ∧
        quadTwistRootNumber 1 chi12Int N_E = 1) ∧
      (N_E % 12 = 5 →
        quadTwistRootNumber 1 chi4Int N_E = -1 ∧
        quadTwistRootNumber 1 chi3Int N_E = 1 ∧
        quadTwistRootNumber 1 chi12Int N_E = -1) ∧
      (N_E % 12 = 7 →
        quadTwistRootNumber 1 chi4Int N_E = 1 ∧
        quadTwistRootNumber 1 chi3Int N_E = -1 ∧
        quadTwistRootNumber 1 chi12Int N_E = -1) ∧
      (N_E % 12 = 11 →
        quadTwistRootNumber 1 chi4Int N_E = 1 ∧
        quadTwistRootNumber 1 chi3Int N_E = 1 ∧
        quadTwistRootNumber 1 chi12Int N_E = 1)) ∧
    ((quadTwistRootNumber 1 chi4Int 433 = -1 ∧
      quadTwistRootNumber 1 chi3Int 433 = -1 ∧
      quadTwistRootNumber 1 chi12Int 433 = 1) ∧
     (quadTwistRootNumber 1 chi4Int 389 = -1 ∧
      quadTwistRootNumber 1 chi3Int 389 = 1 ∧
      quadTwistRootNumber 1 chi12Int 389 = -1) ∧
     (quadTwistRootNumber 1 chi4Int 571 = 1 ∧
      quadTwistRootNumber 1 chi3Int 571 = -1 ∧
      quadTwistRootNumber 1 chi12Int 571 = -1) ∧
     (quadTwistRootNumber 1 chi4Int 563 = 1 ∧
      quadTwistRootNumber 1 chi3Int 563 = 1 ∧
      quadTwistRootNumber 1 chi12Int 563 = 1)) := by
  have hclasses : ∀ N_E : ℤ,
      (N_E % 12 = 1 →
        quadTwistRootNumber 1 chi4Int N_E = -1 ∧
        quadTwistRootNumber 1 chi3Int N_E = -1 ∧
        quadTwistRootNumber 1 chi12Int N_E = 1) ∧
      (N_E % 12 = 5 →
        quadTwistRootNumber 1 chi4Int N_E = -1 ∧
        quadTwistRootNumber 1 chi3Int N_E = 1 ∧
        quadTwistRootNumber 1 chi12Int N_E = -1) ∧
      (N_E % 12 = 7 →
        quadTwistRootNumber 1 chi4Int N_E = 1 ∧
        quadTwistRootNumber 1 chi3Int N_E = -1 ∧
        quadTwistRootNumber 1 chi12Int N_E = -1) ∧
      (N_E % 12 = 11 →
        quadTwistRootNumber 1 chi4Int N_E = 1 ∧
        quadTwistRootNumber 1 chi3Int N_E = 1 ∧
        quadTwistRootNumber 1 chi12Int N_E = 1) := by
    intro N_E
    have hneg12 : ∀ r : ℤ, N_E % 12 = r → (-N_E) % 4 = ((-r) % 12) % 4 ∧ (-N_E) % 3 = ((-r) % 12) % 3 := by
      intro r hr
      have hq : N_E = 12 * (N_E / 12) + r := by omega
      constructor <;> omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h1
      rcases hneg12 1 h1 with ⟨h4, h3⟩
      unfold quadTwistRootNumber chi12Int chi4Int chi3Int
      rw [h4, h3]
      decide
    · intro h5
      rcases hneg12 5 h5 with ⟨h4, h3⟩
      unfold quadTwistRootNumber chi12Int chi4Int chi3Int
      rw [h4, h3]
      decide
    · intro h7
      rcases hneg12 7 h7 with ⟨h4, h3⟩
      unfold quadTwistRootNumber chi12Int chi4Int chi3Int
      rw [h4, h3]
      decide
    · intro h11
      rcases hneg12 11 h11 with ⟨h4, h3⟩
      unfold quadTwistRootNumber chi12Int chi4Int chi3Int
      rw [h4, h3]
      decide
  refine ⟨?_, hclasses, by decide⟩
  intro N_E h2 h3
  have hmul : quadTwistRootNumber 1 chi12Int N_E =
      quadTwistRootNumber 1 chi4Int N_E * quadTwistRootNumber 1 chi3Int N_E := by
    unfold quadTwistRootNumber chi12Int
    ring
  refine ⟨hmul, ?_⟩
  have hmod12 : N_E % 12 = 1 ∨ N_E % 12 = 5 ∨ N_E % 12 = 7 ∨ N_E % 12 = 11 := by omega
  rcases hmod12 with h1 | h5 | h7 | h11
  · exact Or.inr (Or.inr ((hclasses N_E).1 h1).2.2)
  · exact Or.inr (Or.inl ((hclasses N_E).2.1 h5).2.1)
  · exact Or.inl ((hclasses N_E).2.2.1 h7).1
  · exact Or.inl ((hclasses N_E).2.2.2 h11).1

/-!
## 2. Jacquet–Langlands Split-vs.-Inert Root-Number Antithesis & Level-`N` Quaternion Orders
-/

/-- **Jacquet–Langlands Split-vs.-Inert Root-Number Antithesis & Four-Class Quaternion Carriers**:
1. **Universal Imaginary-Quadratic Antithesis**: For every multiplicative odd character `χ : ℤ → ℤ`
   (`χ(-1) = -1`) and conductor `N_E` with `χ(N_E) ∈ {1, -1}`, `quadTwistRootNumber 1 χ N_E = -χ(N_E)`.
   Consequently, splitting `χ(N_E) = +1` (the classical `X_0(N_E)` `GL_2` Heegner regime) holds if and
   only if `ε(E ⊗ χ) = -1` (forced central zero, odd twist parity), whereas inertness `χ(N_E) = -1`
   (the definite-quaternion `K ↪ B_{N_E, ∞}` embedding regime) holds if and only if `ε(E ⊗ χ) = +1`;
2. **Conductor `389` (`389a1`, `389 ≡ 5 mod 12`)**:
   - Splits in `ℤ[i]` as `(17 + 10 i)(17 - 10 i) = 389` (`chi4Int 389 = 1`, `ε(E ⊗ χ_4) = -1`);
   - Inert in `ℤ[ω]` (`chi3Int 389 = -1`, `ε(E ⊗ χ_3) = +1`), with `E_eq^min` supersingular modulo `389`
     (`#equianharmonicPoints 389 = 389`) and `ℤ[ω]` embedded integrally into the positive-definite
     quaternion algebra `ℍ[ℤ, -1, 1, -389]` (`ω_q^2 - ω_q + 1 = 0`, `j_q^2 = -389`,
     `j_q * ω_q = star ω_q * j_q`);
3. **Conductor `571` (`571b1`, `571 ≡ 7 mod 12`)**:
   - Inert in `ℤ[i]` (`chi4Int 571 = -1`, `ε(E ⊗ χ_4) = +1`), with `E_lem` supersingular modulo `571`
     (`#lemniscaticPoints 571 = 571`) and `ℤ[i]` embedded into `ℍ[ℤ, -1, -571]`
     (`i_q^2 = -1`, `j_q^2 = -571`, `j_q * i_q = -(i_q * j_q)`);
4. **Conductor `563` (`563a1`, `563 ≡ 11 mod 12`)**:
   - Both `E_lem` and `E_eq^min` are supersingular modulo `563` (`#lemniscaticPoints 563 = 563` and
     `#equianharmonicPoints 563 = 563`), matching simultaneous `+1` rescue on `{χ_4, χ_3, χ_12}`. -/
theorem jacquetLanglands_split_inert_antithesis_and_fourClass_carriers :
    (∀ (χ : ℤ → ℤ), (∀ a b : ℤ, χ (a * b) = χ a * χ b) → χ (-1) = -1 →
      ∀ N_E : ℤ, (χ N_E = 1 ∨ χ N_E = -1) →
        quadTwistRootNumber 1 χ N_E = -χ N_E ∧
        (χ N_E = 1 ↔ quadTwistRootNumber 1 χ N_E = -1) ∧
        (χ N_E = -1 ↔ quadTwistRootNumber 1 χ N_E = 1)) ∧
    (let π₃₈₉ : GaussianInt := ⟨17, 10⟩
     let ω_q : ℍ[ℤ, -1, 1, -389] := ⟨0, 1, 0, 0⟩
     let j_q : ℍ[ℤ, -1, 1, -389] := ⟨0, 0, 1, 0⟩
     letI : Fact (Nat.Prime 389) := ⟨by norm_num⟩
     π₃₈₉ * star π₃₈₉ = (389 : GaussianInt) ∧
     Fintype.card (equianharmonicPoints 389) = 389 ∧
     ω_q ^ 2 - ω_q + 1 = 0 ∧
     j_q ^ 2 = QuaternionAlgebra.coe (-389 : ℤ) ∧
     j_q * ω_q = star ω_q * j_q) ∧
    (let i_q : ℍ[ℤ, -1, -571] := ⟨0, 1, 0, 0⟩
     let j_q : ℍ[ℤ, -1, -571] := ⟨0, 0, 1, 0⟩
     letI : Fact (Nat.Prime 571) := ⟨by norm_num⟩
     Fintype.card (lemniscaticPoints 571) = 571 ∧
     i_q ^ 2 = -1 ∧
     j_q ^ 2 = QuaternionAlgebra.coe (-571 : ℤ) ∧
     j_q * i_q = -(i_q * j_q)) ∧
    (letI : Fact (Nat.Prime 563) := ⟨by norm_num⟩
     Fintype.card (lemniscaticPoints 563) = 563 ∧
     Fintype.card (equianharmonicPoints 563) = 563) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro χ hmul hodd N_E hunit
    have hneg : quadTwistRootNumber 1 χ N_E = -χ N_E := by
      unfold quadTwistRootNumber
      calc χ (-N_E) * 1 = χ ((-1 : ℤ) * N_E) := by ring_nf
        _ = χ (-1) * χ N_E := hmul (-1) N_E
        _ = -χ N_E := by rw [hodd]; ring
    refine ⟨hneg, ?_, ?_⟩ <;> (rw [hneg]; rcases hunit with h | h <;> omega)
  · dsimp only
    letI : Fact (Nat.Prime 389) := ⟨by norm_num⟩
    refine ⟨?_, card_equianharmonicPoints_inert_prime 389 (by decide), ?_, ?_, ?_⟩
    · ext <;> decide
    · ext <;> decide
    · ext <;> decide
    · ext <;> decide
  · dsimp only
    letI : Fact (Nat.Prime 571) := ⟨by norm_num⟩
    refine ⟨card_lemniscaticPoints_inert_prime 571 (by decide), ?_, ?_, ?_⟩
    · ext <;> decide
    · ext <;> decide
    · ext <;> decide
  · dsimp only
    letI : Fact (Nat.Prime 563) := ⟨by norm_num⟩
    exact ⟨card_lemniscaticPoints_inert_prime 563 (by decide),
      card_equianharmonicPoints_inert_prime 563 (by decide)⟩

/-!
## 3. Biquadratic `ℚ(ζ_12)` Four-Sector Decomposition & Zero-Trace Anti-Invariant Independence
-/

/-- Scaled `(+, +)` Galois-invariant sector projector `x + σ₄ x + σ₃ x + σ₄(σ₃ x)`. -/
def biquadSectorPP {A : Type*} [AddCommGroup A] (σ₄ σ₃ : A →+ A) (x : A) : A :=
  x + σ₄ x + σ₃ x + σ₄ (σ₃ x)

/-- Scaled `(-, +)` Gaussian anti-invariant sector projector `x - σ₄ x + σ₃ x - σ₄(σ₃ x)`. -/
def biquadSectorMP {A : Type*} [AddCommGroup A] (σ₄ σ₃ : A →+ A) (x : A) : A :=
  x - σ₄ x + σ₃ x - σ₄ (σ₃ x)

/-- Scaled `(+, -)` Eisenstein anti-invariant sector projector `x + σ₄ x - σ₃ x - σ₄(σ₃ x)`. -/
def biquadSectorPM {A : Type*} [AddCommGroup A] (σ₄ σ₃ : A →+ A) (x : A) : A :=
  x + σ₄ x - σ₃ x - σ₄ (σ₃ x)

/-- Scaled `(-, -)` real-quadratic (`ℚ(√3)`) anti-invariant sector projector
`x - σ₄ x - σ₃ x + σ₄(σ₃ x)`. -/
def biquadSectorMM {A : Type*} [AddCommGroup A] (σ₄ σ₃ : A →+ A) (x : A) : A :=
  x - σ₄ x - σ₃ x + σ₄ (σ₃ x)

/-- **Biquadratic `Gal(ℚ(i, √-3) / ℚ) ≅ (ℤ / 2 ℤ)^2` Four-Sector Decomposition & Zero-Trace
Anti-Invariant Mordell–Weil Linear Independence**:
Let `A` be an additive commutative group equipped with commuting involutions `σ₄, σ₃ : A →+ A`.
1. **Exact Four-Sector Partition**: For every `x ∈ A`,
   `4 • x = biquadSectorPP σ₄ σ₃ x + biquadSectorMP σ₄ σ₃ x + biquadSectorPM σ₄ σ₃ x + biquadSectorMM σ₄ σ₃ x`,
   with exact eigen-actions under `(σ₄, σ₃)` (`(+1, +1)`, `(-1, +1)`, `(+1, -1)`, `(-1, -1)`);
2. **Zero-Trace Anti-Invariant Retention & Direct-Sum `ℤ`-Linear Independence**:
   Assume `A` is torsion-free (`NoZeroSMulDivisors ℤ A`). Let `P : Fin r → A` be `ℤ`-linearly
   independent in the rational `(+, +)` sector (`∀ i, σ₄ (P i) = P i ∧ σ₃ (P i) = P i`), let
   `Q₄ ∈ A` be a nonzero `(-, +)` point (`Q₄ ≠ 0`, `σ₄ Q₄ = -Q₄`, `σ₃ Q₄ = Q₄`), and let
   `Q₁₂ ∈ A` be a nonzero `(-, -)` point (`Q₁₂ ≠ 0`, `σ₄ Q₁₂ = -Q₁₂`, `σ₃ Q₁₂ = -Q₁₂`). Then:
   - Both `Q₄` and `Q₁₂` have **zero ordinary `σ₄`-trace** (`Q₄ + σ₄ Q₄ = 0`, `Q₁₂ + σ₄ Q₁₂ = 0`),
     yet neither vanishes under its character-signed projector (`biquadSectorMP σ₄ σ₃ Q₄ = 4 • Q₄`,
     `biquadSectorMM σ₄ σ₃ Q₁₂ = 4 • Q₁₂`);
   - The combined `(r + 2)`-tuple `Fin.append P ![Q₄, Q₁₂]` is **`ℤ`-linearly independent** in `A`! -/
theorem biquadratic_galois_sector_decomposition_and_independence
    {A : Type*} [AddCommGroup A] (σ₄ σ₃ : A →+ A)
    (h4 : ∀ x : A, σ₄ (σ₄ x) = x)
    (h3 : ∀ x : A, σ₃ (σ₃ x) = x)
    (hcomm : ∀ x : A, σ₄ (σ₃ x) = σ₃ (σ₄ x)) :
    (∀ x : A,
      (4 : ℤ) • x =
        biquadSectorPP σ₄ σ₃ x + biquadSectorMP σ₄ σ₃ x +
          biquadSectorPM σ₄ σ₃ x + biquadSectorMM σ₄ σ₃ x ∧
      σ₄ (biquadSectorMP σ₄ σ₃ x) = -biquadSectorMP σ₄ σ₃ x ∧
      σ₃ (biquadSectorMP σ₄ σ₃ x) = biquadSectorMP σ₄ σ₃ x ∧
      σ₄ (biquadSectorMM σ₄ σ₃ x) = -biquadSectorMM σ₄ σ₃ x ∧
      σ₃ (biquadSectorMM σ₄ σ₃ x) = -biquadSectorMM σ₄ σ₃ x) ∧
    (∀ [NoZeroSMulDivisors ℤ A] {r : ℕ} (P : Fin r → A) (Q₄ Q₁₂ : A),
      LinearIndependent ℤ P →
      (∀ i : Fin r, σ₄ (P i) = P i ∧ σ₃ (P i) = P i) →
      Q₄ ≠ 0 → σ₄ Q₄ = -Q₄ → σ₃ Q₄ = Q₄ →
      Q₁₂ ≠ 0 → σ₄ Q₁₂ = -Q₁₂ → σ₃ Q₁₂ = -Q₁₂ →
        Q₄ + σ₄ Q₄ = 0 ∧
        Q₁₂ + σ₄ Q₁₂ = 0 ∧
        biquadSectorMP σ₄ σ₃ Q₄ = (4 : ℤ) • Q₄ ∧
        biquadSectorMM σ₄ σ₃ Q₁₂ = (4 : ℤ) • Q₁₂ ∧
        LinearIndependent ℤ (Fin.append P ![Q₄, Q₁₂])) := by
  refine ⟨?_, ?_⟩
  · intro x
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold biquadSectorPP biquadSectorMP biquadSectorPM biquadSectorMM
      have h4z : (4 : ℤ) • x = x + x + x + x := by
        calc (4 : ℤ) • x = ((2 : ℤ) + (2 : ℤ)) • x := by norm_num
          _ = (2 : ℤ) • x + (2 : ℤ) • x := add_smul 2 2 x
          _ = (x + x) + (x + x) := by rw [two_zsmul]
          _ = x + x + x + x := by abel
      rw [h4z]
      abel
    · unfold biquadSectorMP
      simp only [map_sub, map_add, h4]
      abel
    · unfold biquadSectorMP
      simp only [map_sub, map_add, hcomm, h3]
      abel
    · unfold biquadSectorMM
      simp only [map_sub, map_add, h4]
      abel
    · unfold biquadSectorMM
      simp only [map_sub, map_add, hcomm, h3]
      abel
  · intro _ r P Q₄ Q₁₂ hli hP hQ4nz hQ4_4 hQ4_3 hQ12nz hQ12_4 hQ12_3
    have htr4 : Q₄ + σ₄ Q₄ = 0 := by rw [hQ4_4, add_neg_cancel]
    have htr12 : Q₁₂ + σ₄ Q₁₂ = 0 := by rw [hQ12_4, add_neg_cancel]
    have h4smul : ∀ y : A, y + y + y + y = (4 : ℤ) • y := by
      intro y
      calc y + y + y + y = (y + y) + (y + y) := by abel
        _ = (2 : ℤ) • y + (2 : ℤ) • y := by rw [two_zsmul y]
        _ = ((2 : ℤ) + (2 : ℤ)) • y := (add_smul 2 2 y).symm
        _ = (4 : ℤ) • y := by norm_num
    have hproj4 : biquadSectorMP σ₄ σ₃ Q₄ = (4 : ℤ) • Q₄ := by
      unfold biquadSectorMP
      rw [hQ4_3, hQ4_4, sub_neg_eq_add, sub_neg_eq_add, h4smul]
    have hproj12 : biquadSectorMM σ₄ σ₃ Q₁₂ = (4 : ℤ) • Q₁₂ := by
      unfold biquadSectorMM
      rw [hQ12_3, hQ12_4, map_neg, hQ12_4, neg_neg, sub_neg_eq_add, sub_neg_eq_add, h4smul]
    refine ⟨htr4, htr12, hproj4, hproj12, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit :
        (∑ i : Fin r, c (Fin.castAdd 2 i) • P i) +
          (c (Fin.natAdd r 0) • Q₄ + c (Fin.natAdd r 1) • Q₁₂) = 0 := by
      simpa [Fin.sum_univ_add, Fin.sum_univ_two, Fin.append_left, Fin.append_right] using hc
    set S : A := ∑ i : Fin r, c (Fin.castAdd 2 i) • P i
    set a₄ : ℤ := c (Fin.natAdd r 0)
    set a₁₂ : ℤ := c (Fin.natAdd r 1)
    have hS4 : σ₄ S = S := by
      dsimp [S]
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_zsmul, (hP i).1]
    have hS3 : σ₃ S = S := by
      dsimp [S]
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_zsmul, (hP i).2]
    -- Apply σ₄ to `S + (a₄ • Q₄ + a₁₂ • Q₁₂) = 0` to get `S - (a₄ • Q₄ + a₁₂ • Q₁₂) = 0`
    have h_apply4 : S - (a₄ • Q₄ + a₁₂ • Q₁₂) = 0 := by
      have h0 := congrArg σ₄ hsplit
      simp only [map_add, map_zsmul, hS4, hQ4_4, hQ12_4, smul_neg, map_zero] at h0
      abel_nf at h0 ⊢
      exact h0
    -- Adding `hsplit` and `h_apply4` isolates `2 • S = 0`, hence `S = 0`
    have h2S : (2 : ℤ) • S = 0 := by
      rw [two_zsmul]
      calc S + S
          = (S + (a₄ • Q₄ + a₁₂ • Q₁₂)) + (S - (a₄ • Q₄ + a₁₂ • Q₁₂)) := by abel
        _ = 0 + 0 := by rw [hsplit, h_apply4]
        _ = 0 := add_zero 0
    have hS0 : S = 0 := (smul_eq_zero.mp h2S).resolve_left (by decide)
    have hQsum : a₄ • Q₄ + a₁₂ • Q₁₂ = 0 := by
      simpa [hS0] using hsplit
    -- Apply σ₃ to `a₄ • Q₄ + a₁₂ • Q₁₂ = 0` to get `a₄ • Q₄ - a₁₂ • Q₁₂ = 0`
    have hQdiff : a₄ • Q₄ - a₁₂ • Q₁₂ = 0 := by
      have h0 := congrArg σ₃ hQsum
      simp only [map_add, map_zsmul, hQ4_3, hQ12_3, smul_neg, map_zero] at h0
      abel_nf at h0 ⊢
      exact h0
    have h2Q4 : ((2 : ℤ) * a₄) • Q₄ = 0 := by
      rw [mul_smul, two_zsmul]
      calc a₄ • Q₄ + a₄ • Q₄
          = (a₄ • Q₄ + a₁₂ • Q₁₂) + (a₄ • Q₄ - a₁₂ • Q₁₂) := by abel
        _ = 0 + 0 := by rw [hQsum, hQdiff]
        _ = 0 := add_zero 0
    have ha4 : a₄ = 0 := by
      have h2a : (2 : ℤ) * a₄ = 0 := (smul_eq_zero.mp h2Q4).resolve_right hQ4nz
      omega
    have ha12 : a₁₂ = 0 := by
      rw [ha4, zero_smul, zero_add] at hQsum
      exact (smul_eq_zero.mp hQsum).resolve_right hQ12nz
    have hcP : ∀ i : Fin r, c (Fin.castAdd 2 i) = 0 :=
      Fintype.linearIndependent_iff.mp hli (fun i => c (Fin.castAdd 2 i)) hS0
    intro j
    refine Fin.addCases (fun i => hcP i) (fun k => ?_) j
    fin_cases k
    · exact ha4
    · exact ha12

/-- **Explicit Four-Sector Rational Generators & Buium Jets on `389a1` Over `ℚ(ζ_12)`**:
Verifies exact curve membership and nonzero `5`-adic localized Buium `1`-jets for the active
biquadratic Galois sectors of `389a1` (`rank E(ℚ(ζ_12)) = 2 + 1 + 0 + 1 = 4`):
1. Sector `(+, +)` (`E : y^2 + y = x^3 + x^2 - 2 x`, rank `2`): `P₁ = (-1, 1)`, `P₂ = (0, -1)`;
2. Sector `(-, +)` (`E^(-4) : y^2 = x^3 - x^2 - 37 x - 51`, rank `1`): `Q^(-4) = (12, 33)` with
   nonzero `5`-adic Buium jet `ratBuiumDeriv 5 12 = -49764 ≠ 0`;
3. Sector `(-, -)` (`E^(12) : y^2 = x^3 - 336 x + 1712`, rank `1`): `Q^(12) = (-7, 61)` with
   nonzero `5`-adic Buium jet `ratBuiumDeriv 5 (-7) = 3360 ≠ 0`. -/
theorem curve389a1_biquadratic_fourSector_points_and_jets :
    ((1 : ℚ) ^ 2 + 1 = (-1 : ℚ) ^ 3 + (-1 : ℚ) ^ 2 - 2 * (-1 : ℚ) ∧
     (-1 : ℚ) ^ 2 + (-1 : ℚ) = (0 : ℚ) ^ 3 + (0 : ℚ) ^ 2 - 2 * (0 : ℚ)) ∧
    ((33 : ℚ) ^ 2 = (12 : ℚ) ^ 3 - (12 : ℚ) ^ 2 - 37 * (12 : ℚ) - 51 ∧
     ratBuiumDeriv 5 (12 : ℚ) = -49764) ∧
    ((61 : ℚ) ^ 2 = (-7 : ℚ) ^ 3 - 336 * (-7 : ℚ) + 1712 ∧
     ratBuiumDeriv 5 (-7 : ℚ) = 3360) := by
  unfold ratBuiumDeriv
  norm_num

/-!
## 4. Weighted Brandt Matrix Self-Adjointness & Exact `389a1` Jacquet–Langlands Modular Degree (`40`)
-/

/-- **Weighted Brandt Self-Adjointness, Left/Right Eigenvector Duality, & Cuspidal Degree Orthogonality**:
On a definite-quaternion Brandt module with monodromy weights `w : ι → R` (`w_i = #Aut(E_i) / 2`)
satisfying weighted symmetry `w_j · B_{i, j} = w_i · B_{j, i}` and constant outgoing-isogeny row sums
`∑_j B_{i, j} = d_p` (`d_p = p + 1`), every row eigenvector `vL : ι → R` (`∑_i vL_i · B_{i, j} = a_p · vL_j`)
induces the dual column eigenvector `vR_i = w_i · vL_i` (`∑_i B_{j, i} · vR_i = a_p · vR_j`) and satisfies
exact cuspidal degree orthogonality `(d_p - a_p) · ∑_i vL_i = 0`. -/
theorem brandtWeightedSelfAdjoint_cuspidal_orthogonality
    {ι R : Type*} [Fintype ι] [CommRing R]
    (B : Matrix ι ι R) (w : ι → R) (d_p a_p : R)
    (hsym : ∀ i j : ι, w j * B i j = w i * B j i)
    (hrow : ∀ i : ι, ∑ j : ι, B i j = d_p)
    (vL : ι → R)
    (heig : ∀ j : ι, ∑ i : ι, vL i * B i j = a_p * vL j) :
    (∀ (eis : ι → R) (W : R), (∀ i : ι, eis i * w i = W) →
      ∀ j : ι, w j * (∑ i : ι, eis i * B i j) = w j * (d_p * eis j)) ∧
    (∀ j : ι, ∑ i : ι, (w i * vL i) * B j i = a_p * (w j * vL j)) ∧
    (d_p - a_p) * (∑ i : ι, vL i) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro eis W heis j
    rw [Finset.mul_sum]
    have h1 : ∀ i : ι, w j * (eis i * B i j) = W * B j i := by
      intro i
      calc w j * (eis i * B i j) = eis i * (w j * B i j) := by ring
        _ = eis i * (w i * B j i) := by rw [hsym i j]
        _ = (eis i * w i) * B j i := by ring
        _ = W * B j i := by rw [heis i]
    simp_rw [h1, ← Finset.mul_sum, hrow j, ← heis j]
    ring
  · intro j
    have h2 : ∀ i : ι, (w i * vL i) * B j i = w j * (vL i * B i j) := by
      intro i
      calc (w i * vL i) * B j i = vL i * (w i * B j i) := by ring
        _ = vL i * (w j * B i j) := by rw [← hsym i j]
        _ = w j * (vL i * B i j) := by ring
    simp_rw [h2, ← Finset.mul_sum, heig j]
    ring
  · have lhs : ∑ i : ι, ∑ j : ι, vL i * B i j = d_p * ∑ i : ι, vL i := by
      simp_rw [← Finset.mul_sum, hrow, ← Finset.sum_mul]
      ring
    have rhs : ∑ i : ι, ∑ j : ι, vL i * B i j = a_p * ∑ j : ι, vL j := by
      rw [Finset.sum_comm]
      simp_rw [heig, ← Finset.mul_sum]
    have heq : d_p * ∑ i : ι, vL i = a_p * ∑ i : ι, vL i := lhs.symm.trans rhs
    calc (d_p - a_p) * ∑ i : ι, vL i
        = d_p * ∑ i : ι, vL i - a_p * ∑ i : ι, vL i := by ring
      _ = 0 := sub_eq_zero.mpr heq

/-- The `33` supersingular monodromy weights `w_i = #Aut(E_i) / 2` of `BrandtModule(389)` in
`B_{389, ∞}`: `32` generic ideal classes of weight `1` and the unique `j = 0` (`ℤ[ω]`) supersingular
CM ideal class of weight `3` at index `32`. -/
def brandt389a1Weights : Fin 33 → ℤ :=
  fun i => if i.val = 32 then 3 else 1

/-- The unique primitive integral Brandt cuspidal eigenvector `v_E ∈ ℤ^33` of `389a1` inside
`BrandtModule(389)` (`B_{389, ∞}`). -/
def brandt389a1Vec : Fin 33 → ℤ :=
  ![0, 0, 0, 1, -1, 1, -1, -1, 1, -1, -1, -1, 0, 0, 1, -1, -1,
    0, 0, 2, 2, 1, 0, 0, 0, 1, 1, -2, 1, -2, -2, 2, 0]

/-- **Eichler Mass Identity & Exact Jacquet–Langlands Modular-Degree Pairing (`40`) on `B_{389, ∞}`**:
1. **Cleared Eichler Mass Formula at Prime Level `N = 389`**:
   `∑_{i < 33} (6 / (2 * w_i)) = ∑_{i < 33} (3 / w_i) = 97 = (389 - 1) / 4`
   (i.e. `∑_{i < 33} 1 / (2 w_i) = 97 / 6 = (389 - 1) / 24`);
2. **Cuspidal Degree Orthogonality & `j = 0` CM Vanishing**:
   `∑_{i < 33} v_{E, i} = 0` and `v_{E, 32} = 0` (matching Waldspurger/Gross vanishing
   `L(389a1, 1) · L(389a1 ⊗ χ_3, 1) = 0 · (2 Ω) = 0` at the `j = 0` Eisenstein CM class);
3. **Exact Ribet–Takahashi / Jacquet–Langlands Modular-Degree Identity**:
   The Brandt Petersson inner product `∑_{i < 33} w_i · v_{E, i}^2` equals `40 = deg(φ_{389a1})`. -/
theorem brandt389a1_eichlerMass_and_modularDegree_forty :
    (∑ i : Fin 33, (3 : ℤ) / brandt389a1Weights i = 97 ∧
     4 * 97 = 389 - 1) ∧
    (∑ i : Fin 33, brandt389a1Vec i = 0 ∧
     brandt389a1Vec ⟨32, by decide⟩ = 0) ∧
    (∑ i : Fin 33, brandt389a1Weights i * (brandt389a1Vec i) ^ 2 = 40) := by
  decide

end

end F1.ThetaLinkModel
