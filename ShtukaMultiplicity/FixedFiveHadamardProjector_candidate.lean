import ShtukaMultiplicity.FixedFiveSquareFactorial_candidate
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# A two-channel Hadamard projector for the base-five shell

> **STATUS: ACTIVE FRONTIER (Functorial Two-Channel Walsh–Hadamard Frobenius Switch, Prime-Blind `(X!)²` Shell Idempotent `|im P| = J_n`, & Cokernel Presentation Hadamard Reducer — Zero Tensor-Network Vocabulary)**

This module imports `ShtukaMultiplicity.FixedFiveSquareFactorial_candidate`. It makes two uses
of Hadamard precise and separates the finite selection from the open bound.

* The integral matrix for multiplication by `j + i` attains equality in
  Hadamard's determinant inequality. Its rotation part has fourth power one.
* After scalar extension to a ring with `u² = -1`, the two evaluations
  at `u` and `-u` are given by the Walsh matrix with its second column
  scaled by `u`. The identities `split_merge` and `split_intertwines` record
  the inverse up to a factor of `2` and the diagonal action in these channels.
* For odd `d`, a two-channel Walsh transform converts the phase of `i^(d-1)`
  into an integral identity or swap. Reading only the first port selects
  `d` congruent to `1` modulo `4`. The full switch preserves both channels.
* At `X = n²`, take every `d` in `(X, 5X]` coprime to `6`. A composite `d` in this
  range divides `(X!)²`, while any prime there is coprime to `(X!)²`.
  Normalizing modulo `d` gives an idempotent. At each fixed `d` its action
  commutes with module maps and is compatible with `ZMod d`-module products (`⊗ₜ`).
* The global module uses a finite product of repeated local modules, with
  multiplicity `floor(k n³ / d)`. The image has cardinality exactly `J n`.
  Local normalization is performed in `ZMod d`. It gives no bound on the
  integral height of a lift or presentation.
* A full-rank integral presentation whose quotient maps onto the selected
  image gives a second place to use Hadamard. The last two implications
  assume an explicit bound on the product of the squared column lengths.

The file does not prove `PresentationBound` or `FactorialBound`.
-/

namespace F1.ThetaLinkModel.FixedFive.Hadamard

open scoped Matrix

/-- Multiplication by i in the integral basis (1,i). -/
def rotation : Matrix (Fin 2) (Fin 2) ℤ := !![0,-1;1,0]

def block (j : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![(j : ℤ), -1; 1, (j : ℤ)]

theorem block_eq (j : ℕ) : block j = j • (1 : Matrix (Fin 2) (Fin 2) ℤ) + rotation := by
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply]
  fin_cases a <;> fin_cases b <;> simp [block, rotation]

theorem block_gram (j : ℕ) :
    block j * (block j)ᵀ = ((j : ℤ)^2 + 1) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext a b
  rw [Matrix.smul_apply]
  fin_cases a <;> fin_cases b <;>
    simp [block, Matrix.mul_apply, Fin.sum_univ_two, pow_two, add_comm]

theorem block_det (j : ℕ) : (block j).det = (j : ℤ)^2 + 1 := by
  rw [block, Matrix.det_fin_two_of]
  ring

/-- Hadamard's determinant inequality is an equality on every block. -/
theorem block_hadamard_eq (j : ℕ) :
    (block j).det ^ 2 = ∏ a : Fin 2, ∑ b : Fin 2, (block j a b) ^ 2 := by
  rw [block_det]
  simp [Fin.prod_univ_two, Fin.sum_univ_two, block]
  ring

theorem rotation_sq : rotation ^ 2 = -1 := by
  rw [pow_two]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [rotation, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem rotation_four : rotation ^ 4 = 1 := by
  rw [show 4 = 2 * 2 by decide, pow_mul, rotation_sq, neg_sq, one_pow]

/-- Read the scalar action of i^(d-1) on the first basis vector. -/
def phase (d : ℕ) : ℤ := (rotation ^ (d-1)) 0 0

private theorem rotation_pow_cases {d : ℕ} (hd : Odd d) :
    rotation ^ (d-1) = if d % 4 = 1 then 1 else -1 := by
  have hodd := Nat.odd_iff.mp hd
  split
  · rw [show d-1 = 4 * (d/4) by omega, pow_mul, rotation_four, one_pow]
  · rw [show d-1 = 4 * (d/4) + 2 by omega, pow_add, pow_mul, rotation_four,
      one_pow, one_mul, rotation_sq]

theorem phase_eq {d : ℕ} (hd : Odd d) :
    phase d = if d % 4 = 1 then 1 else -1 := by
  rw [phase, rotation_pow_cases hd]
  split <;> simp

theorem rotation_pow {d : ℕ} (hd : Odd d) :
    rotation ^ (d-1) = phase d • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [rotation_pow_cases hd, phase_eq hd]
  split <;> simp

private theorem five_le_of_coprime_six {a : ℕ} (ha : 2 ≤ a) (hc : Nat.Coprime a 6) :
    5 ≤ a := by
  by_contra h
  have hs : a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases hs with rfl | rfl | rfl <;> exact (by decide : ¬ Nat.Coprime _ 6) hc

/-- Both factors in a proper factorization are at least five, so the
upper cutoff forces each to divide X!. -/
theorem composite_dvd_filter {X d : ℕ} (h1 : 1 < d) (ht : d ≤ 5 * X)
    (hc : Nat.Coprime d 6) (hn : ¬ d.Prime) : d ∣ (X.factorial)^2 := by
  obtain ⟨a, ⟨b, rfl⟩, ha, hab⟩ := (Nat.not_prime_iff_exists_dvd_lt h1).mp hn
  have hb : 2 ≤ b := by
    by_contra h
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp at hab
  have ha5 := five_le_of_coprime_six ha hc.coprime_mul_right
  have hb5 := five_le_of_coprime_six hb hc.coprime_mul_left
  have haX : a ≤ X := by
    have h := (Nat.mul_le_mul_left a hb5).trans ht
    omega
  have hbX : b ≤ X := by
    have h := (Nat.mul_le_mul_right b ha5).trans ht
    omega
  rw [pow_two]
  exact Nat.mul_dvd_mul (Nat.dvd_factorial (by omega) haX) (Nat.dvd_factorial (by omega) hbX)

theorem prime_filter_coprime {X p : ℕ} (hp : Nat.Prime p) (h : X < p) :
    Nat.Coprime p (X.factorial ^ 2) := by
  apply Nat.Coprime.pow_right
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hv := hp.factorization_pos_of_dvd X.factorial_ne_zero hd
  rw [Nat.factorization_factorial_eq_zero_of_lt h] at hv
  exact Nat.lt_irrefl 0 hv

theorem prime_six {p : ℕ} (hp : Nat.Prime p) (h : 3 < p) : Nat.Coprime p 6 := by
  rw [hp.coprime_iff_not_dvd, show 6 = 2 * 3 by decide, hp.dvd_mul]
  rintro (hd | hd)
  · have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega

theorem card_range_zero {A : Type} [Zero A] {f : A → A} (h : ∀ x, f x = 0) :
    Nat.card (Set.range f) = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨0, 0, h 0⟩, ?_⟩
  rintro ⟨_, x, rfl⟩
  exact Subtype.ext (h x)

theorem card_range_surjective {A : Type} {f : A → A} (h : Function.Surjective f) :
    Nat.card (Set.range f) = Nat.card A := by
  rw [Set.range_eq_univ.mpr h, Nat.card_univ]

/-- The image of an independent action on repeated coordinates is a product
of the local images, with the prescribed multiplicity at each index. -/
theorem card_range_pi {α : Type} [Fintype α] (copies : α → ℕ)
    (A : α → Type) (f : ∀ i, A i → A i) :
    Nat.card (Set.range (fun (x : ∀ i, Fin (copies i) → A i) i j => f i (x i j))) =
      ∏ i, Nat.card (Set.range (f i)) ^ copies i := by
  let F := fun (x : ∀ i, Fin (copies i) → A i) i j => f i (x i j)
  let e : Set.range F ≃ (∀ i, Fin (copies i) → Set.range (f i)) :=
    { toFun := fun y i j => ⟨y.val i j, by
        obtain ⟨x, hx⟩ := y.property
        exact ⟨x i j, congrFun (congrFun hx i) j⟩⟩
      invFun := fun y => ⟨fun i j => (y i j).val,
        fun i j => Classical.choose (y i j).property,
        funext fun i => funext fun j => Classical.choose_spec (y i j).property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => funext fun _ => funext fun _ => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.card_fun, Nat.card_fin]

/-! ## A two-channel Walsh transform -/

def walsh : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]

def swap : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

theorem walsh_sq : walsh * walsh = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [walsh, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- We divide only after multiplying the integral matrices. -/
def switch (d : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (walsh * !![1, 0; 0, phase d] * walsh).map (fun z => z / 2)

/-- Exact integral switch. In particular the final division is exact for odd d. -/
theorem walsh_identity {d : ℕ} (hd : Odd d) :
    walsh * !![1, 0; 0, phase d] * walsh =
      (2 : ℤ) • (if d % 4 = 1 then (1 : Matrix (Fin 2) (Fin 2) ℤ) else swap) := by
  rw [phase_eq hd]
  split <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [walsh, swap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem switch_eq {d : ℕ} (hd : Odd d) :
    switch d = if d % 4 = 1 then 1 else swap := by
  rw [switch, walsh_identity hd]
  ext i j
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.mul_ediv_cancel_left _ (by decide)]

/-- The full two-channel map is an integral isometry. -/
theorem switch_gram {d : ℕ} (hd : Odd d) : switch d * (switch d)ᵀ = 1 := by
  rw [switch_eq hd]
  split
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [swap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- Only the first output of an input in the first channel is retained. -/
def port (d : ℕ) : ℤ := switch d 0 0

theorem port_eq {d : ℕ} (hd : Odd d) : port d = if d % 4 = 1 then 1 else 0 := by
  rw [port, switch_eq hd]
  split <;> simp [swap]

/-! ## Local arithmetic selection -/

/-- Candidate moduli retain no multiple of 2 or 3. -/
def sites (X : ℕ) : Finset ℕ :=
  (Finset.Ioc X (5 * X)).filter (fun d => Nat.Coprime d 6)

theorem sites_spec {X d : ℕ} (h : d ∈ sites X) :
    (X < d ∧ d ≤ 5 * X) ∧ Nat.Coprime d 6 := by
  simpa only [sites, Finset.mem_filter, Finset.mem_Ioc] using h

/-- On the allowed moduli (X!)² is either zero or a unit. Multiplying it
by its modular inverse normalizes the latter case to one. -/
def weight (X d : ℕ) : ZMod d :=
  let a : ZMod d := ↑(X.factorial ^ 2)
  (port d : ZMod d) * (a * a⁻¹)

theorem weight_eq {X d : ℕ} (hd : d ∈ sites X) :
    weight X d = if d ∈ shell X then 1 else 0 := by
  obtain ⟨⟨hl, hu⟩, hc⟩ := sites_spec hd
  have ho : Odd d := Nat.coprime_two_right.mp (hc.of_dvd_right (by decide))
  unfold weight
  dsimp only
  rw [port_eq ho]
  by_cases hp : Nat.Prime d
  · rw [ZMod.coe_mul_inv_eq_one _ (prime_filter_coprime hp hl).symm]
    by_cases hm : d % 4 = 1 <;> simp [shell, hp, hm, hl, hu]
  · have hz : ((X.factorial ^ 2 : ℕ) : ZMod d) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (composite_dvd_filter (by omega) hu hc hp)
    simp [hz, shell, hp]

theorem weight_idem {X d : ℕ} (hd : d ∈ sites X) :
    weight X d * weight X d = weight X d := by
  rw [weight_eq hd]
  split <;> simp

/-! ## Naturality and module-product compatibility at each fixed modulus -/

open scoped TensorProduct
section
variable {d : ℕ} {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
  [Module (ZMod d) M] [Module (ZMod d) N]

/-- Scalar selection commutes with every linear map of the same modulus. -/
theorem weight_natural (X : ℕ) (f : M →ₗ[ZMod d] N) (x : M) :
    f (weight X d • x) = weight X d • f x := f.map_smul _ _

/-- Duplicating the same projector on both module factors has exactly the
effect of a single projector on the output. -/
theorem weight_tensor {X : ℕ} (hd : d ∈ sites X) (x : M) (y : N) :
    (weight X d • x) ⊗ₜ[ZMod d] (weight X d • y) =
      weight X d • (x ⊗ₜ[ZMod d] y) := by
  rw [weight_eq hd]
  split <;> simp

end

/-! ## Image cardinality of the whole finite module -/

def localMap (X d : ℕ) (x : ZMod d) : ZMod d := weight X d * x

theorem local_card {X d : ℕ} (hd : d ∈ sites X) :
    Nat.card (Set.range (localMap X d)) = if d ∈ shell X then d else 1 := by
  have hl := (sites_spec hd).1.1
  haveI : NeZero d := ⟨by omega⟩
  by_cases hp : d ∈ shell X
  · rw [if_pos hp, card_range_surjective (f := localMap X d) (fun x =>
      ⟨x, by simp [localMap, weight_eq hd, hp]⟩), Nat.card_eq_fintype_card, ZMod.card]
  · rw [if_neg hp]
    exact card_range_zero (fun x => by simp [localMap, weight_eq hd, hp])

def copies (n d : ℕ) := steps n * rankSize n / d

abbrev Space (n : ℕ) := ∀ d : ↥(sites (n^2)), Fin (copies n d.val) → ZMod d.val

def project (n : ℕ) (x : Space n) : Space n :=
  fun d j => localMap (n^2) d.val (x d j)

theorem project_idem (n : ℕ) (x : Space n) :
    project n (project n x) = project n x := by
  funext d j
  simp only [project, localMap, ← mul_assoc, weight_idem d.property]

theorem card_project (n : ℕ) :
    Nat.card (Set.range (project n)) = J n := by
  have hs : shell (n^2) ⊆ sites (n^2) := by
    intro p hp
    obtain ⟨⟨hl, hu⟩, hpr, hm⟩ := shell_spec hp
    have := hpr.two_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hl, hu⟩, prime_six hpr (by omega)⟩
  unfold project
  rw [card_range_pi (α := ↥(sites (n^2))) (fun d => copies n d.val)
    (fun d => ZMod d.val) (fun d => localMap (n^2) d.val),
    Finset.prod_coe_sort (sites (n^2)) (fun d => Nat.card (Set.range (localMap (n^2) d)) ^ copies n d)]
  have hfilter : (sites (n^2)).filter (fun d => d ∈ shell (n^2)) = shell (n^2) :=
    by rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs]
  unfold J
  conv_rhs => rw [← hfilter, Finset.prod_filter]
  refine Finset.prod_congr rfl fun d hd => ?_
  rw [local_card hd]
  unfold copies
  split <;> simp

theorem card_eq_factorial_part (n : ℕ) :
    Nat.card (Set.range (project n)) =
      ∏ p ∈ shell (n ^ 2),
        p ^ (Nat.factorial (steps n * rankSize n)).factorization p :=
  (card_project n).trans (J_eq_factorial_part n)

/-! ## Scalar extension of the integral Gaussian representation to a splitting ring

For a commutative ring `R` containing a chosen root `u` of `u² = -1` the two
maps out of `R ⊗_ℤ ℤ[i]` evaluate `i` at `u` and `-u`. In the basis `(1, i)`, the
matrix below computes both evaluations. Its inverse needs a factor `1/2`.
-/

section
variable {R : Type*} [CommRing R]

def splitMap (u : R) : Matrix (Fin 2) (Fin 2) R := !![1, u; 1, -u]

def mergeMap (u : R) : Matrix (Fin 2) (Fin 2) R := !![1, 1; -u, u]

theorem splitMap_walsh (u : R) :
    splitMap u = (Int.castRingHom R).mapMatrix walsh * !![1, 0; 0, u] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitMap, walsh, Matrix.mul_apply, Fin.sum_univ_two]

theorem split_merge {u : R} (hu : u^2 = -1) :
    splitMap u * mergeMap u = (2 : R) • (1 : Matrix (Fin 2) (Fin 2) R) ∧
    mergeMap u * splitMap u = (2 : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [sq] at hu
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, splitMap, mergeMap, Matrix.mul_apply, Fin.sum_univ_two,
      hu, one_add_one_eq_two]

/-- The two channels are multiplication by a + bu and its conjugate.
The identity is integral, even before 2 is inverted. -/
theorem split_intertwines {u : R} (hu : u^2 = -1) (a b : R) :
    splitMap u * !![a, -b; b, a] =
      !![a + b*u, 0; 0, a - b*u] * splitMap u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitMap, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [hu]

theorem split_block {u : R} (hu : u^2 = -1) (j : ℕ) :
    splitMap u * (Int.castRingHom R).mapMatrix (block j) =
      !![(j : R) + u, 0; 0, (j : R) - u] * splitMap u := by
  have h : (Int.castRingHom R).mapMatrix (block j) =
      !![(j : R), -1; 1, (j : R)] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [block]
  rw [h]
  simpa using split_intertwines hu (j : R) 1

end

/-! ## Applying Hadamard to a presentation of the selected module -/

/-- Columns of A are the integral relations. -/
abbrev Cok {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :=
  (Fin r → ℤ) ⧸ LinearMap.range (Matrix.toLin' A)

theorem card_cok {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (hA : A.det ≠ 0) :
    Nat.card (Cok A) = A.det.natAbs := by
  have hi : Function.Injective (Matrix.toLin' A) := by
    intro x y h
    change A.mulVec x = A.mulVec y at h
    have hh := congrArg A.adjugate.mulVec h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at hh
    exact smul_right_injective _ hA hh
  rw [← LinearMap.det_toLin' A]
  exact (Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective (Matrix.toLin' A) hi)).symm

/-- It suffices that the homomorphism from the finite presentation cover
the selected image. The homomorphism may have additional values. -/
theorem J_le_det {n r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (hA : A.det ≠ 0)
    (f : Cok A →+ Space n) (hf : Set.range (project n) ⊆ Set.range f) :
    J n ≤ A.det.natAbs := by
  haveI : Finite (Cok A) := Nat.finite_of_card_ne_zero
    ((card_cok A hA).symm ▸ Int.natAbs_ne_zero.mpr hA)
  haveI : Finite (Set.range f) := (Set.finite_range f).to_subtype
  rw [← card_project, ← card_cok A hA]
  exact (Nat.card_le_card_of_injective _ (Set.inclusion_injective hf)).trans
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)

/-- The product of squared column lengths can be bounded without requiring
a uniform bound on every column. -/
theorem J_sq_le_column_product {n r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (hA : A.det ≠ 0)
    (f : Cok A →+ Space n) (hf : Set.range (project n) ⊆ Set.range f) :
    (J n : ℝ) ^ 2 ≤ ∏ j : Fin r, ∑ i : Fin r, (A i j : ℝ) ^ 2 := by
  have hd : (J n : ℝ) ≤ (A.det.natAbs : ℝ) := by exact_mod_cast J_le_det A hA f hf
  apply le_trans (pow_le_pow_left₀ (by positivity) hd 2)
  have h := complex_hadamard_det_sq_le_prod_row_l2 ((Int.castRingHom ℂ).mapMatrix Aᵀ)
  rw [← RingHom.map_det, Matrix.det_transpose] at h
  simpa [Nat.cast_natAbs, Int.cast_abs, Complex.norm_intCast, sq_abs] using h

/-- This is a sufficient global height condition, with the presentation
dimension left free. Its existence is an open hypothesis. -/
def PresentationBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ n : ℕ, N ≤ n → ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (f : Cok A →+ Space n),
      A.det ≠ 0 ∧ Set.range (project n) ⊆ Set.range f ∧
      (∏ j : Fin r, ∑ i : Fin r, (A i j : ℝ) ^ 2) ≤
        Real.exp ((steps n : ℝ) * (rankSize n : ℝ) * Real.log 5 +
          2 * C * (rankSize n : ℝ) * (n : ℝ) ^ δ)

theorem presentationBound_implies_factorialBound (H : PresentationBound) : FactorialBound := by
  intro δ hδ
  obtain ⟨C, N, hC, h⟩ := H δ hδ
  refine ⟨C, N, hC, ?_⟩
  intro n hn
  obtain ⟨r, A, f, hA, hf, hcols⟩ := h n hn
  have hj : 0 < (J n : ℝ) := Nat.cast_pos.mpr (J_pos n)
  have hl := Real.log_le_log (pow_pos hj 2) ((J_sq_le_column_product A hA f hf).trans hcols)
  rw [Real.log_pow, Real.log_exp, Nat.cast_ofNat] at hl
  linarith only [hl]

theorem presentationBound_implies_RH_and_betaGRH (H : PresentationBound) :
    RiemannHypothesis ∧ IntrinsicBetaCompletedRH :=
  factorialBound_implies_RH_and_betaGRH (presentationBound_implies_factorialBound H)

end F1.ThetaLinkModel.FixedFive.Hadamard
