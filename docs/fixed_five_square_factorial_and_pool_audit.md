# Fixed Base-Five Square-Scale & Shell-Factorial Reduction and Gaussian Pool Audit

Companion technical reference for:
- Lean 4.27 formalization (base-5 square-scale & shell factorial): `ShtukaMultiplicity/FixedFiveSquareFactorial_candidate.lean` (`namespace F1.ThetaLinkModel.FixedFive`)
- Lean 4.27 formalization (two-channel Walsh–Hadamard Frobenius projector & cokernel presentation): `ShtukaMultiplicity/FixedFiveHadamardProjector_candidate.lean` (`namespace F1.ThetaLinkModel.FixedFive.Hadamard`)
- Lean 4.27 formalization (balanced CRT reblocking, universal Gaussian step schedule, & zero-deficit `TightPoolBound`): `ShtukaMultiplicity/FixedFiveBalancedPool_candidate.lean` (`namespace F1.ThetaLinkModel.FixedFive.Reblock`)
- Lean 4.27 formalization (signed multiscale averages, prime-free `2 × 2` determinant-layer integer test, & scalar Cauchy obstruction): `ShtukaMultiplicity/FixedFiveMultiscale_candidate.lean` (`namespace F1.ThetaLinkModel.FixedFive.Multi`)
- Lean 4.27 formalization (centered determinant layers, log-free `O(√t)` `splitLCM` & `δ ≥ 0` transfer, and Smith totient GCD diagonalization): `ShtukaMultiplicity/FixedFiveCenteredLayers_candidate.lean` (`namespace F1.ThetaLinkModel.FixedFive.Multi`)
- Lean 4.27 formalization (exact odd GCD Gram minimization, `N³ / log N` unconditional main-term saving, `N³ / 972` absolute-value obstruction, cube-root semiprime annihilation, & `SignedGramBound ↔ QuadraticUpper centeredLayers`): `ShtukaMultiplicity/FixedFiveGCDGram_candidate.lean` (`namespace F1.ThetaLinkModel.FixedFive.Multi`)
- Lean 4.27 formalization (logarithmically graded Dirichlet convolution / polynomial-multiplication tensor factorization, divisor-complementation trace `(2 / τ(m)) Tr(L_m) = log m`, & `s = 9 / 4` asymptotic block-sum comparison): `ShtukaMultiplicity/FixedFiveGradedConvolution_candidate.lean` (`namespace F1.ThetaLinkModel.FixedFive.Multi.Graded`)
- Lean 4.27 formalization (shtuka-ordinal divisor-box trace, disjoint square-cell variance `V_N`, mixed `w^opt × w^bal` column residuals, odd Vaughan `triLift` split, & `triLift`-free prime-free `χ_4` divisor-form reduction to `IntrinsicBetaCompletedRH`): `ShtukaMultiplicity/FixedFiveOverlapInnovations_candidate.lean` (`namespace F1.ThetaLinkModel.FixedFive.Multi.Innovations`)
- Lean 4.27 formalization (step-`4` progression trapezoid `progression_error`, `137,702 D` `coeff_cost`, `2,891,742 j` `linear_remainder`, prime-free odd-square sieve `block_lower`, discrete Hardy `L²` inequality, & `variance_psi_iff` / `variance_form_iff`): `ShtukaMultiplicity/FixedFiveInnovations_candidate.lean` (`namespace F1.ThetaLinkModel.FixedFive.Innovations`)
- Lean 4.27 formalization (nested divisor-log multiplicity, two-scale Schur-complement elimination `J(j², ⌊√j⌋, j)` on the ordinary odd Möbius core `d ≤ ⌊√j⌋`, top-quarter single-cofactor collapse, `512 j` corner trimming `J_trim`, & `trimmed_meanSq_implies_RH_and_betaGRH`): `ShtukaMultiplicity/FixedFiveTensor_candidate.lean` (`namespace F1.ThetaLinkModel.FixedFive.Innovations.Tensor`)
- Exact integer & rational-interval checkers: `scripts/check_codim_pool.py`, `scripts/check_fixed_five_reblocking.py`, `scripts/check_fixed_five_multiscale.py`, `scripts/check_fixed_five_gcd_gram.py`, `scripts/check_fixed_five_overlap_innovations.py`, and `scripts/check_fixed_five_tensor.py`
- Mathematical notes PDF: `docs/GaussianPoolNotes.pdf` (*Gaussian Integer Pools: Fractional codimension and dispersion*)

---

## 1. Permanent Base-Five (`q = 5`) Square-Scale (`X = n²`) Specialization

Because `offLineZero_forces_positive_splitPrime_qShell_excess` in `FrobeniusShellArakelov_candidate.lean` holds for **every fixed integer `q ≥ 2`**, the GRH endgame specializes permanently to a single base:

$$\alpha_5 = 2 + i, \qquad q = 5, \qquad X = n^2, \qquad k = \mathrm{steps}(n) = 5^{\lfloor \log_5 n \rfloor}.$$

- Rounding any integer scale `N` down to `n²` where `n = ⌊√N⌋` incurs a shell Dwork-weight tail loss of at most
  $$\mathrm{mass}(N) - \mathrm{mass}(n^2) \le \frac{2 \log(5 N)}{n}$$
  (`mass_le_square`), which is negligible against the power-sized excess forced by any off-line zero of `ζ_{ℚ(i)}(s) = ζ(s) β(s)`.
- Consequently (`all_scales_upper`, `squareBound_implies_RH_and_betaGRH`), it suffices to establish the subpower bound (`SquareBound`):
  $$\forall \delta > 0,\ \exists C_\delta \ge 0,\ n_0 \in \mathbb{N},\ \forall n \ge n_0,\quad k \cdot \left(\sum_{\substack{n^2 < p \le 5 n^2 \\ p \equiv 1 \pmod 4}} \frac{p - 1}{p^2} \log p - \frac{\log 5}{2}\right) \le C_\delta\, n^\delta.$$

---

## 2. Exact Shell-Supported Factorial Formulation (`J_n ∣ (k r)!`)

Setting `r = rankSize(n) = n³` and defining the split-shell factorial factor
$$J_n = \prod_{\substack{n^2 < p \le 5 n^2 \\ p \equiv 1 \pmod 4}} p^{\lfloor k r / p \rfloor},$$
every shell prime satisfies `p² > n⁴ ≥ k r`, so Legendre's valuation sum for `(k r)!` truncates after its very first quotient (`shell_factorial_exponent`, `J_factorization`, `J_dvd_factorial`):
$$v_p((k r)!) = \left\lfloor \frac{k r}{p} \right\rfloor \quad \text{for all } p \in \mathrm{shell}(n^2), \qquad J_n \mid (k r)!.$$

Moreover (`log_J_error`),
$$\left| \frac{\log J_n}{r} - k \cdot \mathrm{mass}(n^2) \right| \le \frac{4 \log(5 n^2)}{n}.$$

This yields the formal three-way equivalence (`squareBound_iff_factorialBound`, `poolBound_iff_squareBound`, `poolBound_iff_factorialBound`):
$$\texttt{PoolBound} \iff \texttt{SquareBound} \iff \texttt{FactorialBound},$$
where `FactorialBound` is the purely arithmetic inequality
$$\log J_n \le \frac{k r}{2} \log 5 + C_\delta\, r\, n^\delta \qquad (\forall \delta > 0,\ n \ge n_0),$$
and each of the three bounds implies `RiemannHypothesis ∧ IntrinsicBetaCompletedRH`.

---

## 3. Signed-Budget Exact Minimum Loss vs. Nonnegative-Error Expand-Then-Compress Pools

### 3.1 Exact Signed-Budget Minimum (`pool_iff`, `GaussianPoolNotes.pdf` p. 1)
In `CMPaleyZygmundCodimPoolChainWitness`, the two error fields `slopeDeficit` (`Δ_slope`) and `spectralExcess` (`Δ_spec`) are unrestricted signed real numbers. For any witness on `(W, u)` with `k = q^u`,
$$r(D + R) \le \log |d_{\text{minor}}| \le r(h + C) \implies \mathcal{L} = h + \Delta_{\text{slope}} + \Delta_{\text{spec}} \ge T - B + \underbrace{(h + C - D - R)}_{\ge 0},$$
where `T = k M(S)` and `B = (k / 2) log q`. Conversely, `identityWitness` (`1 × 1` identity matrices, `H_seed = 1`, `Λ_t = 1`, `Δ_slope = T`, `Δ_spec = -B`) attains `L = T - B` directly (`pool_iff`). Thus:
- Under signed error fields, `PoolBound` is *literally equivalent* to `SquareBound` and `FactorialBound`.
- For a matrix pool construction to do genuine non-trivial arithmetic work (rather than trading `+T` against `-B`), one should either bound `FactorialBound` directly or construct **nonnegative-error** (`Δ_slope ≥ 0`, `Δ_spec ≥ 0`, `h + C - D - R` small) expand-then-compress chains.

### 3.2 Expand-Then-Compress Nonnegative-Error Witnesses (`GaussianPoolNotes.pdf` pp. 2–3, `check_codim_pool.py`)
1. **Two-step simultaneous `{13, 17}` witness (`q = X = 5, k = 2, widths 20 → 60 → 20`)**:
   Using `V^* V = W_1 W_1^* = 5 I_2` with `F = W_1 V = (2 - i) I_2 + (1 + 3 i) P` (swap eigenvalues `3 + 2i` and `1 - 4i = -i(4 + i)` of norms `13` and `17`), `diag(V, V̄)^⊕5` followed by `diag(W_1, W̄_1)^⊕5` achieves simultaneous rank drops `20 → 15` at all four Gaussian split factors above `13` and `17`, base rank `20` at `5`, strict dispersion slack `300² - 19 · 4580 = 2980 > 0`, and **zero errors** (`Δ_slope = 0`, `Δ_spec = 0`).
2. **Five-step calibrated shell witness (`q = 5, X = 226, u = 1, k = 5, ε = 1/8, widths 228 → 1140 → 1140 → 1140 → 1140 → 228`)**:
   `five_step_swap` expands `ℂ² → ℂ¹⁰` (`V^* V = 5 I_2`), applies three norm-`5` diagonal steps in `a = 2 - i, b = 2 + i`, and compresses `ℂ¹⁰ → ℂ²` via `[I, I, I, P, P]` (`W W^* = 5 I_2`), producing `(14 - 27i) I + (12 + 6i) P` with swap eigenvalues of norms `1093` and `1117` in `(226, 1130]`, strict dispersion slack `270,940,836 > 0`, and **nonnegative errors** (`Δ_slope = 0.551`, `Δ_spec = 0`).

### 3.3 Fixed-Dimensional Polynomial-Grid Obstruction (`GaussianPoolNotes.pdf` p. 4)
Any integral polynomial evaluation factorization `A = U E V` over `ℤ[i]` with points `z_j ∈ ℤ[i]^d` and polynomials `f_l ∈ ℤ[i][x_1, …, x_d]` forces every `r`-minor of `A` to be divisible by `(1 + i)^{F_d(r)}` where
$$F_d(r) = \sum_{s \ge 1} \left(r - 2^d \binom{s + d - 1}{d}\right)_+ = \Omega_d\!\left(r^{1 + 1/d}\right)$$
for fixed `d`, incurring extra archimedean loss `≥ \frac{\log 2}{2 r} F_d(r) = \Omega_d(r^{1/d})` outside `S ∪ {q}` (super-polylogarithmic whenever `r ≥ X^δ`). Viable matrix designs must therefore avoid fixed-dimensional integral polynomial evaluation grids (e.g., via growing dimension, non-polynomial incidence/carry structure, or rational/factorial determinant ratios).

---

## 4. Calibrated Large-Scale Base-Five Benchmark (`X = 1,000,000`)

Independently computed full split-prime shell `(X, 5X]` with integer sieving and rigorous rational logarithm enclosures:

| Parameter | Value |
|---|---:|
| Base prime `q` | `5` (`α_5 = 2 + i`) |
| Lower scale `X = n²` | `1,000,000` (`n = 1,000`) |
| Exponent `u = ⌊log_5 n⌋` | `4` |
| Step count `k = 5^u` | `625` (satisfies `ε = 1/32` and `X ≥ q^8 = 390,625`) |
| Split primes `p ≡ 1 (mod 4)` in `(10^6, 5·10^6]` | `135,018` |
| Dwork weighted sum `mass(10^6)` | `0.804947144986` |
| Half-log baseline `(1/2) log 5` | `0.804718956217` |
| Positive shell excess `excess(1000)` | `0.000228188769` |
| Exact minimum possible net loss `k · excess(1000)` | `0.142617980450` |

---

## 5. Functorial Two-Channel Walsh–Hadamard Frobenius Projector & Cokernel Presentation (`FixedFiveHadamardProjector_candidate.lean`)

1. **Hidden Two-Channel Hadamard Conjugacy (`block_hadamard_eq`, `split_merge`, `split_intertwines`, `split_block`)**:
   - The `2 × 2` Gaussian integer block `B_j = j I_2 + R` (`R² = -I_2`) satisfies `B_j B_jᵀ = (j² + 1) I_2`, attaining Hadamard equality `(det B_j)² = (j² + 1)²` individually.
   - Over any commutative ring `R` with `u² = -1`, `S(u) = H · diag(1, u)` (`H = !![1, 1; 1, -1]`) satisfies `S(u) · mergeMap(u) = 2 I_2` and intertwines `B_j` into conjugate diagonal channels:
     $$S(u)\, B_j = \begin{pmatrix} j + u & 0 \\ 0 & j - u \end{pmatrix} S(u).$$
2. **Frobenius as an Orthogonal Walsh–Hadamard Switch (`walsh_identity`, `switch_eq`, `switch_gram`, `port_eq`)**:
   - For odd `d`, `R^{d - 1} = χ_4(d) I_2` (`χ_4(d) = (-1)^{(d - 1)/2}`). The exact integral `2 × 2` gate
     $$U_d = \frac{1}{2}\, H \begin{pmatrix} 1 & 0 \\ 0 & \chi_4(d) \end{pmatrix} H = \begin{cases} I_2, & d \equiv 1 \pmod 4, \\ \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, & d \equiv 3 \pmod 4 \end{cases}$$
     is an integral isometry (`U_d U_dᵀ = I_2`) whose `(0, 0)` port `port(d) ∈ {0, 1}` selects `d ≡ 1 (mod 4)`.
3. **Prime-Blind `(X!)²` Shell Idempotent with Exact Cardinality `|im P| = J(n)` (`composite_dvd_filter`, `prime_filter_coprime`, `weight_eq`, `weight_natural`, `weight_tensor`, `project_idem`, `card_project`)**:
   - On `sites(X) = {X < d ≤ 5 X : gcd(d, 6) = 1}`, every composite `d = a b` has `a, b ≥ 5` and hence `a, b ≤ X`, so `d ∣ (X!)²`, whereas every prime `p > X` satisfies `gcd(p, (X!)²) = 1`.
   - With `X = n²` and `m = k n³`, normalizing `(X!)²` modulo `d` alongside `port(d)` yields a prime-blind idempotent projector `P = project(n)` on
     $$V_n = \bigoplus_{\substack{X < d \le 5 X \\ \gcd(d, 6) = 1}} (\mathbb{Z}/d\mathbb{Z})^{\lfloor m / d \rfloor}$$
     satisfying `P² = P`, **`|im P| = J(n)`**, naturality `f(w • x) = w • f(x)` for every `ZMod d`-linear map `f`, and monoidal compatibility `(w • x) ⊗ₜ (w • y) = w • (x ⊗ₜ y)`.
4. **Cokernel Integral Presentation Hadamard Reducer (`card_cok`, `J_le_det`, `J_sq_le_column_product`, `PresentationBound`, `presentationBound_implies_factorialBound`, `presentationBound_implies_RH_and_betaGRH`)**:
   - Any nonsingular integer relation matrix `A ∈ M_r(ℤ)` (`det A ≠ 0`) whose cokernel `ℤ^r / A ℤ^r` covers `im P` (`im P ⊆ im f`) satisfies
     $$J(n)^2 \le |\det A|^2 \le \prod_{j = 1}^r \|A e_j\|_2^2.$$
   - Bounding the column-norm product by `5^{k n³} exp(2 C_δ n^{3 + δ})` (`PresentationBound`) implies `FactorialBound` and therefore `RiemannHypothesis ∧ IntrinsicBetaCompletedRH`.

---

## 6. Balanced Zero-Deficit Gaussian Pool & Determinant Tightness (`scripts/check_fixed_five_reblocking.py`)

For every canonical positive-excess square window (`n ≥ 5`, `X = n²`, `r = n³`, `k = 5^⌊log_5 n⌋`, `u = ⌊log_5 n⌋`, `T = (k - 1)/2 - u`):

1. **Balanced Prime-Blind CRT Packing (`pack`)**:
   Assign `⌊k r / d⌋ + 1` copies of each accepted modulus `d ∈ (X, 5 X]` (`gcd(d, 6) = 1`, `d ≡ 1 mod 4`, `gcd((X!)², d) = 1`) greedily to the lightest of `r = n³` coordinates, bounding multiplicative spread by `max_i D_i ≤ 5 n² min_i D_i`.
2. **Flat Lifting (`lift`)**:
   Set `B = max_i D_i` and `E_i = (⌊8 r B / D_i⌋ + 1) D_i ∈ (8 r B, (8 r + 1) B]`. Preserves `D_i ∣ E_i` (yielding **`slopeDeficit = 0`** across the entire shell) while flattening all `r` row energies so `(Tr Q)² - (r - 1) Tr(Q²) > 0` holds unconditionally.
3. **Universal Base-Five Gaussian Chain (`lane_powers`)**:
   Encode the base-`5` digits `(a_{i, 0}, …, a_{i, T})` (`a_{i, T} = ⌊E_i / 5^T⌋`) into the seed matrix `M_pool`, and apply a prime-independent `k`-step chain alternating `(2 + i)` and `(2 - i)` (`(2 + i)(2 - i) = 5`), floor locks, a `(T + 1)`-summation fold, and `2 u` identity steps:
   $$5^{2 T} (T + 1) \le 5^k \implies \texttt{spectralExcess} = 0\quad (\text{zero base-5 rebate required}).$$
4. **Sharp Seed Lower & Upper Bounds (`TightPoolBound ↔ PresentationBound ↔ FactorialBound`)**:
   - Constructed zero-deficit loss: `netLoss = log H_seed = k · excess(n) + 12 log n + log 1000`.
   - Universal zero-deficit lower bound: every witness with `slopeDeficit = 0` and `spectralExcess = 0` satisfies `H_seed ≥ exp(k · excess(n))`.
   - Certified benchmarks (`python3 scripts/check_fixed_five_reblocking.py 15 108`):
     - `n = 15` (`X = 225, k = 5, r = 3,375, width = 6,750, 70 split primes`): `target = 4.023629`, `credit = 4.486121`, `log H_seed = 15.612593 ≤ 39.404392`, both deficits `0`.
     - `n = 108` (`X = 11,664, k = 25, r = 1,259,712, width = 13,856,832, 2,254 split primes`): `target = 20.136783`, `credit = 20.943450`, `log H_seed = 21.133147 ≤ 63.112140`, both deficits `0`.

---

## 7. Signed Multiscale Shell Averages, Prime-Free Determinant Layers `D(N)`, & Scalar Cauchy Obstruction (`FixedFiveMultiscale_candidate.lean`, `scripts/check_fixed_five_multiscale.py`)

1. **Signed Multiscale Prefix & Square-Prefix Sufficiency (`SignedBound`, `SparseSignedBound`, `offLineZero_forces_signed_prefix`, `prefix_chord`, `signedBound_implies_RH_and_betaGRH`)**:
   - Let `E(n) = FixedFive.excess n` and `S(N) = ∑_{n=1}^N (2 n + 1) E(n)`. Normalized integration `A(x) = (1 / x) ∫_1^x H(t) dt` multiplies the Mellin transform by `1 / (w + 1)` (`smooth_mellin`), preserving off-line zero detection via one-sided Landau continuation (`smooth_incompatible`).
   - Cancellation across shells is permitted (`SignedBound`: `S(N) ≤ C_δ N^{1 + δ} ⟹ RH ∧ GRH_β`), and by `prefix_chord` (`sparseSignedBound_iff_signedBound`) it suffices to test perfect-square prefix lengths `N = m²`.
2. **Prime-Free `2 × 2` Block-Determinant / Interval-LCM Layer Product `D(N)` (`splitLCM`, `detLayers`, `detLayers_dvd_factorial`, `square_layer_test_implies_RH_and_betaGRH`)**:
   - Define `G(t) = gcd(lcm(1, …, t), ∏_{j=0}^{t-1} (j² + 1))` (requiring zero prime enumeration; `j² + 1 = det !![j, -1; 1, j]`). By Hensel lifting of `x² ≡ -1 (mod p^k)` for `p ≡ 1 (mod 4)`,
     $$G(t) = 2^{\lfloor \log_2 t \rfloor} \prod_{\substack{p^k \le t \\ p \equiv 1 \pmod 4}} p, \qquad \log G(t) = \lfloor \log_2 t \rfloor \log 2 + \psi(t; 4, 1).$$
   - Set `t_j = ⌊5 N (N + 1)² / j⌋` and `D(N) = ∏_{j = N + 1}^{5 N} G(t_j)`. Unconditionally, `D(N) ∣ (4 N (N + 1)²) !` (`detLayers_dvd_factorial`), and `SignedBound` is equivalent (`sparseDeterminantBound_iff_signedBound`) to the purely integer square-prefix test:
     $$\forall d \ge 1,\ \exists A,\ \forall N = m^2 \ge A,\ \forall b \text{ with } b^d \ge N:\quad D(N)^2 \le 5^{\,5 N ((N + 1)^2 - 1) + b N^2}.$$
   - **Why `b = 0` holds across all 26 tested scales up to `N = 100` (`scripts/check_fixed_five_multiscale.py`)**:
     Because `G(t)` includes all split prime powers `p^k ≤ t` (`p ≡ 1 mod 4`) while excluding all even powers `q^{2 m} ≤ t` of inert primes `q ≡ 3 (mod 4)` (which contribute `(1/2)√t` to `(1/2)(ψ(t) + ψ(t, χ_4))`), `log G(t) - t/2` carries a deterministic negative bias `-(1/2)√t`. Summing over `j ∈ (N, 5 N]` yields `-(5 - √5) N² ≈ -2.7639 N²`, while hyperbolic smoothing damps each critical-line zero `ρ = 1/2 + i γ` by `1 / (ρ(ρ - 1)) ≍ 1 / γ²` (total amplitude `< 0.7 N²` under `RH ∧ GRH_β`), so under `RH ∧ GRH_β` the `b = 0` inequality holds permanently for all `N ≥ 1`.
3. **Row-Cleared Scalar Cauchy Kernel Obstruction (`clearedCauchy_mixing_rank_le`, `scalar_seed_cost`, `clearedCauchy_seed_cost`)**:
   - Over `𝔽_p = ℤ[i] / (π_p)`, any row-cleared scalar Cauchy kernel surrounded by arbitrary Gaussian mixing `B * clearedCauchy x y * D` depends on at most `p` distinct row residues in `𝔽_p` and therefore has `𝔽_p`-rank `≤ p`. On positive canonical windows with `r = n³` and `n ≥ 10` (`r ≥ 10 n² ≥ 2 p`), this forces excessive rank drop `≥ r / 2` across *every* shell prime and hence
     $$\log H_{\text{seed}} + \Delta_{\text{spec}} \ge \left(\frac{n^2}{2} - k\right) \frac{\log 5}{2},$$
     ruling out polynomial seed height + zero spectral excess for 1-variable scalar Cauchy kernels while leaving multivariable (`d ≥ 2`, `p^d > r`) evaluation kernels open.

---

## 8. Exact Odd GCD Gram Minimization, Cube-Root Semiprime Annihilation, and Mixed Bilinear Analysis (`FixedFiveCenteredLayers_candidate.lean`, `FixedFiveGCDGram_candidate.lean`, `check_fixed_five_gcd_gram.py`)

1. **Refined Deterministic Trapezoid Bias (`layerBias_improved`)**:
   - Retains the fourth-order reciprocal Euler–Maclaurin remainder `bias_trapezoid_lower` (`2 / (25 N²) - 13 / (625 N⁴)`) and `log 5 ≤ 1006 / 625` to sharpen the deterministic layer bias from `N² - (9/4) N` to
     $$B_N \ge N^2 - \frac{278}{125} N + \frac{2}{5} = N^2 - 2.224 N + 0.4 \qquad (\forall N \ge 1),$$
     matching the exact linear coefficient $\frac{5}{2}\log 5 - \frac{9}{5} = 2.223594781\dots$ before floor loss.

2. **Exact Odd-Support GCD Gram Minimization & Unconditional Main-Term Saving (`gcdEnergy_odd_gap`, `gcdEnergy_oddOptimal`, `centeredLayers_le_gramTail`, `entrywiseCost_not_quadratic`)**:
   - Via Smith's Euler-totient GCD factorization (`gcd_gram_eq`) and finite transposed Möbius inversion (`mobiusBack`, `oddOptimal`), for all odd-supported weights $w$ with $w_1 = 1$:
     $$\min_{\substack{w_1 = 1 \\ 2 \mid d \Rightarrow w_d = 0}} \sum_{1 \le d, e \le z} \gcd(d, e)\, w_d\, w_e = \frac{1}{H_z}, \qquad H_z = \sum_{\substack{1 \le f \le z \\ f\text{ odd}}} \frac{\mu(f)^2}{\varphi(f)},$$
     with $|d \cdot \mathrm{oddOptimal}(z, d)| \le 1$ (`oddOptimal_scaled_le`).
   - Short divisor pairs $d e \le \mathrm{productCut}(t) = \lfloor \sqrt{t} / (1 + \log t)^2 \rfloor$ cost at most $\sqrt{t}$ without cancellation (`small_pairs_abs`), yielding the unconditional main-term saving (`centeredLayers_le_gramTail`):
     $$C(N) \le \mathcal{R}(N) - \frac{N^3}{1 + 20 \log(5 (N + 1)^2)} + 320 N^2.$$
   - Conversely, replacing signed remainder counts by entrywise absolute values costs at least $N^3 / 972$ (`entrywiseCost_cubic`, `entrywiseCost_not_quadratic`).

3. **Exact Cube-Root Semiprime Annihilation & `SignedGramBound ↔ QuadraticUpper centeredLayers` (`siftLog_pairs`, `correctedGram_identity`, `balancedPair_response`, `signedGramBound_iff`)**:
   - Sifting $(t/2, t]$ through $y = \mathrm{cubeLevel}(t) = \lfloor t^{1/3} \rfloor$ leaves only primes, distinct semiprimes $p q$, and prime squares $p^2$ (`roughPairs_prime`, `siftLog_pairs`), with the diagonal square contribution bounded by $2 \sqrt{t} \log 4$ (`pair_diagonal_le`).
   - The balanced weights $w_1 = 1$, $w_d = -\frac{1}{2 d}$ ($d > 1$, `balancedPairWeight`) evaluate on $(t/2, t]$ to **$1$ on primes $p$, $0$ on every distinct semiprime $p q$, and $1/2$ on prime squares $p^2$** (`balancedPair_response`), bounding the remaining prime-square mass by $\frac{1}{2} \sqrt{t} \log 4$ (`balancedBand_layers`).
   - Verified numerically to 5 decimal places at $t = 524{,}288$ ($y = 80$, $\mathrm{productCut} = 3$, $6{,}193$ distinct semiprimes, $31$ prime squares, normalized by $\sqrt{t}$) in `scripts/check_fixed_five_gcd_gram.py`:
     `netGram(0) = +8.46731`, `netGram(cubeLevel) = +0.96248`, `correctedGram = -0.00869`, `bandTheta - bandWidth/2 = -0.11018`.
   - `signedGramBound_iff` establishes `SignedGramBound ↔ QuadraticUpper centeredLayers`, and `signedGramBound_implies_RH_and_betaGRH` closes the conditional bridge to `RiemannHypothesis ∧ IntrinsicBetaCompletedRH`.

4. **Mixed Möbius–Annihilator Bilinear Form & Disjoint-Block Parity Analysis (`check_fixed_five_gcd_gram.py`)**:
   - **Reproducing-Kernel Mixed Density Identity**: Because $Y^{\text{opt}}_f = \frac{\mu(f)}{\varphi(f) H_z}$ for odd $f \le z$, `oddOptimal(z)` is the reproducing kernel of evaluation at $d = 1$ in the odd GCD inner product: for **every** odd-supported weight $w$ with $w_1 = 1$ (including $w^{\text{bal,odd}}$),
     $$\mathcal{B}_z(w^{\text{opt}}, w) := \sum_{1 \le d, e \le z} \gcd(d, e)\, w^{\text{opt}}_d\, w_e = \frac{1}{H_z} \sum_{f=1}^z \mu(f) Y_f = \frac{w_1}{H_z} = \frac{1}{H_z}.$$
   - **Why Raw Unsifted $S_{\text{opt}}(n) S_{\text{bal,odd}}(n)$ Needs Smooth-Factor Sign Control**: While $S_{\text{opt}}(n) S_{\text{bal,odd}}(n)$ equals $1$ on primes and $0$ on all $y$-rough distinct semiprimes in $(t/2, t]$, it takes negative values on $y$-smooth-divisible composites ($\gcd(n, y!) > 1$: `-17.13691 √t` across `22,617` negative smooth terms at $t = 524{,}288$), preventing a free drop of smooth-divisible composites without bounding their signed sum.
    - **Disjoint-Block $\frac{\log\log z}{2\log z}$ Parity Barrier for Pure Squares**: For any odd-supported weight $w$ enforcing exact semiprime annihilation $p w_p = -1/2$ on primes $p \in (z^{2/3}, z]$, the multiple sets $\mathcal{M}_p = \{m p \le z : m\text{ odd}\}$ ($m < z^{1/3}$) are pairwise disjoint, so Cauchy–Schwarz in Smith's totient basis forces $Q_z(w) \ge \sum_{z^{2/3} < p \le z} \frac{p - 1}{4 p^2 H_{\lfloor z/p \rfloor}} \sim \frac{\log\log z}{2 \log z} \gg \frac{2}{\log t}$. By tapering $p w^{\text{opt}}_p \approx -\frac{\log(z/p)}{\log z}$, `oddOptimal` avoids the $\log\log z$ blowup while already suppressing every semiprime response in $(z, 2z]$ to $1 + p w^{\text{opt}}_p + q w^{\text{opt}}_q \approx \frac{\log(p q / z)}{\log z} = O(1/\log t)$.

---

## 9. Graded Convolution Factorization, Disjoint Square-Cell Variance, and Decoupled `β(s)` (`χ_4`) Integer Divisor-Form Reduction (`FixedFiveGradedConvolution_candidate.lean`, `FixedFiveOverlapInnovations_candidate.lean`, `check_fixed_five_overlap_innovations.py`)

1. **Graded Dirichlet Convolution & Divisor-Complementation Trace (`pm_factorization`, `gcd_from_convolution`, `gcd_contraction_eq`, `log_derivation`, `normalized_log_trace`, `shtukaMass_eq`, `layer_log_sum_comparison`, `exponent_nine_fourths_gap`)**:
   - On the divisor box of $m$, Dirichlet multiplication $U_m(e_d, e_e) = e_{d e}$ factors under unique factorization as the Kronecker product $\bigotimes_{p^a \parallel m} \mathrm{PM}_{a + 1, a + 1}$ of 1D polynomial-multiplication operators (`pm_factorization`), and contracting against $\gcd(d(m/e), m)/(m/e) = \gcd(d, e)$ recovers `gcdEnergy` and `oddOptimal` (`gcd_contraction_eq`, `oddOptimal_contraction`).
   - Both the logarithmic grading $L_m e_d = (\log d) e_d$ and the shtuka-ordinal grading $S_m e_d = f(d) e_d$ ($f(n) = \sum_{p \mid n} v_p(n) \frac{\log p}{p - 1}$) satisfy exact divisor-complementation trace identities (`normalized_log_trace`, `shtukaMass_eq`):
     $$\frac{2}{\tau(m)} \sum_{d \mid m} \log d = \log m, \qquad \frac{2}{\tau(m)} \sum_{d \mid m} f(d) = f(m).$$
   - For the divisor-sum power surrogate $R_s(m) = \sum_{d \mid m} d^s$ at exponent $s = 9/4$ across $m_j = \mathrm{splitLCM}(t_j)$ ($j \in (N, 5 N]$),
     $$0 \le \frac{4}{9} \sum_{j = N + 1}^{5 N} \log R_{9/4}(m_j) - \frac{1}{2} \sum_{j = N + 1}^{5 N} t_j - C(N) \le \frac{16}{9} N \log 2,$$
     matching quadratic precision up to a linear $\frac{16}{9} N \log 2$ gap (`exponent_nine_fourths_gap`, `quadratic_iff_logBlockSum`).

2. **Disjoint Square-Cell Variance & Mixed Bilinear Column Identities (`sample_update`, `sample_cells`, `sample_pairs`, `cells_imply_RH_and_betaGRH`, `goldenPhi_add_two_div_sqrt_five`, `mixed_residual`, `mixed_column_error`)**:
   - Sampling the split-prime shtuka prefix on disjoint square cells $(n^2, (n + 1)^2]$ with weights $w_n = 2 n + 1$ and $W_n = \sum_{k=1}^n k^2$ yields the exact recursive variance update (`sample_update`, `sample_cells`, `sample_pairs`):
     $$V_N = \sum_{1 \le i < j \le N} \frac{w_i w_j}{W_N} (x_j - x_i)^2 = \sum_{n = 1}^{N - 1} \frac{(n + 1)^2}{W_n W_{n + 1}} P_n^2, \qquad P_n = \sum_{k = 1}^n W_k (x_{k + 1} - x_k),$$
     and $V_N = O(N)$ implies `SignedBound` and hence `RiemannHypothesis ∧ IntrinsicBetaCompletedRH` (`cells_imply_RH_and_betaGRH`).
   - Exact algebraic audit of the golden-ratio identity $\varphi + \frac{2}{\sqrt{5}} = \frac{5 + \sqrt{5}}{10} \sqrt{5}$ vs. $5 - \sqrt{5}$ (`goldenPhi_add_two_div_sqrt_five`), plus the mixed `oddOptimal × balancedPairWeight` column identity (`mixed_residual`, `mixed_column_error`).

3. **Odd Vaughan `triLift` Split vs. `triLift`-Free Decoupled `β(s)` (`χ_4`) Prime-Free Integer Divisor-Form Reduction (`triLift_moments`, `form_independent`, `shifted_split`, `chi4_vaughan_divisor_decomposition`, `chi4LinearTerm_abs_le`, `unconditional_primeFree_chi4DivisorForm_implies_betaGRH`)**:
   - Because $\zeta_{\mathbb{Q}(i)}(s) = \zeta(s)\beta(s)$, $\Psi_1(X) = \frac{1}{2}(\psi_{\text{odd}}(X) + \psi(X, \chi_4))$ mixes the simple pole of $-\zeta'/\zeta$ at $s = 1$ (which required the 3-point `{r, 3r, 9r}` moment extension `triLift`) with the **entire** $L$-function $\beta(s) = L(s, \chi_4)$ (whose Perron integrand $\frac{\beta'}{\beta}(w) \frac{X^w}{w}$ has **no pole at $w = 1$** and zero residue at $w = 0$ since $\beta(0) = 1/2 \ne 0$, $\beta'(0) = 0$).
   - Twisting the odd Vaughan identity $(1 - b * \mathbf{1})^2 * \log = 0$ on $m \le j^2$ directly by $\chi_4(m)$ with **ordinary integer Möbius** $b(d) = \mu(d)$ on odd $d \le j$ (zero `triLift` tail) collapses the Type-I linear term unconditionally to $O(j \log j)$ (`chi4LinearTerm_abs_le`: $|L_{\chi_4}(j)| \le 2 j (1 + \log j)$ via alternating $4$-block log cancellation `chi4_weighted_log_sum_abs_le`), leaving the **purely integer prime-free $\chi_4$ divisor-difference form**
     $$Q_{\chi_4}(j) = \sum_{\substack{1 \le d, e \le j \\ d, e\text{ odd}}} \mu(d)\mu(e)\chi_4(d e)\log(d)\sum_{1 \le u \le j^2 / (d e)} \chi_4(u)\tau_{\text{odd}}(u), \qquad \left|\sum_{u \le Y} \chi_4(u)\tau_{\text{odd}}(u)\right| \le 2\sqrt{Y} + 2,$$
     with `unconditional_primeFree_chi4DivisorForm_implies_betaGRH` proving unconditionally that $Q_{\chi_4}(j) \ll_\delta j^{1 + \delta}$ ($\forall \delta > 0$) implies `IntrinsicBetaCompletedRH` (`GRH` for $\beta(s)$).

---

## 10. Exact Two-Scale Schur-Complement Fourth-Root Möbius Matrix `J_trim(j², ⌊√j⌋, j)` (`FixedFiveInnovations_candidate.lean`, `FixedFiveTensor_candidate.lean`, `check_fixed_five_tensor.py`)

1. **Nested Valuation Divisor Multiplicity (`weightedAtom_divisor_sum`, `determinant_divisor_sum`, `doubleLog_correction`, `doubleLog_eq_iff`)**:
   - With $P_H = \mathrm{lcm}(1, \dots, H)$ ($P_0 = 1$), $v_p = v_p(n)$, $c_p = v_p(P_H)$, and $e_p = (v_p - c_p)_+$, for any local weight $f(p)$ and $A_{f, H}(n) = \sum_{p \mid n} e_p f(p)$,
     $$\sum_{a \mid n} A_{f, H}(a) = \frac{\tau(n)}{2} \sum_{p \mid n} \frac{e_p (e_p + 1)}{v_p + 1} f(p),$$
     whose deficit from $e_p$ is $\frac{e_p c_p}{v_p + 1}$, nonzero precisely when $p \le H < p^{v_p}$. At $H = 0$, $c_p = 0$ recovers the exact shtuka-ordinal eigenvalue $\sum_{a \mid n} F(a) = \frac{\tau(n)}{2} F(n)$.

2. **Two-Scale Rank-One Schur Elimination of Auxiliary `triLift` Coordinates (`pivot_sum`, `schur_eq`, `schur_corner`, `lower_exact`, `joined_exact`, `joined_fourth`)**:
   - On any valid triple $(X, D, H)$ with $1 \le D \le H$, $D^2 H \le X < (D + 1)^2 (H + 1)$, and $H < (D + 1)^2$, define on the odd core $I_D = \{1 \le d \le D : d\text{ odd}\}$ (plus a single pivot row $r = 4 D + 1$, eliminated via $w_d = B_{r d}/L_r$ when $L_r \ne 0$ and $\mathbf{1}_{d = 1}$ otherwise, satisfying $\mu^\top w = 1$):
     $$\ell_H(m) = \log\frac{m}{\gcd(m, P_H)}, \quad T_H(m) = \sum_{a \mid m} \ell_H(a), \quad L_d = \mathcal{P}_{X, d}(\ell_H), \quad B_{d e} = \mathcal{P}_{X, d e}(T_H),$$
     $$(L^0, B^0) := (L, B)|_{(X, H) \leftarrow (H, 0)}, \qquad J = (L + L^0) w^\top + w (L + L^0)^\top - \frac{X}{2} w w^\top - B - B^0.$$
   - Because $(\delta - g_\mu) * (\delta - g_\mu) * v_H$ vanishes on odd integers $\le X < (D + 1)^2 (H + 1)$ and $(\delta - g_\mu) * (\delta - g_\mu) * \Lambda$ vanishes on odd integers $\le H < (D + 1)^2$, **every auxiliary `triLift` coordinate disappears** (`joined_exact`, `joined_fourth`): at the **fourth-root cutoff** $(X, D, H) = (j^2, \lfloor\sqrt{j}\rfloor, j)$,
     $$\boxed{\mu^\top J(j^2, \lfloor\sqrt{j}\rfloor, j)\, \mu = \Psi_1(j^2) - \frac{j^2}{2}}$$
     holds **identically** using only the ordinary Möbius vector $\mu(d)$ on odd $d \le \lfloor\sqrt{j}\rfloor$ (**13 nonzero coordinates** at $j = 1024, X = 1{,}048{,}576$).
   - Before Schur elimination, $K = \frac{2}{X} L L^\top - B$ suffers the proved $\ell^1$ lower bound $\sum_{d, e} |b_d b_e K_{d e}| \ge X (\log D)^2 / 640000$ (`absCorr_lower` for $\log D \ge 64$). After Schur elimination (`schur_eq`), $w_d = 0$ for all $2 d \ge D$ ($D \ge 3$, `pivotWeight_zero`, `schur_corner`), erasing the outer product completely from the upper half.

3. **Top-Quarter Single-Cofactor Collapse, Unconditional Corner Deletion `J_trim`, & Certified Diagnostics (`joined_block`, `width_ge`, `corner_budget`, `variance_trimmed_iff`, `trimmed_meanSq_implies_RH_and_betaGRH`, `check_fixed_five_tensor.py`)**:
   - For $D \ge 17$ and $3 D / 4 \le d, e \le D$, $X < 2 d e (H + 1)$ forces $J_{d e}$ to collapse to a single cofactor layer (`joined_block`):
     $$J_{d e} = -\sum_{\substack{H < m \le X / (d e) \\ d e m \equiv 1 \pmod 4}} \Lambda(m).$$
   - Setting $E_t = I_D \cap (D - t, D]$ for the maximal $t \le D / 4$ with $t^3 \log X \le 16 D$ (so $t \ge \lfloor D^{1/4} \rfloor$, `width_ge`), the entire corner $E_t \times E_t$ has entrywise absolute mass $\sum_{d, e \in E_t} |\mu(d)\mu(e) J_{d e}| \le 512 H$ (`corner_budget`). Zeroing out $E_t \times E_t$ defines $J_{\mathrm{trim}}$, and `variance_trimmed_iff` + `trimmed_meanSq_implies_RH_and_betaGRH` prove end-to-end:
     $$\left(\exists C \ge 0,\ \forall N \ge 1,\ \sum_{j = 1}^N \left(\frac{\mu^\top J_{\mathrm{trim}}(j^2, \lfloor\sqrt{j}\rfloor, j)\, \mu}{j}\right)^2 \le C N\right) \iff \texttt{VarianceBound} \implies \mathrm{RH} \land \mathrm{GRH}_\beta.$$
   - **Stdlib-certified `j = 1024` diagnostics (`python3 scripts/check_fixed_five_tensor.py`)**:

     | Diagnostic | Cube cutoff $(101, 101)$ | Fourth-root cutoff $(32, 1024)$ |
     |---|---:|---:|
     | Nonzero Möbius coordinates | `42` | **`13`** |
     | Exact score $\mu^\top J \mu / j$ at $j = 1024$ | `-0.288216` | `-0.288216` |
     | Entrywise $\sum |\mu_d \mu_e J_{d e}| / j$ at $j = 1024$ | `6724.21` | `3319.36` |
     | Exact mean square $\frac{1}{1024}\sum_{j \le 1024} (\mu^\top J \mu / j)^2$ | `0.058549` | `0.058549` |
     | Trimmed mean square $\frac{1}{1024}\sum_{j \le 1024} (\mu^\top J_{\mathrm{trim}} \mu / j)^2$ | `0.058592` | **`0.051717`** |

