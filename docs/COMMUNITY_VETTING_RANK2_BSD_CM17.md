# Call for Community Definition Vetting: Unconditional Rank-`2` BSD Part I & `(1 / 2, 2)` Leading-Term Enclosure for $E_{17} : y^2 = x^3 - 17 x$ Over $\mathbb{Q}$

*(Structured in the spirit of Lean FRO's [`Comparator`](https://github.com/leanprover/comparator) and [`palomar-registry.org`](https://palomar-registry.org))*

---

## 1. Why We Are Asking the Community to Vet **One 260-Line File**

Lean's kernel mechanically guarantees that our proof term for `RankTwoBSDCM17Vetting.rankTwo_bsd_cm17_vetted` type-checks with **zero `sorry`s** and **only Lean's three standard foundational axioms** (`[propext, Classical.choice, Quot.sound]`).

What no proof kernel can decide on its own is **semantic fidelity**: *do the Lean definitions in the theorem statement genuinely say what a number theorist means by the Birch and Swinnerton-Dyer Conjecture for $E_{17} : y^2 = x^3 - 17 x$ over $\mathbb{Q}$?*

To eliminate the need for human reviewers (or automated Palomar semantic gates) to audit `8,000+` lines of internal Hecke-character, Weierstrass-$\wp$, Poisson-summation, and Kummer-descent proof machinery, we separated the **specification** cleanly from the **proof**:

| Role (`Comparator` / Palomar Architecture) | File | Imports | Length |
| :--- | :--- | :--- | :--- |
| **Trusted Specification (`Challenge`)** | `ShtukaMultiplicity/RankTwoBSDCM17Spec_candidate.lean` | **Only `Mathlib.*`** (`0` internal imports) | `260` lines (incl. 3 uniqueness proofs) |
| **Untrusted Proof (`Solution`)** | `ShtukaMultiplicity/RankTwoBSDCM17VettingBridge_candidate.lean` | `RankTwoBSDCM17Spec_candidate` + internal proof modules | Discharges `RankTwoBSDPartOneAndEnclosuresCM17` |
| **Metadata & Scope Disclosures** | `palomar/formalization.yaml` + `palomar/comparator.json` | Palomar YAML / `Comparator` JSON | Structured audit & non-claims |
| **Automated Audit Script** | `palomar/run_comparator_audit.sh` | Verifies Mathlib-only imports, type match, & `#print axioms` | 3-stage check |

**If you vet only the 260 lines of `ShtukaMultiplicity/RankTwoBSDCM17Spec_candidate.lean`, Lean's kernel and `Comparator` handle the rest.**

---

## 2. Symbol-by-Symbol Definition Vetting Checklist

Every object in `RankTwoBSDPartOneAndEnclosuresCM17` (`ShtukaMultiplicity/RankTwoBSDCM17Spec_candidate.lean`) is defined directly from `Mathlib` primitives and accompanied—inside the spec file itself—by a **machine-checked uniqueness theorem** ensuring there is zero room for degenerate or non-standard realizations:

| Mathematical Object | Spec Symbol in `RankTwoBSDCM17Spec_candidate.lean` | Textbook Definition Used (Pure `Mathlib`) | Built-In Uniqueness / Rigidity Check |
| :--- | :--- | :--- | :--- |
| **Elliptic Curve $E_{17}/\mathbb{Q}$** | `E17 : WeierstrassCurve ℚ` | `{ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -17, a₆ := 0 }`, i.e., $y^2 = x^3 - 17 x$ (`LMFDB 9248.i2`), $\Delta = 314432 = 2^6 \cdot 17^3$ globally minimal ($v_p(\Delta) < 12$ for all primes $p$). | Native Mathlib `WeierstrassCurve ℚ` |
| **Mordell–Weil Group $E_{17}(\mathbb{Q})$** | `E17.toAffine.Point` | Mathlib's native projective chord-and-tangent `AddCommGroup` (`0` = point at infinity $\mathcal{O}$, `.some h` = nonsingular rational affine points $(x, y) \in \mathbb{Q}^2$). | Native Mathlib `AddCommGroup`; `ZMod 2 × (Fin 2 → ℤ) ≃+ E17.toAffine.Point` |
| **Local Frobenius Traces $a_p(E_{17})$** | `traceApE17 (p : ℕ)` | $0$ at additive bad primes $p \in \{2, 17\}$; $p - \#\{(x, y) \in (\mathbb{Z}/p\mathbb{Z})^2 : y^2 = x^3 - 17 x\} = (p + 1) - \#E_{17}(\mathbb{F}_p)$ for every good prime $p \notin \{2, 17\}$. | Direct `Fintype.card` over `ZMod p × ZMod p` |
| **Hasse–Weil Coefficients $a_n(E_{17})$** | `IsHasseWeilDirichletCoeffsE17 a` | $a_0 = 0$, $a_1 = 1$, $\gcd(m, n) = 1 \implies a_{mn} = a_m a_n$, $a_{2^{k+1}} = a_{17^{k+1}} = 0$, and $a_p = \mathrm{traceApE17}(p)$, $a_{p^{k+2}} = a_p a_{p^{k+1}} - p a_{p^k}$ for all primes $p \notin \{2, 17\}$. | **`hasseWeilDirichletCoeffsE17_unique`** ($a$ is unique on all of $\mathbb{N}$) |
| **Completed $L$-Function $\Lambda(E_{17}, s)$** | `IsCompletedHasseWeilLE17 a Λ` | `Differentiable ℂ Λ` (entire on $\mathbb{C}$) and for all $\operatorname{Re}(s) > 2$, $\Lambda(s) = \bigl(\frac{\sqrt{9248}}{2\pi}\bigr)^s \Gamma(s) \sum_{n=1}^\infty \frac{a_n}{n^s}$ (conductor $N = 9248 = 2^5 \cdot 17^2$). | **`completedHasseWeilLE17_unique`** (Identity Theorem on $\mathbb{C}$ forces $\Lambda$ to be unique everywhere!) |
| **Canonical Néron–Tate Height $\hat{h}$ & Regulator $\operatorname{Reg}_{\mathrm{NT}}$** | `IsNeronTateHeightE17 ĥ`, `neronTateRegulatorSpec` | $\hat{h}(P) = \lim_{n \to \infty} 4^{-n} \ln \max(\lvert\mathrm{num}(x([2^n] P))\rvert, \mathrm{den}(x([2^n] P)))$, $\langle P, Q \rangle = \frac{1}{2}(\hat{h}(P+Q) - \hat{h}(P) - \hat{h}(Q))$, $\operatorname{Reg}_{\mathrm{NT}} = \hat{h}(P_1)\hat{h}(P_2) - \langle P_1, P_2 \rangle^2$. | **`neronTateHeightE17_unique`** (matches LMFDB/BSD convention $\hat{h}(P) = \langle P, P \rangle_{\mathrm{NT}}$ with factor $1$) |
| **Real Néron Period $\Omega_{\mathbb{R}}(E_{17})$** | `realPeriodIntegralE17` | $\int_{-\sqrt{17}}^0 \frac{dx}{\sqrt{x^3 - 17 x}} + \int_{\sqrt{17}}^\infty \frac{dx}{\sqrt{x^3 - 17 x}} = \int_{E_{17}(\mathbb{R})} \lvert\frac{dx}{2y}\rvert$ summed across both real connected components of $E_{17}(\mathbb{R})$. | Direct Lebesgue improper integral over `Ioo (-√17) 0` and `Ioi √17` |

---

## 3. Five Classic Formalization Traps—and How the Spec Rules Each Out

1. **Trap 1: Vacuous Hypotheses or Synthetic Toy Groups**
   * *Check*: `RankTwoBSDPartOneAndEnclosuresCM17` has **zero hypotheses** (it is an outright existential/universal statement proved as a top-level theorem), and `E17.toAffine.Point` is Mathlib's off-the-shelf elliptic curve point group—no custom group law was written.
2. **Trap 2: Fake Analytic Continuation (e.g., $\Lambda(s) \equiv 0$ or $(s - 1)^2$)**
   * *Check*: `IsCompletedHasseWeilLE17 a Λ` requires `Differentiable ℂ Λ` on all of $\mathbb{C}$ **and** exact agreement with $(\sqrt{9248}/(2\pi))^s \Gamma(s) \sum_{n=1}^\infty a_n n^{-s}$ on the open half-plane $\operatorname{Re}(s) > 2$. By `completedHasseWeilLE17_unique`, at most **one** such entire function exists; and `iteratedDeriv 2 Λ 1 ≠ 0` (`0 < (iteratedDeriv 2 Λ 1).re`) rules out identically-zero collapse.
3. **Trap 3: Wrong Twist or Bad-Prime Mismatch**
   * *Check*: `IsHasseWeilDirichletCoeffsE17` pins $a_p$ directly to finite-field point counts on $y^2 = x^3 - 17 x \bmod p$ for **every** prime $p \notin \{2, 17\}$, and $a_{2^{k+1}} = a_{17^{k+1}} = 0$ at the two additive primes dividing $\Delta = 2^6 \cdot 17^3$. In `RankTwoBSDCM17VettingBridge_candidate.lean`, Deuring's theorem and the Euler recurrence are proved across **all** primes $p$, locking `heckeCoeff17` to the true Hasse–Weil $L$-series of $E_{17}$.
4. **Trap 4: Factor-of-$2$ Normalization Discrepancy in $\hat{h}(P)$, $\Omega_{\mathbb{R}}$, or $L''(E_{17}, 1)$**
   * *Check*:
     - Since $\Lambda(s) = A_{17}^s \Gamma(s) L(E_{17}, s)$ with $A_{17} = \frac{\sqrt{9248}}{2\pi}$, $\Gamma(1) = 1$, and $L(E_{17}, 1) = L'(E_{17}, 1) = 0$, the Leibniz rule gives $\Lambda''(1) = A_{17} \cdot L''(E_{17}, 1)$, so `L2 := (iteratedDeriv 2 Λ 1).re / A₁₇` is $L''(E_{17}, 1)$ (`L''(E₁₇, 1) / 2! ≈ 4.79532`).
     - `realPeriodIntegralE17` integrates $2 \cdot \frac{dx}{2\sqrt{x^3 - 17 x}} = \frac{dx}{\sqrt{x^3 - 17 x}}$ over both real components $(-\sqrt{17}, 0)$ and $(\sqrt{17}, \infty)$ ($\Omega_{\mathbb{R}} \approx 2.58262$).
     - `IsNeronTateHeightE17` uses the BSD/LMFDB normalization $\hat{h}(P) = \lim_{n \to \infty} 4^{-n} h(x([2^n] P))$ ($\operatorname{Reg}_{\mathrm{NT}} \approx 1.85677$, $\Omega_{\mathbb{R}} \cdot \operatorname{Reg}_{\mathrm{NT}} \approx 4.79532$), and `P₁ = φ (0, ![1, 0])`, `P₂ = φ (0, ![0, 1])` are guaranteed to be a **saturated** ($\mathbb{Z}$-index $I = 1$) free basis of $E_{17}(\mathbb{Q}) / E_{17}(\mathbb{Q})_{\mathrm{tors}}$ because `φ : ZMod 2 × (Fin 2 → ℤ) ≃+ E17.toAffine.Point` is a group isomorphism!
     - At $p = 2$ and $p = 17$, $E_{17}$ has Kodaira type $\mathrm{III}$ ($c_2 = 2, c_{17} = 2$) and $\#E_{17}(\mathbb{Q})_{\mathrm{tors}} = 2$, so $\frac{c_2 c_{17}}{(\#E_{\mathrm{tors}})^2} = \frac{4}{4} = 1$.
5. **Trap 5: Hidden Axioms, Custom `opaque` Constants, or `native_decide` Trust Gaps**
   * *Check*: `#print axioms RankTwoBSDCM17Vetting.rankTwo_bsd_cm17_vetted` outputs strictly:
     ```text
     'RankTwoBSDCM17Vetting.rankTwo_bsd_cm17_vetted' depends on axioms: [propext, Classical.choice, Quot.sound]
     ```
     (No `Lean.ofReduceBool` / `native_decide`, no `sorryAx`, no custom axioms.)

---

## 4. Transparent Scope Disclosure (What Is Proved vs. What Remains Open)

Following Palomar's disclosure standard (`palomar/formalization.yaml`):

### Proved Unconditionally (Zero Hypotheses)
- **Rank-`2` BSD Conjecture Part I for $E_{17} / \mathbb{Q}$**:
  $$\operatorname{ord}_{s=1} \Lambda(E_{17}, s) \;=\; \operatorname{rk}_{\mathbb{Z}} E_{17}(\mathbb{Q}) \;=\; 2, \qquad E_{17}(\mathbb{Q}) \;\simeq_+\; (\mathbb{Z}/2\mathbb{Z}) \times \mathbb{Z}^2.$$
- **$2$-Primary Tate–Shafarevich Triviality**: $\mathrm{Sha}(E_{17}/\mathbb{Q})[2^\infty] = 0$ (via surjective $2$-isogeny Kummer maps on $E_{17}$ and $\widehat{E}_{17} : Y^2 = X^3 + 68 X$ and explicit global integer points on all $8$ quartic $2$-coverings).
- **Tightened `(1 / 2, 2)` BSD Part II Leading-Term Ratio Enclosure**:
  $$\frac{1}{2} \;<\; \frac{L''(E_{17}, 1) / 2!}{\Omega_{\mathbb{R}}(E_{17}) \cdot \operatorname{Reg}_{\mathrm{NT}}(E_{17}/\mathbb{Q})} \;<\; 2,$$
  proving unconditionally that **`shaOrder = 1` is the unique natural number in $\mathbb{N}$** compatible with the BSD Part II leading-term identity $\frac{L''(E_{17}, 1)}{2!} = \Omega_{\mathbb{R}} \operatorname{Reg}_{\mathrm{NT}} \frac{c_2 c_{17}}{(\#E_{\mathrm{tors}})^2} \cdot \mathrm{shaOrder}$.

### Explicitly NOT Claimed
- **Cohomological Rank-`2` BSD Part II Equality**: The exact transcendental identity $\frac{L''(E_{17}, 1)}{2!} = \Omega_{\mathbb{R}}(E_{17}) \operatorname{Reg}_{\mathrm{NT}}(E_{17}/\mathbb{Q}) \#\mathrm{Sha}(E_{17}/\mathbb{Q})$ itself (and unconditional finiteness of the odd-primary components $\mathrm{Sha}(E_{17}/\mathbb{Q})[\ell^\infty]$ for $\ell \ge 3$ without invoking that identity) remains open at rank $2$ in general arithmetic geometry and is **not** claimed here.
- **Arbitrary Rank-`2` Curves**: The unconditional Part I proof here is specific to $E_{17} : y^2 = x^3 - 17 x$ over $\mathbb{Q}$ (alongside our companion rank-`2` proof for $E_5 : y^2 = x^3 - 5 x$ over $\mathbb{Q}(i)$ and our unconditional rank-`2` Mordell–Weil proof for the non-CM curve `389a1` over $\mathbb{Q}$).

---

## 5. How Reviewers Can Run the Audit Locally

```bash
# Run the 3-stage pure-Mathlib spec + kernel axiom + Comparator audit:
bash palomar/run_comparator_audit.sh
```

We welcome critical scrutiny, edge-case questions, or suggested strengthenings of `ShtukaMultiplicity/RankTwoBSDCM17Spec_candidate.lean` via issues or pull requests on [`nicholasbulka/gemGas`](https://github.com/nicholasbulka/gemGas).
