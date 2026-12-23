# Palomar & `Comparator` Vetting Bundle — Rank-`2` BSD on $E_{17} : y^2 = x^3 - 17 x$ Over $\mathbb{Q}$

This directory packages the metadata, configuration, and automated audit harness for community and automated review (in the spirit of [`leanprover/comparator`](https://github.com/leanprover/comparator) and [`palomar-registry.org`](https://palomar-registry.org)) of our Lean 4.27 formalization of **Unconditional Rank-`2` BSD Part I** and the **`(1 / 2, 2)` BSD Part II Leading-Term Ratio Enclosure** for $E_{17} : y^2 = x^3 - 17 x$ over $\mathbb{Q}$.

## Files in This Bundle

- [`ShtukaMultiplicity/RankTwoBSDCM17Spec_candidate.lean`](../ShtukaMultiplicity/RankTwoBSDCM17Spec_candidate.lean) — **Pure-Mathlib Specification (`260` lines including three uniqueness proofs, `0` internal imports)**. Defines `E17 : WeierstrassCurve ℚ`, finite-field point counts `traceApE17`, the Hasse–Weil Euler recurrence `IsHasseWeilDirichletCoeffsE17`, the completed Hasse–Weil $L$-function `IsCompletedHasseWeilLE17`, Tate's naive-height limit `IsNeronTateHeightE17`, the two-component real Néron elliptic integral `realPeriodIntegralE17`, three built-in pure-Mathlib uniqueness theorems, and the target statement `RankTwoBSDPartOneAndEnclosuresCM17 : Prop`.
- [`ShtukaMultiplicity/RankTwoBSDCM17VettingBridge_candidate.lean`](../ShtukaMultiplicity/RankTwoBSDCM17VettingBridge_candidate.lean) — **Solution & Semantic Equivalence Bridge**. Proves `theorem rankTwo_bsd_cm17_vetted : RankTwoBSDPartOneAndEnclosuresCM17` with zero `sorry`s and `[propext, Classical.choice, Quot.sound]` only.
- [`formalization.yaml`](./formalization.yaml) — Palomar metadata, definition-audit ledger, and explicit scope disclosures (what is proved unconditionally vs. what remains open).
- [`comparator.json`](./comparator.json) — Configuration file for Lean FRO's `comparator` tool (`permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`).
- [`run_comparator_audit.sh`](./run_comparator_audit.sh) — 3-stage audit script checking Mathlib-only imports, exact kernel type matching, `#print axioms`, and `comparator` (if installed on `PATH`), without leaving any `sorry` file in the repository.
- [`../docs/COMMUNITY_VETTING_RANK2_BSD_CM17.md`](../docs/COMMUNITY_VETTING_RANK2_BSD_CM17.md) — Detailed human mathematician vetting checklist and formalization-trap analysis.
