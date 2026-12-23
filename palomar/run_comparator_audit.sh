#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SPEC_FILE="$REPO_ROOT/ShtukaMultiplicity/RankTwoBSDCM17Spec_candidate.lean"
BRIDGE_FILE="$REPO_ROOT/ShtukaMultiplicity/RankTwoBSDCM17VettingBridge_candidate.lean"
LEAN_BIN="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.27.0/bin/lean}"
TOOLCHAIN_LIB="$(cd "$(dirname "$LEAN_BIN")/.." && pwd)/lib/lean"

if [[ -z "${LEAN_PATH:-}" ]]; then
  LAKE_ROOT="${LAKE_ROOT:-$HOME/prog/lean/rhMinPath-commit}"
  LEAN_PATH="$REPO_ROOT/.build"
  if [[ -d "$LAKE_ROOT/.lake" ]]; then
    [[ -d "$LAKE_ROOT/.lake/build/lib/lean" ]] && LEAN_PATH="$LEAN_PATH:$LAKE_ROOT/.lake/build/lib/lean"
    for pkg_lib in "$LAKE_ROOT"/.lake/packages/*/.lake/build/lib/lean; do
      [[ -d "$pkg_lib" ]] && LEAN_PATH="$LEAN_PATH:$pkg_lib"
    done
  fi
  [[ -d "$TOOLCHAIN_LIB" ]] && LEAN_PATH="$LEAN_PATH:$TOOLCHAIN_LIB"
  export LEAN_PATH
fi

echo "=== [Stage 1/3] Auditing Pure-Mathlib Specification Imports & Zero-Placeholder Gate ==="
if grep -E '^import ' "$SPEC_FILE" | grep -Ev '^import Mathlib(\.|$)' >/dev/null; then
  echo "FAIL: Specification imports non-Mathlib modules!"
  grep -En '^import ' "$SPEC_FILE"
  exit 1
fi
if grep -En '\b(sorry|admit|axiom)\b' "$SPEC_FILE" "$BRIDGE_FILE" | grep -Ev '^[0-9]+:[[:space:]]*(--|\*|-|·|/[-!])' >/dev/null; then
  echo "FAIL: Found banned token (sorry/admit/axiom) in spec or bridge!"
  exit 1
fi
echo "PASS: RankTwoBSDCM17Spec_candidate.lean imports ONLY Mathlib and contains zero placeholders."

echo "=== [Stage 2/3] Kernel Type-Equality & Permitted-Axioms Audit ==="
TMP_AUDIT="$(mktemp -d)"
trap 'rm -rf "$TMP_AUDIT"' EXIT

cat > "$TMP_AUDIT/KernelAudit.lean" <<'EOF'
import ShtukaMultiplicity.RankTwoBSDCM17Spec_candidate
import ShtukaMultiplicity.RankTwoBSDCM17VettingBridge_candidate

-- Verify exact syntactic type match against the pure-Mathlib target proposition:
example : RankTwoBSDCM17Vetting.RankTwoBSDPartOneAndEnclosuresCM17 :=
  RankTwoBSDCM17Vetting.rankTwo_bsd_cm17_vetted

#print axioms RankTwoBSDCM17Vetting.rankTwo_bsd_cm17_vetted
EOF

AUDIT_OUT="$("$LEAN_BIN" "$TMP_AUDIT/KernelAudit.lean" 2>&1)"
echo "$AUDIT_OUT"

EXPECTED="'RankTwoBSDCM17Vetting.rankTwo_bsd_cm17_vetted' depends on axioms: [propext, Classical.choice, Quot.sound]"
if [[ "$AUDIT_OUT" != *"$EXPECTED"* ]]; then
  echo "FAIL: Axiom audit did not match exact permitted list [propext, Classical.choice, Quot.sound]!"
  exit 1
fi
echo "PASS: Kernel verified exact theorem type and [propext, Classical.choice, Quot.sound]-only axioms."

echo "=== [Stage 3/3] Optional Lean FRO Comparator Harness ==="
if command -v comparator >/dev/null 2>&1; then
  cat > "$TMP_AUDIT/RankTwoBSDCM17Challenge.lean" <<'EOF'
import ShtukaMultiplicity.RankTwoBSDCM17Spec_candidate
namespace RankTwoBSDCM17Vetting
theorem rankTwo_bsd_cm17_vetted : RankTwoBSDPartOneAndEnclosuresCM17 := by sorry
end RankTwoBSDCM17Vetting
EOF
  cat > "$TMP_AUDIT/RankTwoBSDCM17Solution.lean" <<'EOF'
import ShtukaMultiplicity.RankTwoBSDCM17VettingBridge_candidate
EOF
  comparator --config "$REPO_ROOT/palomar/comparator.json"
else
  echo "INFO: Standalone 'comparator' binary not on PATH; Stages 1-2 completed full kernel & pure-Mathlib spec verification."
fi
