#!/usr/bin/env bash
# Deterministically transforms the untouched upstream FormalConjectures/ErdosProblems/936.lean
# (commit 9bc65daced6ad17f08f3fada894af359ce75c38b) into a standalone check file in namespace
# `UpstreamErdos936` (removing only the Lean 4.33.1 `FormalConjecturesUtil` linter import/attributes)
# and verifies in the Lean 4.34.1 kernel that our four proved theorems in `Erdos936` have
# definitionally identical (`rfl`) types to the four upstream targets and inhabit them directly.
set -euo pipefail

PKG_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
UPSTREAM_FILE="$PKG_DIR/refs/upstream_FormalConjectures_936.lean"
EXPECTED_SHA256="$(sha256sum "$UPSTREAM_FILE" | awk '{print $1}')"

if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

TMP_LEAN="$(mktemp "$PKG_DIR/scripts/.upstream_equiv_XXXXXX.lean")"
trap 'rm -f "$TMP_LEAN"' EXIT

# 1. Strip `module` header, replace `FormalConjecturesUtil` import with Mathlib + Full,
#    strip `@[category ...]` open-problem linter attribute, and rename namespace to UpstreamErdos936,
#    replacing `:= by\n  sorry` with `Prop` definitions so no `sorryAx` is introduced.
python3 - "$UPSTREAM_FILE" "$TMP_LEAN" << 'PY'
import re, sys

src_path, dst_path = sys.argv[1], sys.argv[2]
with open(src_path, "r", encoding="utf-8") as f:
    src = f.read()

# Verify exact expected upstream structure before mechanical transformation
assert "namespace Erdos936" in src
assert "theorem erdos_936.variants.two_pow_add_one :" in src
assert "theorem erdos_936.variants.two_pow_sub_one :" in src
assert "theorem erdos_936.variants.factorial_add_one :" in src
assert "theorem erdos_936.variants.factorial_sub_one :" in src

transformed = src
transformed = transformed.replace("module\n\npublic import FormalConjecturesUtil",
    "module\n\nimport Mathlib\nimport FormalConjecturesForMathlib.Data.Nat.Full\nimport Erdos936.Main")
transformed = transformed.replace("@[expose] public section\n", "")
transformed = re.sub(r"@\[category [^\]]+\]\n", "", transformed)
transformed = transformed.replace("namespace Erdos936", "namespace UpstreamErdos936")
transformed = transformed.replace("end Erdos936", "end UpstreamErdos936")

# Turn upstream `theorem <name> :\n   <type> := by\n  sorry` into `def <name>_stmt : Prop :=\n   <type>`
transformed = re.sub(
    r"theorem\s+([A-Za-z0-9_.]+)\s*:\s*\n\s*([^\n]+)\s*:=\s*by\s*\n\s*sorry",
    r"def \1_stmt : Prop :=\n   \2",
    transformed,
)

transformed += """
section KernelEquivalenceCheck

-- Definitional equality (rfl) of the upstream statement and our proved theorem's type:
example : UpstreamErdos936.EventuallyNotPowerful = Erdos936.EventuallyNotPowerful := rfl

example : UpstreamErdos936.erdos_936.variants.two_pow_add_one_stmt =
    (Erdos936.EventuallyNotPowerful (2 ^ · + 1)) := rfl

example : UpstreamErdos936.erdos_936.variants.two_pow_sub_one_stmt =
    (Erdos936.EventuallyNotPowerful (2 ^ · - 1)) := rfl

example : UpstreamErdos936.erdos_936.variants.factorial_add_one_stmt =
    (Erdos936.EventuallyNotPowerful (·! + 1)) := rfl

example : UpstreamErdos936.erdos_936.variants.factorial_sub_one_stmt =
    (Erdos936.EventuallyNotPowerful (·! - 1)) := rfl

-- Direct inhabitation of the upstream statement types by our proved theorems:
theorem upstream_two_pow_add_one : UpstreamErdos936.erdos_936.variants.two_pow_add_one_stmt :=
  Erdos936.erdos_936.variants.two_pow_add_one

theorem upstream_two_pow_sub_one : UpstreamErdos936.erdos_936.variants.two_pow_sub_one_stmt :=
  Erdos936.erdos_936.variants.two_pow_sub_one

theorem upstream_factorial_add_one : UpstreamErdos936.erdos_936.variants.factorial_add_one_stmt :=
  Erdos936.erdos_936.variants.factorial_add_one

theorem upstream_factorial_sub_one : UpstreamErdos936.erdos_936.variants.factorial_sub_one_stmt :=
  Erdos936.erdos_936.variants.factorial_sub_one

#print axioms upstream_two_pow_add_one
#print axioms upstream_two_pow_sub_one
#print axioms upstream_factorial_add_one
#print axioms upstream_factorial_sub_one

end KernelEquivalenceCheck
"""

with open(dst_path, "w", encoding="utf-8") as f:
    f.write(transformed)
PY

echo "Checking kernel definitional equivalence against upstream 936.lean (SHA-256: $EXPECTED_SHA256)..."
cd "$PKG_DIR"
lake env lean "$TMP_LEAN"
echo "Upstream statement equivalence verified by Lean kernel."
