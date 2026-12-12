#!/usr/bin/env bash
# Self-contained reproduction script for Erdős Problem #936 in Lean 4 (v4.34.1)
# Run from the directory containing this package (erdos936/), or pass a target workspace path.
set -euo pipefail

PKG_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PARENT_DIR="$(cd "$PKG_DIR/.." && pwd)"
OPENAI_MATH_DIR="${OPENAI_MATH_DIR:-$PARENT_DIR/openai-math}"
FORMAL_CONJECTURES_DIR="${FORMAL_CONJECTURES_DIR:-$PARENT_DIR/formal-conjectures}"

OPENAI_COMMIT="0a7d702ba75db81ba09de7600adeefcd637588c1"
FC_COMMIT="9bc65daced6ad17f08f3fada894af359ce75c38b"
MATHLIB_COMMIT="d13f23b723b8a846827a245b89c10fc7d3f11612"
LEAN_TOOLCHAIN="leanprover/lean4:v4.34.1"

if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

if ! command -v lake >/dev/null 2>&1; then
  echo "Error: 'lake' not found on PATH. Install elan first:" >&2
  echo "  curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y --default-toolchain $LEAN_TOOLCHAIN" >&2
  exit 1
fi

echo "=== [1/5] Preparing pinned openai/math checkout ($OPENAI_COMMIT) ==="
if [ ! -d "$OPENAI_MATH_DIR/.git" ]; then
  mkdir -p "$OPENAI_MATH_DIR"
  git -C "$OPENAI_MATH_DIR" init
  git -C "$OPENAI_MATH_DIR" remote add origin https://github.com/openai/math.git
  git -C "$OPENAI_MATH_DIR" sparse-checkout init --cone
  git -C "$OPENAI_MATH_DIR" sparse-checkout set \
    lean/OAI/NumberTheory/ABC \
    lean/OAI/NumberTheory/ExtendedRiemannHypothesis \
    lean/OAI/NumberTheory/Transcendence \
    lean/OAI/LinearAlgebra/Determinant \
    lean/OAI/LinearAlgebra/Unitriangular \
    lean/OAI/RingTheory \
    lean/OAI/RingTheory/LogValuation
  git -C "$OPENAI_MATH_DIR" fetch --depth 1 --filter=blob:none origin "$OPENAI_COMMIT"
  git -C "$OPENAI_MATH_DIR" checkout FETCH_HEAD
fi

ACTUAL_OAI_COMMIT="$(git -C "$OPENAI_MATH_DIR" rev-parse HEAD)"
if [ "$ACTUAL_OAI_COMMIT" != "$OPENAI_COMMIT" ]; then
  echo "Error: openai/math HEAD is $ACTUAL_OAI_COMMIT, expected $OPENAI_COMMIT" >&2
  exit 1
fi
if [ -n "$(git -C "$OPENAI_MATH_DIR" status --porcelain --sparse)" ]; then
  echo "Error: openai/math working tree is dirty!" >&2
  exit 1
fi
echo "Verified clean openai/math @ $ACTUAL_OAI_COMMIT"

echo "=== [2/5] Verifying upstream google-deepmind/formal-conjectures ($FC_COMMIT) ==="
if [ ! -d "$FORMAL_CONJECTURES_DIR/.git" ]; then
  mkdir -p "$FORMAL_CONJECTURES_DIR"
  git -C "$FORMAL_CONJECTURES_DIR" init
  git -C "$FORMAL_CONJECTURES_DIR" remote add origin https://github.com/google-deepmind/formal-conjectures.git
  git -C "$FORMAL_CONJECTURES_DIR" sparse-checkout init --cone
  git -C "$FORMAL_CONJECTURES_DIR" sparse-checkout set \
    FormalConjectures/ErdosProblems \
    FormalConjecturesForMathlib/Data/Nat
  git -C "$FORMAL_CONJECTURES_DIR" fetch --depth 1 --filter=blob:none origin "$FC_COMMIT"
  git -C "$FORMAL_CONJECTURES_DIR" checkout FETCH_HEAD
fi

cmp -s \
  "$FORMAL_CONJECTURES_DIR/FormalConjecturesForMathlib/Data/Nat/Full.lean" \
  "$PKG_DIR/FormalConjecturesForMathlib/Data/Nat/Full.lean"
echo "Verified byte-for-byte identity of FormalConjecturesForMathlib/Data/Nat/Full.lean"

echo "=== [3/5] Resolving Mathlib ($MATHLIB_COMMIT) and precompiled cache ==="
cd "$PKG_DIR"
if [ ! -d ".lake/packages/mathlib" ]; then
  lake update
else
  lake exe cache get
fi

ACTUAL_MATHLIB_COMMIT="$(git -C .lake/packages/mathlib rev-parse HEAD)"
if [ "$ACTUAL_MATHLIB_COMMIT" != "$MATHLIB_COMMIT" ]; then
  echo "Error: mathlib HEAD is $ACTUAL_MATHLIB_COMMIT, expected $MATHLIB_COMMIT" >&2
  exit 1
fi
echo "Verified mathlib @ $ACTUAL_MATHLIB_COMMIT"

echo "=== [4/5] Building Erdos936 and OpenAI Effective ABC from source ==="
lake build Erdos936

echo "=== [5/5] Verifying #print axioms footprint ==="
lake env lean scripts/print_axioms.lean
echo "Reproduction succeeded with zero unapproved axioms."
