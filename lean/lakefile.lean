import Lake
open Lake DSL

package «erdos936» where
  version := v!"0.1.0"
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

/-- Unmodified upstream OpenAI math library checkout at commit 0a7d702ba75db81ba09de7600adeefcd637588c1. -/
lean_lib OAI where
  srcDir := "../openai-math/lean"

/-- Exact reproduction of FormalConjecturesForMathlib.Data.Nat.Full (commit 9bc65daced6ad17f08f3fada894af359ce75c38b). -/
lean_lib FormalConjecturesForMathlib

/-- Formal proofs and verification of all four variants of Erdős Problem #936. -/
@[default_target]
lean_lib Erdos936
