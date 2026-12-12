# Exact Repository Commits, Toolchain, and Dependency Versions

## 1. Compiler & Build Tooling
- **Lean 4 Toolchain (`lean-toolchain`)**: `leanprover/lean4:v4.34.1`
- **`lean --version`**: `Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`
- **`lake --version`**: `Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)`

## 2. Primary Pinned Repositories
| Role | Repository URL | Pinned Commit SHA | Subdirectory / Notes |
|---|---|---|---|
| OpenAI *abc* Formalization | `https://github.com/openai/math.git` | `0a7d702ba75db81ba09de7600adeefcd637588c1` | `lean/` (compiled unmodified from source via `OAI.NumberTheory.ABC.Effective.Main`) |
| Mathlib4 | `https://github.com/leanprover-community/mathlib4.git` | `d13f23b723b8a846827a245b89c10fc7d3f11612` | Matches `openai/math/lean/lake-manifest.json` |
| Formal Conjectures (Targets) | `https://github.com/google-deepmind/formal-conjectures.git` | `9bc65daced6ad17f08f3fada894af359ce75c38b` | `FormalConjectures/ErdosProblems/936.lean` & `FormalConjecturesForMathlib/Data/Nat/Full.lean` |

## 3. Inherited Transitive Lake Dependencies (`lake-manifest.json`)
All transitive packages match `openai/math/lean/lake-manifest.json` verbatim:
- `mathlib`: `d13f23b723b8a846827a245b89c10fc7d3f11612` (`https://github.com/leanprover-community/mathlib4.git`)
- `plausible`: `118aa17ee84656b8bd727fef7c458ee8c833385c` (`https://github.com/leanprover-community/plausible`)
- `LeanSearchClient`: `ddf04cf3949fa556442341e87d47f9f6e6074707` (`https://github.com/leanprover-community/LeanSearchClient`)
- `importGraph`: `e928b72544873815af278d38681b31c0293588e3` (`https://github.com/leanprover-community/import-graph`)
- `proofwidgets`: `106ff4fafc74ef4ac99d81dbf3ab399118f497a5` (`https://github.com/leanprover-community/ProofWidgets4`)
- `aesop`: `355695d523e41d0554926416cba2a2b3544fbbc9` (`https://github.com/leanprover-community/aesop`)
- `Qq`: `6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259` (`https://github.com/leanprover-community/quote4`)
- `batteries`: `f2effa3d803fda822b1f97b806c47cf2adfbcbc2` (`https://github.com/leanprover-community/batteries`)
- `Cli`: `e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204` (`https://github.com/leanprover/lean4-cli`)
