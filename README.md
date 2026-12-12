# Erdős Problem 936: powerful values of 2^n ± 1 and n! ± 1

Lean proof and audit for the paper in [`paper/`](paper/Erdos936_paper.pdf).

## The result

A positive integer m is powerful if p² divides m for every prime p dividing m. Erdős asked whether 2^n ± 1 and n! ± 1 are powerful for only finitely many n. This is [Erdős Problem 936](https://www.erdosproblems.com/936).

**Theorem.** Each of 2^n + 1, 2^n − 1, n! + 1 and n! − 1 is powerful for only finitely many positive integers n.

This answers all four questions of Problem 936 in the affirmative, with no hypothesis. The proof joins two parts:

- OpenAI's effective *abc* inequality, released with a Lean proof in [openai/math](https://github.com/openai/math) on 12 December 2026.
- An elementary reduction from that inequality to the four statements, formalized here.

Lean compiles both together and reports that the four formal statements of Problem 936 in [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/ErdosProblems/936.lean) depend only on its three standard axioms. To our knowledge, this is the first proof of these statements that does not assume *abc*.

That *abc* implies the four statements is not new. Cushing and Pascoe proved it for n! ± 1 ([arXiv:1611.01192](https://arxiv.org/abs/1611.01192)), and CrowdMath for 2^n ± 1 ([arXiv:2005.07321](https://arxiv.org/abs/2005.07321)). Lean proofs of the statements under an *abc* hypothesis were also public before this one. [`audit/PRIOR_WORK.md`](audit/PRIOR_WORK.md) lists them.

The theorem is a finiteness statement. The threshold that the proof gives is explicit but far beyond any search, so the exceptional n are not determined. In particular the theorem implies that Brocard's equation n! + 1 = m² has finitely many solutions, but it does not list them.

OpenAI's manuscripts have not been refereed. The formal proof does not depend on reading them. It depends on Lean accepting OpenAI's formalization and the reduction.

## Contents

| Folder | What it holds |
| --- | --- |
| `paper/` | The paper, as PDF and LaTeX source. |
| `lean/` | The Lean 4 project: three new modules, one file copied from formal-conjectures, the pinned toolchain and manifest, and the scripts. |
| `audit/` | The recorded logs, the statement comparison, the list of prior work, the limitations, the pinned versions, and a list of changes from the audit archive. |

`SHA256SUMS` lists every file in `lean/` and `audit/`. `audit/CHANGES.txt` describes every difference from the audit archive.

OpenAI's Lean library is not copied into this repository. The build script fetches it at the pinned commit.

## Check the result

You need `git`, `python3`, [elan](https://github.com/leanprover/elan) and a network connection. The project pins Lean 4.34.1. Its dependencies are pinned in `lean/lake-manifest.json`.

From `lean/`:

```sh
./scripts/reproduce.sh                   # fetch, build, print axioms
./scripts/verify_upstream_equivalence.sh # compare with the published statements
```

`reproduce.sh` does the following:

1. It fetches `openai/math` at commit `0a7d702` into `openai-math/` and `formal-conjectures` at commit `9bc65da` into `formal-conjectures/`. Both folders are created at the top of this repository and are ignored by git.
2. It checks that `FormalConjecturesForMathlib/Data/Nat/Full.lean` is identical to the upstream file.
3. It downloads the Mathlib cache and builds `Erdos936`. This compiles the OpenAI modules for the *abc* inequality from source.
4. It prints the axioms of OpenAI's theorem and of the four theorems.

The module `Erdos936/StatementCheck.lean` stops the build if any of the four theorems depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. The expected line for each theorem has this form:

```
'Erdos936.erdos_936.variants.two_pow_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The recorded first build, with its two failed attempts, took about 32 minutes with the Mathlib cache, on two processor cores.

## The formal statement

```lean
def Nat.Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

abbrev Nat.Powerful : ℕ → Prop := (2).Full

def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ (a n).Powerful)

theorem erdos_936.variants.two_pow_add_one : EventuallyNotPowerful (2 ^ · + 1)
theorem erdos_936.variants.two_pow_sub_one : EventuallyNotPowerful (2 ^ · - 1)
theorem erdos_936.variants.factorial_add_one : EventuallyNotPowerful (·! + 1)
theorem erdos_936.variants.factorial_sub_one : EventuallyNotPowerful (·! - 1)
```

The first two definitions are in the file copied from formal-conjectures. The third definition and the four statements are copied from its file for Problem 936. The theorems are in `lean/Erdos936/Main.lean`, in the namespace `Erdos936`.

`lean/Erdos936/StatementCheck.lean` also proves that `EventuallyNotPowerful a` holds if and only if the set of positive n with `a n` powerful is finite.

The theorem imported from OpenAI is:

```lean
theorem OAI.NumberTheory.ABC.Effective.log_radical_bound :
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (heightThreshold η : ℝ) ≤ Real.log c →
    (1 - η) * Real.log c < Real.log (radical (a * b * c))
```

The reduction uses it at η = 1/4.

## What the audit records

The first four rows are from the logs of the run that produced the Lean project.

| Check | Log in `audit/logs/` | Result |
| --- | --- | --- |
| First build, with the OpenAI modules compiled from source | `first_build.log`, `first_build.exit.txt` | Exit code 0, 9498 jobs. Two earlier attempts at `StatementCheck` failed and are in the log. |
| Second build, with no compiled files of the new modules present | `clean_rebuild.log`, `clean_rebuild.exit.txt` | Exit code 0. |
| Axioms of OpenAI's theorem and of the four theorems | `print_axioms.log` | Only `propext`, `Classical.choice`, `Quot.sound`. |
| Same statements as the published conjecture | `upstream_equivalence.log` | Lean accepts that each statement equals the upstream one by `rfl`, and that the proved theorems inhabit them. |

A separate check of the files was made on 12 December 2026, without Lean:

| Check | Result |
| --- | --- |
| Source scan, the three new modules | No `sorry`, added axiom or `native_decide`. |
| Pinned `openai/math` commit `0a7d702` | It exists and was the head of the main branch on 12 December 2026. The statement of `log_radical_bound` and the definitions of `radical` and `heightThreshold` are as the project describes them. |
| Reference files in `lean/refs/` | Byte-identical to formal-conjectures at commit `9bc65da`. The file for Problem 936 was the same at the head of that repository on 12 December 2026. |
| Build | **Not repeated.** The machine used for this check could not download the Lean toolchain. |
| Kernel replay with an external checker | Not made. |

After the recorded builds, one comment line in each of the three new modules was edited (the copyright holder). The build was not run again after that edit.

[`audit/LIMITATIONS.md`](audit/LIMITATIONS.md) gives the remaining limitations. The upstream repository pins Lean 4.33.1, so the comparison with its statements took place on Lean 4.34.1, through a copy.

## Credits and licenses

- The effective *abc* inequality and its Lean proof are OpenAI's: *The abc conjecture*, preprint, 11 December 2026, in [openai/math](https://github.com/openai/math) at commit `0a7d702`.
- The route from *abc* to the four statements is due to Cushing and Pascoe, [arXiv:1611.01192](https://arxiv.org/abs/1611.01192), and CrowdMath, [arXiv:2005.07321](https://arxiv.org/abs/2005.07321).
- `lean/FormalConjecturesForMathlib/Data/Nat/Full.lean` and the files in `lean/refs/` are from [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), under the Apache 2.0 license stated in their headers.
- The proof of `powerful_radical_sq_dvd` adapts an argument from two contributions to [open-math-agents](https://github.com/lefttosolve2/open-math-agents) (pull requests 8690 and 10729).
- Earlier Lean proofs of the four statements under an *abc* hypothesis: baobingzhang, [jsp-000778-erdos936-lean](https://github.com/baobingzhang/jsp-000778-erdos936-lean); senamakel, [conjectures-lean, pull request 4](https://github.com/senamakel/conjectures-lean/pull/4); Svyable, [erdos-tier0-abc](https://github.com/Svyable/erdos-tier0-abc). None was used as a source.
- The Lean files in `lean/` are under the Apache 2.0 license in `lean/LICENSE-Apache-2.0.txt`, as their headers state. Everything else is under the MIT license in [`LICENSE`](LICENSE).

## Use of AI tools

The mathematical content of the paper, namely Theorem 1.1 and its proof, and the Lean formalization, was generated by Gemini 4 Carbon (Google).

## Citation

See [`CITATION.cff`](CITATION.cff).
