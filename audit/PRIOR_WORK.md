# Prior work, credits and licenses

This file replaces `docs/ATTRIBUTION_AND_PRIOR_ART.md` of the audit archive. Sections 2 and 3 keep its content. Sections 1 and 4 were rewritten on 12 December 2026 after a separate search found earlier conditional formalizations that the archive did not list. `CHANGES.txt` records the edit.

## 1. What is claimed and what is not

**Not claimed.**

- The implication from the *abc* conjecture to Erdős Problem 936. It is due to Cushing and Pascoe (factorials) and to CrowdMath (powers of two), and it is recorded on [erdosproblems.com/936](https://www.erdosproblems.com/936).
- The proof of the effective *abc* inequality `OAI.NumberTheory.ABC.Effective.log_radical_bound`. It is OpenAI's, from `openai/math`.
- The first Lean proof of the four statements *under* an *abc* hypothesis. Several were public before this project; see Section 3.
- The remark that a proof of *abc* would make Problem 936 unconditional. Prizmic's status record of 8 December 2026 lists Problem 936 among such problems; see Section 3.

**Claimed.**

- A Lean proof of the four formal statements of Problem 936 in `google-deepmind/formal-conjectures`, with no hypothesis, obtained by joining an elementary reduction to OpenAI's theorem. Lean reports that each statement depends only on `propext`, `Classical.choice` and `Quot.sound`.
- To our knowledge, this is the first proof of these statements that does not assume *abc*. Section 4 records the search behind "to our knowledge".

## 2. Mathematical sources

1. **P. Erdős**, *Problems and results on number theoretic properties of consecutive integers and related questions*, Proc. Fifth Manitoba Conf. on Numerical Mathematics (1975), Congressus Numerantium XVI (1976), 25–44. The problem is on p. 32 (`[Er76d]` on erdosproblems.com).
2. **T. F. Bloom**, *Erdős Problem #936*, [erdosproblems.com/936](https://www.erdosproblems.com/936).
3. **D. Cushing and J. E. Pascoe**, *Powerful numbers and the ABC-conjecture*, [arXiv:1611.01192](https://arxiv.org/abs/1611.01192), Theorem 4.1: under *abc*, for each fixed k ≥ 0 there are only finitely many n and powerful x with |x − n!| ≤ k.
4. **P. A. CrowdMath**, *Applications of the abc conjecture to powerful numbers*, [arXiv:2005.07321](https://arxiv.org/abs/2005.07321), Section 2: under *abc*, 2^n ± 1 is powerful for only finitely many n.
5. **OpenAI**, *The abc conjecture*, preprint dated 11 December 2026, with a Lean formalization, in [`openai/math`](https://github.com/openai/math) at commit `0a7d702ba75db81ba09de7600adeefcd637588c1`. The theorem used is `OAI.NumberTheory.ABC.Effective.log_radical_bound`.

## 3. Lean sources and earlier formalizations

### Used by this project

| Source | Revision | License | Use |
|---|---|---|---|
| [`openai/math`](https://github.com/openai/math) | `0a7d702ba75db81ba09de7600adeefcd637588c1` | Apache-2.0 | Imported unchanged and compiled from source. Not copied into this repository. |
| [`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4) | `d13f23b723b8a846827a245b89c10fc7d3f11612` | Apache-2.0 | Library. The same revision as in `openai/math`. |
| [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) | `9bc65daced6ad17f08f3fada894af359ce75c38b` | Apache-2.0 | `FormalConjecturesForMathlib/Data/Nat/Full.lean` copied unchanged. The definition `EventuallyNotPowerful` and the four statements copied from `FormalConjectures/ErdosProblems/936.lean`. |
| [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents) | PR 8690 (NoahPuckett-IO), PR 10729 (JamesSlash) | Apache-2.0 | The proof of `powerful_radical_sq_dvd` adapts their prime-factorization argument, as its docstring says. |

### Earlier conditional formalizations, not used

Each of these proves the four statements, or some of them, from an *abc* hypothesis. None was used as a source. They are listed because they came first.

| Source | Date | Hypothesis |
|---|---|---|
| baobingzhang, [`jsp-000778-erdos936-lean`](https://github.com/baobingzhang/jsp-000778-erdos936-lean), tag `v1.0.0`; submitted as [pull request 541](https://github.com/TheJustinSunPrize/awards/pull/541) to `TheJustinSunPrize/awards` | September 2026 | The statement `ABC.abc` of formal-conjectures. All four statements. |
| senamakel, [`conjectures-lean`, pull request 4](https://github.com/senamakel/conjectures-lean/pull/4) | 26 November 2026 | The statement `ABC.abc` of formal-conjectures. All four statements. |
| Svyable, [`erdos-tier0-abc`](https://github.com/Svyable/erdos-tier0-abc) and [`erdos-936`](https://github.com/Svyable/erdos-936) | December 2026 | *abc* at the single exponent 1/2 (`AbcAt (1/2)`). All four statements. The second repository describes them as waiting for an effective *abc* theorem. |
| Left to Solve contributors in [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents): LordMike (PR 10475), Raimo33 (PR 17902), dk8827, tox5tox5 | 2026 | Conditional reductions for single statements, and elementary steps. |
| M. V. Prizmic, *Erdős problems whose conditional resolutions become unconditional if Alpöge's December 2026 announcement holds*, [doi:10.5281/zenodo.24979508](https://doi.org/10.5281/zenodo.24979508) | 8 December 2026 | A status record. It lists Problem 936 among problems that a proof of *abc* would settle, and gives a Lean bridge from an announced *abc* statement to `ABC.abc`. It states that nothing listed is unconditional. |

The Left to Solve pull-request numbers and names are those recorded by the run that produced the Lean project. They were not checked again.

All sources above that this project uses are under the Apache License 2.0. Its text is in `lean/LICENSE-Apache-2.0.txt`.

## 4. Search for an earlier unconditional proof

Two searches were made on 12 December 2026. Neither found a proof of any of the four statements that does not assume *abc*.

**By the run that produced the Lean project, about 19:10 UTC.** It reported:

- erdosproblems.com listed Problem 936 as open, with no proof claim on its forum thread.
- `google-deepmind/formal-conjectures` had no open or merged pull request proving a statement of `936.lean`.
- The Left to Solve status pages listed all four statements as open, and `lefttosolve2/open-math-agents` held no proof file for them.
- A GitHub search found no repository, issue or pull request that joins Problem 936 to `openai/math`.

These four reports were not checked again.

**Separately, about 21:00 UTC, by web search.** It found the conditional formalizations of Section 3, which the first search had missed. It found no unconditional proof. At that time the `Svyable/erdos-936` page still described its result as conditional, and the conjectures.io page for the statement on n! − 1 showed no submission. The release notes of `openai/math` for 12 December 2026 do not mention Problem 936.

A search of this kind cannot show that no such proof exists. OpenAI's theorem had been public for a few hours when these searches were made, and several of the projects above were placed to use it.
