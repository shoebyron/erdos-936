/-
Copyright 2025 The Formal Conjectures Authors.
Modifications Copyright 2026 Excession.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Erdos936.Reduction
import OAI.NumberTheory.ABC.Effective.Main

/-!
# Erdős Problem #936 — Unconditional Proofs of All Four Variants

*Reference:* [erdosproblems.com/936](https://www.erdosproblems.com/936)
*Upstream formal target:* `FormalConjectures/ErdosProblems/936.lean`
(`google-deepmind/formal-conjectures` commit `9bc65daced6ad17f08f3fada894af359ce75c38b`)
*Imported abc theorem:* `OAI.NumberTheory.ABC.Effective.log_radical_bound`
(`openai/math` commit `0a7d702ba75db81ba09de7600adeefcd637588c1`)
-/

@[expose] public section

open Filter Nat

namespace Erdos936

/-- Is $2^n + 1$ powerful for finitely many $n$? -/
theorem erdos_936.variants.two_pow_add_one :
   EventuallyNotPowerful (2 ^ · + 1) :=
  two_pow_add_one_of_log_radical_bound OAI.NumberTheory.ABC.Effective.log_radical_bound

/-- Is $2^n - 1$ powerful for finitely many $n$? -/
theorem erdos_936.variants.two_pow_sub_one :
   EventuallyNotPowerful (2 ^ · - 1) :=
  two_pow_sub_one_of_log_radical_bound OAI.NumberTheory.ABC.Effective.log_radical_bound

/-- Is $n! + 1$ powerful for finitely many $n$? -/
theorem erdos_936.variants.factorial_add_one :
   EventuallyNotPowerful (·! + 1) :=
  factorial_add_one_of_log_radical_bound OAI.NumberTheory.ABC.Effective.log_radical_bound

/-- Is $n! - 1$ powerful for finitely many $n$? -/
theorem erdos_936.variants.factorial_sub_one :
   EventuallyNotPowerful (·! - 1) :=
  factorial_sub_one_of_log_radical_bound OAI.NumberTheory.ABC.Effective.log_radical_bound

end Erdos936
