/-
Copyright 2026 Excession.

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

public import Erdos936.Main
public meta import Lean

/-!
# Statement Equivalence and Axiom Footprint Verification

1. Verifies definitional equality (`rfl`) of `Nat.Full`, `Nat.Powerful`,
   `Erdos936.EventuallyNotPowerful`, and the four target theorem types against their
   unfolded Mathlib forms.
2. Proves mathematical equivalence between `EventuallyNotPowerful a` and finiteness of
   both `{n : ℕ | (a n).Powerful}` and `{n : ℕ | 0 < n ∧ (a n).Powerful}` ("powerful for only
   finitely many positive integers `n`"), and derives the four explicit `Set.Finite` corollaries.
3. Prints `#print axioms` for all four target theorems and enforces at compile time via
   `Lean.collectAxioms` that only standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
   appear in their transitive dependency chains.
-/

@[expose] public section

open Filter Nat

namespace Erdos936.Verification

/-! ## 1. Definitional equality (`rfl`) checks against unfolded Mathlib primitives -/

example : @Nat.Full = (fun k n : ℕ => ∀ p ∈ n.primeFactors, p ^ k ∣ n) := rfl

example : @Nat.Powerful = (fun n : ℕ => ∀ p ∈ n.primeFactors, p ^ 2 ∣ n) := rfl

example : @Erdos936.EventuallyNotPowerful =
    (fun a : ℕ → ℕ => Filter.atTop.Eventually (fun n : ℕ => ¬ ∀ p ∈ (a n).primeFactors, p ^ 2 ∣ a n)) :=
  rfl

example :
    (Erdos936.EventuallyNotPowerful (2 ^ · + 1)) =
    (Filter.atTop.Eventually (fun n : ℕ => ¬ (2 ^ n + 1).Powerful)) := rfl

example :
    (Erdos936.EventuallyNotPowerful (2 ^ · - 1)) =
    (Filter.atTop.Eventually (fun n : ℕ => ¬ (2 ^ n - 1).Powerful)) := rfl

example :
    (Erdos936.EventuallyNotPowerful (·! + 1)) =
    (Filter.atTop.Eventually (fun n : ℕ => ¬ (Nat.factorial n + 1).Powerful)) := rfl

example :
    (Erdos936.EventuallyNotPowerful (·! - 1)) =
    (Filter.atTop.Eventually (fun n : ℕ => ¬ (Nat.factorial n - 1).Powerful)) := rfl

/-! ## 2. Equivalence with `Set.Finite` over `ℕ` and over positive integers `n > 0` -/

/-- On `ℕ`, `EventuallyNotPowerful a` holds iff `{n : ℕ | (a n).Powerful}` is finite. -/
theorem eventuallyNotPowerful_iff_finite (a : ℕ → ℕ) :
    Erdos936.EventuallyNotPowerful a ↔ {n : ℕ | (a n).Powerful}.Finite := by
  unfold Erdos936.EventuallyNotPowerful
  rw [Nat.cofinite_eq_atTop.symm]
  simp [Filter.eventually_cofinite]

/-- On `ℕ`, `EventuallyNotPowerful a` holds iff `{n : ℕ | 0 < n ∧ (a n).Powerful}` is finite. -/
theorem eventuallyNotPowerful_iff_finite_pos (a : ℕ → ℕ) :
    Erdos936.EventuallyNotPowerful a ↔ {n : ℕ | 0 < n ∧ (a n).Powerful}.Finite := by
  rw [eventuallyNotPowerful_iff_finite]
  constructor
  · intro h
    exact h.subset fun n hn => hn.2
  · intro h
    have hsub : {n : ℕ | (a n).Powerful} ⊆ {0} ∪ {n : ℕ | 0 < n ∧ (a n).Powerful} := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr ⟨hpos, hn⟩
    exact ((Set.finite_singleton 0).union h).subset hsub

theorem finite_pos_two_pow_add_one :
    {n : ℕ | 0 < n ∧ (2 ^ n + 1).Powerful}.Finite :=
  (eventuallyNotPowerful_iff_finite_pos _).mp Erdos936.erdos_936.variants.two_pow_add_one

theorem finite_pos_two_pow_sub_one :
    {n : ℕ | 0 < n ∧ (2 ^ n - 1).Powerful}.Finite :=
  (eventuallyNotPowerful_iff_finite_pos _).mp Erdos936.erdos_936.variants.two_pow_sub_one

theorem finite_pos_factorial_add_one :
    {n : ℕ | 0 < n ∧ ((n !) + 1).Powerful}.Finite :=
  (eventuallyNotPowerful_iff_finite_pos _).mp Erdos936.erdos_936.variants.factorial_add_one

theorem finite_pos_factorial_sub_one :
    {n : ℕ | 0 < n ∧ ((n !) - 1).Powerful}.Finite :=
  (eventuallyNotPowerful_iff_finite_pos _).mp Erdos936.erdos_936.variants.factorial_sub_one

/-! ## 3. `#print axioms` and compile-time kernel axiom audit -/

#print axioms Erdos936.erdos_936.variants.two_pow_add_one
#print axioms Erdos936.erdos_936.variants.two_pow_sub_one
#print axioms Erdos936.erdos_936.variants.factorial_add_one
#print axioms Erdos936.erdos_936.variants.factorial_sub_one

open Lean Elab Command in
run_cmd do
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    ``Erdos936.erdos_936.variants.two_pow_add_one,
    ``Erdos936.erdos_936.variants.two_pow_sub_one,
    ``Erdos936.erdos_936.variants.factorial_add_one,
    ``Erdos936.erdos_936.variants.factorial_sub_one
  ]
  for t in targets do
    let axioms ← collectAxioms t
    for ax in axioms do
      unless permitted.contains ax do
        throwError m!"Unapproved axiom '{ax}' detected in '{t}'!"
    logInfo m!"Verified axiom footprint for {t}: {axioms.toList}"

end Erdos936.Verification
