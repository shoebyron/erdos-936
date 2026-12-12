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

public import Mathlib
public import FormalConjecturesForMathlib.Data.Nat.Full
public import OAI.NumberTheory.ABC.Effective.Statement

/-!
# Elementary Reduction of Erdős Problem #936 to OpenAI's Effective *abc* Bound

This module formalizes the complete elementary reduction of all four variants of
[Erdős Problem #936](https://www.erdosproblems.com/936) (`2^n + 1`, `2^n - 1`, `n! + 1`, `n! - 1`)
from the statement `OAI.NumberTheory.ABC.Effective.LogRadicalBound`.

## Mathematical Attribution & Prior Art
* **Conditional mathematical proofs under *abc***:
  * Factorials (`n! ± 1`): D. Cushing and J. E. Pascoe, *Powerful numbers and the ABC-conjecture*,
    arXiv:1611.01192 (2016), Theorem 4.1.
  * Powers of two (`2^n ± 1`): P. A. CrowdMath, *Applications of the abc conjecture to powerful
    numbers*, arXiv:2005.07321 (2020), Theorems 2.3–2.4.
* **Authoritative Lean target definitions**:
  * `Nat.Full` and `Nat.Powerful` from `google-deepmind/formal-conjectures`
    (`FormalConjecturesForMathlib/Data/Nat/Full.lean`, commit `9bc65daced6ad17f08f3fada894af359ce75c38b`).
  * `Erdos936.EventuallyNotPowerful` and the four target theorem signatures from
    `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/936.lean`,
    commit `9bc65daced6ad17f08f3fada894af359ce75c38b`).
* **Prior community Lean supporting lemmas (`lefttosolve2/open-math-agents`, Apache-2.0)**:
  * `powerful_radical_sq_dvd` adapts the prime-factorization product argument of
    `@NoahPuckett-IO` (PR #8690) and `@JamesSlash` (PR #10729).
  * Related conditional reductions for individual variants on Left to Solve were contributed by
    `@dk8827`, `@LordMike` (PR #10475), `@Raimo33` (PR #17902), and `@tox5tox5`.
-/

@[expose] public section

open Filter Nat
open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Effective

namespace Erdos936

/--
The predicate that `a n` is only powerful for finitely many `n`.
Reproduced verbatim from `FormalConjectures/ErdosProblems/936.lean`
(commit `9bc65daced6ad17f08f3fada894af359ce75c38b`).
-/
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ (a n).Powerful)

/-! ## Lemma A: Powerful numbers have small radicals -/

/-- The radical of every natural number is strictly positive. -/
theorem radical_pos (n : ℕ) : 0 < radical n := by
  unfold radical
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

/--
For every positive powerful integer `y`, `rad(y)^2 ∣ y`.
Adapted from `@NoahPuckett-IO` (PR #8690) and `@JamesSlash` (PR #10729) in
`lefttosolve2/open-math-agents` (Apache-2.0).
-/
theorem powerful_radical_sq_dvd {y : ℕ} (hy : 0 < y) (hpow : y.Powerful) :
    (radical y) ^ 2 ∣ y := by
  have hy0 : y ≠ 0 := Nat.ne_of_gt hy
  have hfact : ∏ p ∈ y.primeFactors, p ^ y.factorization p = y := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hy0
  have hdvd : ∏ p ∈ y.primeFactors, p ^ 2 ∣ ∏ p ∈ y.primeFactors, p ^ y.factorization p := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact Nat.pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hy0).mp (hpow p hp))
  rw [hfact] at hdvd
  unfold radical
  simpa [Finset.prod_pow] using hdvd

/-- For every positive powerful integer `y`, `rad(y)^2 ≤ y`. -/
theorem powerful_radical_sq_le {y : ℕ} (hy : 0 < y) (hpow : y.Powerful) :
    (radical y) ^ 2 ≤ y :=
  Nat.le_of_dvd hy (powerful_radical_sq_dvd hy hpow)

/-- Submultiplicativity of the radical on nonzero natural numbers:
`rad(m * y) ≤ rad(m) * rad(y)`. -/
theorem radical_mul_le {m y : ℕ} (hm : m ≠ 0) (hy : y ≠ 0) :
    radical (m * y) ≤ radical m * radical y := by
  unfold radical
  rw [Nat.primeFactors_mul hm hy]
  have hinter : 0 < (m.primeFactors ∩ y.primeFactors).prod id :=
    Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_inter_left hp)).pos
  calc
    (m.primeFactors ∪ y.primeFactors).prod id
        ≤ (m.primeFactors ∪ y.primeFactors).prod id *
            (m.primeFactors ∩ y.primeFactors).prod id :=
      Nat.le_mul_of_pos_right _ hinter
    _ = m.primeFactors.prod id * y.primeFactors.prod id :=
      Finset.prod_union_inter

/-! ## Lemma B: Adjacent-number obstruction from `LogRadicalBound` -/

/-- Symbolic threshold ensuring `(heightThreshold (1 / 4) : ℝ) ≤ Real.log M` and `3 ≤ M`.
`heightThreshold` is kept completely opaque/symbolic throughout elaboration. -/
noncomputable def abcThreshold : ℕ :=
  ⌈Real.exp (heightThreshold ((1 : ℝ) / 4) : ℝ)⌉₊ + 3

private theorem heightThreshold_quarter_le_log {M c : ℕ}
    (hM_big : abcThreshold ≤ M) (hMc : M ≤ c) :
    (heightThreshold ((1 : ℝ) / 4) : ℝ) ≤ Real.log (c : ℝ) := by
  have hexp_le : Real.exp (heightThreshold ((1 : ℝ) / 4) : ℝ) ≤ (c : ℝ) := by
    calc
      Real.exp (heightThreshold ((1 : ℝ) / 4) : ℝ)
          ≤ (⌈Real.exp (heightThreshold ((1 : ℝ) / 4) : ℝ)⌉₊ : ℝ) :=
        Nat.le_ceil _
      _ ≤ (abcThreshold : ℝ) := by
        unfold abcThreshold
        push_cast
        linarith
      _ ≤ (c : ℝ) := by
        exact_mod_cast le_trans hM_big hMc
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rwa [Real.log_exp] at hlog

private theorem abc_contradiction_of_powerful
    (h_abc : LogRadicalBound)
    {a b c M Y : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = c) (hcop : Nat.Coprime a b)
    (habc_eq : a * b * c = M * Y)
    (hM : 0 < M) (hY : 0 < Y) (hMc : M ≤ c) (hYc : Y ≤ c)
    (hM_rad : (radical M) ^ 4 ≤ M) (hY_pow : Y.Powerful)
    (hthresh : (heightThreshold ((1 : ℝ) / 4) : ℝ) ≤ Real.log (c : ℝ)) :
    False := by
  have hR_le : radical (a * b * c) ≤ radical M * radical Y := by
    rw [habc_eq]
    exact radical_mul_le (Nat.ne_of_gt hM) (Nat.ne_of_gt hY)
  have hY_rad : (radical Y) ^ 2 ≤ Y := powerful_radical_sq_le hY hY_pow
  have hR4_le_c3 : (radical (a * b * c)) ^ 4 ≤ c ^ 3 := by
    calc
      (radical (a * b * c)) ^ 4
          ≤ (radical M * radical Y) ^ 4 := Nat.pow_le_pow_left hR_le 4
      _ = (radical M) ^ 4 * ((radical Y) ^ 2) ^ 2 := by ring
      _ ≤ M * Y ^ 2 := Nat.mul_le_mul hM_rad (Nat.pow_le_pow_left hY_rad 2)
      _ ≤ c * c ^ 2 := Nat.mul_le_mul hMc (Nat.pow_le_pow_left hYc 2)
      _ = c ^ 3 := by ring
  have hR_pos : (0 : ℝ) < (radical (a * b * c) : ℝ) :=
    Nat.cast_pos.mpr (radical_pos _)
  have hR4_pos : (0 : ℝ) < (radical (a * b * c) : ℝ) ^ 4 := pow_pos hR_pos 4
  have hR4_real : (radical (a * b * c) : ℝ) ^ 4 ≤ (c : ℝ) ^ 3 := by
    exact_mod_cast hR4_le_c3
  have hlog_le : Real.log ((radical (a * b * c) : ℝ) ^ 4) ≤ Real.log ((c : ℝ) ^ 3) :=
    Real.log_le_log hR4_pos hR4_real
  rw [Real.log_pow, Real.log_pow] at hlog_le
  have hlog_gt : (1 - ((1 : ℝ) / 4)) * Real.log (c : ℝ) <
      Real.log (radical (a * b * c) : ℝ) :=
    h_abc ((1 : ℝ) / 4) (by norm_num) (by norm_num) a b c ha hb hab hcop hthresh
  norm_num at hlog_le hlog_gt
  linarith

/--
**Lemma B (Adjacent-number obstruction)**:
Assuming `LogRadicalBound`, for every integer `M ≥ abcThreshold` satisfying `rad(M)^4 ≤ M`,
neither `M + 1` nor `M - 1` is powerful.
-/
theorem adjacent_not_powerful_of_log_radical_bound
    (h_abc : LogRadicalBound) {M : ℕ}
    (hM_big : abcThreshold ≤ M) (hM_rad : (radical M) ^ 4 ≤ M) :
    ¬ (M + 1).Powerful ∧ ¬ (M - 1).Powerful := by
  have hM3 : 3 ≤ M := by
    have : 3 ≤ abcThreshold := by unfold abcThreshold; omega
    exact le_trans this hM_big
  constructor
  · intro hpow_add
    exact abc_contradiction_of_powerful h_abc
      (a := M) (b := 1) (c := M + 1) (M := M) (Y := M + 1)
      (by omega) (by decide) rfl (Nat.coprime_one_right M) (by ring)
      (by omega) (by omega) (Nat.le_succ M) le_rfl
      hM_rad hpow_add (heightThreshold_quarter_le_log hM_big (Nat.le_succ M))
  · intro hpow_sub
    exact abc_contradiction_of_powerful h_abc
      (a := M - 1) (b := 1) (c := M) (M := M) (Y := M - 1)
      (by omega) (by decide) (by omega) (Nat.coprime_one_right (M - 1)) (by ring)
      (by omega) (by omega) le_rfl (Nat.sub_le M 1)
      hM_rad hpow_sub (heightThreshold_quarter_le_log hM_big le_rfl)

/-! ## Lemma C: Powers of two (`2^n ± 1`) -/

/-- For `n ≠ 0`, `rad(2^n) = 2`. -/
theorem radical_two_pow {n : ℕ} (hn : n ≠ 0) : radical (2 ^ n) = 2 := by
  unfold radical
  rw [Nat.primeFactors_prime_pow hn Nat.prime_two]
  simp

/-- For `n ≥ 4`, `rad(2^n)^4 ≤ 2^n`. -/
theorem radical_two_pow_fourth_le {n : ℕ} (hn : 4 ≤ n) : (radical (2 ^ n)) ^ 4 ≤ 2 ^ n := by
  rw [radical_two_pow (by omega)]
  exact Nat.pow_le_pow_right (by decide) hn

/-- Conditional derivation of `erdos_936.variants.two_pow_add_one` from `LogRadicalBound`. -/
theorem two_pow_add_one_of_log_radical_bound (h_abc : LogRadicalBound) :
    EventuallyNotPowerful (2 ^ · + 1) := by
  rw [EventuallyNotPowerful, Filter.eventually_atTop]
  refine ⟨max 4 abcThreshold, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn_thresh : abcThreshold ≤ n := le_trans (le_max_right _ _) hn
  have hpow_big : abcThreshold ≤ 2 ^ n :=
    le_trans hn_thresh (Nat.le_of_lt n.lt_two_pow_self)
  exact (adjacent_not_powerful_of_log_radical_bound h_abc hpow_big
    (radical_two_pow_fourth_le hn4)).1

/-- Conditional derivation of `erdos_936.variants.two_pow_sub_one` from `LogRadicalBound`. -/
theorem two_pow_sub_one_of_log_radical_bound (h_abc : LogRadicalBound) :
    EventuallyNotPowerful (2 ^ · - 1) := by
  rw [EventuallyNotPowerful, Filter.eventually_atTop]
  refine ⟨max 4 abcThreshold, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn_thresh : abcThreshold ≤ n := le_trans (le_max_right _ _) hn
  have hpow_big : abcThreshold ≤ 2 ^ n :=
    le_trans hn_thresh (Nat.le_of_lt n.lt_two_pow_self)
  exact (adjacent_not_powerful_of_log_radical_bound h_abc hpow_big
    (radical_two_pow_fourth_le hn4)).2

/-! ## Lemma D: Factorials (`n! ± 1`) -/

/-- The prime factors of `n!` are precisely the primes `≤ n`. -/
theorem primeFactors_factorial (n : ℕ) :
    (n !).primeFactors = (Finset.range (n + 1)).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range,
    Nat.factorial_ne_zero, Ne, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hdvd⟩
    exact ⟨Nat.lt_succ_of_le (hp.dvd_factorial.mp hdvd), hp⟩
  · rintro ⟨hlt, hp⟩
    exact ⟨hp, hp.dvd_factorial.mpr (Nat.le_of_lt_succ hlt)⟩

/-- `rad(n!)` equals the primorial `n#`. -/
theorem radical_factorial_eq_primorial (n : ℕ) : radical (n !) = primorial n := by
  unfold radical primorial
  rw [primeFactors_factorial]
  simp

/-- For every `n`, `rad(n!)^4 ≤ 256^n`. -/
theorem radical_factorial_fourth_le (n : ℕ) : (radical (n !)) ^ 4 ≤ 256 ^ n := by
  calc
    (radical (n !)) ^ 4 = (primorial n) ^ 4 := by rw [radical_factorial_eq_primorial]
    _ ≤ (4 ^ n) ^ 4 := Nat.pow_le_pow_left (primorial_le_four_pow n) 4
    _ = (4 ^ 4) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
    _ = 256 ^ n := by norm_num

/-- Elementary factorial lower bound: `k^d ≤ (k + d)!` for all `k, d : ℕ`. -/
theorem pow_le_add_factorial (k d : ℕ) : k ^ d ≤ (k + d)! := by
  induction d with
  | zero =>
    simpa using Nat.succ_le_of_lt (Nat.factorial_pos k)
  | succ d ih =>
    calc
      k ^ (d + 1) = k ^ d * k := pow_succ k d
      _ ≤ (k + d)! * (k + d + 1) := Nat.mul_le_mul ih (by omega)
      _ = (k + d + 1)! := by rw [Nat.factorial_succ, Nat.mul_comm]

/-- For `n ≥ 131072`, `256^n ≤ n!` (via `65536 = 256^2` and `131072 = 2 * 65536`). -/
theorem two_five_six_pow_le_factorial {n : ℕ} (hn : 131072 ≤ n) : 256 ^ n ≤ n ! := by
  calc
    256 ^ n ≤ 256 ^ (2 * (n - 65536)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    _ = (256 ^ 2) ^ (n - 65536) := by rw [pow_mul]
    _ = 65536 ^ (n - 65536) := by norm_num
    _ ≤ (65536 + (n - 65536))! := pow_le_add_factorial 65536 (n - 65536)
    _ = n ! := by
      have h_eq : 65536 + (n - 65536) = n := by omega
      rw [h_eq]

/-- For `n ≥ 131072`, `rad(n!)^4 ≤ n!`. -/
theorem radical_factorial_fourth_le_factorial {n : ℕ} (hn : 131072 ≤ n) :
    (radical (n !)) ^ 4 ≤ n ! :=
  le_trans (radical_factorial_fourth_le n) (two_five_six_pow_le_factorial hn)

/-- Conditional derivation of `erdos_936.variants.factorial_add_one` from `LogRadicalBound`. -/
theorem factorial_add_one_of_log_radical_bound (h_abc : LogRadicalBound) :
    EventuallyNotPowerful (·! + 1) := by
  rw [EventuallyNotPowerful, Filter.eventually_atTop]
  refine ⟨max 131072 abcThreshold, fun n hn => ?_⟩
  have hn_bound : 131072 ≤ n := le_trans (le_max_left _ _) hn
  have hn_thresh : abcThreshold ≤ n := le_trans (le_max_right _ _) hn
  have hfact_big : abcThreshold ≤ n ! := le_trans hn_thresh n.self_le_factorial
  exact (adjacent_not_powerful_of_log_radical_bound h_abc hfact_big
    (radical_factorial_fourth_le_factorial hn_bound)).1

/-- Conditional derivation of `erdos_936.variants.factorial_sub_one` from `LogRadicalBound`. -/
theorem factorial_sub_one_of_log_radical_bound (h_abc : LogRadicalBound) :
    EventuallyNotPowerful (·! - 1) := by
  rw [EventuallyNotPowerful, Filter.eventually_atTop]
  refine ⟨max 131072 abcThreshold, fun n hn => ?_⟩
  have hn_bound : 131072 ≤ n := le_trans (le_max_left _ _) hn
  have hn_thresh : abcThreshold ≤ n := le_trans (le_max_right _ _) hn
  have hfact_big : abcThreshold ≤ n ! := le_trans hn_thresh n.self_le_factorial
  exact (adjacent_not_powerful_of_log_radical_bound h_abc hfact_big
    (radical_factorial_fourth_le_factorial hn_bound)).2

end Erdos936
