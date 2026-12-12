# Statement Equivalence & Upstream Comparison Report

## 1. Authoritative Upstream Target Source

- **Repository**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
- **Pinned Commit**: `9bc65daced6ad17f08f3fada894af359ce75c38b`
- **Target File**: `FormalConjectures/ErdosProblems/936.lean`
  - SHA-256: verified from upstream checkout
- **Supporting Definition File**: `FormalConjecturesForMathlib/Data/Nat/Full.lean`
  - SHA-256: `b91b72a3ebd38b686a0b695acd87799fa40053fc447a161e20a12de7f3b43e3f`

## 2. Exact Supporting Definitions Comparison

### `Nat.Full` and `Nat.Powerful`
`FormalConjecturesForMathlib/Data/Nat/Full.lean` in this package is **byte-for-byte identical**
(SHA-256 `b91b72a3ebd38b686a0b695acd87799fa40053fc447a161e20a12de7f3b43e3f`) to the upstream file at
commit `9bc65daced6ad17f08f3fada894af359ce75c38b`:

```lean
namespace Nat

def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

abbrev Powerful : ℕ → Prop := (2).Full

end Nat
```

### `Erdos936.EventuallyNotPowerful`
In `FormalConjectures/ErdosProblems/936.lean` (with `open Filter Nat` in `namespace Erdos936`):
```lean
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ (a n).Powerful)
```
In `Erdos936/Reduction.lean` (re-exported publicly by `Erdos936/Main.lean`, with `open Filter Nat`
in `namespace Erdos936`):
```lean
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ (a n).Powerful)
```
The definitions are token-for-token and definitionally (`rfl`) identical.

## 3. Side-by-Side Comparison of the Four Target Theorems

The only differences between upstream `FormalConjectures/ErdosProblems/936.lean` and our
`Erdos936/Main.lean` are:
1. Removal of the `FormalConjecturesUtil` metadata linter attributes `@[category research open, question, AMS 11]`
   (which exist solely in the Lean 4.33.1 `FormalConjecturesUtil` linter package to mark unsolved open stubs).
2. Replacement of `:= by sorry` with complete machine-checked proof terms.

| # | Fully Qualified Declaration Name | Upstream `FormalConjectures/ErdosProblems/936.lean` Signature | Proved `Erdos936/Main.lean` Signature | Match |
|---|---|---|---|---|
| 1 | `Erdos936.erdos_936.variants.two_pow_add_one` | `EventuallyNotPowerful (2 ^ · + 1)` | `EventuallyNotPowerful (2 ^ · + 1)` | **Exact (`rfl`)** |
| 2 | `Erdos936.erdos_936.variants.two_pow_sub_one` | `EventuallyNotPowerful (2 ^ · - 1)` | `EventuallyNotPowerful (2 ^ · - 1)` | **Exact (`rfl`)** |
| 3 | `Erdos936.erdos_936.variants.factorial_add_one` | `EventuallyNotPowerful (·! + 1)` | `EventuallyNotPowerful (·! + 1)` | **Exact (`rfl`)** |
| 4 | `Erdos936.erdos_936.variants.factorial_sub_one` | `EventuallyNotPowerful (·! - 1)` | `EventuallyNotPowerful (·! - 1)` | **Exact (`rfl`)** |

 Note that with `open Filter Nat`:
- `(2 ^ · + 1)` elaborates to `fun x : ℕ => 2 ^ x + 1`
- `(2 ^ · - 1)` elaborates to `fun x : ℕ => 2 ^ x - 1` (natural truncating subtraction; for `x ≥ 1`, `2 ^ x - 1` equals ordinary integer subtraction)
- `(·! + 1)` elaborates to `fun x : ℕ => Nat.factorial x + 1`
- `(·! - 1)` elaborates to `fun x : ℕ => Nat.factorial x - 1` (for all `x : ℕ`, `1 ≤ x!`, so `x! - 1` equals ordinary integer subtraction)

## 4. Machine-Checked Mathematical Equivalence to Finiteness over Positive Integers

In `Erdos936/StatementCheck.lean`, Lean verifies both:
1. **Definitional (`rfl`) unfolding** to raw Mathlib primitives (`Filter.Eventually`, `Filter.atTop`, `Nat.primeFactors`, `Nat.factorial`).
2. **Logical equivalence with finiteness over `ℕ` and over positive integers `n > 0`**:
   - `eventuallyNotPowerful_iff_finite`:
     `Erdos936.EventuallyNotPowerful a ↔ {n : ℕ | (a n).Powerful}.Finite`
   - `eventuallyNotPowerful_iff_finite_pos`:
     `Erdos936.EventuallyNotPowerful a ↔ {n : ℕ | 0 < n ∧ (a n).Powerful}.Finite`
   - Direct corollaries `finite_pos_two_pow_add_one`, `finite_pos_two_pow_sub_one`,
     `finite_pos_factorial_add_one`, and `finite_pos_factorial_sub_one` proving that each of
     $2^n + 1$, $2^n - 1$, $n! + 1$, and $n! - 1$ is powerful for only finitely many positive integers $n$.
   (Note also that for every positive integer $y > 0$, `Nat.Powerful y` — i.e.,
   `∀ p ∈ y.primeFactors, p^2 ∣ y` — is equivalent to the classical number-theoretic definition
   that every prime $p \mid y$ satisfies $p^2 \mid y$, since $y \neq 0$ implies
   `p ∈ y.primeFactors ↔ p.Prime ∧ p ∣ y`.)
