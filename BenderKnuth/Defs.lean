import Mathlib

/-!
# Definitions

Gelfand–Tsetlin patterns, validity, the interval bounds,
the Bender–Knuth toggle, row sums, the weight and promotion.
-/

namespace BenderKnuth

/-- A raw Gelfand–Tsetlin pattern: `x r j` is entry `j` (0-indexed) of row `r`.
    Row `r` has `r` entries, so row `0` is empty and row `N` is the shape.
    Entries outside the triangle are required to be `0` by `Valid`. -/
abbrev Pat := ℕ → ℕ → ℤ

/-- Adjacent rows interlace: `x (r+1) (j+1) ≤ x r j ≤ x (r+1) j`. -/
abbrev Interlace (N : ℕ) (x : Pat) : Prop :=
  ∀ r < N, ∀ j < r, x (r + 1) (j + 1) ≤ x r j ∧ x r j ≤ x (r + 1) j

/-- `x` is a GT pattern with `N` rows. -/
structure Valid (N : ℕ) (x : Pat) : Prop where
  interlace : Interlace N x
  nonneg : ∀ r ≤ N, ∀ j < r, 0 ≤ x r j
  zero : ∀ r j, (N < r ∨ r ≤ j) → x r j = 0

/-- For `j > 0`, the upper bound for entry `j` of row `k` is
    `min (x (k + 1) j) (x (k - 1) (j - 1))`.
    At `j = 0`, omit the lower-row term and use `x (k + 1) 0`. -/
def upper (x : Pat) (k : ℕ) : ℕ → ℤ
  | 0 => x (k + 1) 0
  | j + 1 => min (x (k + 1) (j + 1)) (x (k - 1) j)

/-- The lower bound for entry `j` of row `k` is
    `max (x (k + 1) (j + 1)) (x (k - 1) j)`. -/
def lower (x : Pat) (k j : ℕ) : ℤ :=
  max (x (k + 1) (j + 1)) (x (k - 1) j)

/-- The Bender–Knuth toggle `t_k`: reflect each entry of row `k` in
    `[lower, upper]`. -/
def toggle (k : ℕ) (x : Pat) : Pat := fun r j =>
  if r = k ∧ j < k then upper x k j + lower x k j - x r j else x r j

/-- Sum of the `r` entries of row `r`. -/
def rowSum (x : Pat) (r : ℕ) : ℤ :=
  ∑ j ∈ Finset.range r, x r j

/-- For `Valid N x` and `1 ≤ r ≤ N`, the weight `wt x r = |row r| - |row (r-1)|`
    counts occurrences of `r` in the tableau. The boundary values are
    `wt x 0 = 0` and `wt x (N + 1) = -rowSum x N`. -/
def wt (x : Pat) : ℕ → ℤ
  | 0 => 0
  | r + 1 => rowSum x (r + 1) - rowSum x r

/-- `rot n = swap 1 2 * swap 2 3 * ⋯ * swap n (n+1)`, the weight permutation of `promo n`. -/
def rot : ℕ → Equiv.Perm ℕ
  | 0 => 1
  | n + 1 => rot n * Equiv.swap (n + 1) (n + 2)

/-- Partial promotion: apply `toggle 1`, then `toggle 2`, …, then `toggle n`. -/
def promo : ℕ → Pat → Pat
  | 0, x => x
  | n + 1, x => toggle (n + 1) (promo n x)

/-- Inverse of `promo n`: apply `toggle n`, …, then `toggle 1`. -/
def unpromo : ℕ → Pat → Pat
  | 0, x => x
  | n + 1, x => unpromo n (toggle (n + 1) x)

end BenderKnuth
