import Mathlib

/-!
# Definitions

Gelfand–Tsetlin patterns, validity, the interval bounds,
the Bender–Knuth toggle, row sums and the weight.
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

/-- Upper bound for entry `j` of row `k`: `min (a j) (b (j-1))`,
    with `b (-1) = ∞`. -/
def upper (x : Pat) (k : ℕ) : ℕ → ℤ
  | 0 => x (k + 1) 0
  | j + 1 => min (x (k + 1) (j + 1)) (x (k - 1) j)

/-- Lower bound for entry `j` of row `k`: `max (a (j+1)) (b j)`. -/
def lower (x : Pat) (k j : ℕ) : ℤ :=
  max (x (k + 1) (j + 1)) (x (k - 1) j)

/-- The Bender–Knuth toggle `t_k`: reflect each entry of row `k` in
    `[lower, upper]`. -/
def toggle (k : ℕ) (x : Pat) : Pat := fun r j =>
  if r = k ∧ j < k then upper x k j + lower x k j - x r j else x r j

/-- Sum of the `r` entries of row `r`. -/
def rowSum (x : Pat) (r : ℕ) : ℤ :=
  ∑ j ∈ Finset.range r, x r j

/-- Weight: `wt x r` is the number of `r`s in the tableau,
    `|row r| - |row (r-1)|`, with `wt x 0 = 0`. -/
def wt (x : Pat) : ℕ → ℤ
  | 0 => 0
  | r + 1 => rowSum x (r + 1) - rowSum x r

end BenderKnuth
