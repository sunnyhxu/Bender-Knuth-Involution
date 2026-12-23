import BenderKnuth.Defs

/-!
# Local lemmas

How `toggle k` acts on single entries, and the reflection arithmetic.
-/

namespace BenderKnuth

/-- `toggle k` leaves rows other than `k` unchanged. -/
theorem toggle_of_ne {k r : ℕ} (h : r ≠ k) (x : Pat) (j : ℕ) :
    toggle k x r j = x r j := by
  simp [toggle, h]

/-- `toggle k` leaves entries with `k ≤ j` unchanged in every row,
    including all padding beyond the end of row `k`. -/
theorem toggle_of_le {k j : ℕ} (h : k ≤ j) (x : Pat) (r : ℕ) :
    toggle k x r j = x r j := by
  simp [toggle, not_lt.mpr h]

/-- On row `k`, `toggle k` reflects the entry in `[lower, upper]`. -/
theorem toggle_apply {k j : ℕ} (h : j < k) (x : Pat) :
    toggle k x k j = upper x k j + lower x k j - x k j := by
  simp [toggle, h]

/-- Reflection `a ↦ U + L - a` maps `[L, U]` into itself. -/
theorem reflect_mem {L U a : ℤ} (hL : L ≤ a) (hU : a ≤ U) :
    L ≤ U + L - a ∧ U + L - a ≤ U := by
  exact ⟨by linarith, by linarith⟩

/-- `upper x k` reads only rows `k + 1` and `k - 1`, so `toggle k` keeps it. -/
theorem upper_toggle {k : ℕ} (hk : 1 ≤ k) (x : Pat) (j : ℕ) :
    upper (toggle k x) k j = upper x k j := by
  have h1 : k + 1 ≠ k := Nat.succ_ne_self k
  have h2 : k - 1 ≠ k := (Nat.sub_one_lt (Nat.one_le_iff_ne_zero.mp hk)).ne
  cases j with
  | zero => simp only [upper, toggle_of_ne h1]
  | succ j => simp only [upper, toggle_of_ne h1, toggle_of_ne h2]

/-- `lower x k` reads only rows `k + 1` and `k - 1`, so `toggle k` keeps it. -/
theorem lower_toggle {k : ℕ} (hk : 1 ≤ k) (x : Pat) (j : ℕ) :
    lower (toggle k x) k j = lower x k j := by
  have h1 : k + 1 ≠ k := Nat.succ_ne_self k
  have h2 : k - 1 ≠ k := (Nat.sub_one_lt (Nat.one_le_iff_ne_zero.mp hk)).ne
  simp only [lower, toggle_of_ne h1, toggle_of_ne h2]

/-- `toggle k` leaves the sums of rows other than `k` unchanged. -/
theorem rowSum_toggle_of_ne {k r : ℕ} (h : r ≠ k) (x : Pat) :
    rowSum (toggle k x) r = rowSum x r := by
  simp only [rowSum, toggle_of_ne h]

/-- `toggle k` is an involution. -/
theorem toggle_toggle {k : ℕ} (hk : 1 ≤ k) (x : Pat) :
    toggle k (toggle k x) = x := by
  funext r j
  cases eq_or_ne r k with
  | inl hr =>
    rw [hr]
    cases lt_or_ge j k with
    | inl hj =>
      rw [toggle_apply hj, upper_toggle hk, lower_toggle hk, toggle_apply hj]
      ring
    | inr hj => simp only [toggle_of_le hj]
  | inr hr => simp only [toggle_of_ne hr]

end BenderKnuth
