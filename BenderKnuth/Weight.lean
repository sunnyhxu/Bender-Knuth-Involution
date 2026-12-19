import BenderKnuth.Valid

/-!
# Weight swap

`toggle k` swaps the weights `k` and `k + 1`.
-/

namespace BenderKnuth

/-- The intervals of row `m + 1` sum to the two neighbouring rows. -/
theorem sum_upper_lower {m : ℕ} {x : Pat} (hb : x m m = 0)
  (ha : 0 ≤ x (m + 2) (m + 1)) :
    ∑ j ∈ Finset.range (m + 1), (upper x (m + 1) j + lower x (m + 1) j) =
      rowSum x (m + 2) + rowSum x m := by
  change _ = rowSum x (m + 1 + 1) + rowSum x m
  have ha' : 0 ≤ x (m + 1 + 1) (m + 1) := ha
  have hU0 : upper x (m + 1) 0 = x (m + 1 + 1) 0 := rfl
  have hLm : lower x (m + 1) m = x (m + 1 + 1) (m + 1) := by
    unfold lower
    rw [Nat.add_sub_cancel, hb]
    exact max_eq_left ha'
  have hmid : ∀ j, upper x (m + 1) (j + 1) + lower x (m + 1) j =
      x (m + 1 + 1) (j + 1) + x m j := by
    intro j
    simp only [upper, lower, Nat.add_sub_cancel, min_add_max]
  have hsum : ∑ j ∈ Finset.range m, upper x (m + 1) (j + 1) +
      ∑ j ∈ Finset.range m, lower x (m + 1) j =
      ∑ j ∈ Finset.range m, x (m + 1 + 1) (j + 1) + ∑ j ∈ Finset.range m, x m j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => hmid j)
  rw [Finset.sum_add_distrib, Finset.sum_range_succ' (upper x (m + 1)),
    Finset.sum_range_succ (lower x (m + 1)), hU0, hLm]
  unfold rowSum
  rw [Finset.sum_range_succ' (x (m + 1 + 1)), Finset.sum_range_succ]
  linarith [hsum]

/-- New sum of row `m + 1` after `toggle (m + 1)`. -/
theorem rowSum_toggle {m : ℕ} {x : Pat} (hb : x m m = 0) (ha : 0 ≤ x (m + 2) (m + 1)) :
    rowSum (toggle (m + 1) x) (m + 1) =
      rowSum x (m + 2) + rowSum x m - rowSum x (m + 1) := by
  have h : ∀ j ∈ Finset.range (m + 1),
      toggle (m + 1) x (m + 1) j = upper x (m + 1) j + lower x (m + 1) j - x (m + 1) j :=
    fun j hj => toggle_apply (Finset.mem_range.mp hj) x
  rw [← sum_upper_lower hb ha]
  unfold rowSum
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib]

/-- `toggle k` swaps the weights `k` and `k + 1`. -/
theorem wt_toggle {N k : ℕ} {x : Pat} (hx : Valid N x) (hk : 1 ≤ k) (hkN : k < N) :
    wt (toggle k x) = wt x ∘ Equiv.swap k (k + 1) := by
  cases k with
  | zero => simp at hk
  | succ m =>
    have hb : x m m = 0 := hx.zero m m (Or.inr le_rfl)
    have ha : 0 ≤ x (m + 2) (m + 1) := hx.nonneg (m + 2) (by linarith) (m + 1) (by linarith)
    have hE1 : rowSum (toggle (m + 1) x) (m + 1) =
        rowSum x (m + 1 + 1) + rowSum x m - rowSum x (m + 1) := rowSum_toggle hb ha
    funext i
    rw [Function.comp_apply]
    by_cases h1 : i = m + 1
    · rw [h1, Equiv.swap_apply_left]
      change rowSum (toggle (m + 1) x) (m + 1) - rowSum (toggle (m + 1) x) m =
        rowSum x (m + 1 + 1) - rowSum x (m + 1)
      rw [hE1, rowSum_toggle_of_ne (Nat.succ_ne_self m).symm]
      ring
    · by_cases h2 : i = m + 1 + 1
      · rw [h2, Equiv.swap_apply_right]
        change rowSum (toggle (m + 1) x) (m + 1 + 1) - rowSum (toggle (m + 1) x) (m + 1) =
          rowSum x (m + 1) - rowSum x m
        rw [rowSum_toggle_of_ne (Nat.succ_ne_self (m + 1)), hE1]
        ring
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        cases i with
        | zero => rfl
        | succ r =>
          have hr : r ≠ m + 1 := fun h => h2 (by rw [h])
          change rowSum (toggle (m + 1) x) (r + 1) - rowSum (toggle (m + 1) x) r =
            rowSum x (r + 1) - rowSum x r
          rw [rowSum_toggle_of_ne h1, rowSum_toggle_of_ne hr]

end BenderKnuth
