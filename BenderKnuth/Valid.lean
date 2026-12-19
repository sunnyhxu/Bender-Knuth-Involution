import BenderKnuth.Local

/-!
# Validity

A valid pattern lies in its intervals, and `toggle k` keeps patterns valid.
-/

namespace BenderKnuth

/-- In a valid pattern, each entry of row `k` is at least its lower bound. -/
theorem lower_le {N k j : ℕ} {x : Pat} (hx : Valid N x) (hkN : k < N) (hj : j < k) :
    lower x k j ≤ x k j := by
  cases k with
  | zero => simp at hj
  | succ m =>
    simp only [lower, Nat.add_sub_cancel]
    apply max_le (hx.interlace (m + 1) hkN j hj).left
    cases (Nat.le_of_lt_succ hj).lt_or_eq with
    | inl hjm => exact (hx.interlace m (by linarith) j hjm).right
    | inr hjm =>
      rw [hjm, hx.zero m m (Or.inr le_rfl)]
      exact hx.nonneg (m + 1) hkN.le m (Nat.lt_succ_self m)

/-- In a valid pattern, each entry of row `k` is at most its upper bound. -/
theorem le_upper {N k j : ℕ} {x : Pat} (hx : Valid N x) (hkN : k < N) (hj : j < k) :
    x k j ≤ upper x k j := by
  cases j with
  | zero =>
    simp only [upper]
    exact (hx.interlace k hkN 0 hj).right
  | succ j =>
    cases k with
    | zero => simp at hj
    | succ m =>
      simp only [upper, Nat.add_sub_cancel]
      apply le_min (hx.interlace (m + 1) hkN (j + 1) hj).right
      exact (hx.interlace m (by linarith) j (by linarith)).left

/-- In a valid pattern, the toggled entry stays in `[lower, upper]`. -/
theorem toggle_mem {N k j : ℕ} {x : Pat} (hx : Valid N x) (hkN : k < N) (hj : j < k) :
    lower x k j ≤ toggle k x k j ∧ toggle k x k j ≤ upper x k j := by
  rw [toggle_apply hj]
  exact reflect_mem (lower_le hx hkN hj) (le_upper hx hkN hj)

/-- `upper x k j` is at most the entry above it. -/
theorem upper_le_succ (x : Pat) (k j : ℕ) : upper x k j ≤ x (k + 1) j := by
  cases j with
  | zero => simp [upper]
  | succ j =>
    simp only [upper]
    exact min_le_left _ _

/-- In a valid pattern, `toggle k` keeps interlacing. -/
theorem interlace_toggle {N k : ℕ} {x : Pat} (hx : Valid N x) (hkN : k < N) :
    Interlace N (toggle k x) := by
  intro r hr j hj
  cases eq_or_ne r k with
  | inl hrk =>
    rw [hrk] at hj
    rw [hrk]
    simp only [toggle_of_ne (Nat.succ_ne_self k)]
    have hm := toggle_mem hx hkN hj
    have h1 : x (k + 1) (j + 1) ≤ lower x k j := le_max_left _ _
    have h2 := upper_le_succ x k j
    exact ⟨by linarith [hm.left], by linarith [hm.right]⟩
  | inr hrk =>
    cases eq_or_ne (r + 1) k with
    | inl hrk' =>
      rw [← hrk'] at hrk hkN
      rw [← hrk']
      simp only [toggle_of_ne hrk]
      have hm1 := toggle_mem hx hkN (show j + 1 < r + 1 by linarith)
      have hm0 := toggle_mem hx hkN (show j < r + 1 by linarith)
      have h1 : upper x (r + 1) (j + 1) ≤ x r j := by
        simp only [upper, Nat.add_sub_cancel]
        exact min_le_right _ _
      have h2 : x r j ≤ lower x (r + 1) j := by
        simp only [lower, Nat.add_sub_cancel]
        exact le_max_right _ _
      exact ⟨by linarith [hm1.right], by linarith [hm0.left]⟩
    | inr hrk' =>
      simp only [toggle_of_ne hrk, toggle_of_ne hrk']
      exact hx.interlace r hr j hj

/-- In a valid pattern, `toggle k` keeps entries nonnegative. -/
theorem nonneg_toggle {N k : ℕ} {x : Pat} (hx : Valid N x) (hkN : k < N) :
    ∀ r ≤ N, ∀ j < r, 0 ≤ toggle k x r j := by
  intro r hr j hj
  cases eq_or_ne r k with
  | inl hrk =>
    rw [hrk] at hj
    rw [hrk]
    have hm := toggle_mem hx hkN hj
    have h1 : x (k + 1) (j + 1) ≤ lower x k j := le_max_left _ _
    have h2 := hx.nonneg (k + 1) (by linarith) (j + 1) (by linarith)
    linarith [hm.left]
  | inr hrk =>
    rw [toggle_of_ne hrk]
    exact hx.nonneg r hr j hj

/-- In a valid pattern, `toggle k` keeps entries outside the triangle zero. -/
theorem zero_toggle {N k : ℕ} {x : Pat} (hx : Valid N x) (hkN : k < N) :
    ∀ r j, (N < r ∨ r ≤ j) → toggle k x r j = 0 := by
  intro r j h
  cases eq_or_ne r k with
  | inl hrk =>
    rw [hrk] at h
    rw [hrk]
    cases h with
    | inl hNk =>
      apply False.elim
      linarith
    | inr hkj =>
      rw [toggle_of_le hkj]
      exact hx.zero k j (Or.inr hkj)
  | inr hrk =>
    rw [toggle_of_ne hrk]
    exact hx.zero r j h

/-- `toggle k` maps valid patterns to valid patterns. -/
theorem valid_toggle {N k : ℕ} {x : Pat} (hx : Valid N x) (hkN : k < N) :
    Valid N (toggle k x) :=
  ⟨interlace_toggle hx hkN, nonneg_toggle hx hkN, zero_toggle hx hkN⟩

end BenderKnuth
