import BenderKnuth.Weight

/-!
# Kostka symmetry

`toggle k` is a bijection between the patterns of weight `α` and of weight
`α ∘ Equiv.swap k (k + 1)`, with the same shape.
-/

namespace BenderKnuth

/-- Valid patterns with shape `lam` and weight `α`. -/
abbrev Fibre (N : ℕ) (lam α : ℕ → ℤ) : Type :=
  {x : Pat // Valid N x ∧ x N = lam ∧ wt x = α}

/-- `toggle k` maps a fibre into the fibre of the swapped weight. -/
theorem toggle_fibre {N k : ℕ} {lam α : ℕ → ℤ} {x : Pat} (hk : 1 ≤ k) (hkN : k < N)
    (h : Valid N x ∧ x N = lam ∧ wt x = α) :
    Valid N (toggle k x) ∧ toggle k x N = lam ∧
      wt (toggle k x) = α ∘ Equiv.swap k (k + 1) := by
  constructor
  · exact valid_toggle h.left hkN
  · constructor
    · funext j
      rw [toggle_of_ne hkN.ne' x j, h.right.left]
    · rw [wt_toggle h.left hk hkN, h.right.right]

/-- Swapping a function's argument twice gives the function back. -/
theorem comp_swap_swap (α : ℕ → ℤ) (a b : ℕ) :
    (α ∘ Equiv.swap a b) ∘ Equiv.swap a b = α := by
  funext i
  rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_self]

/-- `toggle k` is a bijection between the fibres of `α` and `α ∘ Equiv.swap k (k + 1)`. -/
def toggleEquiv {N k : ℕ} {lam α : ℕ → ℤ} (hk : 1 ≤ k) (hkN : k < N) :
    Fibre N lam α ≃ Fibre N lam (α ∘ Equiv.swap k (k + 1)) where
  toFun x := ⟨toggle k x.val, toggle_fibre hk hkN x.property⟩
  invFun y := ⟨toggle k y.val, by
    have h := toggle_fibre hk hkN y.property
    rw [comp_swap_swap] at h
    exact h⟩
  left_inv x := Subtype.ext (toggle_toggle hk x.val)
  right_inv y := Subtype.ext (toggle_toggle hk y.val)

end BenderKnuth
