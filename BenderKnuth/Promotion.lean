import BenderKnuth.Kostka

/-!
# Promotion

`promo n` keeps validity and the shape, and rotates the weight by `rot n`.
-/

namespace BenderKnuth

/-- `promo n` maps a fibre into the fibre of the rotated weight. -/
theorem promo_fibre {N n : ℕ} {lam α : ℕ → ℤ} {x : Pat} (hn : n < N)
    (h : Valid N x ∧ x N = lam ∧ wt x = α) :
    Valid N (promo n x) ∧ promo n x N = lam ∧ wt (promo n x) = α ∘ rot n := by
  induction n with
  | zero => exact h
  | succ m ih =>
    have h' := toggle_fibre (by linarith : 1 ≤ m + 1) hn (ih (by linarith))
    rw [Function.comp_assoc, ← Equiv.Perm.coe_mul] at h'
    exact h'

/-- `promo n` maps valid patterns to valid patterns. -/
theorem valid_promo {N n : ℕ} {x : Pat} (hx : Valid N x) (hn : n < N) :
    Valid N (promo n x) :=
  (promo_fibre hn ⟨hx, rfl, rfl⟩).left

/-- `promo n` rotates the weight by `rot n`. -/
theorem wt_promo {N n : ℕ} {x : Pat} (hx : Valid N x) (hn : n < N) :
    wt (promo n x) = wt x ∘ rot n :=
  (promo_fibre hn ⟨hx, rfl, rfl⟩).right.right

/-- `unpromo n` keeps validity and the shape. -/
theorem unpromo_valid_shape {N n : ℕ} {lam : ℕ → ℤ} {y : Pat} (hn : n < N)
    (h : Valid N y ∧ y N = lam) : Valid N (unpromo n y) ∧ unpromo n y N = lam := by
  induction n generalizing y with
  | zero => exact h
  | succ m ih =>
    have h' := toggle_fibre (by linarith : 1 ≤ m + 1) hn ⟨h.left, h.right, rfl⟩
    exact ih (y := toggle (m + 1) y) (by linarith) ⟨h'.left, h'.right.left⟩

/-- `unpromo n` undoes `promo n`. -/
theorem unpromo_promo (n : ℕ) (x : Pat) : unpromo n (promo n x) = x := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [promo, unpromo]
    rw [toggle_toggle (by linarith) (promo m x)]
    exact ih

/-- `promo n` undoes `unpromo n`. -/
theorem promo_unpromo (n : ℕ) (y : Pat) : promo n (unpromo n y) = y := by
  induction n generalizing y with
  | zero => rfl
  | succ m ih =>
    simp only [promo, unpromo]
    rw [ih, toggle_toggle (by linarith) y]

/-- A permutation can be cancelled on the right of `∘`. -/
theorem comp_perm_cancel {f g : ℕ → ℤ} (σ : Equiv.Perm ℕ) (h : f ∘ σ = g ∘ σ) : f = g := by
  funext i
  have hi := congrFun h (σ.symm i)
  rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply] at hi
  exact hi

/-- `promo n` is a bijection between the fibres of `α` and `α ∘ rot n`. -/
def promoEquiv {N n : ℕ} {lam α : ℕ → ℤ} (hn : n < N) :
    Fibre N lam α ≃ Fibre N lam (α ∘ rot n) where
  toFun x := ⟨promo n x.val, promo_fibre hn x.property⟩
  invFun y := ⟨unpromo n y.val, by
    have hvs := unpromo_valid_shape hn ⟨y.property.left, y.property.right.left⟩
    have hw : wt (unpromo n y.val) ∘ rot n = α ∘ rot n := by
      rw [← wt_promo hvs.left hn, promo_unpromo]
      exact y.property.right.right
    exact ⟨hvs.left, hvs.right, comp_perm_cancel (rot n) hw⟩⟩
  left_inv x := Subtype.ext (unpromo_promo n x.val)
  right_inv y := Subtype.ext (promo_unpromo n y.val)

/-- Full promotion `promo (N - 1)` is a bijection between the fibres of `α` and `α ∘ rot (N - 1)`. -/
def fullPromoEquiv {N : ℕ} {lam α : ℕ → ℤ} (hN : 0 < N) :
    Fibre N lam α ≃ Fibre N lam (α ∘ rot (N - 1)) :=
  promoEquiv (Nat.sub_lt hN Nat.one_pos)

/-- One step of `rot`: apply the last swap, then `rot m`. -/
theorem rot_succ_apply (m i : ℕ) : rot (m + 1) i = rot m (Equiv.swap (m + 1) (m + 2) i) :=
  rfl

/-- `rot n` fixes `0`. -/
theorem rot_zero_apply (n : ℕ) : rot n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have h1 : 0 < m + 1 := by linarith
    have h2 : 0 < m + 2 := by linarith
    rw [rot_succ_apply, Equiv.swap_apply_of_ne_of_ne h1.ne h2.ne, ih]

/-- `rot n` fixes everything above `n + 1`. -/
theorem rot_apply_of_gt {n i : ℕ} (h : n + 1 < i) : rot n i = i := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have h1 : m + 1 < i := by linarith
    have h2 : m + 2 < i := by linarith
    rw [rot_succ_apply, Equiv.swap_apply_of_ne_of_ne h1.ne' h2.ne', ih h1]

/-- `rot n` sends `n + 1` to `1`. -/
theorem rot_apply_succ (n : ℕ) : rot n (n + 1) = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change rot m (Equiv.swap (m + 1) (m + 2) (m + 2)) = 1
    rw [Equiv.swap_apply_right, ih]

/-- `rot n` sends `i` to `i + 1` for `1 ≤ i ≤ n`. -/
theorem rot_apply_of_le {n i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) : rot n i = i + 1 := by
  induction n with
  | zero =>
    exfalso
    linarith
  | succ m ih =>
    cases lt_or_eq_of_le h2 with
    | inl h =>
      have h3 : i < m + 2 := by linarith
      rw [rot_succ_apply, Equiv.swap_apply_of_ne_of_ne h.ne h3.ne, ih (by linarith)]
    | inr h =>
      have h3 : m + 1 < m + 2 := by linarith
      rw [h, rot_succ_apply, Equiv.swap_apply_left, rot_apply_of_gt h3]

/-- Full promotion moves weight `i + 1` to position `i`, for `1 ≤ i ≤ n`. -/
theorem wt_promo_of_le {n i : ℕ} {x : Pat} (hx : Valid (n + 1) x) (h1 : 1 ≤ i) (h2 : i ≤ n) :
    wt (promo n x) i = wt x (i + 1) := by
  have hn : n < n + 1 := by linarith
  rw [wt_promo hx hn, Function.comp_apply, rot_apply_of_le h1 h2]

/-- Full promotion moves weight `1` to the last position `n + 1`. -/
theorem wt_promo_last {n : ℕ} {x : Pat} (hx : Valid (n + 1) x) :
    wt (promo n x) (n + 1) = wt x 1 := by
  have hn : n < n + 1 := by linarith
  rw [wt_promo hx hn, Function.comp_apply, rot_apply_succ]

end BenderKnuth
