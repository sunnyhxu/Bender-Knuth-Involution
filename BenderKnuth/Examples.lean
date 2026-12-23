import BenderKnuth.Defs

/-!
# Examples

Small-case checks of the definitions in `Defs.lean`, by `#eval` and `decide`.
-/

namespace BenderKnuth

/-- Build a pattern from lists. -/
def ofRows (rows : List (List ℤ)) : Pat :=
  fun r j => (rows.getD r []).getD j 0

/-- Read rows `0, …, N` of a pattern back as lists (row `r` has `r` entries). -/
def toRows (N : ℕ) (x : Pat) : List (List ℤ) :=
  (List.range (N + 1)).map fun r => (List.range r).map (x r)

/-- N = 3, shape λ = (2,1,0), tableau `1 2 / 2`. -/
def ex_pat : Pat := ofRows [[], [1], [2, 1], [2, 1, 0]]

#eval toRows 3 ex_pat      -- expect [[], [1], [2, 1], [2, 1, 0]]
#eval ex_pat 3 2           -- expect 0
#eval ex_pat 2 2           -- expect 0
#eval ex_pat 7 5           -- expect 0

example : toRows 3 ex_pat = [[], [1], [2, 1], [2, 1, 0]] := by decide

/-- Row 1 entry 3 exceeds the entry 2 above it. -/
def bad_pat : Pat := ofRows [[], [3], [2, 1], [2, 1, 0]]

#eval decide (Interlace 3 ex_pat)    -- expect true
#eval decide (Interlace 3 bad_pat)   -- expect false

example : Interlace 3 ex_pat := by decide
example : ¬ Interlace 3 bad_pat := by decide
example : ∀ r ≤ 3, ∀ j < r, 0 ≤ ex_pat r j := by decide

/-- N = 2, shape λ = (3,1), tableau `1 2 2 / 2`. -/
def worked_pat : Pat := ofRows [[], [1], [3, 1]]

#eval (upper worked_pat 1 0, lower worked_pat 1 0)   -- expect (3, 1)
#eval toRows 2 (toggle 1 worked_pat)                 -- expect [[], [3], [3, 1]]

example : toRows 2 (toggle 1 worked_pat) = [[], [3], [3, 1]] := by decide

#eval toRows 3 (toggle 1 ex_pat)    -- expect [[], [2], [2, 1], [2, 1, 0]]
#eval (upper ex_pat 2 0, lower ex_pat 2 0, upper ex_pat 2 1, lower ex_pat 2 1)
                                    -- expect (2, 1, 1, 0)
#eval toRows 3 (toggle 2 ex_pat)    -- expect [[], [1], [1, 0], [2, 1, 0]]

example : toRows 3 (toggle 1 ex_pat) = [[], [2], [2, 1], [2, 1, 0]] := by decide
example : toRows 3 (toggle 2 ex_pat) = [[], [1], [1, 0], [2, 1, 0]] := by decide
example : Interlace 3 (toggle 1 ex_pat) := by decide
example : Interlace 3 (toggle 2 ex_pat) := by decide
example : toRows 3 (toggle 2 (toggle 2 ex_pat)) = toRows 3 ex_pat := by decide

#eval (List.range 4).map (rowSum ex_pat)              -- expect [0, 1, 3, 3]
#eval (List.range 5).map (wt ex_pat)                  -- expect [0, 1, 2, 0, -3]
#eval (List.range 4).map (wt (toggle 1 ex_pat))       -- expect [0, 2, 1, 0]
#eval (List.range 4).map (wt (toggle 2 ex_pat))       -- expect [0, 1, 0, 2]
#eval (List.range 3).map (wt worked_pat)              -- expect [0, 1, 3]
#eval (List.range 3).map (wt (toggle 1 worked_pat))   -- expect [0, 3, 1]

example : (List.range 5).map (wt ex_pat) = [0, 1, 2, 0, -3] := by decide
example : (List.range 4).map (wt (toggle 1 ex_pat)) = [0, 2, 1, 0] := by decide
example : (List.range 4).map (wt (toggle 2 ex_pat)) = [0, 1, 0, 2] := by decide
example : (List.range 6).map (wt (toggle 2 ex_pat)) =
    (List.range 6).map (wt ex_pat ∘ Equiv.swap 2 3) := by decide

#eval (List.range 2).map (upper (toggle 2 ex_pat) 2)   -- expect [2, 1]
#eval (List.range 2).map (lower (toggle 2 ex_pat) 2)   -- expect [1, 0]

example : (List.range 2).map (upper (toggle 2 ex_pat) 2) =
    (List.range 2).map (upper ex_pat 2) := by decide
example : (List.range 2).map (lower (toggle 2 ex_pat) 2) =
    (List.range 2).map (lower ex_pat 2) := by decide

#eval (List.range 4).map (rowSum (toggle 2 ex_pat))   -- expect [0, 1, 1, 3]

example : (List.range 4).map (rowSum (toggle 2 ex_pat)) = [0, 1, 1, 3] := by decide

#eval (List.range 2).map fun j => (lower ex_pat 2 j, ex_pat 2 j, upper ex_pat 2 j)
                                    -- expect [(1, 2, 2), (0, 1, 1)]
#eval (lower ex_pat 1 0, ex_pat 1 0, upper ex_pat 1 0)              -- expect (1, 1, 2)
#eval (lower worked_pat 1 0, worked_pat 1 0, upper worked_pat 1 0)  -- expect (1, 1, 3)
#eval (lower bad_pat 1 0, bad_pat 1 0, upper bad_pat 1 0)           -- expect (1, 3, 2)

example : ∀ k < 3, ∀ j < k, lower ex_pat k j ≤ ex_pat k j ∧
                            ex_pat k j ≤ upper ex_pat k j := by decide
example : ¬ (bad_pat 1 0 ≤ upper bad_pat 1 0) := by decide

#eval (List.range 2).map fun j => (lower ex_pat 2 j, toggle 2 ex_pat 2 j, upper ex_pat 2 j)
                                    -- expect [(1, 1, 2), (0, 0, 1)]
#eval (lower ex_pat 1 0, toggle 1 ex_pat 1 0, upper ex_pat 1 0)
                                    -- expect (1, 2, 2)
#eval (lower worked_pat 1 0, toggle 1 worked_pat 1 0, upper worked_pat 1 0)
                                    -- expect (1, 3, 3)
#eval (lower bad_pat 1 0, toggle 1 bad_pat 1 0, upper bad_pat 1 0)
                                    -- expect (1, 0, 2)

example : ∀ k < 3, ∀ j < k,
    lower ex_pat k j ≤ toggle k ex_pat k j ∧ toggle k ex_pat k j ≤ upper ex_pat k j := by
  decide
example : ¬ (lower bad_pat 1 0 ≤ toggle 1 bad_pat 1 0) := by decide

example : ∀ k < 3, ∀ j < k, upper ex_pat k j ≤ ex_pat (k + 1) j := by decide
example : ∀ k < 3, ∀ j < k, upper bad_pat k j ≤ bad_pat (k + 1) j := by decide

/-- Last entry of row 2 is negative. -/
def neg_pat : Pat := ofRows [[], [0], [0, -1]]

/-- Junk entry `x 0 0 = 5` outside the triangle. -/
def junk_pat : Pat := ofRows [[5], [1], [3, 1]]

#eval (List.range 2).map fun j => upper ex_pat 2 j + lower ex_pat 2 j   -- expect [3, 1]
#eval (List.range 1).map fun j => upper ex_pat 1 j + lower ex_pat 1 j   -- expect [3]
#eval upper worked_pat 1 0 + lower worked_pat 1 0                       -- expect 4
#eval (upper neg_pat 1 0 + lower neg_pat 1 0, rowSum neg_pat 2 + rowSum neg_pat 0)
                                    -- expect (0, -1)
#eval (upper junk_pat 1 0 + lower junk_pat 1 0, rowSum junk_pat 2 + rowSum junk_pat 0)
                                    -- expect (8, 4)

example : ∑ j ∈ Finset.range 2, (upper ex_pat 2 j + lower ex_pat 2 j) =
    rowSum ex_pat 3 + rowSum ex_pat 1 := by decide
example : ∑ j ∈ Finset.range 1, (upper ex_pat 1 j + lower ex_pat 1 j) =
    rowSum ex_pat 2 + rowSum ex_pat 0 := by decide
example : ∑ j ∈ Finset.range 1, (upper worked_pat 1 j + lower worked_pat 1 j) =
    rowSum worked_pat 2 + rowSum worked_pat 0 := by decide
example : ∑ j ∈ Finset.range 1, (upper neg_pat 1 j + lower neg_pat 1 j) ≠
    rowSum neg_pat 2 + rowSum neg_pat 0 := by decide
example : ∑ j ∈ Finset.range 1, (upper junk_pat 1 j + lower junk_pat 1 j) ≠
    rowSum junk_pat 2 + rowSum junk_pat 0 := by decide

#eval (rowSum (toggle 2 ex_pat) 2, rowSum ex_pat 3 + rowSum ex_pat 1 - rowSum ex_pat 2)
                                    -- expect (1, 1)
#eval (rowSum (toggle 1 neg_pat) 1, rowSum neg_pat 2 + rowSum neg_pat 0 - rowSum neg_pat 1)
                                    -- expect (0, -1)
#eval (rowSum (toggle 1 junk_pat) 1, rowSum junk_pat 2 + rowSum junk_pat 0 - rowSum junk_pat 1)
                                    -- expect (7, 3)

example : rowSum (toggle 2 ex_pat) 2 = rowSum ex_pat 3 + rowSum ex_pat 1 - rowSum ex_pat 2 := by
  decide
example : rowSum (toggle 1 ex_pat) 1 = rowSum ex_pat 2 + rowSum ex_pat 0 - rowSum ex_pat 1 := by
  decide
example : rowSum (toggle 1 worked_pat) 1 =
    rowSum worked_pat 2 + rowSum worked_pat 0 - rowSum worked_pat 1 := by decide
example : rowSum (toggle 1 neg_pat) 1 ≠
    rowSum neg_pat 2 + rowSum neg_pat 0 - rowSum neg_pat 1 := by decide

example : ∀ j < 3, toggle 2 ex_pat 3 j = ex_pat 3 j := by decide

#eval (List.range 6).map (rot 3)    -- expect [0, 2, 3, 4, 1, 5]

example : (List.range 5).map (rot 2) = [0, 2, 3, 1, 4] := by decide
example : toRows 3 (promo 2 ex_pat) = [[], [2], [2, 0], [2, 1, 0]] := by decide
example : Interlace 3 (promo 2 ex_pat) := by decide
example : (List.range 5).map (wt (promo 2 ex_pat)) = [0, 2, 0, 1, -3] := by decide
example : (List.range 5).map (wt (promo 2 ex_pat)) =
    (List.range 5).map (wt ex_pat ∘ rot 2) := by decide
example : toRows 3 (unpromo 2 (promo 2 ex_pat)) = toRows 3 ex_pat := by decide
example : toRows 3 (promo 2 (unpromo 2 ex_pat)) = toRows 3 ex_pat := by decide

example : rot 4 0 = 0 := by decide
example : ∀ i < 8, 5 < i → rot 4 i = i := by decide
example : rot 4 5 = 1 := by decide
example : ∀ i < 8, 1 ≤ i → i ≤ 4 → rot 4 i = i + 1 := by decide

end BenderKnuth
