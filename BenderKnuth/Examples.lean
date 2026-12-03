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

end BenderKnuth
