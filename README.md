# Bender–Knuth Involutions in Lean 4

This project formalizes Bender–Knuth involutions on Gelfand–Tsetlin patterns in Lean 4 with Mathlib `v4.33.0`. It proves Kostka symmetry by an explicit bijection and shows that promotion is a bijection that rotates the weight.
[CSCI_1715_Presentation.pdf](CSCI_1715_Presentation.pdf) is a six-slide visual companion.

## The idea in one example

A semistandard Young tableau of shape $\lambda$ fills the boxes of $\lambda$ with entries in $1, \dots, N$. Rows increase weakly and columns increase strictly. Its weight $\alpha = (\alpha_1, \dots, \alpha_N)$ records how
often each entry occurs. The Kostka number $K_{\lambda,\alpha}$ counts tableaux of this shape and weight. Why does swapping $\alpha_k$ and $\alpha_{k+1}$ leave the count unchanged?

Take $\lambda = (3, 1)$ and $N = 2$. Here is `worked_pat` from `Examples.lean` and slide 6, alongside its image under $t_1$.

```text
Tableau      1 2 2       t_1       1 1 1
             2           --->      2

GT pattern   3 1                   3 1
              1                     3

Weight       (1, 3)                (3, 1)
```

To read the Gelfand–Tsetlin (GT) triangle, keep just the boxes with entries $\le r$ for each $r = 1, \dots, N$. Their shape gives row $r$, with the full shape $\lambda$ at row $N$. Start with an empty row $0$. To recover the
tableau, label each box added at step $r$ with $r$. If $|\text{row } r|$ is the sum of row $r$, then $|\text{row } 0| = 0$ and

$$
\mathrm{wt}_r = |\text{row } r| - |\text{row } (r-1)|.
$$

In the example, row $1$ of the triangle has just one entry. It can range from $1$ to $3$, so reflecting it in $[1, 3]$ sends $1$ to $1 + 3 - 1 = 3$.

In general, positions start at $j = 0$, and consecutive rows satisfy the interlacing inequalities

$$
x_{r+1, j+1} \le x_{r, j} \le x_{r+1, j}.
$$

Fix $1 \le k < N$. For each $j = 0, \dots, k - 1$, the two neighboring rows give the bounds

$$
U_j = \min(x_{k+1, j}, x_{k-1, j-1}) \quad (j > 0), \qquad L_j = \max(x_{k+1, j+1}, x_{k-1, j}).
$$

At $j = 0$, use $U_0 = x_{k+1, 0}$. At $j = k - 1$, zero-padding in a valid pattern gives $L_{k-1} = \max(x_{k+1, k}, 0)$. Both rules apply when $k = 1$. The toggle $t_k$ reflects each entry of row $k$ by $x_{k, j} \mapsto L_j + U_j - x_{k, j}$
and leaves every other row alone.

Lean proves the weight-swapping bijection and promotion directly on GT patterns. The tableau correspondence, counting the finite fibres, and the fact that adjacent swaps generate all permutations are the informal steps from
these bijections to Kostka symmetry.

## Modeling GT patterns in Lean

```lean
abbrev Pat := ℕ → ℕ → ℤ

abbrev Interlace (N : ℕ) (x : Pat) : Prop :=
  ∀ r < N, ∀ j < r, x (r + 1) (j + 1) ≤ x r j ∧ x r j ≤ x (r + 1) j

structure Valid (N : ℕ) (x : Pat) : Prop where
  interlace : Interlace N x
  nonneg : ∀ r ≤ N, ∀ j < r, 0 ≤ x r j
  zero : ∀ r j, (N < r ∨ r ≤ j) → x r j = 0

def upper (x : Pat) (k : ℕ) : ℕ → ℤ
  | 0 => x (k + 1) 0
  | j + 1 => min (x (k + 1) (j + 1)) (x (k - 1) j)

def lower (x : Pat) (k j : ℕ) : ℤ :=
  max (x (k + 1) (j + 1)) (x (k - 1) j)

def toggle (k : ℕ) (x : Pat) : Pat := fun r j =>
  if r = k ∧ j < k then upper x k j + lower x k j - x r j else x r j
```

In `Defs.lean`, `toggle` replaces the separate rules for paired and free entries in a tableau with a single reflection formula. For patterns themselves, `Pat` uses a total function instead of Mathlib tableaux, `Fin`-indexed rows, or lists. This avoids casts
between row lengths, and `funext` reduces pattern equality to checking each entry. `Valid` is a three-field structure, while the shape constraint `x N = lam` stays separate. For $k < N$, the guard `r = k ∧ j < k` in `toggle` leaves all the padding untouched.

Subtraction in `ℕ` would truncate $L + U - x$ unless $x \le L + U$. In `ℤ` it is exact, so `toggle_toggle` holds on every raw pattern for $k \ge 1$. The cost is an explicit `Valid.nonneg` field. Matching on `j` in `upper`
avoids subtracting one from zero. In `lower` a single `max` suffices because `Valid.zero` gives $x_{k-1, k-1} = 0$ at the right edge.

Both `Pat` and `Interlace` are transparent abbreviations (`abbrev`). Lean can find instances for functions into $\mathbb{Z}$ and use `decide` for small interlacing checks in `Examples.lean`. The weight `wt x : ℕ → ℤ` is also
total. By definition `wt x 0 = 0`, and for a valid pattern the extra value at $N + 1$ is the negative of the shape size, which swaps with $1 \le k < N$ never touch.

## What is proved

All declarations are in `namespace BenderKnuth`.

### 1. Involution and validity (`Local.lean`, `Valid.lean`)

```lean
theorem toggle_toggle {k : ℕ} (hk : 1 ≤ k) (x : Pat) :
    toggle k (toggle k x) = x

theorem valid_toggle {N k : ℕ} {x : Pat} (hx : Valid N x) (hkN : k < N) :
    Valid N (toggle k x)
```

For `toggle_toggle`, the only hypothesis is $1 \le k$. There is no need for validity or even a size $N$. The bounds read only rows $k \pm 1$, so `upper_toggle` and `lower_toggle` show that both reflections use the same
interval. Then `ring` simplifies $U + L - (U + L - x)$ to $x$.

The proof of `valid_toggle` needs `Valid N x` and $k < N$ but allows $k = 0$. By `reflect_mem` and `toggle_mem`, each reflected entry stays in its interval. For interlacing, either $r = k$, $r + 1 = k$, or neither row changes.
In the first two cases `linarith` combines the interval bounds. Nonnegativity and zero-padding follow by the same distinction between changed and unchanged rows.

### 2. Swapping adjacent weights (`Weight.lean`)

```lean
theorem wt_toggle {N k : ℕ} {x : Pat} (hx : Valid N x) (hk : 1 ≤ k) (hkN : k < N) :
    wt (toggle k x) = wt x ∘ Equiv.swap k (k + 1)
```

The trick is to pair $U_{j+1}$ with $L_j$ for $0 \le j < k - 1$. They take the minimum and maximum of the same two entries, $p = x_{k+1, j+1}$ and $q = x_{k-1, j}$. Since $\min(p, q) + \max(p, q) = p + q$, only
$U_0 = x_{k+1, 0}$ and $L_{k-1} = x_{k+1, k}$ remain unmatched. Thus the bounds sum to $|\text{row } (k+1)| + |\text{row } (k-1)|$ by `sum_upper_lower`. Subtracting the old row sum gives

$$
|\text{new row } k| = |\text{row } (k+1)| + |\text{row } (k-1)| - |\text{row } k|.
$$

Taking differences with the neighboring rows now exchanges $\mathrm{wt}_k$ and $\mathrm{wt}_{k+1}$. Surprisingly, the proof never uses interlacing. It uses just $x_{k-1, k-1} = 0$ and $x_{k+1, k} \ge 0$ to simplify the last
lower bound. In `Examples.lean`, `junk_pat` breaks the first condition and `neg_pat` breaks the second. The sum identity fails in both. The swap also fails in general at $k = 0$, since the empty row never changes.

### 3. Kostka symmetry (`Kostka.lean`)

```lean
abbrev Fibre (N : ℕ) (lam α : ℕ → ℤ) : Type :=
  {x : Pat // Valid N x ∧ x N = lam ∧ wt x = α}

def toggleEquiv {N k : ℕ} {lam α : ℕ → ℤ} (hk : 1 ≤ k) (hkN : k < N) :
    Fibre N lam α ≃ Fibre N lam (α ∘ Equiv.swap k (k + 1))
```

A fibre collects all valid patterns with a given shape and weight. An `Equiv` gives the actual matching between patterns, which is stronger than an equality of `Finset.card` values and avoids setting up finiteness and
decidability. Even an impossible weight $\alpha$ works, since both fibres are then empty.

The two directions use the same toggle. The lemma `toggle_fibre` bundles validity, the unchanged shape at row $N$, and `wt_toggle`. On the way back, `comp_swap_swap` restores the original weight function. The proof of
`toggle_toggle` supplies both `left_inv` and `right_inv` on the patterns themselves.

### 4. Promotion (`Promotion.lean`)

```lean
def rot : ℕ → Equiv.Perm ℕ
  | 0 => 1
  | n + 1 => rot n * Equiv.swap (n + 1) (n + 2)

def promo : ℕ → Pat → Pat
  | 0, x => x
  | n + 1, x => toggle (n + 1) (promo n x)
```

```lean
def promoEquiv {N n : ℕ} {lam α : ℕ → ℤ} (hn : n < N) :
    Fibre N lam α ≃ Fibre N lam (α ∘ rot n)

def fullPromoEquiv {N : ℕ} {lam α : ℕ → ℤ} (hN : 0 < N) :
    Fibre N lam α ≃ Fibre N lam (α ∘ rot (N - 1)) :=
  promoEquiv (Nat.sub_lt hN Nat.one_pos)

theorem wt_promo {N n : ℕ} {x : Pat} (hx : Valid N x) (hn : n < N) :
    wt (promo n x) = wt x ∘ rot n

theorem wt_promo_of_le {n i : ℕ} {x : Pat} (hx : Valid (n + 1) x) (h1 : 1 ≤ i) (h2 : i ≤ n) :
    wt (promo n x) i = wt x (i + 1)

theorem wt_promo_last {n : ℕ} {x : Pat} (hx : Valid (n + 1) x) :
    wt (promo n x) (n + 1) = wt x 1
```

Promotion applies $t_1$ through $t_n$ in order. Each step adds the corresponding adjacent swap to `rot`. One induction on $n$ using `toggle_fibre` proves `promo_fibre`. For $n < N$, this gives `promoEquiv` with validity inside
`Fibre`, and `wt_promo` for any `Valid N x`. For $N > 0$, `fullPromoEquiv` takes $n = N - 1$. The inverse `unpromo n` runs the toggles in reverse, and its weight needs no second induction: applying `wt_promo` to `unpromo n y` and using `promo n (unpromo n y) = y` leaves `rot n` to cancel.

Separate induction arguments on $n$ compute the action of `rot n`. For `Valid (n + 1) x`, position $i$ receives the old weight at $i + 1$ for $1 \le i \le n$, and position $n + 1$ receives the old weight at $1$. Full promotion
therefore shifts the weight to the left.

$$
(\alpha_1, \alpha_2, \dots, \alpha_N) \mapsto (\alpha_2, \dots, \alpha_N, \alpha_1).
$$

## Building and files

```bash
lake exe cache get
lake build
```

The seven files live in `BenderKnuth/`.

- `Defs.lean` - Defines patterns, toggles, weights, and promotion.
- `Examples.lean` - Concrete examples tested with `#eval` and `decide`.
- `Local.lean` - Proves the entrywise identities and involution.
- `Valid.lean` - Proves that toggles preserve validity.
- `Weight.lean` - Proves the row sum identity and weight swap.
- `Kostka.lean` - Constructs the bijection between fibres.
- `Promotion.lean` - Proves bijectivity and the cyclic shift.

## Future work

A `Fintype` instance for each fibre would make it possible to count patterns on both sides of `toggleEquiv`. Extending the resulting equality to arbitrary permutations would give Kostka symmetry in counting form and hence symmetry of Schur
polynomials.

For birational toggles on positive reals, replace $(\max, \min, +, -)$ with $(+, \text{parallel sum } ab/(a+b), \times, \div)$. Reflection becomes $x \mapsto L \cdot U / x$. Formalizing that lift would carry the involution and weight swap over with products in place of sums, with tropicalization recovering the piecewise-linear version proved here.

## References

- E. A. Bender and D. E. Knuth, *Enumeration of plane partitions*,
  J. Combin. Theory Ser. A 13 (1972), 40–54.
- R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Cambridge University
  Press, 1999, §7.10.
- A. D. Berenstein and A. N. Kirillov, *Groups generated by involutions,
  Gelfand–Tsetlin patterns, and combinatorics of Young tableaux*,
  St. Petersburg Math. J. 7 (1996), 77–127.
