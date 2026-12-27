module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# The discrepancy of the Kolakoski sequence is unbounded

The Kolakoski sequence is the sequence over `{1, 2}` that begins with 1 and is its own sequence of
run lengths. This file defines it, defines its discrepancy `D(n)` (the number of 2s minus the number
of 1s among the first `n` terms), and states three results: the sequence exists and is unique; the
range of `D` on `{0, …, N}` is greater than `log₂ log₂ N / 6150` for every `N ≥ 2`; and `D` is
unbounded. The proofs are in `Solution.lean`.
-/

namespace Kolakoski

open Finset

/-- The position at which run number `m` starts, if the run lengths are `K 0, K 1, K 2, …`:
the sum `K 0 + ⋯ + K (m - 1)`. Runs and positions are numbered from 0. -/
def runStart (K : ℕ → ℕ) (m : ℕ) : ℕ := ∑ i ∈ range m, K i

/-- `K` is the Kolakoski sequence `1, 2, 2, 1, 1, 2, 1, 2, 2, 1, …` with terms numbered from 0:
the sequence of 1s and 2s that begins with 1 and is its own sequence of run lengths.

In detail, every term is 1 or 2. For every `m`, run number `m` has length `K m`, that is, it
occupies the positions `runStart K m ≤ i < runStart K (m + 1)`. The runs alternate between the
letters, starting with 1: run `m` consists of 1s if `m` is even and of 2s if `m` is odd. -/
def IsKolakoski (K : ℕ → ℕ) : Prop :=
  (∀ n, K n = 1 ∨ K n = 2) ∧
    ∀ m i, runStart K m ≤ i → i < runStart K (m + 1) → K i = if Even m then 1 else 2

/-- The discrepancy `D(n)`: the number of 2s minus the number of 1s among the first `n` terms
of `K`. -/
def D (K : ℕ → ℕ) (n : ℕ) : ℤ :=
  (#{i ∈ range n | K i = 2} : ℤ) - (#{i ∈ range n | K i = 1} : ℤ)

/-- There is exactly one sequence with the property `IsKolakoski`, so the two theorems below are
about one well-defined sequence. -/
theorem existsUnique_isKolakoski : ∃! K : ℕ → ℕ, IsKolakoski K := by
  sorry

/-- **The rate.** Let `K` be the Kolakoski sequence and `N ≥ 2`. There are `p, q ≤ N` with
`log₂ log₂ N < 6150 (D(p) - D(q))`. Equivalently, the maximum minus the minimum of `D` on
`{0, …, N}` is greater than `log₂ log₂ N / 6150`. -/
theorem K_rate {K : ℕ → ℕ} (hK : IsKolakoski K) (N : ℕ) (hN : 2 ≤ N) :
    ∃ p ≤ N, ∃ q ≤ N,
      Real.logb 2 (Real.logb 2 (N : ℝ)) < 6150 * ((D K p - D K q : ℤ) : ℝ) := by
  sorry

/-- **The discrepancy is unbounded.** For every `B` there is an `n` with `|D(n)| > B`. This says
nothing about the sign of `D(n)`: it is not claimed that `D` is unbounded in both directions. -/
theorem D_unbounded {K : ℕ → ℕ} (hK : IsKolakoski K) (B : ℕ) : ∃ n, (B : ℤ) < |D K n| := by
  sorry

end Kolakoski
