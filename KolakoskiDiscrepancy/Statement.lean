module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# The definitions used in the statement

These are the definitions of `Challenge.lean`, repeated word for word.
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

end Kolakoski
