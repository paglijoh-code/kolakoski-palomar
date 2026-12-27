module

public import KolakoskiDiscrepancy

@[expose] public section

/-!
# Proved solution

The three theorems of `Challenge.lean`, with the same statements, proved from the library
`KolakoskiDiscrepancy`.
-/

namespace Kolakoski

/-- There is exactly one sequence with the property `IsKolakoski`, so the two theorems below are
about one well-defined sequence. -/
theorem existsUnique_isKolakoski : ∃! K : ℕ → ℕ, IsKolakoski K := 
  Internal.existsUnique

/-- **The rate.** Let `K` be the Kolakoski sequence and `N ≥ 2`. There are `p, q ≤ N` with
`log₂ log₂ N < 6150 (D(p) - D(q))`. Equivalently, the maximum minus the minimum of `D` on
`{0, …, N}` is greater than `log₂ log₂ N / 6150`. -/
theorem K_rate {K : ℕ → ℕ} (hK : IsKolakoski K) (N : ℕ) (hN : 2 ≤ N) :
    ∃ p ≤ N, ∃ q ≤ N,
      Real.logb 2 (Real.logb 2 (N : ℝ)) < 6150 * ((D K p - D K q : ℤ) : ℝ) := 
  Internal.rate hK N hN

/-- **The discrepancy is unbounded.** For every `B` there is an `n` with `|D(n)| > B`. This says
nothing about the sign of `D(n)`: it is not claimed that `D` is unbounded in both directions. -/
theorem D_unbounded {K : ℕ → ℕ} (hK : IsKolakoski K) (B : ℕ) : ∃ n, (B : ℤ) < |D K n| := 
  Internal.unbounded hK B

end Kolakoski
