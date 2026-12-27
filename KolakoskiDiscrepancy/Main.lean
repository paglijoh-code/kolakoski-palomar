module

public import KolakoskiDiscrepancy.Statement
public import KolakoskiDiscrepancy.Height

@[expose] public section

/-!
# The results for the sequence defined in the statement

The sequence `kval n = val (k n)` built in `Sequence.lean` satisfies `IsKolakoski`, and it is the
only sequence that does (`eq_kval`). Its discrepancy `D` is the height of `KSys`, so the bounds of
`Rate.lean` apply.
-/

namespace Kolakoski.Internal

open Finset

/-- The constructed sequence with values in `{1, 2}`. -/
def kval (n : ℕ) : ℕ := val (k n)

/-- The first terms are `1, 2, 2, 1, 1, 2, 1, 2, 2, 1`. -/
example : (List.range 10).map kval = [1, 2, 2, 1, 1, 2, 1, 2, 2, 1] := by decide

lemma runStart_kval (m : ℕ) : runStart kval m = P m := by
  induction m with
  | zero => simp [runStart, P_zero]
  | succ m ih =>
    rw [P_succ, ← ih]
    simp [runStart, sum_range_succ, kval]

theorem isKolakoski_kval : IsKolakoski kval := by
  refine ⟨fun n => ?_, fun m i h1 h2 => ?_⟩
  · cases h : k n <;> simp [kval, h]
  · rw [runStart_kval] at h1 h2
    have e := Nat.mod_two_of_bodd m
    rw [kval, k_run h1 h2]
    cases h : m.bodd <;> simp [h] at e <;> simp [Nat.even_iff, e]

lemma runStart_succ (K : ℕ → ℕ) (m : ℕ) : runStart K (m + 1) = runStart K m + K m :=
  sum_range_succ _ _

/-- Every sequence with the defining property is the constructed one. -/
theorem eq_kval {K : ℕ → ℕ} (hK : IsKolakoski K) : K = kval := by
  obtain ⟨h12, hrun⟩ := hK
  obtain ⟨-, hrun'⟩ := isKolakoski_kval
  have pos : ∀ n, 1 ≤ K n := fun n => by rcases h12 n with h | h <;> omega
  have s0 : runStart K 0 = 0 := by simp [runStart]
  have k0 : K 0 = 1 := by
    have := hrun 0 0 (by omega) (by rw [runStart_succ]; have := pos 0; omega)
    simpa using this
  have k1 : K 1 = 2 := by
    have := hrun 1 1 (by rw [runStart_succ]; omega)
      (by rw [runStart_succ, runStart_succ]; have := pos 1; omega)
    simpa using this
  have s2 : runStart K 2 = 3 := by rw [runStart_succ, runStart_succ]; omega
  -- run `m ≥ 2` starts after position `m`
  have late : ∀ m, 2 ≤ m → m < runStart K m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => omega
    | succ m _ ih => rw [runStart_succ]; have := pos m; omega
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have same : ∀ m ≤ n, runStart K m = runStart kval m := fun m hm =>
      sum_congr rfl fun i hi => ih i (by have := mem_range.mp hi; omega)
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · rw [k0]; decide
      · rw [k1]; decide
    · -- the run that contains position `n`
      have hex : ∃ m, n < runStart K (m + 1) := ⟨n, by
        have := late (n + 1) (by omega); omega⟩
      obtain ⟨m, hm1, hm2⟩ : ∃ m, runStart K m ≤ n ∧ n < runStart K (m + 1) := by
        refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
        rcases hf : Nat.find hex with _ | m
        · omega
        · have := Nat.find_min hex (show m < Nat.find hex by omega)
          omega
      have hmn : m < n := by
        by_contra hc
        rcases Nat.lt_or_ge m 2 with h' | h'
        · omega
        · have := late m h'; omega
      rw [hrun m n hm1 hm2,
        hrun' m n (same m hmn.le ▸ hm1) (same (m + 1) hmn ▸ hm2)]

theorem existsUnique : ∃! K : ℕ → ℕ, IsKolakoski K :=
  ⟨kval, isKolakoski_kval, fun _ hK => eq_kval hK⟩

lemma count_succ (c n : ℕ) : (#{i ∈ range (n + 1) | kval i = c} : ℤ) =
    #{i ∈ range n | kval i = c} + if kval n = c then 1 else 0 := by
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
    push_cast
    rfl
  · simp

/-- The discrepancy is the height of `KSys`. -/
lemma D_kval (n : ℕ) : D kval n = RG.KSys.h n := by
  induction n with
  | zero => simp [D, RG.Sys.h_zero]
  | succ n ih =>
    rw [RG.Sys.h_succ, ← ih]
    change D kval (n + 1) = D kval n + RG.sgn (k n)
    rw [D, D, count_succ, count_succ]
    cases h : k n <;> simp [RG.sgn, kval, h] <;> ring

theorem rate {K : ℕ → ℕ} (hK : IsKolakoski K) (N : ℕ) (hN : 2 ≤ N) :
    ∃ p ≤ N, ∃ q ≤ N,
      Real.logb 2 (Real.logb 2 (N : ℝ)) < 6150 * ((D K p - D K q : ℤ) : ℝ) := by
  rw [eq_kval hK]
  simpa only [D_kval] using RG.Sys.rate (S := RG.KSys) RG.K_cplx N hN

theorem unbounded {K : ℕ → ℕ} (hK : IsKolakoski K) (B : ℕ) : ∃ n, (B : ℤ) < |D K n| := by
  rw [eq_kval hK]
  simp only [D_kval]
  obtain ⟨p, -, q, -, hpq⟩ := RG.Sys.range_note (S := RG.KSys) RG.K_cplx (2 * B + 1) (by omega)
  by_contra hc
  push Not at hc
  have a := (abs_le.mp (hc p)).2
  have b := (abs_le.mp (hc q)).1
  push_cast at hpq
  linarith

end Kolakoski.Internal
