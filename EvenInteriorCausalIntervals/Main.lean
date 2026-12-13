/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EvenInteriorCausalIntervals.Defs
public import EvenInteriorCausalIntervals.Sharpness
public import EvenInteriorCausalIntervals.TwoColorInduction

@[expose] public section

namespace EvenInteriorCausalIntervals

/-- Sharp finite-poset bound on even-interior causal intervals (`n ≥ 3`):
for every finite causal set (strict partial order) `lt` on `Fin n`,
`N₂(P) + N₄(P) ≤ ⌊n² / 4⌋ + n - 3` (in Benincasa–Dowker 2010 notation,
`N₁ + N₃ ≤ ⌊n² / 4⌋ + n - 3`). -/
theorem even_interior_causal_intervals_le
    (n : ℕ) (hn : 3 ≤ n)
    (lt : Fin n → Fin n → Bool) (hP : IsCausalSet lt) :
    intervalCount lt 0 + intervalCount lt 2 ≤ n * n / 4 + n - 3 := by
  rcases Nat.lt_or_ge n 4 with h | h
  · have hn3 : n = 3 := by omega
    subst hn3
    exact even_interior_n3 lt hP
  · exact Internal.even_interior_causal_intervals_ge4 n h lt hP

/-- Unconditional sharp global lower bounds on both the 2D and 4D dimensionless
Benincasa–Dowker causal-set actions for every finite causal set of size `n ≥ 3`. -/
theorem bd2_and_bd4_action_minima
    (n : ℕ) (hn : 3 ≤ n)
    (lt : Fin n → Fin n → Bool) (hP : IsCausalSet lt) :
    -2 * (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) - 3 * (n : ℤ) + 8 ≤ bdAction2 lt ∧
    -16 * (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) - (n : ℤ) + 4 ≤ bdAction4 lt :=
  bd2_and_bd4_action_minima_of_even_interior_bound n hn lt hP
    (even_interior_causal_intervals_le n hn lt hP)

end EvenInteriorCausalIntervals
