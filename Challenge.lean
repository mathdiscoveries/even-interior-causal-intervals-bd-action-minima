/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

namespace EvenInteriorCausalIntervals

/-- A finite causal set (strict partial order) on `Fin n`: irreflexive and transitive. -/
def IsCausalSet {n : ℕ} (lt : Fin n → Fin n → Bool) : Prop :=
  (∀ x, lt x x = false) ∧ (∀ x y z, lt x y = true → lt y z = true → lt x z = true)

/-- Cardinality of the open Alexandrov causal interval `(x, y) = {z : x < z < y}`. -/
def openIntervalCard {n : ℕ} (lt : Fin n → Fin n → Bool) (x y : Fin n) : ℕ :=
  (Finset.univ.filter fun z => lt x z && lt z y).card

/-- Abundance `N_{k+2}(P)` of causal pairs `x < y` whose open Alexandrov interval `(x, y)`
has cardinality `k` (equivalently, `(k + 2)`-element inclusive order intervals, matching
Benincasa–Dowker 2010 `N_{k+1}` via a one-step index shift).
In particular: `intervalCount lt 0 = N₂` (BD `N₁`, Hasse covering links),
`intervalCount lt 1 = N₃` (BD `N₂`, pairs with a 1-element open interval),
`intervalCount lt 2 = N₄` (BD `N₃`, pairs with a 2-element open interval — counting both
2-element open diamonds and 4-chains), and
`intervalCount lt 3 = N₅` (BD `N₄`, pairs with a 3-element open interval). -/
def intervalCount {n : ℕ} (lt : Fin n → Fin n → Bool) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n =>
    lt p.1 p.2 && decide (openIntervalCard lt p.1 p.2 = k)).card

/-- Dimensionless unnormalized two-dimensional Benincasa–Dowker causal-set action
`S_BD^(2)(P) = n - 2 N₂ + 4 N₃ - 2 N₄` (Benincasa–Dowker 2010 eq. (13) up to overall
positive normalization constant, with `N_{k+2}` = BD `N_{k+1}`). -/
def bdAction2 {n : ℕ} (lt : Fin n → Fin n → Bool) : ℤ :=
  (n : ℤ) - 2 * (intervalCount lt 0 : ℤ) + 4 * (intervalCount lt 1 : ℤ) -
    2 * (intervalCount lt 2 : ℤ)

/-- Dimensionless unnormalized four-dimensional Benincasa–Dowker causal-set action
`S_BD^(4)(P) = n - N₂ + 9 N₃ - 16 N₄ + 8 N₅` (Benincasa–Dowker 2010 eq. (14) up to overall
positive normalization constant, with `N_{k+2}` = BD `N_{k+1}`). -/
def bdAction4 {n : ℕ} (lt : Fin n → Fin n → Bool) : ℤ :=
  (n : ℤ) - (intervalCount lt 0 : ℤ) + 9 * (intervalCount lt 1 : ℤ) -
    16 * (intervalCount lt 2 : ℤ) + 8 * (intervalCount lt 3 : ℤ)

/-- Layer index (`0` = bottom, `1` = 2-element middle bottleneck, `2` = top) for an extremal
3-layer causal set of layer sizes `(⌊(n - 2)/2⌋, 2, ⌈(n - 2)/2⌉)`. -/
def bottleneckLayer (n : ℕ) (i : Fin n) : ℕ :=
  if i.val < (n - 2) / 2 then 0 else if i.val < (n - 2) / 2 + 2 then 1 else 2

/-- Strict partial order of an extremal 3-layer causal diamond bottleneck
`(⌊(n - 2)/2⌋, 2, ⌈(n - 2)/2⌉)`. -/
def bottleneckLt (n : ℕ) (x y : Fin n) : Bool :=
  decide (bottleneckLayer n x < bottleneckLayer n y)

/-- Layer index (`0`, `1`, `2`, `3` from bottom to top) for the complete 4-layer causal set
`Q_{a,d}` on `Fin n` with layer sizes `(a, 2, 2, d)`, where `d = n - 4 - a`. -/
def fourLayerLayer (n a : ℕ) (i : Fin n) : ℕ :=
  if i.val < a then 0 else if i.val < a + 2 then 1 else if i.val < a + 4 then 2 else 3

/-- Strict partial order of the complete 4-layer causal set `Q_{a,d}` with layer sizes
`(a, 2, 2, n - 4 - a)`: `x < y` iff the layer of `x` is strictly below the layer of `y`. -/
def fourLayerLt (n a : ℕ) (x y : Fin n) : Bool :=
  decide (fourLayerLayer n a x < fourLayerLayer n a y)

/-- Sharp finite-poset bound on even-interior causal intervals (`n ≥ 3`):
`N₂(P) + N₄(P) ≤ ⌊n² / 4⌋ + n - 3` (BD 2010 notation: `N₁ + N₃ ≤ ⌊n² / 4⌋ + n - 3`). -/
theorem even_interior_causal_intervals_le
    (n : ℕ) (hn : 3 ≤ n)
    (lt : Fin n → Fin n → Bool) (hP : IsCausalSet lt) :
    intervalCount lt 0 + intervalCount lt 2 ≤ n * n / 4 + n - 3 := by
  sorry

/-- Unconditional sharp global lower bounds on both the 2D and 4D dimensionless
Benincasa–Dowker causal-set actions for every finite causal set of size `n ≥ 3`. -/
theorem bd2_and_bd4_action_minima
    (n : ℕ) (hn : 3 ≤ n)
    (lt : Fin n → Fin n → Bool) (hP : IsCausalSet lt) :
    -2 * (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) - 3 * (n : ℤ) + 8 ≤ bdAction2 lt ∧
    -16 * (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) - (n : ℤ) + 4 ≤ bdAction4 lt := by
  sorry

/-- Universal sharpness for all `n ≥ 3`: an extremal 3-layer causal diamond bottleneck
`(⌊(n - 2)/2⌋, 2, ⌈(n - 2)/2⌉)` is a valid causal set attaining exact equality in
`N₂ + N₄`, `bdAction2`, and `bdAction4` simultaneously, with `N₄ = ⌊(n - 2)² / 4⌋`
(not unique in general: for example, dual 3-layer orders `(1, 2, 2)` and `(2, 2, 1)` tie at
`n = 5`, and complete 4-layer orders `(a, 2, 2, d)` with `a, d ≥ 1` attain all three bounds iff
`n = 6` or `n = 7`; see `four_layer_ties_iff_six_or_seven`). -/
theorem bottleneck_three_layer_sharp_all_n (n : ℕ) (hn : 3 ≤ n) :
    IsCausalSet (bottleneckLt n) ∧
    intervalCount (bottleneckLt n) 0 + intervalCount (bottleneckLt n) 2 = n * n / 4 + n - 3 ∧
    bdAction2 (bottleneckLt n) = -2 * (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) - 3 * (n : ℤ) + 8 ∧
    bdAction4 (bottleneckLt n) = -16 * (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) - (n : ℤ) + 4 ∧
    intervalCount (bottleneckLt n) 2 = (n - 2) * (n - 2) / 4 := by
  sorry

/-- Four-layer equality characterization: for `a ≥ 1` and `d = n - 4 - a ≥ 1`,
the complete 4-layer causal set `Q_{a,d}` with layer sizes `(a, 2, 2, d)` has
`N₂ = 2(n - 2)`, `N₃ = 0`, `N₄ = 2(n - 4)`, `N₅ = 0`, `N₆ = a d`, hence `N₂ + N₄ = 4n - 12`,
`bdAction2 = 24 - 7n` and `bdAction4 = 132 - 33n`; within this 4-layer family with positive end
layers, `Q_{a,d}` attains equality in `N₂ + N₄`, `bdAction2` and `bdAction4` simultaneously iff
`n = 6` or `n = 7`. -/
theorem four_layer_ties_iff_six_or_seven (n a : ℕ) (ha : 1 ≤ a) (hd : a + 5 ≤ n) :
    IsCausalSet (fourLayerLt n a) ∧
    intervalCount (fourLayerLt n a) 0 = 2 * (n - 2) ∧
    intervalCount (fourLayerLt n a) 1 = 0 ∧
    intervalCount (fourLayerLt n a) 2 = 2 * (n - 4) ∧
    intervalCount (fourLayerLt n a) 3 = 0 ∧
    intervalCount (fourLayerLt n a) 4 = a * (n - 4 - a) ∧
    intervalCount (fourLayerLt n a) 0 + intervalCount (fourLayerLt n a) 2 = 4 * n - 12 ∧
    bdAction2 (fourLayerLt n a) = 24 - 7 * (n : ℤ) ∧
    bdAction4 (fourLayerLt n a) = 132 - 33 * (n : ℤ) ∧
    ((intervalCount (fourLayerLt n a) 0 + intervalCount (fourLayerLt n a) 2 =
        n * n / 4 + n - 3 ∧
      bdAction2 (fourLayerLt n a) = -2 * (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) - 3 * (n : ℤ) + 8 ∧
      bdAction4 (fourLayerLt n a) = -16 * (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) - (n : ℤ) + 4) ↔
      (n = 6 ∨ n = 7)) := by
  sorry

/-- Sharp bound on pairs with a 2-element open interval (`n ≥ 2`):
`N₄(P) ≤ ⌊(n - 2)² / 4⌋`. -/
theorem n4_le_mantel_shift (n : ℕ) (hn : 2 ≤ n)
    (lt : Fin n → Fin n → Bool) (hP : IsCausalSet lt) :
    intervalCount lt 2 ≤ (n - 2) * (n - 2) / 4 := by
  sorry

/-- Direct `n = 3` base case: every 3-element causal set satisfies `N₂ + N₄ ≤ 2`. -/
theorem even_interior_n3
    (lt : Fin 3 → Fin 3 → Bool) (hP : IsCausalSet lt) :
    intervalCount lt 0 + intervalCount lt 2 ≤ 2 := by
  sorry

/-- Strict necessity of `n ≥ 3`: the 2-element chain on `Fin 2` has `N₂ + N₄ = 1 > 0`. -/
theorem strict_necessity_n_ge_3 :
    let lt : Fin 2 → Fin 2 → Bool := fun x y => decide (x.val < y.val)
    IsCausalSet lt ∧ 2 * 2 / 4 + 2 - 3 < intervalCount lt 0 + intervalCount lt 2 := by
  sorry

/-- Strict necessity of poset transitivity: the irreflexive asymmetric directed 3-cycle
on `Fin 3` satisfies `N₂ + N₄ = 3 > 2`. -/
theorem strict_necessity_transitivity_n3 :
    let cyc : Fin 3 → Fin 3 → Bool := fun x y =>
      (x.val = 0 && y.val = 1) || (x.val = 1 && y.val = 2) || (x.val = 2 && y.val = 0)
    (∀ x, cyc x x = false) ∧
    (∀ x y, cyc x y = true → cyc y x = false) ∧
    3 * 3 / 4 + 3 - 3 < intervalCount cyc 0 + intervalCount cyc 2 := by
  sorry

/-- Uniqueness for `N₂ + N₄` (`n ≥ 8`): every causal set on `Fin n` attaining
`N₂(P) + N₄(P) = ⌊n² / 4⌋ + n - 3` is order-isomorphic to the 3-layer bottleneck
`bottleneckLt n` or its order dual `fun x y => bottleneckLt n y x`. -/
theorem even_interior_unique_extremizer_ge8
    (n : ℕ) (hn : 8 ≤ n)
    (lt : Fin n → Fin n → Bool) (hP : IsCausalSet lt)
    (hEq : intervalCount lt 0 + intervalCount lt 2 = n * n / 4 + n - 3) :
    ∃ e : Equiv.Perm (Fin n),
      (∀ x y, lt (e x) (e y) = bottleneckLt n x y) ∨
      (∀ x y, lt (e x) (e y) = bottleneckLt n y x) := by
  sorry

/-- Uniqueness for both the 2D and 4D Benincasa–Dowker action minima (`n ≥ 8`):
every causal set on `Fin n` attaining the global minimum of `bdAction2` or
the global minimum of `bdAction4` is order-isomorphic to `bottleneckLt n` or its order dual. -/
theorem bd2_and_bd4_minima_unique_ge8
    (n : ℕ) (hn : 8 ≤ n)
    (lt : Fin n → Fin n → Bool) (hP : IsCausalSet lt)
    (hMin : bdAction2 lt = -2 * (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) - 3 * (n : ℤ) + 8 ∨
            bdAction4 lt = -16 * (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) - (n : ℤ) + 4) :
    ∃ e : Equiv.Perm (Fin n),
      (∀ x y, lt (e x) (e y) = bottleneckLt n x y) ∨
      (∀ x y, lt (e x) (e y) = bottleneckLt n y x) := by
  sorry

/-- Exact self-duality characterization (`n ≥ 3`): `bottleneckLt n` is order-isomorphic
to its own order dual iff `Even n` (giving 1 unlabelled isomorphism class for even `n ≥ 8`
and 2 dual classes for odd `n ≥ 9`). -/
theorem bottleneck_self_dual_iff_even (n : ℕ) (hn : 3 ≤ n) :
    (∃ e : Equiv.Perm (Fin n), ∀ x y, bottleneckLt n (e x) (e y) = bottleneckLt n y x) ↔
      Even n := by
  sorry

end EvenInteriorCausalIntervals
