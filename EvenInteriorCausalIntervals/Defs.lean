/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod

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

end EvenInteriorCausalIntervals
