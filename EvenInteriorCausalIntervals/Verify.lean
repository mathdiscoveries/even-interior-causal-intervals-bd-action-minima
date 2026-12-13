/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EvenInteriorCausalIntervals

/-! ### Explicit axiom audit for 19 core public declarations in `EvenInteriorCausalIntervals` (separate from the 24 public theorems in `Sanity.lean`) -/

-- 9 public definitions
#print axioms EvenInteriorCausalIntervals.IsCausalSet
#print axioms EvenInteriorCausalIntervals.openIntervalCard
#print axioms EvenInteriorCausalIntervals.intervalCount
#print axioms EvenInteriorCausalIntervals.bdAction2
#print axioms EvenInteriorCausalIntervals.bdAction4
#print axioms EvenInteriorCausalIntervals.bottleneckLayer
#print axioms EvenInteriorCausalIntervals.bottleneckLt
#print axioms EvenInteriorCausalIntervals.fourLayerLayer
#print axioms EvenInteriorCausalIntervals.fourLayerLt

-- 8 compared theorems (Challenge.lean / comparator.json)
#print axioms EvenInteriorCausalIntervals.even_interior_causal_intervals_le
#print axioms EvenInteriorCausalIntervals.bd2_and_bd4_action_minima
#print axioms EvenInteriorCausalIntervals.bottleneck_three_layer_sharp_all_n
#print axioms EvenInteriorCausalIntervals.n4_le_mantel_shift
#print axioms EvenInteriorCausalIntervals.even_interior_n3
#print axioms EvenInteriorCausalIntervals.strict_necessity_n_ge_3
#print axioms EvenInteriorCausalIntervals.strict_necessity_transitivity_n3
#print axioms EvenInteriorCausalIntervals.four_layer_ties_iff_six_or_seven

-- 2 public auxiliary theorems
#print axioms EvenInteriorCausalIntervals.bd2_and_bd4_action_minima_of_even_interior_bound
#print axioms EvenInteriorCausalIntervals.Internal.even_interior_causal_intervals_ge4
