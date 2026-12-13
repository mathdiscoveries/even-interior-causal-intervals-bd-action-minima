/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EvenInteriorCausalIntervals

/-! ### Explicit axiom audit for 33 core public declarations in `EvenInteriorCausalIntervals` (separate from the 27 public theorems in `Sanity.lean`) -/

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

-- 11 compared theorems (Challenge.lean / comparator.json)
#print axioms EvenInteriorCausalIntervals.even_interior_causal_intervals_le
#print axioms EvenInteriorCausalIntervals.bd2_and_bd4_action_minima
#print axioms EvenInteriorCausalIntervals.bottleneck_three_layer_sharp_all_n
#print axioms EvenInteriorCausalIntervals.n4_le_mantel_shift
#print axioms EvenInteriorCausalIntervals.even_interior_n3
#print axioms EvenInteriorCausalIntervals.strict_necessity_n_ge_3
#print axioms EvenInteriorCausalIntervals.strict_necessity_transitivity_n3
#print axioms EvenInteriorCausalIntervals.four_layer_ties_iff_six_or_seven
#print axioms EvenInteriorCausalIntervals.even_interior_unique_extremizer_ge8
#print axioms EvenInteriorCausalIntervals.bd2_and_bd4_minima_unique_ge8
#print axioms EvenInteriorCausalIntervals.bottleneck_self_dual_iff_even

-- 13 public auxiliary definitions and theorems
#print axioms EvenInteriorCausalIntervals.bd2_and_bd4_action_minima_of_even_interior_bound
#print axioms EvenInteriorCausalIntervals.Internal.even_interior_bound_step
#print axioms EvenInteriorCausalIntervals.Internal.two_color_k4_free_ordered_edges_le
#print axioms EvenInteriorCausalIntervals.Internal.causalAdj0
#print axioms EvenInteriorCausalIntervals.Internal.causalAdj2
#print axioms EvenInteriorCausalIntervals.Internal.causal_lt_asym
#print axioms EvenInteriorCausalIntervals.Internal.causal_openIntervalCard_ge_one
#print axioms EvenInteriorCausalIntervals.Internal.causalAdj0_triangle_free
#print axioms EvenInteriorCausalIntervals.Internal.causalAdj2_common_nbr_between
#print axioms EvenInteriorCausalIntervals.Internal.causalAdj2_common_nbrs_le_two
#print axioms EvenInteriorCausalIntervals.Internal.causalAdj02_k4_free
#print axioms EvenInteriorCausalIntervals.Internal.causal_ordered_edges_02_eq
#print axioms EvenInteriorCausalIntervals.Internal.even_interior_causal_intervals_ge4
