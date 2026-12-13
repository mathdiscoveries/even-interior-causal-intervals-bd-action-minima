# `EvenInteriorCausalIntervals` Source Modules

- `Defs.lean`: 9 public tactic-free definitions (`IsCausalSet`, `openIntervalCard`, `intervalCount`, `bdAction2`, `bdAction4`, `bottleneckLayer`, `bottleneckLt`, `fourLayerLayer`, `fourLayerLt`).
- `Sharpness.lean`: universal 3-layer bottleneck equality (`bottleneck_three_layer_sharp_all_n`), the 4-layer equality cases at `n = 6, 7` (`four_layer_ties_iff_six_or_seven`), shifted Mantel bound (`n4_le_mantel_shift`), conditional BD2/BD4 derivation (`bd2_and_bd4_action_minima_of_even_interior_bound`), direct `n = 3` base case (`even_interior_n3`), and strict necessity witnesses (`strict_necessity_n_ge_3`, `strict_necessity_transitivity_n3`).
- `TwoColorInduction.lean`: hereditary 2-color `K₄`-free minimum-degree induction establishing `N₂(P) + N₄(P) ≤ ⌊n²/4⌋ + n - 3` for all `n ≥ 4`.
- `Main.lean`: main theorem `even_interior_causal_intervals_le` (`n ≥ 3`) and unconditional `bd2_and_bd4_action_minima`.
- `Sanity.lean`: 24 public sanity/non-vacuity theorems (18 definition tests + 6 hypothesis-satisfiability witnesses).
- `Verify.lean`: explicit `#print axioms` audit querying 19 declarations in the core library (9 definitions, 8 compared theorems, and 2 auxiliary theorems; separate from the 24 public theorems in `Sanity.lean`).
