/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EvenInteriorCausalIntervals

@[expose] public section

namespace EvenInteriorCausalIntervals.Sanity

open EvenInteriorCausalIntervals

/-! ### Affirmative and negative definition tests (all 9 Challenge definitions shared by `Challenge.lean` and `Defs.lean`) -/

theorem isCausalSet_pos : IsCausalSet (bottleneckLt 3) :=
  (bottleneck_three_layer_sharp_all_n 3 (by decide)).1

theorem isCausalSet_neg : ¬ IsCausalSet (fun (_ _ : Fin 1) => true) := by
  intro h
  have := h.1 0
  contradiction

theorem openIntervalCard_pos :
    openIntervalCard (bottleneckLt 4) ⟨0, by decide⟩ ⟨3, by decide⟩ = 2 := by
  decide

theorem openIntervalCard_neg :
    openIntervalCard (bottleneckLt 4) ⟨0, by decide⟩ ⟨3, by decide⟩ ≠ 0 := by
  decide

theorem intervalCount_pos : intervalCount (bottleneckLt 4) 0 = 4 := by
  decide

theorem intervalCount_neg : intervalCount (bottleneckLt 4) 0 ≠ 0 := by
  decide

theorem bdAction2_pos : bdAction2 (bottleneckLt 4) = -6 := by
  decide

theorem bdAction2_neg : bdAction2 (bottleneckLt 4) ≠ 0 := by
  decide

theorem bdAction4_pos : bdAction4 (bottleneckLt 4) = -16 := by
  decide

theorem bdAction4_neg : bdAction4 (bottleneckLt 4) ≠ 0 := by
  decide

theorem bottleneckLayer_pos : bottleneckLayer 4 ⟨0, by decide⟩ = 0 := by
  decide

theorem bottleneckLayer_neg : bottleneckLayer 4 ⟨0, by decide⟩ ≠ 1 := by
  decide

theorem bottleneckLt_pos :
    bottleneckLt 4 ⟨0, by decide⟩ ⟨3, by decide⟩ = true := by
  decide

theorem bottleneckLt_neg :
    bottleneckLt 4 ⟨3, by decide⟩ ⟨0, by decide⟩ ≠ true := by
  decide

theorem fourLayerLayer_pos : fourLayerLayer 6 1 ⟨5, by decide⟩ = 3 := by
  decide

theorem fourLayerLayer_neg : fourLayerLayer 6 1 ⟨1, by decide⟩ ≠ 0 := by
  decide

theorem fourLayerLt_pos :
    fourLayerLt 6 1 ⟨0, by decide⟩ ⟨5, by decide⟩ = true := by
  decide

theorem fourLayerLt_neg :
    fourLayerLt 6 1 ⟨1, by decide⟩ ⟨2, by decide⟩ ≠ true := by
  decide

/-! ### Hypothesis-satisfiability witnesses for all 9 binder-bearing compared theorems -/

theorem even_interior_causal_intervals_le_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n) (lt : Fin n → Fin n → Bool) (_ : IsCausalSet lt), True :=
  ⟨3, by decide, bottleneckLt 3, isCausalSet_pos, trivial⟩

theorem bd2_and_bd4_action_minima_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n) (lt : Fin n → Fin n → Bool) (_ : IsCausalSet lt), True :=
  ⟨3, by decide, bottleneckLt 3, isCausalSet_pos, trivial⟩

theorem bottleneck_three_layer_sharp_all_n_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True :=
  ⟨3, by decide, trivial⟩

theorem four_layer_ties_iff_six_or_seven_nonvacuous :
    ∃ (n a : ℕ) (_ : 1 ≤ a) (_ : a + 5 ≤ n), True :=
  ⟨6, 1, by decide, by decide, trivial⟩

theorem n4_le_mantel_shift_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (lt : Fin n → Fin n → Bool) (_ : IsCausalSet lt), True :=
  ⟨3, by decide, bottleneckLt 3, isCausalSet_pos, trivial⟩

theorem even_interior_n3_nonvacuous :
    ∃ (lt : Fin 3 → Fin 3 → Bool) (_ : IsCausalSet lt), True :=
  ⟨bottleneckLt 3, isCausalSet_pos, trivial⟩

theorem even_interior_unique_extremizer_ge8_nonvacuous :
    ∃ (n : ℕ) (_ : 8 ≤ n) (lt : Fin n → Fin n → Bool) (_ : IsCausalSet lt)
      (_ : intervalCount lt 0 + intervalCount lt 2 = n * n / 4 + n - 3), True :=
  let h := bottleneck_three_layer_sharp_all_n 8 (by decide)
  ⟨8, by decide, bottleneckLt 8, h.1, h.2.1, trivial⟩

theorem bd2_and_bd4_minima_unique_ge8_nonvacuous :
    ∃ (n : ℕ) (_ : 8 ≤ n) (lt : Fin n → Fin n → Bool) (_ : IsCausalSet lt)
      (_ : bdAction2 lt = -2 * (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) - 3 * (n : ℤ) + 8 ∨
           bdAction4 lt = -16 * (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) - (n : ℤ) + 4), True :=
  let h := bottleneck_three_layer_sharp_all_n 8 (by decide)
  ⟨8, by decide, bottleneckLt 8, h.1, Or.inl h.2.2.1, trivial⟩

theorem bottleneck_self_dual_iff_even_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True :=
  ⟨8, by decide, trivial⟩

end EvenInteriorCausalIntervals.Sanity
