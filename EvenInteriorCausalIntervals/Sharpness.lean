/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EvenInteriorCausalIntervals.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace EvenInteriorCausalIntervals

private lemma bottleneckLayer_le_two (n : ℕ) (i : Fin n) : bottleneckLayer n i ≤ 2 := by
  unfold bottleneckLayer
  split_ifs <;> omega

private lemma bottleneck_card_layer0 (n : ℕ) (hn : 3 ≤ n) :
    (Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 0).card = (n - 2) / 2 := by
  set a := (n - 2) / 2
  have ha : a ≤ n := by omega
  have hEq : (Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 0) =
      Finset.univ.filter (fun i : Fin n => i.val < a) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold bottleneckLayer
    split_ifs with h1 h2
    · exact iff_of_true rfl h1
    · exact iff_of_false (by norm_num) h1
    · exact iff_of_false (by norm_num) h1
  rw [hEq]
  trans (Finset.range a).card
  · refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk
  · exact Finset.card_range a

private lemma bottleneck_card_layer1 (n : ℕ) (hn : 3 ≤ n) :
    (Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 1).card = 2 := by
  set a := (n - 2) / 2
  have h1 : a < n := by omega
  have h2 : a + 1 < n := by omega
  let m0 : Fin n := ⟨a, h1⟩
  let m1 : Fin n := ⟨a + 1, h2⟩
  have hne : m0 ≠ m1 := by
    intro h; have := congrArg Fin.val h; dsimp [m0, m1] at this; omega
  have hEq : (Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 1) = {m0, m1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    unfold bottleneckLayer
    constructor
    · intro h
      by_cases hlt1 : i.val < (n - 2) / 2
      · simp [hlt1] at h
      · by_cases hlt2 : i.val < (n - 2) / 2 + 2
        · have : i.val = a ∨ i.val = a + 1 := by omega
          rcases this with hv | hv
          · left; exact Fin.ext hv
          · right; exact Fin.ext hv
        · simp [hlt1, hlt2] at h
    · rintro (rfl | rfl)
      · dsimp [m0]; split_ifs <;> omega
      · dsimp [m1]; split_ifs <;> omega
  rw [hEq, Finset.card_pair hne]

private lemma bottleneck_card_layer2 (n : ℕ) (hn : 3 ≤ n) :
    (Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 2).card = n - 2 - (n - 2) / 2 := by
  set a := (n - 2) / 2
  have hsum :
      (Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 0).card +
      (Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 1).card +
      (Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 2).card = n := by
    have hdisj01 : Disjoint (Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 0)
        (Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 1) := by
      rw [Finset.disjoint_left]; intro i h0 h1
      simp only [Finset.mem_filter] at h0 h1; omega
    have hdisj012 : Disjoint
        ((Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 0) ∪
         (Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 1))
        (Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 2) := by
      rw [Finset.disjoint_left]; intro i h01 h2
      simp only [Finset.mem_union, Finset.mem_filter] at h01 h2; omega
    have hunion :
        ((Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 0) ∪
         (Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 1)) ∪
        (Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 2) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := bottleneckLayer_le_two n i; omega
    rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj012,
      hunion, Finset.card_fin]
  have h0 := bottleneck_card_layer0 n hn
  have h1 := bottleneck_card_layer1 n hn
  omega

private lemma bottleneck_openCard (n : ℕ) (hn : 3 ≤ n) (x y : Fin n)
    (hlt : bottleneckLayer n x < bottleneckLayer n y) :
    openIntervalCard (bottleneckLt n) x y =
      if bottleneckLayer n x = 0 ∧ bottleneckLayer n y = 2 then 2 else 0 := by
  unfold openIntervalCard bottleneckLt
  have hx := bottleneckLayer_le_two n x
  have hy := bottleneckLayer_le_two n y
  by_cases h02 : bottleneckLayer n x = 0 ∧ bottleneckLayer n y = 2
  · rw [ite_eq_left h02]
    have hEq : (Finset.univ.filter fun z : Fin n =>
        decide (bottleneckLayer n x < bottleneckLayer n z) &&
        decide (bottleneckLayer n z < bottleneckLayer n y)) =
        (Finset.univ.filter fun z : Fin n => bottleneckLayer n z = 1) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      have hz := bottleneckLayer_le_two n z
      omega
    rw [hEq, bottleneck_card_layer1 n hn]
  · rw [ite_eq_right h02]
    have hEq : (Finset.univ.filter fun z : Fin n =>
        decide (bottleneckLayer n x < bottleneckLayer n z) &&
        decide (bottleneckLayer n z < bottleneckLayer n y)) = ∅ := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq, Finset.notMem_empty, iff_false]
      have hz := bottleneckLayer_le_two n z
      omega
    rw [hEq, Finset.card_empty]

private lemma bottleneck_counts (n : ℕ) (hn : 3 ≤ n) :
    intervalCount (bottleneckLt n) 0 = 2 * (n - 2) ∧
    intervalCount (bottleneckLt n) 1 = 0 ∧
    intervalCount (bottleneckLt n) 2 = ((n - 2) / 2) * (n - 2 - (n - 2) / 2) ∧
    intervalCount (bottleneckLt n) 3 = 0 := by
  let L0 := Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 0
  let L1 := Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 1
  let L2 := Finset.univ.filter fun i : Fin n => bottleneckLayer n i = 2
  have hL0 : L0.card = (n - 2) / 2 := bottleneck_card_layer0 n hn
  have hL1 : L1.card = 2 := bottleneck_card_layer1 n hn
  have hL2 : L2.card = n - 2 - (n - 2) / 2 := bottleneck_card_layer2 n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- N₂ = |L0 × L1| + |L1 × L2| = 2 * (n - 2)
    unfold intervalCount
    have hEq : (Finset.univ.filter fun p : Fin n × Fin n =>
        bottleneckLt n p.1 p.2 && decide (openIntervalCard (bottleneckLt n) p.1 p.2 = 0)) =
        (L0 ×ˢ L1) ∪ (L1 ×ˢ L2) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq, Finset.mem_union, Finset.mem_product, L0, L1, L2]
      constructor
      · rintro ⟨hlt, hc⟩
        have hlt' : bottleneckLayer n x < bottleneckLayer n y := of_decide_eq_true hlt
        rw [bottleneck_openCard n hn x y hlt'] at hc
        have hx := bottleneckLayer_le_two n x
        have hy := bottleneckLayer_le_two n y
        split_ifs at hc; omega
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · have hlt' : bottleneckLayer n x < bottleneckLayer n y := by omega
          refine ⟨decide_eq_true hlt', ?_⟩
          rw [bottleneck_openCard n hn x y hlt']; simp [hx, hy]
        · have hlt' : bottleneckLayer n x < bottleneckLayer n y := by omega
          refine ⟨decide_eq_true hlt', ?_⟩
          rw [bottleneck_openCard n hn x y hlt']; simp [hx, hy]
    have hdisj : Disjoint (L0 ×ˢ L1) (L1 ×ˢ L2) := by
      rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter, L0, L1, L2] at h1 h2; omega
    rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      hL0, hL1, hL2]
    omega
  · -- N₃ = 0
    unfold intervalCount
    have hEq : (Finset.univ.filter fun p : Fin n × Fin n =>
        bottleneckLt n p.1 p.2 && decide (openIntervalCard (bottleneckLt n) p.1 p.2 = 1)) = ∅ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq, Finset.notMem_empty, iff_false]
      rintro ⟨hlt, hc⟩
      have hlt' : bottleneckLayer n x < bottleneckLayer n y := of_decide_eq_true hlt
      rw [bottleneck_openCard n hn x y hlt'] at hc
      split_ifs at hc; omega
    rw [hEq, Finset.card_empty]
  · -- N₄ = |L0 × L2|
    unfold intervalCount
    have hEq : (Finset.univ.filter fun p : Fin n × Fin n =>
        bottleneckLt n p.1 p.2 && decide (openIntervalCard (bottleneckLt n) p.1 p.2 = 2)) =
        L0 ×ˢ L2 := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq, Finset.mem_product, L0, L2]
      constructor
      · rintro ⟨hlt, hc⟩
        have hlt' : bottleneckLayer n x < bottleneckLayer n y := of_decide_eq_true hlt
        rw [bottleneck_openCard n hn x y hlt'] at hc
        split_ifs at hc with h02
        exact h02
      · rintro ⟨hx, hy⟩
        have hlt' : bottleneckLayer n x < bottleneckLayer n y := by omega
        refine ⟨decide_eq_true hlt', ?_⟩
        rw [bottleneck_openCard n hn x y hlt']; simp [hx, hy]
    rw [hEq, Finset.card_product, hL0, hL2]
  · -- N₅ = 0
    unfold intervalCount
    have hEq : (Finset.univ.filter fun p : Fin n × Fin n =>
        bottleneckLt n p.1 p.2 && decide (openIntervalCard (bottleneckLt n) p.1 p.2 = 3)) = ∅ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq, Finset.notMem_empty, iff_false]
      rintro ⟨hlt, hc⟩
      have hlt' : bottleneckLayer n x < bottleneckLayer n y := of_decide_eq_true hlt
      rw [bottleneck_openCard n hn x y hlt'] at hc
      split_ifs at hc; omega
    rw [hEq, Finset.card_empty]

private lemma floor_sq_prod (m : ℕ) : (m / 2) * (m - m / 2) = m * m / 4 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h1 : 2 * k / 2 = k := by omega
    have h2 : 2 * k - k = k := by omega
    have h3 : (2 * k) * (2 * k) / 4 = k * k := by
      have : (2 * k) * (2 * k) = 4 * (k * k) := by ring
      rw [this]; omega
    rw [h1, h2, h3]
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : 2 * k + 1 - k = k + 1 := by omega
    have h3 : (2 * k + 1) * (2 * k + 1) / 4 = k * (k + 1) := by
      have : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by ring
      rw [this]; omega
    rw [h1, h2, h3]

private lemma bound_alt_form (n : ℕ) (hn : 3 ≤ n) :
    2 * (n - 2) + (n - 2) * (n - 2) / 4 = n * n / 4 + n - 3 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 2 ≤ k := by omega
    have h2k : 2 ≤ 2 * k := by omega
    have h1 : (2 * k - 2) * (2 * k - 2) = 4 * ((k - 1) * (k - 1)) := by
      have hk1 : 1 ≤ k := by omega
      zify [hk1, h2k]; ring
    have h2 : (2 * k) * (2 * k) = 4 * (k * k) := by ring
    rw [h1, h2]
    have d1 : 4 * ((k - 1) * (k - 1)) / 4 = (k - 1) * (k - 1) := by omega
    have d2 : 4 * (k * k) / 4 = k * k := by omega
    rw [d1, d2]
    have hge : 3 ≤ k * k + 2 * k := by nlinarith
    have hk1 : 1 ≤ k := by omega
    zify [hk1, hge, h2k]
    ring
  · have hk : 1 ≤ k := by omega
    have h2k1 : 2 ≤ 2 * k + 1 := by omega
    have h1 : (2 * k + 1 - 2) * (2 * k + 1 - 2) = 4 * ((k - 1) * k) + 1 := by
      zify [hk, h2k1]; ring
    have h2 : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by ring
    rw [h1, h2]
    have d1 : (4 * ((k - 1) * k) + 1) / 4 = (k - 1) * k := by omega
    have d2 : (4 * (k * (k + 1)) + 1) / 4 = k * (k + 1) := by omega
    rw [d1, d2]
    have hge : 3 ≤ k * (k + 1) + (2 * k + 1) := by nlinarith
    zify [hk, hge, h2k1]
    ring

/-- **Universal sharpness for ALL `n ≥ 3`:**
An extremal 3-layer causal diamond bottleneck `(⌊(n-2)/2⌋, 2, ⌈(n-2)/2⌉)` is a valid causal set
attaining exact equality in the even-interior causal-interval bound, AND simultaneously attains the
exact global minima of both the 2D and 4D Benincasa–Dowker causal-set actions for every `n ≥ 3`,
with `N₄ = ⌊(n - 2)² / 4⌋` (equality in `n4_le_mantel_shift`). -/
theorem bottleneck_three_layer_sharp_all_n (n : ℕ) (hn : 3 ≤ n) :
    IsCausalSet (bottleneckLt n) ∧
    intervalCount (bottleneckLt n) 0 + intervalCount (bottleneckLt n) 2 = n * n / 4 + n - 3 ∧
    bdAction2 (bottleneckLt n) = -2 * (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) - 3 * (n : ℤ) + 8 ∧
    bdAction4 (bottleneckLt n) = -16 * (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) - (n : ℤ) + 4 ∧
    intervalCount (bottleneckLt n) 2 = (n - 2) * (n - 2) / 4 := by
  have hcs : IsCausalSet (bottleneckLt n) := by
    refine ⟨?_, ?_⟩
    · intro x; simp [bottleneckLt]
    · intro x y z hxy hyz
      simp only [bottleneckLt, decide_eq_true_eq] at hxy hyz ⊢
      omega
  rcases bottleneck_counts n hn with ⟨h0, h1, h2, h3⟩
  rw [floor_sq_prod] at h2
  refine ⟨hcs, ?_, ?_, ?_, h2⟩
  · rw [h0, h2]; exact bound_alt_form n hn
  · unfold bdAction2; rw [h0, h1, h2]
    have h2n : 2 ≤ n := by omega
    zify [h2n]; ring
  · unfold bdAction4; rw [h0, h1, h2, h3]
    have h2n : 2 ≤ n := by omega
    zify [h2n]; ring

/-! ### Non-uniqueness at `n = 6, 7`: the complete 4-layer causal set `Q_{a,d}` -/

private lemma card_filter_fin_Ico (n lo hi : ℕ) (h : hi ≤ n) :
    (Finset.univ.filter fun i : Fin n => lo ≤ i.val ∧ i.val < hi).card = hi - lo := by
  rw [← Nat.card_Ico lo hi]
  refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
    exact Finset.mem_Ico.mpr hi'
  · intro i₁ _ i₂ _ h; exact Fin.ext h
  · intro k hk
    rw [Finset.mem_Ico] at hk
    refine ⟨⟨k, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk

private lemma fourLayerLayer_le_three (n a : ℕ) (i : Fin n) : fourLayerLayer n a i ≤ 3 := by
  unfold fourLayerLayer
  split_ifs <;> omega

private lemma fourLayer_card (n a : ℕ) (hd : a + 4 ≤ n) (k : ℕ) (hk : k ≤ 3) :
    (Finset.univ.filter fun i : Fin n => fourLayerLayer n a i = k).card =
      if k = 0 then a else if k = 3 then n - (a + 4) else 2 := by
  have hEq : (Finset.univ.filter fun i : Fin n => fourLayerLayer n a i = k) =
      Finset.univ.filter fun i : Fin n =>
        (if k = 0 then 0 else a + 2 * k - 2) ≤ i.val ∧
          i.val < (if k = 3 then n else a + 2 * k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := i.isLt
    unfold fourLayerLayer
    split_ifs <;> omega
  rw [hEq, card_filter_fin_Ico _ _ _ (by split_ifs <;> omega)]
  split_ifs <;> omega

/-- The open interval between layers `i < j` of `Q_{a,d}` is the union of the (2-element)
layers strictly between them, so it has `2 (j - i - 1)` elements. -/
private lemma fourLayer_openCard (n a : ℕ) (hd : a + 4 ≤ n) (x y : Fin n)
    (hlt : fourLayerLayer n a x < fourLayerLayer n a y) :
    openIntervalCard (fourLayerLt n a) x y =
      2 * (fourLayerLayer n a y - fourLayerLayer n a x - 1) := by
  unfold openIntervalCard fourLayerLt
  have hy := fourLayerLayer_le_three n a y
  have hEq : (Finset.univ.filter fun z : Fin n =>
      decide (fourLayerLayer n a x < fourLayerLayer n a z) &&
      decide (fourLayerLayer n a z < fourLayerLayer n a y)) =
      Finset.univ.filter fun z : Fin n =>
        a + 2 * fourLayerLayer n a x ≤ z.val ∧ z.val < a + 2 * (fourLayerLayer n a y - 1) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq]
    generalize fourLayerLayer n a x = i at hlt ⊢
    generalize fourLayerLayer n a y = j at hlt hy ⊢
    unfold fourLayerLayer
    split_ifs <;> omega
  rw [hEq, card_filter_fin_Ico _ _ _ (by omega)]
  omega

private lemma fourLayer_counts (n a : ℕ) (hd : a + 4 ≤ n) :
    intervalCount (fourLayerLt n a) 0 = 2 * (n - 2) ∧
    intervalCount (fourLayerLt n a) 1 = 0 ∧
    intervalCount (fourLayerLt n a) 2 = 2 * (n - 4) ∧
    intervalCount (fourLayerLt n a) 3 = 0 ∧
    intervalCount (fourLayerLt n a) 4 = a * (n - 4 - a) := by
  let S : ℕ → Finset (Fin n) := fun k =>
    Finset.univ.filter fun i : Fin n => fourLayerLayer n a i = k
  have hS0 : (S 0).card = a := by
    have := fourLayer_card n a hd 0 (by norm_num)
    rw [ite_eq_left rfl] at this; exact this
  have hS1 : (S 1).card = 2 := by
    have := fourLayer_card n a hd 1 (by norm_num)
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)] at this; exact this
  have hS2 : (S 2).card = 2 := by
    have := fourLayer_card n a hd 2 (by norm_num)
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)] at this; exact this
  have hS3 : (S 3).card = n - (a + 4) := by
    have := fourLayer_card n a hd 3 (by norm_num)
    rw [ite_eq_right (by norm_num), ite_eq_left rfl] at this; exact this
  have key : ∀ k, intervalCount (fourLayerLt n a) k =
      (Finset.univ.filter fun p : Fin n × Fin n =>
        fourLayerLayer n a p.1 < fourLayerLayer n a p.2 ∧
        2 * (fourLayerLayer n a p.2 - fourLayerLayer n a p.1 - 1) = k).card := by
    intro k
    unfold intervalCount
    congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hlt, hc⟩
      have hlt' : fourLayerLayer n a x < fourLayerLayer n a y := of_decide_eq_true hlt
      rw [fourLayer_openCard n a hd x y hlt'] at hc
      exact ⟨hlt', hc⟩
    · rintro ⟨hlt, hc⟩
      refine ⟨decide_eq_true hlt, ?_⟩
      rw [fourLayer_openCard n a hd x y hlt]; exact hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- N₂ = |S0 × S1| + |S1 × S2| + |S2 × S3|
    rw [key]
    have hEq : (Finset.univ.filter fun p : Fin n × Fin n =>
        fourLayerLayer n a p.1 < fourLayerLayer n a p.2 ∧
        2 * (fourLayerLayer n a p.2 - fourLayerLayer n a p.1 - 1) = 0) =
        ((S 0 ×ˢ S 1) ∪ (S 1 ×ˢ S 2)) ∪ (S 2 ×ˢ S 3) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_product, S]
      have hx := fourLayerLayer_le_three n a x
      have hy := fourLayerLayer_le_three n a y
      omega
    have hd1 : Disjoint (S 0 ×ˢ S 1) (S 1 ×ˢ S 2) := by
      rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, S] at h1 h2
      omega
    have hd2 : Disjoint ((S 0 ×ˢ S 1) ∪ (S 1 ×ˢ S 2)) (S 2 ×ˢ S 3) := by
      rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and, S] at h1 h2
      omega
    rw [hEq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_product, Finset.card_product, Finset.card_product, hS0, hS1, hS2, hS3]
    omega
  · -- N₃ = 0
    rw [key]
    have hEq : (Finset.univ.filter fun p : Fin n × Fin n =>
        fourLayerLayer n a p.1 < fourLayerLayer n a p.2 ∧
        2 * (fourLayerLayer n a p.2 - fourLayerLayer n a p.1 - 1) = 1) = ∅ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hEq, Finset.card_empty]
  · -- N₄ = |S0 × S2| + |S1 × S3|
    rw [key]
    have hEq : (Finset.univ.filter fun p : Fin n × Fin n =>
        fourLayerLayer n a p.1 < fourLayerLayer n a p.2 ∧
        2 * (fourLayerLayer n a p.2 - fourLayerLayer n a p.1 - 1) = 2) =
        (S 0 ×ˢ S 2) ∪ (S 1 ×ˢ S 3) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_product, S]
      have hx := fourLayerLayer_le_three n a x
      have hy := fourLayerLayer_le_three n a y
      omega
    have hd1 : Disjoint (S 0 ×ˢ S 2) (S 1 ×ˢ S 3) := by
      rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, S] at h1 h2
      omega
    rw [hEq, Finset.card_union_of_disjoint hd1, Finset.card_product, Finset.card_product,
      hS0, hS1, hS2, hS3]
    omega
  · -- N₅ = 0
    rw [key]
    have hEq : (Finset.univ.filter fun p : Fin n × Fin n =>
        fourLayerLayer n a p.1 < fourLayerLayer n a p.2 ∧
        2 * (fourLayerLayer n a p.2 - fourLayerLayer n a p.1 - 1) = 3) = ∅ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hEq, Finset.card_empty]
  · -- N₆ = |S0 × S3|
    rw [key]
    have hEq : (Finset.univ.filter fun p : Fin n × Fin n =>
        fourLayerLayer n a p.1 < fourLayerLayer n a p.2 ∧
        2 * (fourLayerLayer n a p.2 - fourLayerLayer n a p.1 - 1) = 4) = S 0 ×ˢ S 3 := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, S]
      have hx := fourLayerLayer_le_three n a x
      have hy := fourLayerLayer_le_three n a y
      omega
    have hsub : n - 4 - a = n - (a + 4) := by omega
    rw [hEq, Finset.card_product, hS0, hS3, hsub]

/-- The deficit `⌊(n - 2)² / 4⌋ - 2 (n - 4) = ⌊(n - 6)² / 4⌋` vanishes iff `n ∈ {6, 7}`. -/
private lemma deficit_zero_iff (n : ℕ) (hn : 6 ≤ n) :
    (n - 2) * (n - 2) / 4 = 2 * (n - 4) ↔ n = 6 ∨ n = 7 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have hsq : (m + 6 - 2) * (m + 6 - 2) = m * m + (2 * m + 4) * 4 := by
    have h : m + 6 - 2 = m + 4 := by omega
    rw [h]; ring
  have hm4 : 2 * (m + 6 - 4) = 2 * m + 4 := by omega
  rw [hsq, Nat.add_mul_div_right _ _ (by norm_num : 0 < 4), hm4]
  constructor
  · intro h
    by_contra hne
    have hm : 2 ≤ m := by omega
    have h4 : 4 ≤ m * m := by nlinarith
    generalize m * m = s at h h4
    omega
  · intro h
    have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with rfl | rfl <;> norm_num

/-- **Four-layer equality characterization (`n ∈ {6, 7}`).** For `a ≥ 1` and `d = n - 4 - a ≥ 1`,
the complete 4-layer causal set `Q_{a,d}` with layer sizes `(a, 2, 2, d)` has `N₂ = 2(n - 2)`,
`N₃ = 0`, `N₄ = 2(n - 4)`, `N₅ = 0`, `N₆ = a d`, so `N₂ + N₄ = 4n - 12`, `bdAction2 = 24 - 7n`
and `bdAction4 = 132 - 33n`; within this complete 4-layer family with positive end layers,
`Q_{a,d}` attains equality in the even-interior bound and both action minima simultaneously iff
`n = 6` or `n = 7`. Since `N₆(Q_{a,d}) = a d ≥ 1` while every open interval of the bottleneck has
at most 2 elements, these ties are not isomorphic to the bottleneck (other non-uniqueness also
occurs outside this family, e.g., the dual 3-layer orders `(1, 2, 2)` and `(2, 2, 1)` at `n = 5`). -/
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
  have hd4 : a + 4 ≤ n := by omega
  have hcs : IsCausalSet (fourLayerLt n a) := by
    refine ⟨?_, ?_⟩
    · intro x; simp [fourLayerLt]
    · intro x y z hxy hyz
      simp only [fourLayerLt, decide_eq_true_eq] at hxy hyz ⊢
      omega
  rcases fourLayer_counts n a hd4 with ⟨h0, h1, h2, h3, h4⟩
  have h2n : 2 ≤ n := by omega
  have h4n : 4 ≤ n := by omega
  have hS2 : bdAction2 (fourLayerLt n a) = 24 - 7 * (n : ℤ) := by
    unfold bdAction2; rw [h0, h1, h2]
    push_cast [Nat.cast_sub h2n, Nat.cast_sub h4n]; ring
  have hS4 : bdAction4 (fourLayerLt n a) = 132 - 33 * (n : ℤ) := by
    unfold bdAction4; rw [h0, h1, h2, h3]
    push_cast [Nat.cast_sub h2n, Nat.cast_sub h4n]; ring
  have halt := bound_alt_form n (by omega)
  have hdef := deficit_zero_iff n (by omega)
  refine ⟨hcs, h0, h1, h2, h3, h4, by rw [h0, h2]; omega, hS2, hS4, ?_⟩
  rw [h0, h2, hS2, hS4, ← halt, ← hdef]
  generalize (n - 2) * (n - 2) / 4 = F
  omega

/-! ### Complete proof of the `N₄(P) ≤ ⌊(n-2)²/4⌋` bound and dual 2D/4D BD action minima -/

/-- Auxiliary graph `G₂(P)` of unordered pairs `{x, y}` forming a 2-element open interval. -/
private def adj2 {n : ℕ} (lt : Fin n → Fin n → Bool) (x y : Fin n) : Bool :=
  (lt x y && decide (openIntervalCard lt x y = 2)) ||
  (lt y x && decide (openIntervalCard lt y x = 2))

private lemma causal_asym {n : ℕ} {lt : Fin n → Fin n → Bool} (hP : IsCausalSet lt)
    {x y : Fin n} (hxy : lt x y = true) : lt y x = false := by
  by_contra h
  have hyx : lt y x = true := by cases h' : lt y x <;> simp_all
  have hxx := hP.2 x y x hxy hyx
  rw [hP.1 x] at hxx; cases hxx

private lemma causal_ne {n : ℕ} {lt : Fin n → Fin n → Bool} (hP : IsCausalSet lt)
    {x y : Fin n} (hxy : lt x y = true) : x ≠ y := by
  rintro rfl; rw [hP.1 x] at hxy; cases hxy

private lemma adj2_irrefl {n : ℕ} {lt : Fin n → Fin n → Bool} (hP : IsCausalSet lt) (x : Fin n) :
    adj2 lt x x = false := by
  simp [adj2, hP.1 x]

private lemma adj2_symm {n : ℕ} {lt : Fin n → Fin n → Bool} (x y : Fin n) :
    adj2 lt x y = adj2 lt y x := by
  simp [adj2, Bool.or_comm]

private lemma adj2_triangle_free {n : ℕ} {lt : Fin n → Fin n → Bool} (hP : IsCausalSet lt)
    (u v w : Fin n) (huv : adj2 lt u v = true) (hvw : adj2 lt v w = true) :
    adj2 lt u w = false := by
  -- Any triangle in a poset has a linear chain a < b < c; if |(a,b)| = 2 and |(b,c)| = 2 then
  -- |(a,c)| ≥ 3 (contains b plus two elements in (a,b)), contradiction.
  have hchain : ∀ a b c : Fin n,
      lt a b = true → openIntervalCard lt a b = 2 →
      lt b c = true → openIntervalCard lt b c = 2 →
      ¬(lt a c = true ∧ openIntervalCard lt a c = 2) := by
    intro a b c hab hcab hbc _ ⟨_, hcac⟩
    have hsub : insert b (Finset.univ.filter fun z => lt a z && lt z b) ⊆
        (Finset.univ.filter fun z => lt a z && lt z c) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.and_eq_true] at hz ⊢
      rcases hz with rfl | ⟨haz, hzb⟩
      · exact ⟨hab, hbc⟩
      · exact ⟨haz, hP.2 z b c hzb hbc⟩
    have hb_not : b ∉ (Finset.univ.filter fun z => lt a z && lt z b) := by
      simp [hP.1 b]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hb_not] at hcard
    unfold openIntervalCard at hcab hcac
    omega
  by_contra hne
  have huw : adj2 lt u w = true := by cases h : adj2 lt u w <;> simp_all
  simp only [adj2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huv hvw huw
  rcases huv with ⟨h1, c1⟩ | ⟨h1, c1⟩ <;> rcases hvw with ⟨h2, c2⟩ | ⟨h2, c2⟩ <;>
    rcases huw with ⟨h3, c3⟩ | ⟨h3, c3⟩
  · exact hchain u v w h1 c1 h2 c2 ⟨h3, c3⟩
  · have := hP.2 u v w h1 h2; rw [causal_asym hP this] at h3; cases h3
  · exact hchain u w v h3 c3 h2 c2 ⟨h1, c1⟩
  · exact hchain w u v h3 c3 h1 c1 ⟨h2, c2⟩
  · exact hchain v u w h1 c1 h3 c3 ⟨h2, c2⟩
  · exact hchain v w u h2 c2 h3 c3 ⟨h1, c1⟩
  · have := hP.2 w v u h2 h1; rw [causal_asym hP this] at h3; cases h3
  · exact hchain w v u h2 c2 h1 c1 ⟨h3, c3⟩

private lemma interior_not_adj2 {n : ℕ} {lt : Fin n → Fin n → Bool} (hP : IsCausalSet lt)
    {v y z : Fin n} (hvy : lt v y = true) (hcvy : openIntervalCard lt v y = 2)
    (hvz : lt v z = true) (hzy : lt z y = true) :
    adj2 lt v z = false ∧ ∀ w : Fin n, adj2 lt v w = true → adj2 lt z w = false := by
  have hsub_lt : ∀ {a b : Fin n}, lt a b = true →
      (Finset.univ.filter fun u => lt a u && lt u b) ⊆
      (Finset.univ.filter fun u => lt v u && lt u y) →
      (∃ t, lt v t = true ∧ lt t y = true ∧ ¬(lt a t = true ∧ lt t b = true)) →
      openIntervalCard lt a b < 2 := by
    intro a b _ hsub ⟨t, hvt, hty, hnot⟩
    have hss : (Finset.univ.filter fun u => lt a u && lt u b) ⊂
        (Finset.univ.filter fun u => lt v u && lt u y) := by
      rw [Finset.ssubset_iff_of_subset hsub]
      refine ⟨t, ?_, ?_⟩
      · simp [hvt, hty]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]; exact hnot
    have := Finset.card_lt_card hss
    unfold openIntervalCard at hcvy ⊢; omega
  refine ⟨?_, ?_⟩
  · -- z is not adj2 to v because (v, z) ⊂ (v, y) misses z
    have hlt_card : openIntervalCard lt v z < 2 := by
      refine hsub_lt hvz ?_ ⟨z, hvz, hzy, fun h => by rw [hP.1 z] at h; cases h.2⟩
      intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hu ⊢
      exact ⟨hu.1, hP.2 u z y hu.2 hzy⟩
    simp only [adj2, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨Or.inr (by omega), Or.inl (causal_asym hP hvz)⟩
  · intro w hvw
    by_contra hne
    have hzw : adj2 lt z w = true := by cases h : adj2 lt z w <;> simp_all
    simp only [adj2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hvw hzw
    rcases hvw with ⟨hvw', cvw⟩ | ⟨hwv', cwv⟩
    · rcases hzw with ⟨hzw', czw⟩ | ⟨hwz', cwz⟩
      · -- v < z < w and |(z, w)| = 2, so (v, w) contains z plus (z, w) -> card ≥ 3!
        have hsub : insert z (Finset.univ.filter fun u => lt z u && lt u w) ⊆
            (Finset.univ.filter fun u => lt v u && lt u w) := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            Bool.and_eq_true] at hu ⊢
          rcases hu with rfl | ⟨hzu, huw⟩
          · exact ⟨hvz, hzw'⟩
          · exact ⟨hP.2 v z u hvz hzu, huw⟩
        have hz_not : z ∉ (Finset.univ.filter fun u => lt z u && lt u w) := by simp [hP.1 z]
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hz_not] at hc
        unfold openIntervalCard at cvw czw; omega
      · -- v < w < z < y and |(w, z)| = 2, so (v, y) contains w, z, plus (w, z) -> card ≥ 4!
        have hsub : insert w (Finset.univ.filter fun u => lt w u && lt u z) ⊆
            (Finset.univ.filter fun u => lt v u && lt u y) := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            Bool.and_eq_true] at hu ⊢
          rcases hu with rfl | ⟨hwu, huz⟩
          · exact ⟨hvw', hP.2 u z y hwz' hzy⟩
          · exact ⟨hP.2 v w u hvw' hwu, hP.2 u z y huz hzy⟩
        have hw_not : w ∉ (Finset.univ.filter fun u => lt w u && lt u z) := by simp [hP.1 w]
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hw_not] at hc
        unfold openIntervalCard at hcvy cwz; omega
    · rcases hzw with ⟨hzw', _⟩ | ⟨hwz', cwz⟩
      · -- w < v < z < w: cycle!
        have := hP.2 w v z hwv' hvz
        rw [causal_asym hP this] at hzw'; cases hzw'
      · -- w < v < z and |(w, v)| = 2, so (w, z) contains v plus (w, v) -> card ≥ 3!
        have hsub : insert v (Finset.univ.filter fun u => lt w u && lt u v) ⊆
            (Finset.univ.filter fun u => lt w u && lt u z) := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            Bool.and_eq_true] at hu ⊢
          rcases hu with rfl | ⟨hwu, huv⟩
          · exact ⟨hwv', hvz⟩
          · exact ⟨hwu, hP.2 u v z huv hvz⟩
        have hv_not : v ∉ (Finset.univ.filter fun u => lt w u && lt u v) := by simp [hP.1 v]
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hv_not] at hc
        unfold openIntervalCard at cwv cwz; omega

/-- **Complete bound on 2-element open causal intervals (`∀ n ≥ 2`):**
`N₄(P) ≤ ⌊(n - 2)² / 4⌋` for every finite causal set `P` of size `n ≥ 2`. -/
theorem n4_le_mantel_shift (n : ℕ) (hn : 2 ≤ n)
    (lt : Fin n → Fin n → Bool) (hP : IsCausalSet lt) :
    intervalCount lt 2 ≤ (n - 2) * (n - 2) / 4 := by
  -- Degree of u in G₂
  let deg : Fin n → ℕ := fun u => (Finset.univ.filter fun w => adj2 lt u w).card
  have hsum_deg : (∑ u : Fin n, deg u) = 2 * intervalCount lt 2 := by
    -- Sum of degrees equals number of ordered pairs with adj2 u w = true, which is 2 * N₄
    have h1 : (∑ u : Fin n, deg u) =
        (Finset.univ.filter fun p : Fin n × Fin n => adj2 lt p.1 p.2).card := by
      simp only [deg]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_
      · intro ⟨u, w⟩ h
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h ⊢
        exact h
      · intro ⟨u₁, w₁⟩ _ ⟨u₂, w₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; rfl
      · intro ⟨u, w⟩ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact ⟨⟨u, w⟩, by simp [h], rfl⟩
    rw [h1]
    let A := Finset.univ.filter fun p : Fin n × Fin n =>
      lt p.1 p.2 && decide (openIntervalCard lt p.1 p.2 = 2)
    let B := Finset.univ.filter fun p : Fin n × Fin n =>
      lt p.2 p.1 && decide (openIntervalCard lt p.2 p.1 = 2)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro ⟨x, y⟩ ha hb
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at ha hb
      rw [causal_asym hP ha.1] at hb; cases hb.1
    have hunion : (Finset.univ.filter fun p : Fin n × Fin n => adj2 lt p.1 p.2) = A ∪ B := by
      ext ⟨x, y⟩; simp [A, B, adj2]
    have hcardB : B.card = A.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨x, y⟩ h; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h
      · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
      · intro ⟨x, y⟩ h; exact ⟨(y, x), by simpa [A, B] using h, rfl⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcardB, two_mul]; rfl
  by_cases hempty : intervalCount lt 2 = 0
  · rw [hempty]; exact Nat.zero_le _
  · -- Pick a vertex v of maximum degree Δ in G₂; since N₄ > 0, Δ ≥ 1
    have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ deg hne_univ
    have hv_pos : 0 < deg v := by
      by_contra h0
      have hz : ∀ u : Fin n, deg u = 0 := fun u => Nat.eq_zero_of_le_zero (by have := hv_max u (Finset.mem_univ u); omega)
      have htot : (∑ u : Fin n, deg u) = 0 := Finset.sum_eq_zero (fun u _ => hz u)
      omega
    -- Pick a neighbor y of v in G₂
    have hnv : (Finset.univ.filter fun w => adj2 lt v w).Nonempty := Finset.card_pos.mp hv_pos
    obtain ⟨y, hy⟩ := hnv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    -- Obtain two distinct interior elements z1, z2 of the 2-element open interval between v and y
    have hex2 : ∃ z₁ z₂ : Fin n, z₁ ≠ z₂ ∧
        adj2 lt v z₁ = false ∧ adj2 lt v z₂ = false ∧
        (∀ w : Fin n, adj2 lt v w = true → adj2 lt z₁ w = false) ∧
        (∀ w : Fin n, adj2 lt v w = true → adj2 lt z₂ w = false) ∧
        adj2 lt z₁ z₂ = false := by
      -- Either lt v y or lt y v holds with openIntervalCard = 2
      have hcase : ∀ a b : Fin n, (a = v ∨ b = v) →
          lt a b = true → openIntervalCard lt a b = 2 →
          ∃ z₁ z₂ : Fin n, z₁ ≠ z₂ ∧
            (∀ w : Fin n, adj2 lt v w = true → adj2 lt z₁ w = false) ∧
            (∀ w : Fin n, adj2 lt v w = true → adj2 lt z₂ w = false) ∧
            adj2 lt v z₁ = false ∧ adj2 lt v z₂ = false ∧ adj2 lt z₁ z₂ = false := by
        intro a b hab hlt hc
        have hcard2 : (Finset.univ.filter fun z => lt a z && lt z b).card = 2 := hc
        rw [Finset.card_eq_two] at hcard2
        obtain ⟨z₁, z₂, hne12, hset⟩ := hcard2
        have hz1 : lt a z₁ = true ∧ lt z₁ b = true := by
          have : z₁ ∈ (Finset.univ.filter fun z => lt a z && lt z b) := by rw [hset]; simp
          simpa using this
        have hz2 : lt a z₂ = true ∧ lt z₂ b = true := by
          have : z₂ ∈ (Finset.univ.filter fun z => lt a z && lt z b) := by rw [hset]; simp
          simpa using this
        -- Also z₁ and z₂ cannot be adj2 to each other: if z₁ < z₂ then (z₁, z₂) ⊆ (a, b) \ {z₁, z₂} = ∅!
        have hz12 : adj2 lt z₁ z₂ = false := by
          have hsub : ∀ p q : Fin n, lt a p = true → lt p b = true → lt a q = true → lt q b = true →
              lt p q = true → openIntervalCard lt p q < 2 := by
            intro p q hap hpb haq hqb hpq
            have hs : (Finset.univ.filter fun u => lt p u && lt u q) ⊆
                (Finset.univ.filter fun u => lt a u && lt u b) := by
              intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hu ⊢
              exact ⟨hP.2 a p u hap hu.1, hP.2 u q b hu.2 hqb⟩
            have hss : (Finset.univ.filter fun u => lt p u && lt u q) ⊂
                (Finset.univ.filter fun u => lt a u && lt u b) := by
              rw [Finset.ssubset_iff_of_subset hs]
              exact ⟨p, by simp [hap, hpb], by simp [hP.1 p]⟩
            have := Finset.card_lt_card hss; unfold openIntervalCard at hc ⊢; omega
          simp only [adj2, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          constructor
          · by_cases h12 : lt z₁ z₂ = true
            · exact Or.inr (ne_of_lt (hsub z₁ z₂ hz1.1 hz1.2 hz2.1 hz2.2 h12))
            · exact Or.inl (by cases h : lt z₁ z₂ <;> simp_all)
          · by_cases h21 : lt z₂ z₁ = true
            · exact Or.inr (ne_of_lt (hsub z₂ z₁ hz2.1 hz2.2 hz1.1 hz1.2 h21))
            · exact Or.inl (by cases h : lt z₂ z₁ <;> simp_all)
        rcases hab with rfl | rfl
        · have i1 := interior_not_adj2 hP hlt hc hz1.1 hz1.2
          have i2 := interior_not_adj2 hP hlt hc hz2.1 hz2.2
          exact ⟨z₁, z₂, hne12, i1.2, i2.2, i1.1, i2.1, hz12⟩
        · -- Reverse poset symmetry: dual poset lt' x y = lt y x!
          let lt' : Fin n → Fin n → Bool := fun x y => lt y x
          have hP' : IsCausalSet lt' := ⟨hP.1, fun x y z hxy hyz => hP.2 z y x hyz hxy⟩
          have hcard_dual : ∀ x y, openIntervalCard lt' x y = openIntervalCard lt y x := by
            intro x y; unfold openIntervalCard lt'
            congr 1; ext z; simp [Bool.and_comm]
          have hadj_dual : ∀ x y, adj2 lt' x y = adj2 lt x y := by
            intro x y; simp [adj2, lt', hcard_dual, Bool.or_comm]
          have i1 := interior_not_adj2 hP' hlt (by rw [hcard_dual]; exact hc) hz1.2 hz1.1
          have i2 := interior_not_adj2 hP' hlt (by rw [hcard_dual]; exact hc) hz2.2 hz2.1
          simp only [hadj_dual] at i1 i2
          exact ⟨z₁, z₂, hne12, i1.2, i2.2, i1.1, i2.1, hz12⟩
      simp only [adj2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hy
      rcases hy with ⟨hlt, hc⟩ | ⟨hlt, hc⟩
      · obtain ⟨z₁, z₂, hne, h1, h2, hv1, hv2, h12⟩ := hcase v y (Or.inl rfl) hlt hc
        exact ⟨z₁, z₂, hne, hv1, hv2, h1, h2, h12⟩
      · obtain ⟨z₁, z₂, hne, h1, h2, hv1, hv2, h12⟩ := hcase y v (Or.inr rfl) hlt hc
        exact ⟨z₁, z₂, hne, hv1, hv2, h1, h2, h12⟩
    obtain ⟨z₁, z₂, hne12, hvz1, hvz2, hnw1, hnw2, hz12⟩ := hex2
    -- Independent set I = N(v) ∪ {z₁, z₂} has cardinality deg v + 2!
    let S := Finset.univ.filter fun w : Fin n => adj2 lt v w
    let I := insert z₁ (insert z₂ S)
    have hz2_not : z₂ ∉ S := by simp [S, hvz2]
    have hz1_not : z₁ ∉ insert z₂ S := by simp [S, hvz1, hne12]
    have hcardI : I.card = deg v + 2 := by
      simp only [I, Finset.card_insert_of_notMem hz1_not, Finset.card_insert_of_notMem hz2_not]
      change deg v + 1 + 1 = deg v + 2; omega
    have hI_indep : ∀ a ∈ I, ∀ b ∈ I, adj2 lt a b = false := by
      intro a ha b hb
      simp only [I, S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
      · exact adj2_irrefl hP _
      · exact hz12
      · exact hnw1 b hb
      · rw [adj2_symm]; exact hz12
      · exact adj2_irrefl hP _
      · exact hnw2 b hb
      · rw [adj2_symm]; exact hnw1 a ha
      · rw [adj2_symm]; exact hnw2 a ha
      · exact adj2_triangle_free hP a v b (by rw [adj2_symm]; exact ha) hb
    -- Every edge incident to I goes to Iᶜ, so ∑_{u ∈ I} deg u ≤ ∑_{u ∈ Iᶜ} deg u!
    have hI_le : (∑ u ∈ I, deg u) ≤ ∑ u ∈ Iᶜ, deg u := by
      have hL : (∑ u ∈ I, deg u) =
          (Finset.univ.filter fun p : Fin n × Fin n => p.1 ∈ I ∧ p.2 ∈ Iᶜ ∧ adj2 lt p.1 p.2 = true).card := by
        have hpt : ∀ u ∈ I, deg u = (Finset.univ.filter fun w => w ∈ Iᶜ ∧ adj2 lt u w = true).card := by
          intro u hu; simp only [deg]; congr 1; ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
          constructor
          · intro h; refine ⟨?_, h⟩; intro hw; rw [hI_indep u hu w hw] at h; cases h
          · exact And.right
        rw [Finset.sum_congr rfl hpt, ← Finset.card_sigma]
        refine Finset.card_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_
        · intro ⟨u, w⟩ h; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          exact ⟨h.1, h.2.1, h.2.2⟩
        · intro ⟨u₁, w₁⟩ _ ⟨u₂, w₂⟩ _ h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
        · intro ⟨u, w⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact ⟨⟨u, w⟩, by simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h.1, h.2.1, h.2.2⟩, rfl⟩
      have hR : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ∈ I ∧ p.2 ∈ Iᶜ ∧ adj2 lt p.1 p.2 = true).card ≤
          ∑ u ∈ Iᶜ, deg u := by
        have hswap : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ∈ I ∧ p.2 ∈ Iᶜ ∧ adj2 lt p.1 p.2 = true).card =
            (Finset.univ.filter fun p : Fin n × Fin n => p.1 ∈ Iᶜ ∧ p.2 ∈ I ∧ adj2 lt p.1 p.2 = true).card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro ⟨a, b⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
            exact ⟨h.2.1, h.1, by rw [adj2_symm]; exact h.2.2⟩
          · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
          · intro ⟨a, b⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
            exact ⟨(b, a), by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h.2.1, h.1, by rw [adj2_symm]; exact h.2.2⟩, rfl⟩
        rw [hswap]
        calc
          (Finset.univ.filter fun p : Fin n × Fin n => p.1 ∈ Iᶜ ∧ p.2 ∈ I ∧ adj2 lt p.1 p.2 = true).card
              ≤ (Finset.univ.filter fun p : Fin n × Fin n => p.1 ∈ Iᶜ ∧ adj2 lt p.1 p.2 = true).card := by
                refine Finset.card_le_card (fun ⟨a, b⟩ h => ?_)
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact ⟨h.1, h.2.2⟩
          _ = ∑ u ∈ Iᶜ, deg u := by
                rw [← Finset.card_sigma]
                refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
                · intro ⟨a, b⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_sigma] at h ⊢; exact h
                · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
                  rcases h with ⟨rfl, rfl⟩; rfl
                · intro ⟨a, b⟩ h; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
                    true_and] at h
                  exact ⟨(a, b), by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h, rfl⟩
      rw [hL]; exact hR
    have hsplit : (∑ u : Fin n, deg u) = (∑ u ∈ I, deg u) + ∑ u ∈ Iᶜ, deg u :=
      (Finset.sum_add_sum_compl I deg).symm
    have hIc_bound : (∑ u ∈ Iᶜ, deg u) ≤ Iᶜ.card * deg v := by
      calc (∑ u ∈ Iᶜ, deg u) ≤ ∑ _u ∈ Iᶜ, deg v :=
            Finset.sum_le_sum (fun u _ => hv_max u (Finset.mem_univ u))
        _ = Iᶜ.card * deg v := by simp
    have hcardIc : Iᶜ.card = n - (deg v + 2) := by
      rw [Finset.card_compl, Fintype.card_fin, hcardI]
    have hdeg_le : deg v + 2 ≤ n := by
      have := Finset.card_le_univ I; rw [Fintype.card_fin, hcardI] at this; exact this
    have hN4_le : intervalCount lt 2 ≤ (n - 2 - deg v) * deg v := by
      have : 2 * intervalCount lt 2 ≤ 2 * (Iᶜ.card * deg v) := by omega
      have hsub : Iᶜ.card = n - 2 - deg v := by omega
      rw [hsub] at this; omega
    -- AM-GM in ℕ: (m - d) * d ≤ m * m / 4 for all d ≤ m
    have hamgm : ∀ m d : ℕ, d ≤ m → (m - d) * d ≤ m * m / 4 := by
      intro m d hdm
      have h4 : 4 * ((m - d) * d) ≤ m * m := by
        zify [hdm]
        nlinarith [sq_nonneg ((m : ℤ) - 2 * (d : ℤ))]
      omega
    exact le_trans hN4_le (hamgm (n - 2) (deg v) (by omega))

/-- **Exact derivation of both the 2D and 4D Benincasa–Dowker causal-set action minima:**
Assuming the even-interior bound (`N₂ + N₄ ≤ ⌊n²/4⌋ + n - 3`), any finite causal set of size
`n ≥ 3` satisfies the sharp global lower bound on `bdAction2` directly from `-2 (N₂ + N₄) + 4 N₃`,
and satisfies the sharp global lower bound on `bdAction4` by combining the even-interior bound with
the shifted Mantel bound `n4_le_mantel_shift` (`N₄ ≤ ⌊(n - 2)² / 4⌋`) to control the additional
`-15 N₄` term after grouping `-N₂ - N₄`. -/
theorem bd2_and_bd4_action_minima_of_even_interior_bound
    (n : ℕ) (hn : 3 ≤ n)
    (lt : Fin n → Fin n → Bool) (hP : IsCausalSet lt)
    (hEven : intervalCount lt 0 + intervalCount lt 2 ≤ n * n / 4 + n - 3) :
    -2 * (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) - 3 * (n : ℤ) + 8 ≤ bdAction2 lt ∧
    -16 * (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) - (n : ℤ) + 4 ≤ bdAction4 lt := by
  have halt := bound_alt_form n hn
  have hEven' : intervalCount lt 0 + intervalCount lt 2 ≤ 2 * (n - 2) + (n - 2) * (n - 2) / 4 := by
    omega
  have hN4 : intervalCount lt 2 ≤ (n - 2) * (n - 2) / 4 := n4_le_mantel_shift n (by omega) lt hP
  have h2n : 2 ≤ n := by omega
  have h1z : (intervalCount lt 0 : ℤ) + (intervalCount lt 2 : ℤ) ≤
      2 * ((n : ℤ) - 2) + (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) := by
    have := Int.ofNat_le.mpr hEven'
    push_cast [h2n] at this ⊢; linarith
  have h4z : (intervalCount lt 2 : ℤ) ≤ (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hN4
  have h3z : (0 : ℤ) ≤ (intervalCount lt 1 : ℤ) := Int.natCast_nonneg _
  have h5z : (0 : ℤ) ≤ (intervalCount lt 3 : ℤ) := Int.natCast_nonneg _
  refine ⟨?_, ?_⟩
  · unfold bdAction2; linarith
  · unfold bdAction4; linarith

/-! ### Complete `n = 3` base case and strict necessity witnesses -/

/-- **Complete `n = 3` proof:** every 3-element causal set has `N₂ + N₄ ≤ 2`. -/
theorem even_interior_n3
    (lt : Fin 3 → Fin 3 → Bool) (hP : IsCausalSet lt) :
    intervalCount lt 0 + intervalCount lt 2 ≤ 2 := by
  have hN4 : intervalCount lt 2 = 0 := by
    have := n4_le_mantel_shift 3 (by omega) lt hP
    norm_num at this; omega
  rw [hN4, add_zero]
  -- On Fin 3, the 3 unordered pairs {0,1}, {0,2}, {1,2} cannot all be Hasse links:
  -- if all 3 pairs were comparable, the 3 elements would form a 3-chain a < b < c, making b ∈ (a, c).
  have hpair : ∀ x y : Fin 3,
      ¬(lt x y = true ∧ lt y x = true) := fun x y ⟨h1, h2⟩ => by
    rw [causal_asym hP h1] at h2; cases h2
  -- Direct case split on the 3 Boolean values lt 0 1, lt 1 0, lt 0 2, lt 2 0, lt 1 2, lt 2 1!
  have h00 := hP.1 0; have h11 := hP.1 1; have h22 := hP.1 2
  have h01 := hpair 0 1; have h02 := hpair 0 2; have h12 := hpair 1 2
  -- Show at least one of the 3 unordered pairs contributes 0 to intervalCount lt 0
  have hsum : intervalCount lt 0 =
      (if lt 0 1 && decide (openIntervalCard lt 0 1 = 0) then 1 else 0) +
      (if lt 1 0 && decide (openIntervalCard lt 1 0 = 0) then 1 else 0) +
      (if lt 0 2 && decide (openIntervalCard lt 0 2 = 0) then 1 else 0) +
      (if lt 2 0 && decide (openIntervalCard lt 2 0 = 0) then 1 else 0) +
      (if lt 1 2 && decide (openIntervalCard lt 1 2 = 0) then 1 else 0) +
      (if lt 2 1 && decide (openIntervalCard lt 2 1 = 0) then 1 else 0) := by
    unfold intervalCount
    rw [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, h00, h11, h22, Bool.false_and, Bool.false_eq_true, ite_false]
    omega
  rw [hsum]
  -- Helper: if a < b and b < c then openIntervalCard lt a c ≠ 0 (contains b)
  have hmid : ∀ a b c : Fin 3, lt a b = true → lt b c = true → openIntervalCard lt a c ≠ 0 := by
    intro a b c hab hbc h0
    have hmem : b ∈ (Finset.univ.filter fun z => lt a z && lt z c) := by simp [hab, hbc]
    have hpos := Finset.card_pos.mpr ⟨b, hmem⟩
    unfold openIntervalCard at h0; omega
  -- Define pair contribution indicators p01, p02, p12 ∈ {0, 1}
  let f : Fin 3 → Fin 3 → ℕ := fun x y =>
    if lt x y && decide (openIntervalCard lt x y = 0) then 1 else 0
  have hf_le1 : ∀ x y : Fin 3, f x y + f y x ≤ 1 := by
    intro x y
    dsimp only [f]
    by_cases hxy : lt x y = true
    · rw [causal_asym hP hxy]; simp only [Bool.false_and, Bool.false_eq_true, ite_false]; split_ifs <;> omega
    · have hxy' : lt x y = false := by cases h : lt x y <;> simp_all
      rw [hxy']; simp only [Bool.false_and, Bool.false_eq_true, ite_false]; split_ifs <;> omega
  have h01_le := hf_le1 0 1
  have h02_le := hf_le1 0 2
  have h12_le := hf_le1 1 2
  by_contra hgt
  have heq01 : f 0 1 + f 1 0 = 1 := by dsimp only [f] at h01_le h02_le h12_le ⊢; omega
  have heq02 : f 0 2 + f 2 0 = 1 := by dsimp only [f] at h01_le h02_le h12_le ⊢; omega
  have heq12 : f 1 2 + f 2 1 = 1 := by dsimp only [f] at h01_le h02_le h12_le ⊢; omega
  have hex : ∀ x y : Fin 3, f x y + f y x = 1 →
      (lt x y = true ∧ openIntervalCard lt x y = 0) ∨ (lt y x = true ∧ openIntervalCard lt y x = 0) := by
    intro x y h
    dsimp only [f] at h
    by_cases h1 : (lt x y && decide (openIntervalCard lt x y = 0)) = true
    · left; simpa only [Bool.and_eq_true, decide_eq_true_eq] using h1
    · right
      by_cases h2 : (lt y x && decide (openIntervalCard lt y x = 0)) = true
      · simpa only [Bool.and_eq_true, decide_eq_true_eq] using h2
      · simp [h1, h2] at h
  rcases hex 0 1 heq01 with ⟨h01t, h01c⟩ | ⟨h10t, h10c⟩ <;>
  rcases hex 0 2 heq02 with ⟨h02t, h02c⟩ | ⟨h20t, h20c⟩ <;>
  rcases hex 1 2 heq12 with ⟨h12t, h12c⟩ | ⟨h21t, h21c⟩
  · exact hmid 0 1 2 h01t h12t h02c
  · exact hmid 0 2 1 h02t h21t h01c
  · have := hP.2 0 1 2 h01t h12t; rw [causal_asym hP this] at h20t; cases h20t
  · exact hmid 2 0 1 h20t h01t h21c
  · exact hmid 1 0 2 h10t h02t h12c
  · have := hP.2 0 2 1 h02t h21t; rw [causal_asym hP this] at h10t; cases h10t
  · exact hmid 1 2 0 h12t h20t h10c
  · exact hmid 2 1 0 h21t h10t h20c

/-- **Strict necessity of `n ≥ 3`:** At `n = 2`, the 2-chain `0 < 1` is a causal set
with `N₂ + N₄ = 1 > 0 = 2 * 2 / 4 + 2 - 3`. -/
theorem strict_necessity_n_ge_3 :
    let lt : Fin 2 → Fin 2 → Bool := fun x y => decide (x.val < y.val)
    IsCausalSet lt ∧ 2 * 2 / 4 + 2 - 3 < intervalCount lt 0 + intervalCount lt 2 := by
  intro lt
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x; fin_cases x <;> rfl
  · intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  · unfold intervalCount
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_two, openIntervalCard, lt]
    norm_num

/-- **Strict necessity of poset transitivity (`n = 3` directed 3-cycle):**
The irreflexive, asymmetric directed 3-cycle `0 → 1 → 2 → 0` on `Fin 3` satisfies
`N₂ + N₄ = 3 > 2 = 3 * 3 / 4 + 3 - 3`, showing transitivity is strictly required. -/
theorem strict_necessity_transitivity_n3 :
    let cyc : Fin 3 → Fin 3 → Bool := fun x y =>
      (x.val = 0 && y.val = 1) || (x.val = 1 && y.val = 2) || (x.val = 2 && y.val = 0)
    (∀ x, cyc x x = false) ∧
    (∀ x y, cyc x y = true → cyc y x = false) ∧
    3 * 3 / 4 + 3 - 3 < intervalCount cyc 0 + intervalCount cyc 2 := by
  intro cyc
  refine ⟨?_, ?_, ?_⟩
  · intro x; fin_cases x <;> rfl
  · intro x y; fin_cases x <;> fin_cases y <;> decide
  · unfold intervalCount
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three, openIntervalCard, cyc]
    norm_num


end EvenInteriorCausalIntervals
