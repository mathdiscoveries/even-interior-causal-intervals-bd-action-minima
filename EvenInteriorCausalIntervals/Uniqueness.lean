/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EvenInteriorCausalIntervals.Defs
public import EvenInteriorCausalIntervals.Sharpness
public import EvenInteriorCausalIntervals.TwoColorInduction
public import EvenInteriorCausalIntervals.Main
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace EvenInteriorCausalIntervals

open EvenInteriorCausalIntervals.Internal

/-!
# Extremal Uniqueness for `n ≥ 8` and Bottleneck Self-Duality

Resolves Section 6 Open Problem 1 unconditionally in pure-kernel Lean 4:
for every `n ≥ 8`, every causal set attaining equality in `N₂ + N₄ ≤ ⌊n² / 4⌋ + n - 3`,
or minimizing `bdAction2`, or minimizing `bdAction4`, is order-isomorphic to the
3-layer bottleneck `bottleneckLt n` or its order dual `fun x y => bottleneckLt n y x`.
Furthermore, `bottleneckLt n` is self-dual iff `Even n` (`n ≥ 3`).
-/

section GraphUniqueness

variable {α : Type*} [DecidableEq α]

/-- Complete tripartite structure on `S = A ⊔ M ⊔ B` with forced edge colors:
all `M`–`A` and `M`–`B` edges have color `e0`, and all `A`–`B` edges have color `e2`. -/
private structure TripartiteExtremal (e0 e2 : α → α → Bool) (S : Finset α) (k : ℕ) where
  A : Finset α
  M : Finset α
  B : Finset α
  hAM : Disjoint A M
  hAB : Disjoint A B
  hMB : Disjoint M B
  hunion : (A ∪ M) ∪ B = S
  hA : A.card = (k - 2) / 2
  hM : M.card = 2
  hB : B.card = k - 2 - (k - 2) / 2
  hg_iff : ∀ x ∈ S, ∀ y ∈ S,
    (e0 x y || e2 x y) = true ↔
      ¬ ((x ∈ A ∧ y ∈ A) ∨ (x ∈ M ∧ y ∈ M) ∨ (x ∈ B ∧ y ∈ B))
  he0_MA : ∀ m ∈ M, ∀ a ∈ A, e0 m a = true
  he0_MB : ∀ m ∈ M, ∀ b ∈ B, e0 m b = true
  he2_AB : ∀ a ∈ A, ∀ b ∈ B, e2 a b = true

/-- Color forcing on any complete tripartite `G = (A, M, B)` with `|A|, |B| ≥ 3` and `|M| = 2`. -/
private lemma tripartite_force_colors
    (e0 e2 : α → α → Bool)
    (he0_symm : ∀ x y, e0 x y = e0 y x)
    (he0_tri : ∀ x y z, e0 x y = true → e0 y z = true → e0 x z = false)
    (he2_cn : ∀ (S : Finset α) (x y : α), e2 x y = true →
      (S.filter fun z => (e0 x z || e2 x z) && (e0 y z || e2 y z)).card ≤ 2)
    (S A M B : Finset α) (k : ℕ) (hk : 8 ≤ k)
    (hAM : Disjoint A M) (hAB : Disjoint A B) (hMB : Disjoint M B)
    (hunion : (A ∪ M) ∪ B = S)
    (hA : A.card = (k - 2) / 2) (hM : M.card = 2) (hB : B.card = k - 2 - (k - 2) / 2)
    (hg_iff : ∀ x ∈ S, ∀ y ∈ S,
      (e0 x y || e2 x y) = true ↔
        ¬ ((x ∈ A ∧ y ∈ A) ∨ (x ∈ M ∧ y ∈ M) ∨ (x ∈ B ∧ y ∈ B))) :
    Nonempty (TripartiteExtremal e0 e2 S k) := by
  have hA_sub : A ⊆ S := by
    intro x hx; rw [← hunion]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hM_sub : M ⊆ S := by
    intro x hx; rw [← hunion]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hB_sub : B ⊆ S := by
    intro x hx; rw [← hunion]; exact Finset.mem_union_right _ hx
  have hA_ge3 : 3 ≤ A.card := by omega
  have hB_ge3 : 3 ≤ B.card := by omega
  have he0_MA : ∀ m ∈ M, ∀ a ∈ A, e0 m a = true := by
    intro m hm a ha
    have hma_g : (e0 m a || e2 m a) = true := by
      rw [hg_iff m (hM_sub hm) a (hA_sub ha)]
      rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
      · exact Finset.disjoint_left.mp hAM h hm
      · exact Finset.disjoint_left.mp hAM ha h
      · exact Finset.disjoint_left.mp hMB hm h
    have he2_false : e2 m a = false := by
      by_contra h
      have he2_true : e2 m a = true := by cases h' : e2 m a <;> simp_all
      have hsub : B ⊆ S.filter fun z => (e0 m z || e2 m z) && (e0 a z || e2 a z) := by
        intro b hb
        simp only [Finset.mem_filter, Bool.and_eq_true]
        refine ⟨hB_sub hb, ?_, ?_⟩
        · rw [hg_iff m (hM_sub hm) b (hB_sub hb)]
          rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
          · exact Finset.disjoint_left.mp hAM h hm
          · exact Finset.disjoint_left.mp hMB h hb
          · exact Finset.disjoint_left.mp hMB hm h
        · rw [hg_iff a (hA_sub ha) b (hB_sub hb)]
          rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · exact Finset.disjoint_left.mp hAB h hb
          · exact Finset.disjoint_left.mp hAM ha h
          · exact Finset.disjoint_left.mp hAB ha h
      have hc := Finset.card_le_card hsub
      have hle2 := he2_cn S m a he2_true
      omega
    simp only [he2_false, Bool.or_false] at hma_g
    exact hma_g
  have he0_MB : ∀ m ∈ M, ∀ b ∈ B, e0 m b = true := by
    intro m hm b hb
    have hmb_g : (e0 m b || e2 m b) = true := by
      rw [hg_iff m (hM_sub hm) b (hB_sub hb)]
      rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
      · exact Finset.disjoint_left.mp hAM h hm
      · exact Finset.disjoint_left.mp hMB h hb
      · exact Finset.disjoint_left.mp hMB hm h
    have he2_false : e2 m b = false := by
      by_contra h
      have he2_true : e2 m b = true := by cases h' : e2 m b <;> simp_all
      have hsub : A ⊆ S.filter fun z => (e0 m z || e2 m z) && (e0 b z || e2 b z) := by
        intro a ha
        simp only [Finset.mem_filter, Bool.and_eq_true]
        refine ⟨hA_sub ha, ?_, ?_⟩
        · rw [hg_iff m (hM_sub hm) a (hA_sub ha)]
          rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
          · exact Finset.disjoint_left.mp hAM h hm
          · exact Finset.disjoint_left.mp hAM ha h
          · exact Finset.disjoint_left.mp hMB hm h
        · rw [hg_iff b (hB_sub hb) a (hA_sub ha)]
          rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
          · exact Finset.disjoint_left.mp hAB h hb
          · exact Finset.disjoint_left.mp hMB h hb
          · exact Finset.disjoint_left.mp hAB ha h
      have hc := Finset.card_le_card hsub
      have hle2 := he2_cn S m b he2_true
      omega
    simp only [he2_false, Bool.or_false] at hmb_g
    exact hmb_g
  have he2_AB : ∀ a ∈ A, ∀ b ∈ B, e2 a b = true := by
    intro a ha b hb
    have hab_g : (e0 a b || e2 a b) = true := by
      rw [hg_iff a (hA_sub ha) b (hB_sub hb)]
      rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact Finset.disjoint_left.mp hAB h hb
      · exact Finset.disjoint_left.mp hAM ha h
      · exact Finset.disjoint_left.mp hAB ha h
    obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
    have ham : e0 a m = true := by rw [he0_symm]; exact he0_MA m hm a ha
    have hmb : e0 m b = true := he0_MB m hm b hb
    have hab0 : e0 a b = false := he0_tri a m b ham hmb
    simp only [hab0, Bool.false_or] at hab_g
    exact hab_g
  exact ⟨⟨A, M, B, hAM, hAB, hMB, hunion, hA, hM, hB, hg_iff, he0_MA, he0_MB, he2_AB⟩⟩

/-- Any simple graph on `8` vertices with `42` ordered edges (`21` edges) contains a triangle. -/
private lemma triangle_of_eight_42
    (g : α → α → Bool)
    (hg_irrefl : ∀ x, g x x = false)
    (hg_symm : ∀ x y, g x y = g y x)
    (S : Finset α) (hS : S.card = 8)
    (hE : ((S ×ˢ S).filter fun p => g p.1 p.2).card = 42) :
    ∃ t0 ∈ S, ∃ t1 ∈ S, ∃ t2 ∈ S,
      t0 ≠ t1 ∧ t0 ≠ t2 ∧ t1 ≠ t2 ∧
      g t0 t1 = true ∧ g t0 t2 = true ∧ g t1 t2 = true := by
  by_contra hno
  have htri_free : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      g x y = true → g y z = true → g x z = false := by
    intro x hx y hy z hz hxy hyz
    by_contra hne
    have hxz : g x z = true := by cases h : g x z <;> simp_all
    have hxy_ne : x ≠ y := by rintro rfl; rw [hg_irrefl] at hxy; cases hxy
    have hxz_ne : x ≠ z := by rintro rfl; rw [hg_irrefl] at hxz; cases hxz
    have hyz_ne : y ≠ z := by rintro rfl; rw [hg_irrefl] at hyz; cases hyz
    exact hno ⟨x, hx, y, hy, z, hz, hxy_ne, hxz_ne, hyz_ne, hxy, hxz, hyz⟩
  let deg : α → ℕ := fun x => (S.filter fun z => g x z).card
  let E := (S ×ˢ S).filter fun p => g p.1 p.2
  have hsum_deg : ∑ x ∈ S, deg x = 42 := by
    have hbij : E.card = ∑ x ∈ S, deg x := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro ⟨a, b⟩ h
        simp only [E, Finset.mem_filter, Finset.mem_product] at h
        simp only [Finset.mem_sigma, Finset.mem_filter]
        exact ⟨h.1.1, h.1.2, h.2⟩
      · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        rcases h with ⟨rfl, rfl⟩; rfl
      · intro ⟨a, b⟩ h
        simp only [Finset.mem_sigma, Finset.mem_filter] at h
        exact ⟨(a, b), by simp [E, h.1, h.2.1, h.2.2], rfl⟩
    exact hbij.symm.trans hE
  have hedge_deg_le : ∀ p ∈ E, deg p.1 + deg p.2 ≤ 8 := by
    intro ⟨u, v⟩ hp
    simp only [E, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hu, hv⟩, huv⟩
    have hdisj : Disjoint (S.filter fun z => g u z) (S.filter fun z => g v z) := by
      rw [Finset.disjoint_left]
      intro z hzu hzv
      simp only [Finset.mem_filter] at hzu hzv
      have hfalse := htri_free u hu v hv z hzu.1 huv hzv.2
      rw [hfalse] at hzu
      cases hzu.2
    have hsub : (S.filter fun z => g u z) ∪ (S.filter fun z => g v z) ⊆ S := by
      intro z hz
      simp only [Finset.mem_union, Finset.mem_filter] at hz
      rcases hz with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hS] at hle
    exact hle
  have hsum_edge_le : ∑ p ∈ E, (deg p.1 + deg p.2) ≤ 336 := by
    calc ∑ p ∈ E, (deg p.1 + deg p.2)
        ≤ ∑ _p ∈ E, 8 := Finset.sum_le_sum hedge_deg_le
      _ = E.card * 8 := by simp
      _ = 336 := by rw [hE]
  have hsum_p1 : ∑ p ∈ E, deg p.1 = ∑ x ∈ S, deg x * deg x := by
    have h1 : ∑ p ∈ E, deg p.1 = ∑ x ∈ S, ∑ y ∈ S.filter (fun z => g x z), deg x := by
      rw [← Finset.sum_sigma (f := fun p : Σ _ : α, α => deg p.1)]
      refine Finset.sum_bij (fun p _ => (⟨p.1, p.2⟩ : Σ _ : α, α)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ h
        simp only [E, Finset.mem_filter, Finset.mem_product] at h
        simp only [Finset.mem_sigma, Finset.mem_filter]
        exact ⟨h.1.1, h.1.2, h.2⟩
      · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        rcases h with ⟨rfl, rfl⟩; rfl
      · intro ⟨a, b⟩ h
        simp only [Finset.mem_sigma, Finset.mem_filter] at h
        exact ⟨(a, b), by simp [E, h.1, h.2.1, h.2.2], rfl⟩
      · intro ⟨a, b⟩ _; rfl
    rw [h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [deg]
  have hsum_p2 : ∑ p ∈ E, deg p.2 = ∑ p ∈ E, deg p.1 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ h
      simp only [E, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, by rw [hg_symm]; exact h.2⟩
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    · intro ⟨a, b⟩ h
      simp only [E, Finset.mem_filter, Finset.mem_product] at h
      exact ⟨(b, a), by simp [E, h.1.1, h.1.2, hg_symm b a, h.2], rfl⟩
    · intro ⟨a, b⟩ _; rfl
  have hsum_sq_le : ∑ x ∈ S, deg x * deg x ≤ 168 := by
    rw [Finset.sum_add_distrib, hsum_p2, hsum_p1] at hsum_edge_le
    omega
  have hcs : (0 : ℤ) ≤ ∑ x ∈ S, (8 * (deg x : ℤ) - 42) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ S, (8 * (deg x : ℤ) - 42) ^ 2 =
      64 * (∑ x ∈ S, ((deg x : ℤ) * (deg x : ℤ))) -
        672 * (∑ x ∈ S, (deg x : ℤ)) + 1764 * (S.card : ℤ) := by
    have hterm : ∀ x ∈ S, (8 * (deg x : ℤ) - 42) ^ 2 =
        64 * ((deg x : ℤ) * (deg x : ℤ)) - 672 * (deg x : ℤ) + 1764 := by
      intro x _; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hexp, hS] at hcs
  have h1z : (∑ x ∈ S, (deg x : ℤ)) = 42 := by exact_mod_cast hsum_deg
  have h2z : (∑ x ∈ S, (deg x : ℤ) * (deg x : ℤ)) ≤ 168 := by exact_mod_cast hsum_sq_le
  norm_num at hcs
  linarith

private lemma triple_sum_8_sq_le_22 (a b c : ℕ)
    (hs : a + b + c = 8) (hq : a * a + b * b + c * c ≤ 22) :
    (a = 2 ∧ b = 3 ∧ c = 3) ∨ (b = 2 ∧ a = 3 ∧ c = 3) ∨ (c = 2 ∧ a = 3 ∧ b = 3) := by
  have hsz : (a : ℤ) + (b : ℤ) + (c : ℤ) = 8 := by exact_mod_cast hs
  have hqz : (a : ℤ) * a + (b : ℤ) * b + (c : ℤ) * c ≤ 22 := by exact_mod_cast hq
  have ha : a ≤ 3 := by
    by_contra h
    have hge : (4 : ℤ) ≤ a := by exact_mod_cast (by omega : 4 ≤ a)
    nlinarith [sq_nonneg ((b : ℤ) - c), sq_nonneg ((a : ℤ) - 4)]
  have hb : b ≤ 3 := by
    by_contra h
    have hge : (4 : ℤ) ≤ b := by exact_mod_cast (by omega : 4 ≤ b)
    nlinarith [sq_nonneg ((a : ℤ) - c), sq_nonneg ((b : ℤ) - 4)]
  have hc : c ≤ 3 := by
    by_contra h
    have hge : (4 : ℤ) ≤ c := by exact_mod_cast (by omega : 4 ≤ c)
    nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((c : ℤ) - 4)]
  omega

/-- Extract a triangle `T = {t0, t1, t2} ⊆ S` in an 8-vertex 42-ordered-edge two-color
`K_4`-free graph such that every vertex outside `T` misses a unique vertex of `T`. -/
private lemma graph_eq_eight_miss_unique
    (e0 e2 : α → α → Bool)
    (he0_irrefl : ∀ x, e0 x x = false)
    (he2_irrefl : ∀ x, e2 x x = false)
    (he0_symm : ∀ x y, e0 x y = e0 y x)
    (he2_symm : ∀ x y, e2 x y = e2 y x)
    (he0_tri : ∀ x y z, e0 x y = true → e0 y z = true → e0 x z = false)
    (he2_cn : ∀ (S : Finset α) (x y : α), e2 x y = true →
      (S.filter fun z => (e0 x z || e2 x z) && (e0 y z || e2 y z)).card ≤ 2)
    (hg_k4 : ∀ a b c d : α,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (e0 a b || e2 a b) = true → (e0 a c || e2 a c) = true → (e0 a d || e2 a d) = true →
      (e0 b c || e2 b c) = true → (e0 b d || e2 b d) = true → (e0 c d || e2 c d) = false)
    (S : Finset α) (hS : S.card = 8)
    (hE : ((S ×ˢ S).filter fun p => e0 p.1 p.2 || e2 p.1 p.2).card = 42) :
    ∃ t0 ∈ S, ∃ t1 ∈ S, ∃ t2 ∈ S,
      t0 ≠ t1 ∧ t0 ≠ t2 ∧ t1 ≠ t2 ∧
      (e0 t0 t1 || e2 t0 t1) = true ∧ (e0 t0 t2 || e2 t0 t2) = true ∧
      (e0 t1 t2 || e2 t1 t2) = true ∧
      ∀ v ∈ S \ ({t0, t1, t2} : Finset α),
        ((e0 v t0 || e2 v t0) = false ∧ (e0 v t1 || e2 v t1) = true ∧ (e0 v t2 || e2 v t2) = true) ∨
        ((e0 v t0 || e2 v t0) = true ∧ (e0 v t1 || e2 v t1) = false ∧ (e0 v t2 || e2 v t2) = true) ∨
        ((e0 v t0 || e2 v t0) = true ∧ (e0 v t1 || e2 v t1) = true ∧ (e0 v t2 || e2 v t2) = false) := by
  let g : α → α → Bool := fun x y => e0 x y || e2 x y
  have hg_irrefl : ∀ x, g x x = false := fun x => by simp [g, he0_irrefl x, he2_irrefl x]
  have hg_symm : ∀ x y, g x y = g y x := fun x y => by simp [g, he0_symm x y, he2_symm x y]
  obtain ⟨t0, ht0, t1, ht1, t2, ht2, h01, h02, h12, g01, g02, g12⟩ :=
    triangle_of_eight_42 g hg_irrefl hg_symm S hS hE
  let T : Finset α := {t0, t1, t2}
  have hT_sub : T ⊆ S := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  let R : Finset α := S \ T
  have hR_card : R.card = 5 := by rw [Finset.card_sdiff_of_subset hT_sub, hS, hT_card]
  have hTR_union : T ∪ R = S := Finset.union_sdiff_of_subset hT_sub
  let E := (S ×ˢ S).filter fun p => g p.1 p.2
  let ETT := (T ×ˢ T).filter fun p => g p.1 p.2
  let ERR := (R ×ˢ R).filter fun p => g p.1 p.2
  let ERT := (R ×ˢ T).filter fun p => g p.1 p.2
  let ETR := (T ×ˢ R).filter fun p => g p.1 p.2
  have hE_split : E = (ETT ∪ ERR) ∪ (ERT ∪ ETR) := by
    ext ⟨a, b⟩
    simp only [E, ETT, ERR, ERT, ETR, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨ha, hb⟩, hgab⟩
      rw [← hTR_union, Finset.mem_union] at ha hb
      rcases ha with haT | haR <;> rcases hb with hbT | hbR
      · left; left; exact ⟨⟨haT, hbT⟩, hgab⟩
      · right; right; exact ⟨⟨haT, hbR⟩, hgab⟩
      · right; left; exact ⟨⟨haR, hbT⟩, hgab⟩
      · left; right; exact ⟨⟨haR, hbR⟩, hgab⟩
    · rintro ((⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩) | (⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩))
      · exact ⟨⟨hT_sub ha, hT_sub hb⟩, h⟩
      · exact ⟨⟨Finset.sdiff_subset ha, Finset.sdiff_subset hb⟩, h⟩
      · exact ⟨⟨Finset.sdiff_subset ha, hT_sub hb⟩, h⟩
      · exact ⟨⟨hT_sub ha, Finset.sdiff_subset hb⟩, h⟩
  have hE_le : E.card ≤ ETT.card + ERR.card + ERT.card + ETR.card := by
    rw [hE_split]
    calc ((ETT ∪ ERR) ∪ (ERT ∪ ETR)).card
        ≤ (ETT ∪ ERR).card + (ERT ∪ ETR).card := Finset.card_union_le _ _
      _ ≤ (ETT.card + ERR.card) + (ERT.card + ETR.card) :=
          Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ = ETT.card + ERR.card + ERT.card + ETR.card := by omega
  have hETT_le : ETT.card ≤ 6 := by
    let D := T.image fun x => (x, x)
    have hD_card : D.card = 3 := by
      rw [Finset.card_image_of_injective T (fun x y h => (Prod.mk.inj h).1), hT_card]
    have hdisj : Disjoint ETT D := by
      rw [Finset.disjoint_left]
      intro p hp hD
      simp only [ETT, Finset.mem_filter] at hp
      simp only [D, Finset.mem_image] at hD
      obtain ⟨x, _, rfl⟩ := hD
      rw [hg_irrefl x] at hp; cases hp.2
    have hsub : ETT ∪ D ⊆ T ×ˢ T := by
      intro p hp
      simp only [Finset.mem_union, ETT, D, Finset.mem_filter, Finset.mem_image] at hp
      rcases hp with hp | ⟨x, hx, rfl⟩
      · exact hp.1
      · exact Finset.mem_product.mpr ⟨hx, hx⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hD_card, Finset.card_product, hT_card] at hc
    omega
  have hERR_le : ERR.card ≤ 16 := by
    have hb := two_color_k4_free_ordered_edges_le e0 e2 he0_irrefl he2_irrefl
      he0_symm he2_symm he0_tri he2_cn hg_k4 5 (by decide) R hR_card
    change ERR.card ≤ 2 * (5 * 5 / 4 + 5 - 3) at hb
    omega
  have hETR_eq : ETR.card = ERT.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ h
      simp only [ETR, ERT, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, by rw [hg_symm]; exact h.2⟩
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
      simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · intro ⟨a, b⟩ h
      simp only [ERT, Finset.mem_filter, Finset.mem_product] at h
      exact ⟨(b, a), by simp [ETR, h.1.1, h.1.2, hg_symm b a, h.2], rfl⟩
  have hdegT_le : ∀ v ∈ R, (T.filter fun t => g v t).card ≤ 2 := by
    intro v hv
    by_contra hgt
    have heq3 : (T.filter fun t => g v t).card = 3 := by
      have hle := Finset.card_le_card (Finset.filter_subset (fun t => g v t) T)
      omega
    have hall : T.filter (fun t => g v t) = T :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hT_card, heq3])
    have gv0 : g v t0 = true := by
      have : t0 ∈ T.filter (fun t => g v t) := by rw [hall]; simp [T]
      exact (Finset.mem_filter.mp this).2
    have gv1 : g v t1 = true := by
      have : t1 ∈ T.filter (fun t => g v t) := by rw [hall]; simp [T]
      exact (Finset.mem_filter.mp this).2
    have gv2 : g v t2 = true := by
      have : t2 ∈ T.filter (fun t => g v t) := by rw [hall]; simp [T]
      exact (Finset.mem_filter.mp this).2
    have hv_notT : v ∉ T := (Finset.mem_sdiff.mp hv).2
    have hv0 : v ≠ t0 := fun h => hv_notT (h ▸ by simp [T])
    have hv1 : v ≠ t1 := fun h => hv_notT (h ▸ by simp [T])
    have hv2 : v ≠ t2 := fun h => hv_notT (h ▸ by simp [T])
    have hf := hg_k4 v t0 t1 t2 hv0 hv1 hv2 h01 h02 h12 gv0 gv1 gv2 g01 g02
    change g t1 t2 = false at hf
    rw [hf] at g12; cases g12
  have hERT_eq_sum : ERT.card = ∑ v ∈ R, (T.filter fun t => g v t).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro ⟨a, b⟩ h
      simp only [ERT, Finset.mem_filter, Finset.mem_product] at h
      simp only [Finset.mem_sigma, Finset.mem_filter]
      exact ⟨h.1.1, h.1.2, h.2⟩
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · intro ⟨a, b⟩ h
      simp only [Finset.mem_sigma, Finset.mem_filter] at h
      exact ⟨(a, b), by simp [ERT, h.1, h.2.1, h.2.2], rfl⟩
  have hERT_le : ERT.card ≤ 10 := by
    rw [hERT_eq_sum]
    calc ∑ v ∈ R, (T.filter fun t => g v t).card
        ≤ ∑ _v ∈ R, 2 := Finset.sum_le_sum hdegT_le
      _ = R.card * 2 := by simp
      _ = 10 := by rw [hR_card]
  have hE_eq42 : E.card = 42 := hE
  have hERT_eq10 : ERT.card = 10 := by omega
  have hdegT_eq2 : ∀ v ∈ R, (T.filter fun t => g v t).card = 2 := by
    intro v hv
    by_contra hne
    have hlt : (T.filter fun t => g v t).card < 2 := Nat.lt_of_le_of_ne (hdegT_le v hv) hne
    have hsum_lt : ∑ u ∈ R, (T.filter fun t => g u t).card < ∑ _u ∈ R, 2 :=
      Finset.sum_lt_sum hdegT_le ⟨v, hv, hlt⟩
    simp only [Finset.sum_const, smul_eq_mul, hR_card] at hsum_lt
    omega
  refine ⟨t0, ht0, t1, ht1, t2, ht2, h01, h02, h12, g01, g02, g12, ?_⟩
  intro v hv
  have hc := hdegT_eq2 v hv
  match h0 : g v t0, h1 : g v t1, h2 : g v t2 with
  | false, true, true => exact Or.inl ⟨h0, h1, h2⟩
  | true, false, true => exact Or.inr (Or.inl ⟨h0, h1, h2⟩)
  | true, true, false => exact Or.inr (Or.inr ⟨h0, h1, h2⟩)
  | false, false, false =>
      have hfilt : T.filter (fun t => g v t) = ∅ := by
        ext t
        simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl | rfl) ht
        · rw [h0] at ht; cases ht
        · rw [h1] at ht; cases ht
        · rw [h2] at ht; cases ht
      rw [hfilt, Finset.card_empty] at hc; omega
  | false, false, true =>
      have hfilt : T.filter (fun t => g v t) = {t2} := by
        ext t
        simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, ht⟩
          · rw [h0] at ht; cases ht
          · rw [h1] at ht; cases ht
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), h2⟩
      rw [hfilt, Finset.card_singleton] at hc; omega
  | false, true, false =>
      have hfilt : T.filter (fun t => g v t) = {t1} := by
        ext t
        simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, ht⟩
          · rw [h0] at ht; cases ht
          · rfl
          · rw [h2] at ht; cases ht
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), h1⟩
      rw [hfilt, Finset.card_singleton] at hc; omega
  | true, false, false =>
      have hfilt : T.filter (fun t => g v t) = {t0} := by
        ext t
        simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, ht⟩
          · rfl
          · rw [h1] at ht; cases ht
          · rw [h2] at ht; cases ht
        · rintro rfl; exact ⟨Or.inl rfl, h0⟩
      rw [hfilt, Finset.card_singleton] at hc; omega
  | true, true, true =>
      have hfilt : T.filter (fun t => g v t) = T := by
        ext t
        simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          and_iff_left_iff_imp]
        rintro (rfl | rfl | rfl)
        · exact h0
        · exact h1
        · exact h2
      rw [hfilt, hT_card] at hc; omega

/-- Base case `k = 8` of the graph equality characterization. -/
private lemma graph_eq_eight
    (e0 e2 : α → α → Bool)
    (he0_irrefl : ∀ x, e0 x x = false)
    (he2_irrefl : ∀ x, e2 x x = false)
    (he0_symm : ∀ x y, e0 x y = e0 y x)
    (he2_symm : ∀ x y, e2 x y = e2 y x)
    (he0_tri : ∀ x y z, e0 x y = true → e0 y z = true → e0 x z = false)
    (he2_cn : ∀ (S : Finset α) (x y : α), e2 x y = true →
      (S.filter fun z => (e0 x z || e2 x z) && (e0 y z || e2 y z)).card ≤ 2)
    (hg_k4 : ∀ a b c d : α,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (e0 a b || e2 a b) = true → (e0 a c || e2 a c) = true → (e0 a d || e2 a d) = true →
      (e0 b c || e2 b c) = true → (e0 b d || e2 b d) = true → (e0 c d || e2 c d) = false)
    (S : Finset α) (hS : S.card = 8)
    (hE : ((S ×ˢ S).filter fun p => e0 p.1 p.2 || e2 p.1 p.2).card = 42) :
    Nonempty (TripartiteExtremal e0 e2 S 8) := by
  let g : α → α → Bool := fun x y => e0 x y || e2 x y
  have hg_irrefl : ∀ x, g x x = false := fun x => by simp [g, he0_irrefl x, he2_irrefl x]
  have hg_symm : ∀ x y, g x y = g y x := fun x y => by simp [g, he0_symm x y, he2_symm x y]
  obtain ⟨t0, ht0, t1, ht1, t2, ht2, h01, h02, h12, g01, g02, g12, hv_miss_unique⟩ :=
    graph_eq_eight_miss_unique e0 e2 he0_irrefl he2_irrefl he0_symm he2_symm he0_tri he2_cn hg_k4
      S hS hE
  let T : Finset α := {t0, t1, t2}
  have hT_sub : T ⊆ S := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  let R : Finset α := S \ T
  have hTR_union : T ∪ R = S := Finset.union_sdiff_of_subset hT_sub
  have hv_miss_g : ∀ v ∈ R,
      (g v t0 = false ∧ g v t1 = true ∧ g v t2 = true) ∨
      (g v t0 = true ∧ g v t1 = false ∧ g v t2 = true) ∨
      (g v t0 = true ∧ g v t1 = true ∧ g v t2 = false) := hv_miss_unique
  let E := (S ×ˢ S).filter fun p => g p.1 p.2
  have hE_eq : E.card = 42 := hE
  let C0 : Finset α := insert t0 (R.filter fun v => g v t0 = false)
  let C1 : Finset α := insert t1 (R.filter fun v => g v t1 = false)
  let C2 : Finset α := insert t2 (R.filter fun v => g v t2 = false)
  have hmem_C0 : ∀ x ∈ C0, x = t0 ∨ (x ∈ R ∧ g x t0 = false ∧ g x t1 = true ∧ g x t2 = true) := by
    intro x hx
    simp only [C0, Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨hxR, hx0⟩
    · exact Or.inl rfl
    · rcases hv_miss_g x hxR with ⟨_, h1, h2⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
      · exact Or.inr ⟨hxR, hx0, h1, h2⟩
      · rw [h0] at hx0; cases hx0
      · rw [h0] at hx0; cases hx0
  have hmem_C1 : ∀ x ∈ C1, x = t1 ∨ (x ∈ R ∧ g x t0 = true ∧ g x t1 = false ∧ g x t2 = true) := by
    intro x hx
    simp only [C1, Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨hxR, hx1⟩
    · exact Or.inl rfl
    · rcases hv_miss_g x hxR with ⟨_, h1, _⟩ | ⟨h0, _, h2⟩ | ⟨_, h1, _⟩
      · rw [h1] at hx1; cases hx1
      · exact Or.inr ⟨hxR, h0, hx1, h2⟩
      · rw [h1] at hx1; cases hx1
  have hmem_C2 : ∀ x ∈ C2, x = t2 ∨ (x ∈ R ∧ g x t0 = true ∧ g x t1 = true ∧ g x t2 = false) := by
    intro x hx
    simp only [C2, Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨hxR, hx2⟩
    · exact Or.inl rfl
    · rcases hv_miss_g x hxR with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨h0, h1, _⟩
      · rw [h2] at hx2; cases hx2
      · rw [h2] at hx2; cases hx2
      · exact Or.inr ⟨hxR, h0, h1, hx2⟩
  have h01_disj : Disjoint C0 C1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rcases hmem_C0 x hx0 with hx_eq | ⟨hxR, hx0f, _, _⟩
    · subst x
      rcases hmem_C1 t0 hx1 with h | ⟨ht0R, _, _, _⟩
      · exact h01 h
      · exact (Finset.mem_sdiff.mp ht0R).2 (by simp [T])
    · rcases hmem_C1 x hx1 with hx_eq | ⟨_, hx0t, _, _⟩
      · subst x; exact (Finset.mem_sdiff.mp hxR).2 (by simp [T])
      · rw [hx0t] at hx0f; cases hx0f
  have h02_disj : Disjoint C0 C2 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx2
    rcases hmem_C0 x hx0 with hx_eq | ⟨hxR, hx0f, _, _⟩
    · subst x
      rcases hmem_C2 t0 hx2 with h | ⟨ht0R, _, _, _⟩
      · exact h02 h
      · exact (Finset.mem_sdiff.mp ht0R).2 (by simp [T])
    · rcases hmem_C2 x hx2 with hx_eq | ⟨_, hx0t, _, _⟩
      · subst x; exact (Finset.mem_sdiff.mp hxR).2 (by simp [T])
      · rw [hx0t] at hx0f; cases hx0f
  have h12_disj : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases hmem_C1 x hx1 with hx_eq | ⟨hxR, _, hx1f, _⟩
    · subst x
      rcases hmem_C2 t1 hx2 with h | ⟨ht1R, _, _, _⟩
      · exact h12 h
      · exact (Finset.mem_sdiff.mp ht1R).2 (by simp [T])
    · rcases hmem_C2 x hx2 with hx_eq | ⟨_, _, hx1t, _⟩
      · subst x; exact (Finset.mem_sdiff.mp hxR).2 (by simp [T])
      · rw [hx1t] at hx1f; cases hx1f
  have hC_union : (C0 ∪ C1) ∪ C2 = S := by
    ext x
    constructor
    · intro hx
      simp only [Finset.mem_union] at hx
      rcases hx with (hx0 | hx1) | hx2
      · rcases hmem_C0 x hx0 with rfl | ⟨hxR, _⟩
        · exact ht0
        · exact Finset.sdiff_subset hxR
      · rcases hmem_C1 x hx1 with rfl | ⟨hxR, _⟩
        · exact ht1
        · exact Finset.sdiff_subset hxR
      · rcases hmem_C2 x hx2 with rfl | ⟨hxR, _⟩
        · exact ht2
        · exact Finset.sdiff_subset hxR
    · intro hx
      rw [← hTR_union, Finset.mem_union] at hx
      rcases hx with hxT | hxR
      · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
        rcases hxT with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [C0]))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [C1]))
        · exact Finset.mem_union_right _ (by simp [C2])
      · rcases hv_miss_g x hxR with ⟨h0, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxR, h0⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxR, h1⟩)))
        · exact Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxR, h2⟩))
  have hC_card_sum : C0.card + C1.card + C2.card = 8 := by
    have hdisj012 : Disjoint (C0 ∪ C1) C2 := Finset.disjoint_union_left.mpr ⟨h02_disj, h12_disj⟩
    have hc := congrArg Finset.card hC_union
    rw [Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint h01_disj, hS] at hc
    exact hc
  -- Each class `C0`, `C1`, `C2` is an independent set in `g`.
  have hC0_ind : ∀ u ∈ C0, ∀ v ∈ C0, g u v = false := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv; exact hg_irrefl u
    · rcases hmem_C0 u hu with rfl | ⟨huR, hu0, hu1, hu2⟩
      · rcases hmem_C0 v hv with rfl | ⟨_, hv0, _, _⟩
        · exact absurd rfl huv
        · rw [hg_symm]; exact hv0
      · rcases hmem_C0 v hv with rfl | ⟨hvR, _, hv1, hv2⟩
        · exact hu0
        · have hu1_ne : u ≠ t1 := fun h => (Finset.mem_sdiff.mp huR).2 (h ▸ by simp [T])
          have hu2_ne : u ≠ t2 := fun h => (Finset.mem_sdiff.mp huR).2 (h ▸ by simp [T])
          have hv1_ne : v ≠ t1 := fun h => (Finset.mem_sdiff.mp hvR).2 (h ▸ by simp [T])
          have hv2_ne : v ≠ t2 := fun h => (Finset.mem_sdiff.mp hvR).2 (h ▸ by simp [T])
          exact hg_k4 t1 t2 u v h12 hu1_ne.symm hv1_ne.symm hu2_ne.symm hv2_ne.symm huv
            g12 (by change g t1 u = true; rw [hg_symm]; exact hu1)
            (by change g t1 v = true; rw [hg_symm]; exact hv1)
            (by change g t2 u = true; rw [hg_symm]; exact hu2)
            (by change g t2 v = true; rw [hg_symm]; exact hv2)
  have hC1_ind : ∀ u ∈ C1, ∀ v ∈ C1, g u v = false := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv; exact hg_irrefl u
    · rcases hmem_C1 u hu with rfl | ⟨huR, hu0, hu1, hu2⟩
      · rcases hmem_C1 v hv with rfl | ⟨_, _, hv1, _⟩
        · exact absurd rfl huv
        · rw [hg_symm]; exact hv1
      · rcases hmem_C1 v hv with rfl | ⟨hvR, hv0, _, hv2⟩
        · exact hu1
        · have hu0_ne : u ≠ t0 := fun h => (Finset.mem_sdiff.mp huR).2 (h ▸ by simp [T])
          have hu2_ne : u ≠ t2 := fun h => (Finset.mem_sdiff.mp huR).2 (h ▸ by simp [T])
          have hv0_ne : v ≠ t0 := fun h => (Finset.mem_sdiff.mp hvR).2 (h ▸ by simp [T])
          have hv2_ne : v ≠ t2 := fun h => (Finset.mem_sdiff.mp hvR).2 (h ▸ by simp [T])
          exact hg_k4 t0 t2 u v h02 hu0_ne.symm hv0_ne.symm hu2_ne.symm hv2_ne.symm huv
            g02 (by change g t0 u = true; rw [hg_symm]; exact hu0)
            (by change g t0 v = true; rw [hg_symm]; exact hv0)
            (by change g t2 u = true; rw [hg_symm]; exact hu2)
            (by change g t2 v = true; rw [hg_symm]; exact hv2)
  have hC2_ind : ∀ u ∈ C2, ∀ v ∈ C2, g u v = false := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv; exact hg_irrefl u
    · rcases hmem_C2 u hu with rfl | ⟨huR, hu0, hu1, hu2⟩
      · rcases hmem_C2 v hv with rfl | ⟨_, _, _, hv2⟩
        · exact absurd rfl huv
        · rw [hg_symm]; exact hv2
      · rcases hmem_C2 v hv with rfl | ⟨hvR, hv0, hv1, _⟩
        · exact hu2
        · have hu0_ne : u ≠ t0 := fun h => (Finset.mem_sdiff.mp huR).2 (h ▸ by simp [T])
          have hu1_ne : u ≠ t1 := fun h => (Finset.mem_sdiff.mp huR).2 (h ▸ by simp [T])
          have hv0_ne : v ≠ t0 := fun h => (Finset.mem_sdiff.mp hvR).2 (h ▸ by simp [T])
          have hv1_ne : v ≠ t1 := fun h => (Finset.mem_sdiff.mp hvR).2 (h ▸ by simp [T])
          exact hg_k4 t0 t1 u v h01 hu0_ne.symm hv0_ne.symm hu1_ne.symm hv1_ne.symm huv
            g01 (by change g t0 u = true; rw [hg_symm]; exact hu0)
            (by change g t0 v = true; rw [hg_symm]; exact hv0)
            (by change g t1 u = true; rw [hg_symm]; exact hu1)
            (by change g t1 v = true; rw [hg_symm]; exact hv1)
  -- Count non-edges inside `C0 ×ˢ C0`, `C1 ×ˢ C1`, `C2 ×ˢ C2`.
  let Intra : Finset (α × α) := ((C0 ×ˢ C0) ∪ (C1 ×ˢ C1)) ∪ (C2 ×ˢ C2)
  have hIntra_sub : Intra ⊆ S ×ˢ S := by
    intro ⟨a, b⟩ hp
    simp only [Intra, Finset.mem_union, Finset.mem_product] at hp
    rw [Finset.mem_product, ← hC_union]
    rcases hp with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩
    · exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ ha),
        Finset.mem_union_left _ (Finset.mem_union_left _ hb)⟩
    · exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ ha),
        Finset.mem_union_left _ (Finset.mem_union_right _ hb)⟩
    · exact ⟨Finset.mem_union_right _ ha, Finset.mem_union_right _ hb⟩
  have hIntra_card : Intra.card = C0.card * C0.card + C1.card * C1.card + C2.card * C2.card := by
    have hd01 : Disjoint (C0 ×ˢ C0) (C1 ×ˢ C1) := by
      rw [Finset.disjoint_left]; intro ⟨a, _⟩ h1 h2
      exact Finset.disjoint_left.mp h01_disj (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
    have hd012 : Disjoint ((C0 ×ˢ C0) ∪ (C1 ×ˢ C1)) (C2 ×ˢ C2) := by
      rw [Finset.disjoint_left]; intro ⟨a, _⟩ h1 h2
      simp only [Finset.mem_union, Finset.mem_product] at h1 h2
      rcases h1 with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact Finset.disjoint_left.mp h02_disj ha h2.1
      · exact Finset.disjoint_left.mp h12_disj ha h2.1
    simp only [Intra, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      Finset.card_product]
  have hE_sub_sdiff : E ⊆ (S ×ˢ S) \ Intra := by
    intro ⟨a, b⟩ hp
    simp only [E, Finset.mem_filter] at hp
    rw [Finset.mem_sdiff]
    refine ⟨hp.1, ?_⟩
    simp only [Intra, Finset.mem_union, Finset.mem_product]
    rintro ((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩)
    · rw [hC0_ind a ha b hb] at hp; cases hp.2
    · rw [hC1_ind a ha b hb] at hp; cases hp.2
    · rw [hC2_ind a ha b hb] at hp; cases hp.2
  have hsdiff_card : ((S ×ˢ S) \ Intra).card = 64 - Intra.card := by
    rw [Finset.card_sdiff_of_subset hIntra_sub, Finset.card_product, hS]
  have hle_sdiff := Finset.card_le_card hE_sub_sdiff
  rw [hE_eq, hsdiff_card, hIntra_card] at hle_sdiff
  have hsq_le : C0.card * C0.card + C1.card * C1.card + C2.card * C2.card ≤ 22 := by omega
  have hsizes := triple_sum_8_sq_le_22 C0.card C1.card C2.card hC_card_sum hsq_le
  have hsq_eq : C0.card * C0.card + C1.card * C1.card + C2.card * C2.card = 22 := by
    rcases hsizes with ⟨h0, h1, h2⟩ | ⟨h1, h0, h2⟩ | ⟨h2, h0, h1⟩ <;> rw [h0, h1, h2]
  have hE_eq_sdiff : E = (S ×ˢ S) \ Intra :=
    Finset.eq_of_subset_of_card_le hE_sub_sdiff (by rw [hE_eq, hsdiff_card, hIntra_card, hsq_eq])
  have hg_iff_C : ∀ x ∈ S, ∀ y ∈ S,
      g x y = true ↔ ¬ ((x ∈ C0 ∧ y ∈ C0) ∨ (x ∈ C1 ∧ y ∈ C1) ∨ (x ∈ C2 ∧ y ∈ C2)) := by
    intro x hx y hy
    have hmem : (x, y) ∈ E ↔ (x, y) ∈ (S ×ˢ S) \ Intra := by rw [hE_eq_sdiff]
    simp only [E, Intra, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_union, hx, hy, and_self, true_and] at hmem
    exact hmem.trans (not_congr ⟨fun h => by rcases h with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
      fun h => by rcases h with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h⟩)
  rcases hsizes with ⟨h0, h1, h2⟩ | ⟨h1, h0, h2⟩ | ⟨h2, h0, h1⟩
  · have hu : (C1 ∪ C0) ∪ C2 = S := by
      rw [← hC_union]; ext x; simp only [Finset.mem_union]
      exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl (Or.inr h); exact Or.inl (Or.inl h); exact Or.inr h,
        fun h => by rcases h with (h | h) | h; exact Or.inl (Or.inr h); exact Or.inl (Or.inl h); exact Or.inr h⟩
    exact tripartite_force_colors e0 e2 he0_symm he0_tri he2_cn S C1 C0 C2 8 (by decide)
      h01_disj.symm h12_disj h02_disj hu (by omega) h0 (by omega)
      (fun x hx y hy => (hg_iff_C x hx y hy).trans (not_congr
        ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
         fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)⟩))
  · exact tripartite_force_colors e0 e2 he0_symm he0_tri he2_cn S C0 C1 C2 8 (by decide)
      h01_disj h02_disj h12_disj hC_union (by omega) h1 (by omega) hg_iff_C
  · have hu : (C0 ∪ C2) ∪ C1 = S := by
      rw [← hC_union]; ext x; simp only [Finset.mem_union]
      exact ⟨fun h => by rcases h with (h | h) | h; exact Or.inl (Or.inl h); exact Or.inr h; exact Or.inl (Or.inr h),
        fun h => by rcases h with (h | h) | h; exact Or.inl (Or.inl h); exact Or.inr h; exact Or.inl (Or.inr h)⟩
    exact tripartite_force_colors e0 e2 he0_symm he0_tri he2_cn S C0 C2 C1 8 (by decide)
      h02_disj h01_disj h12_disj.symm hu (by omega) h2 (by omega)
      (fun x hx y hy => (hg_iff_C x hx y hy).trans (not_congr
        ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h),
         fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩))

/-- Extend complete tripartite adjacency when inserting `v` into the first class `X`
with `g v z = true ↔ z ∈ Y ∪ Z` for all `z ∈ S.erase v`. -/
private lemma hg_iff_insert_first
    (g : α → α → Bool) (hg_irrefl : ∀ x, g x x = false) (hg_symm : ∀ x y, g x y = g y x)
    (S X Y Z : Finset α) (v : α)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hvY : v ∉ Y) (hvZ : v ∉ Z)
    (hunion : (X ∪ Y) ∪ Z = S.erase v)
    (hg_S' : ∀ x ∈ S.erase v, ∀ y ∈ S.erase v,
      g x y = true ↔ ¬ ((x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y) ∨ (x ∈ Z ∧ y ∈ Z)))
    (hgv_iff : ∀ z ∈ S.erase v, g v z = true ↔ z ∈ Y ∪ Z) :
    ∀ x ∈ S, ∀ y ∈ S,
      g x y = true ↔
        ¬ ((x ∈ insert v X ∧ y ∈ insert v X) ∨ (x ∈ Y ∧ y ∈ Y) ∨ (x ∈ Z ∧ y ∈ Z)) := by
  intro x hx y hy
  by_cases hxv : x = v
  · rw [hxv]
    by_cases hyv : y = v
    · rw [hyv]; simp [hg_irrefl]
    · have hyS' : y ∈ S.erase v := Finset.mem_erase.mpr ⟨hyv, hy⟩
      rw [hgv_iff y hyS']
      have hy_part := hyS'; rw [← hunion, Finset.mem_union, Finset.mem_union] at hy_part
      constructor
      · intro hyYZ
        rintro (⟨_, hyX1⟩ | ⟨hvY', _⟩ | ⟨hvZ', _⟩)
        · simp only [Finset.mem_insert, hyv, false_or] at hyX1
          rcases Finset.mem_union.mp hyYZ with hyY | hyZ
          · exact Finset.disjoint_left.mp hXY hyX1 hyY
          · exact Finset.disjoint_left.mp hXZ hyX1 hyZ
        · exact hvY hvY'
        · exact hvZ hvZ'
      · intro hnot
        rcases hy_part with (hyX | hyY) | hyZ
        · exact absurd (Or.inl ⟨Finset.mem_insert_self v X, Finset.mem_insert_of_mem hyX⟩) hnot
        · exact Finset.mem_union_left _ hyY
        · exact Finset.mem_union_right _ hyZ
  · by_cases hyv : y = v
    · rw [hyv]
      have hxS' : x ∈ S.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
      rw [hg_symm, hgv_iff x hxS']
      have hx_part := hxS'; rw [← hunion, Finset.mem_union, Finset.mem_union] at hx_part
      constructor
      · intro hxYZ
        rintro (⟨hxX1, _⟩ | ⟨_, hvY'⟩ | ⟨_, hvZ'⟩)
        · simp only [Finset.mem_insert, hxv, false_or] at hxX1
          rcases Finset.mem_union.mp hxYZ with hxY | hxZ
          · exact Finset.disjoint_left.mp hXY hxX1 hxY
          · exact Finset.disjoint_left.mp hXZ hxX1 hxZ
        · exact hvY hvY'
        · exact hvZ hvZ'
      · intro hnot
        rcases hx_part with (hxX | hxY) | hxZ
        · exact absurd (Or.inl ⟨Finset.mem_insert_of_mem hxX, Finset.mem_insert_self v X⟩) hnot
        · exact Finset.mem_union_left _ hxY
        · exact Finset.mem_union_right _ hxZ
    · have hxS' : x ∈ S.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
      have hyS' : y ∈ S.erase v := Finset.mem_erase.mpr ⟨hyv, hy⟩
      rw [hg_S' x hxS' y hyS']
      simp only [Finset.mem_insert, hxv, hyv, false_or]

/-- Find a vertex `v ∈ S` of degree `(k + 3) / 2` whose removal leaves an extremal `k`-vertex graph. -/
private lemma graph_eq_step_find_low_deg
    (e0 e2 : α → α → Bool)
    (he0_irrefl : ∀ x, e0 x x = false)
    (he2_irrefl : ∀ x, e2 x x = false)
    (he0_symm : ∀ x y, e0 x y = e0 y x)
    (he2_symm : ∀ x y, e2 x y = e2 y x)
    (he0_tri : ∀ x y z, e0 x y = true → e0 y z = true → e0 x z = false)
    (he2_cn : ∀ (S : Finset α) (x y : α), e2 x y = true →
      (S.filter fun z => (e0 x z || e2 x z) && (e0 y z || e2 y z)).card ≤ 2)
    (hg_k4 : ∀ a b c d : α,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (e0 a b || e2 a b) = true → (e0 a c || e2 a c) = true → (e0 a d || e2 a d) = true →
      (e0 b c || e2 b c) = true → (e0 b d || e2 b d) = true → (e0 c d || e2 c d) = false)
    (k : ℕ) (hk : 8 ≤ k) (S : Finset α) (hS : S.card = k + 1)
    (hE : ((S ×ˢ S).filter fun p => e0 p.1 p.2 || e2 p.1 p.2).card =
      2 * ((k + 1) * (k + 1) / 4 + (k + 1) - 3)) :
    ∃ v ∈ S,
      (((S.erase v) ×ˢ (S.erase v)).filter fun p => e0 p.1 p.2 || e2 p.1 p.2).card =
        2 * (k * k / 4 + k - 3) ∧
      (S.filter fun z => e0 v z || e2 v z).card = (k + 3) / 2 := by
  let g : α → α → Bool := fun x y => e0 x y || e2 x y
  have hg_symm : ∀ x y, g x y = g y x := fun x y => by simp [g, he0_symm x y, he2_symm x y]
  let E := (S ×ˢ S).filter fun p => g p.1 p.2
  have hE_eq : E.card = 2 * ((k + 1) * (k + 1) / 4 + (k + 1) - 3) := hE
  have hE_pos : 0 < E.card := by
    have : 0 < (k + 1) * (k + 1) / 4 + (k + 1) - 3 := by
      have : 81 ≤ (k + 1) * (k + 1) := by nlinarith
      omega
    omega
  have hE_ne : E.Nonempty := Finset.card_pos.mp hE_pos
  have hex_pair : ∃ x ∈ S, ∃ y ∈ S, (S.filter fun z => g x z && g y z).card ≤ 2 := by
    let E2 := (S ×ˢ S).filter fun p => e2 p.1 p.2
    by_cases hE2 : E2.Nonempty
    · obtain ⟨⟨x, y⟩, hxy⟩ := hE2
      simp only [E2, Finset.mem_filter, Finset.mem_product] at hxy
      exact ⟨x, hxy.1.1, y, hxy.1.2, he2_cn S x y hxy.2⟩
    · have hE2_empty : ∀ u ∈ S, ∀ v ∈ S, e2 u v = false := by
        intro u hu v hv
        by_contra hne
        have ht : e2 u v = true := by cases h : e2 u v <;> simp_all
        exact hE2 ⟨(u, v), by simp [E2, hu, hv, ht]⟩
      obtain ⟨⟨x, y⟩, hxy⟩ := hE_ne
      simp only [E, Finset.mem_filter, Finset.mem_product] at hxy
      have he0xy : e0 x y = true := by
        have := hxy.2
        simp only [g, hE2_empty x hxy.1.1 y hxy.1.2, Bool.or_false] at this
        exact this
      have hcn0 : (S.filter fun z => g x z && g y z) = ∅ := by
        ext z
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hz hgz
        simp only [Bool.and_eq_true] at hgz
        have he0xz : e0 x z = true := by
          have := hgz.1
          simp only [g, hE2_empty x hxy.1.1 z hz, Bool.or_false] at this
          exact this
        have he0yz : e0 y z = true := by
          have := hgz.2
          simp only [g, hE2_empty y hxy.1.2 z hz, Bool.or_false] at this
          exact this
        have hfalse := he0_tri x y z he0xy he0yz
        rw [hfalse] at he0xz; cases he0xz
      exact ⟨x, hxy.1.1, y, hxy.1.2, by rw [hcn0, Finset.card_empty]; omega⟩
  obtain ⟨x, hx, y, hy, hcn⟩ := hex_pair
  let Nx := S.filter fun z => g x z
  let Ny := S.filter fun z => g y z
  have hsum_deg : Nx.card + Ny.card ≤ k + 3 := by
    have hunion : (Nx ∪ Ny).card ≤ k + 1 := by
      rw [← hS]
      refine Finset.card_le_card fun z hz => ?_
      simp only [Finset.mem_union, Nx, Ny, Finset.mem_filter] at hz
      rcases hz with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    have hinter : Nx ∩ Ny = S.filter fun z => g x z && g y z := by
      ext z
      simp only [Finset.mem_inter, Nx, Ny, Finset.mem_filter, Bool.and_eq_true]
      exact ⟨fun ⟨⟨hz, hx'⟩, ⟨_, hy'⟩⟩ => ⟨hz, hx', hy'⟩,
        fun ⟨hz, hx', hy'⟩ => ⟨⟨hz, hx'⟩, ⟨hz, hy'⟩⟩⟩
    have hinc := Finset.card_union_add_card_inter Nx Ny
    rw [hinter] at hinc
    omega
  have hex_v : ∃ v ∈ S, (S.filter fun z => g v z).card ≤ (k + 3) / 2 := by
    by_cases hle : Nx.card ≤ Ny.card
    · exact ⟨x, hx, by change Nx.card ≤ (k + 3) / 2; omega⟩
    · exact ⟨y, hy, by change Ny.card ≤ (k + 3) / 2; omega⟩
  obtain ⟨v, hv, hdeg_le⟩ := hex_v
  let S' := S.erase v
  have hS' : S'.card = k := by rw [Finset.card_erase_of_mem hv, hS]; omega
  let E' := (S' ×ˢ S').filter fun p => g p.1 p.2
  let Nv := S.filter fun z => g v z
  let L := Nv.image fun z => (v, z)
  let R := Nv.image fun z => (z, v)
  have hsub : E ⊆ (E' ∪ L) ∪ R := by
    intro ⟨a, b⟩ hp
    simp only [E, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨ha, hb⟩, hgab⟩
    simp only [Finset.mem_union, E', L, R, Nv, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image, S', Finset.mem_erase]
    by_cases hav : a = v
    · left; right; subst a; exact ⟨b, ⟨hb, hgab⟩, rfl⟩
    · by_cases hbv : b = v
      · right; subst b; exact ⟨a, ⟨ha, by rw [hg_symm]; exact hgab⟩, rfl⟩
      · left; left; exact ⟨⟨⟨hav, ha⟩, ⟨hbv, hb⟩⟩, hgab⟩
  have hcard_le : E.card ≤ E'.card + Nv.card + Nv.card := by
    calc E.card
        ≤ ((E' ∪ L) ∪ R).card := Finset.card_le_card hsub
      _ ≤ (E' ∪ L).card + R.card := Finset.card_union_le _ _
      _ ≤ E'.card + L.card + R.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ E'.card + Nv.card + Nv.card := by
          have hL : L.card ≤ Nv.card := Finset.card_image_le
          have hR : R.card ≤ Nv.card := Finset.card_image_le
          omega
  have hE'_le : E'.card ≤ 2 * (k * k / 4 + k - 3) :=
    two_color_k4_free_ordered_edges_le e0 e2 he0_irrefl he2_irrefl
      he0_symm he2_symm he0_tri he2_cn hg_k4 k (by omega) S' hS'
  have hstep := even_interior_bound_step k (by omega)
  have hdeg_le' : Nv.card ≤ (k + 3) / 2 := hdeg_le
  exact ⟨v, hv, by change E'.card = _; omega, by change Nv.card = _; omega⟩

/-- Extend a tripartite decomposition from `S.erase v` to `S` when `deg_S(v) = (k + 3) / 2`. -/
private lemma graph_eq_step_extend
    (e0 e2 : α → α → Bool)
    (he0_irrefl : ∀ x, e0 x x = false)
    (he2_irrefl : ∀ x, e2 x x = false)
    (he0_symm : ∀ x y, e0 x y = e0 y x)
    (he2_symm : ∀ x y, e2 x y = e2 y x)
    (he0_tri : ∀ x y z, e0 x y = true → e0 y z = true → e0 x z = false)
    (he2_cn : ∀ (S : Finset α) (x y : α), e2 x y = true →
      (S.filter fun z => (e0 x z || e2 x z) && (e0 y z || e2 y z)).card ≤ 2)
    (k : ℕ) (hk : 8 ≤ k) (S : Finset α) (v : α) (hv : v ∈ S)
    (hdeg_eq : (S.filter fun z => e0 v z || e2 v z).card = (k + 3) / 2)
    (hIH : TripartiteExtremal e0 e2 (S.erase v) k) :
    Nonempty (TripartiteExtremal e0 e2 S (k + 1)) := by
  let g : α → α → Bool := fun x y => e0 x y || e2 x y
  have hg_irrefl : ∀ x, g x x = false := fun x => by simp [g, he0_irrefl x, he2_irrefl x]
  have hg_symm : ∀ x y, g x y = g y x := fun x y => by simp [g, he0_symm x y, he2_symm x y]
  let S' := S.erase v
  let Nv := S.filter fun z => g v z
  let A' := hIH.A
  let M' := hIH.M
  let B' := hIH.B
  have hv_notS' : v ∉ S' := Finset.notMem_erase v S
  have hA'_sub : A' ⊆ S' := fun z hz => by
    show z ∈ S.erase v
    rw [← hIH.hunion]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hz)
  have hM'_sub : M' ⊆ S' := fun z hz => by
    show z ∈ S.erase v
    rw [← hIH.hunion]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hz)
  have hB'_sub : B' ⊆ S' := fun z hz => by
    show z ∈ S.erase v
    rw [← hIH.hunion]
    exact Finset.mem_union_right _ hz
  have hv_notA' : v ∉ A' := fun h => hv_notS' (hA'_sub h)
  have hv_notM' : v ∉ M' := fun h => hv_notS' (hM'_sub h)
  have hv_notB' : v ∉ B' := fun h => hv_notS' (hB'_sub h)
  have hNv_sub_S' : Nv ⊆ S' := by
    intro z hz
    simp only [Nv, Finset.mem_filter] at hz
    refine Finset.mem_erase.mpr ⟨?_, hz.1⟩
    intro hzv; rw [hzv, hg_irrefl] at hz; cases hz.2
  have hnot_both : ¬ ((∃ a ∈ A', g v a = true) ∧ (∃ b ∈ B', g v b = true)) := by
    rintro ⟨⟨a, ha, hva⟩, ⟨b, hb, hvb⟩⟩
    have he2ab : e2 a b = true := hIH.he2_AB a ha b hb
    have hsub3 : insert v M' ⊆ S.filter fun z => g a z && g b z := by
      intro z hz
      simp only [Finset.mem_insert] at hz
      simp only [Finset.mem_filter, Bool.and_eq_true]
      rcases hz with rfl | hzM
      · exact ⟨hv, by rw [hg_symm]; exact hva, by rw [hg_symm]; exact hvb⟩
      · exact ⟨Finset.mem_of_mem_erase (hM'_sub hzM),
          by rw [hg_symm]; simp [g, hIH.he0_MA z hzM a ha],
          by rw [hg_symm]; simp [g, hIH.he0_MB z hzM b hb]⟩
    have hc := Finset.card_le_card hsub3
    rw [Finset.card_insert_of_notMem hv_notM', hIH.hM] at hc
    have hle2 : (S.filter fun z => g a z && g b z).card ≤ 2 := he2_cn S a b he2ab
    omega
  have hcases : (∀ a ∈ A', g v a = false) ∨ (∀ b ∈ B', g v b = false) := by
    by_cases hA : ∀ a ∈ A', g v a = false
    · exact Or.inl hA
    · right
      have hexA : ∃ a ∈ A', g v a ≠ false := by
        by_contra hall; apply hA; intro a ha; by_contra hne; exact hall ⟨a, ha, hne⟩
      obtain ⟨a, ha, hva_ne⟩ := hexA
      have hva : g v a = true := by cases h : g v a <;> simp_all
      intro b hb; by_contra hvb_ne
      have hvb : g v b = true := by cases h : g v b <;> simp_all
      exact hnot_both ⟨⟨a, ha, hva⟩, ⟨b, hb, hvb⟩⟩
  have hdeg_eq' : Nv.card = (k + 3) / 2 := hdeg_eq
  have hNv_card_MB' : (M' ∪ B').card = (k + 3) / 2 := by
    rw [Finset.card_union_of_disjoint hIH.hMB, hIH.hM, hIH.hB]; omega
  rcases hcases with hnoA | hnoB
  · have hNv_sub : Nv ⊆ M' ∪ B' := by
      intro z hz
      have hzS' : z ∈ (A' ∪ M') ∪ B' := by rw [hIH.hunion]; exact hNv_sub_S' hz
      simp only [Finset.mem_union] at hzS'
      rcases hzS' with (hzA | hzM) | hzB
      · have hgvz := (Finset.mem_filter.mp hz).2
        rw [hnoA z hzA] at hgvz; cases hgvz
      · exact Finset.mem_union_left _ hzM
      · exact Finset.mem_union_right _ hzB
    have hNv_eq : Nv = M' ∪ B' :=
      Finset.eq_of_subset_of_card_le hNv_sub (by rw [hdeg_eq', hNv_card_MB'])
    have hgv_iff : ∀ z ∈ S', g v z = true ↔ z ∈ M' ∪ B' := fun z hz => by
      constructor
      · intro hgvz; rw [← hNv_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hz, hgvz⟩
      · intro hzMB; rw [← hNv_eq] at hzMB; exact (Finset.mem_filter.mp hzMB).2
    let A1 := insert v A'
    have hA1_card : A1.card = (k - 2) / 2 + 1 := by
      rw [Finset.card_insert_of_notMem hv_notA', hIH.hA]
    have hA1M : Disjoint A1 M' := Finset.disjoint_insert_left.mpr ⟨hv_notM', hIH.hAM⟩
    have hA1B : Disjoint A1 B' := Finset.disjoint_insert_left.mpr ⟨hv_notB', hIH.hAB⟩
    have hunion1 : (A1 ∪ M') ∪ B' = S := by
      ext z; simp only [A1, Finset.mem_union, Finset.mem_insert]
      by_cases hzv : z = v
      · rw [hzv]; simp [hv]
      · have hmem : z ∈ (A' ∪ M') ∪ B' ↔ z ∈ S' := by rw [hIH.hunion]
        simp only [Finset.mem_union, S', Finset.mem_erase, hzv, ne_eq, not_false_eq_true,
          true_and] at hmem
        constructor
        · rintro (((rfl | hzA) | hzM) | hzB)
          · exact hv
          · exact hmem.mp (Or.inl (Or.inl hzA))
          · exact hmem.mp (Or.inl (Or.inr hzM))
          · exact hmem.mp (Or.inr hzB)
        · intro hzS
          rcases hmem.mpr hzS with (hzA | hzM) | hzB
          · exact Or.inl (Or.inl (Or.inr hzA))
          · exact Or.inl (Or.inr hzM)
          · exact Or.inr hzB
    have hg_iff1 : ∀ x ∈ S, ∀ y ∈ S,
        g x y = true ↔ ¬ ((x ∈ A1 ∧ y ∈ A1) ∨ (x ∈ M' ∧ y ∈ M') ∨ (x ∈ B' ∧ y ∈ B')) :=
      hg_iff_insert_first g hg_irrefl hg_symm S A' M' B' v
        hIH.hAM hIH.hAB hv_notM' hv_notB' hIH.hunion hIH.hg_iff hgv_iff
    have hB'_card : B'.card = k - 2 - (k - 2) / 2 := hIH.hB
    by_cases hleAB : A1.card ≤ B'.card
    · exact tripartite_force_colors e0 e2 he0_symm he0_tri he2_cn S A1 M' B' (k + 1) (by omega)
        hA1M hA1B hIH.hMB hunion1 (by omega) hIH.hM (by omega) hg_iff1
    · have hunion1' : (B' ∪ M') ∪ A1 = S := by
        rw [← hunion1]; ext z; simp only [Finset.mem_union]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl h)
        · rintro ((h | h) | h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl h)
      have hg_iff1' : ∀ x ∈ S, ∀ y ∈ S,
          g x y = true ↔ ¬ ((x ∈ B' ∧ y ∈ B') ∨ (x ∈ M' ∧ y ∈ M') ∨ (x ∈ A1 ∧ y ∈ A1)) := by
        intro x hx y hy
        rw [hg_iff1 x hx y hy]
        exact not_congr ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h,
          fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h⟩
      exact tripartite_force_colors e0 e2 he0_symm he0_tri he2_cn S B' M' A1 (k + 1) (by omega)
        hIH.hMB.symm hA1B.symm hA1M.symm hunion1' (by omega) hIH.hM (by omega) hg_iff1'
  · have hNv_sub : Nv ⊆ M' ∪ A' := by
      intro z hz
      have hzS' : z ∈ (A' ∪ M') ∪ B' := by rw [hIH.hunion]; exact hNv_sub_S' hz
      simp only [Finset.mem_union] at hzS'
      rcases hzS' with (hzA | hzM) | hzB
      · exact Finset.mem_union_right _ hzA
      · exact Finset.mem_union_left _ hzM
      · have hgvz := (Finset.mem_filter.mp hz).2
        rw [hnoB z hzB] at hgvz; cases hgvz
    have hMA'_card : (M' ∪ A').card = 2 + (k - 2) / 2 := by
      rw [Finset.card_union_of_disjoint hIH.hAM.symm, hIH.hM, hIH.hA]
    have hle_MA' := Finset.card_le_card hNv_sub
    rw [hdeg_eq', hMA'_card] at hle_MA'
    have hNv_eq : Nv = M' ∪ A' :=
      Finset.eq_of_subset_of_card_le hNv_sub (by rw [hdeg_eq', hMA'_card]; omega)
    have hgv_iff : ∀ z ∈ S', g v z = true ↔ z ∈ M' ∪ A' := fun z hz => by
      constructor
      · intro hgvz; rw [← hNv_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hz, hgvz⟩
      · intro hzMA; rw [← hNv_eq] at hzMA; exact (Finset.mem_filter.mp hzMA).2
    let B1 := insert v B'
    have hB1_card : B1.card = k - 2 - (k - 2) / 2 + 1 := by
      rw [Finset.card_insert_of_notMem hv_notB', hIH.hB]
    have hAB1 : Disjoint A' B1 := Finset.disjoint_insert_right.mpr ⟨hv_notA', hIH.hAB⟩
    have hMB1 : Disjoint M' B1 := Finset.disjoint_insert_right.mpr ⟨hv_notM', hIH.hMB⟩
    have hunion1 : (A' ∪ M') ∪ B1 = S := by
      ext z; simp only [B1, Finset.mem_union, Finset.mem_insert]
      by_cases hzv : z = v
      · rw [hzv]; simp [hv]
      · have hmem : z ∈ (A' ∪ M') ∪ B' ↔ z ∈ S' := by rw [hIH.hunion]
        simp only [Finset.mem_union, S', Finset.mem_erase, hzv, ne_eq, not_false_eq_true,
          true_and] at hmem
        constructor
        · rintro ((hzA | hzM) | (rfl | hzB))
          · exact hmem.mp (Or.inl (Or.inl hzA))
          · exact hmem.mp (Or.inl (Or.inr hzM))
          · exact hv
          · exact hmem.mp (Or.inr hzB)
        · intro hzS
          rcases hmem.mpr hzS with (hzA | hzM) | hzB
          · exact Or.inl (Or.inl hzA)
          · exact Or.inl (Or.inr hzM)
          · exact Or.inr (Or.inr hzB)
    have hperm_union : (B' ∪ M') ∪ A' = S' := by
      refine Eq.trans ?_ hIH.hunion
      ext z; simp only [A', M', B', Finset.mem_union]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
      · rintro ((h | h) | h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
    have hg_S'_perm : ∀ x ∈ S', ∀ y ∈ S',
        g x y = true ↔ ¬ ((x ∈ B' ∧ y ∈ B') ∨ (x ∈ M' ∧ y ∈ M') ∨ (x ∈ A' ∧ y ∈ A')) := by
      intro x hx y hy
      rw [hIH.hg_iff x hx y hy]
      exact not_congr ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h,
        fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h⟩
    have hg_iff1_perm :=
      hg_iff_insert_first g hg_irrefl hg_symm S B' M' A' v
        hIH.hMB.symm hIH.hAB.symm hv_notM' hv_notA' hperm_union hg_S'_perm hgv_iff
    have hg_iff1 : ∀ x ∈ S, ∀ y ∈ S,
        g x y = true ↔ ¬ ((x ∈ A' ∧ y ∈ A') ∨ (x ∈ M' ∧ y ∈ M') ∨ (x ∈ B1 ∧ y ∈ B1)) := by
      intro x hx y hy
      rw [hg_iff1_perm x hx y hy]
      exact not_congr ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h,
        fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h⟩
    have hA'_card : A'.card = (k - 2) / 2 := hIH.hA
    exact tripartite_force_colors e0 e2 he0_symm he0_tri he2_cn S A' M' B1 (k + 1) (by omega)
      hIH.hAM hAB1 hMB1 hunion1 (by omega) hIH.hM (by omega) hg_iff1

/-- Graph equality theorem for all `k ≥ 8`: every extremal `(e0, e2)` graph on `k` vertices
is complete tripartite `(A, M, B)` with `|A| = ⌊(k - 2)/2⌋`, `|M| = 2`, `|B| = ⌈(k - 2)/2⌉`,
all `M`–`(A ∪ B)` edges colored `e0`, and all `A`–`B` edges colored `e2`. -/
private lemma graph_eq_ge8
    (e0 e2 : α → α → Bool)
    (he0_irrefl : ∀ x, e0 x x = false)
    (he2_irrefl : ∀ x, e2 x x = false)
    (he0_symm : ∀ x y, e0 x y = e0 y x)
    (he2_symm : ∀ x y, e2 x y = e2 y x)
    (he0_tri : ∀ x y z, e0 x y = true → e0 y z = true → e0 x z = false)
    (he2_cn : ∀ (S : Finset α) (x y : α), e2 x y = true →
      (S.filter fun z => (e0 x z || e2 x z) && (e0 y z || e2 y z)).card ≤ 2)
    (hg_k4 : ∀ a b c d : α,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (e0 a b || e2 a b) = true → (e0 a c || e2 a c) = true → (e0 a d || e2 a d) = true →
      (e0 b c || e2 b c) = true → (e0 b d || e2 b d) = true → (e0 c d || e2 c d) = false)
    (k : ℕ) (hk : 8 ≤ k) (S : Finset α) (hS : S.card = k)
    (hE : ((S ×ˢ S).filter fun p => e0 p.1 p.2 || e2 p.1 p.2).card = 2 * (k * k / 4 + k - 3)) :
    Nonempty (TripartiteExtremal e0 e2 S k) := by
  revert S
  induction k, hk using Nat.le_induction with
  | base =>
    intro S hS hE
    exact graph_eq_eight e0 e2 he0_irrefl he2_irrefl he0_symm he2_symm he0_tri he2_cn hg_k4
      S hS (by simpa using hE)
  | succ k hk ih =>
    intro S hS hE
    obtain ⟨v, hv, hE'_eq, hdeg_eq⟩ :=
      graph_eq_step_find_low_deg e0 e2 he0_irrefl he2_irrefl he0_symm he2_symm he0_tri he2_cn
        hg_k4 k hk S hS hE
    have hS' : (S.erase v).card = k := by rw [Finset.card_erase_of_mem hv, hS]; omega
    obtain ⟨hIH⟩ := ih (S.erase v) hS' hE'_eq
    exact graph_eq_step_extend e0 e2 he0_irrefl he2_irrefl he0_symm he2_symm he0_tri he2_cn
      k hk S v hv hdeg_eq hIH

end GraphUniqueness

/-- Build a permutation of `Fin n` aligning the 3 bottleneck layers with any disjoint
partition `(A, M, B)` of `Fin n` of matching cardinalities. -/
private noncomputable def permOfPartition {n : ℕ} (hn : 3 ≤ n)
    (A M B : Finset (Fin n))
    (hAM : Disjoint A M) (hAB : Disjoint A B) (hMB : Disjoint M B)
    (hunion : (A ∪ M) ∪ B = Finset.univ)
    (hA : A.card = (n - 2) / 2) (hM : M.card = 2) (hB : B.card = n - 2 - (n - 2) / 2) :
    { e : Equiv.Perm (Fin n) //
      (∀ x, bottleneckLayer n x = 0 → e x ∈ A) ∧
      (∀ x, bottleneckLayer n x = 1 → e x ∈ M) ∧
      (∀ x, bottleneckLayer n x = 2 → e x ∈ B) } := by
  classical
  let L0 : Finset (Fin n) := Finset.univ.filter fun i => bottleneckLayer n i = 0
  let L1 : Finset (Fin n) := Finset.univ.filter fun i => bottleneckLayer n i = 1
  let L2 : Finset (Fin n) := Finset.univ.filter fun i => bottleneckLayer n i = 2
  have hmem_L0 : ∀ x : Fin n, x ∈ L0 ↔ bottleneckLayer n x = 0 := fun x => by simp [L0]
  have hmem_L1 : ∀ x : Fin n, x ∈ L1 ↔ bottleneckLayer n x = 1 := fun x => by simp [L1]
  have hmem_L2 : ∀ x : Fin n, x ∈ L2 ↔ bottleneckLayer n x = 2 := fun x => by simp [L2]
  have hL0_card : L0.card = (n - 2) / 2 := by
    have hbij : L0.card = (Finset.range ((n - 2) / 2)).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        rw [hmem_L0] at hx
        unfold bottleneckLayer at hx
        simp only [Finset.mem_range]
        split_ifs at hx; omega
      · intro x _ y _ h; exact Fin.ext h
      · intro m hm
        simp only [Finset.mem_range] at hm
        refine ⟨⟨m, by omega⟩, ?_, rfl⟩
        rw [hmem_L0]; unfold bottleneckLayer; simp only [hm, ↓reduceIte]
    rw [hbij, Finset.card_range]
  have hL1_card : L1.card = 2 := by
    have hbij : L1.card = (Finset.Ico ((n - 2) / 2) ((n - 2) / 2 + 2)).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        rw [hmem_L1] at hx
        unfold bottleneckLayer at hx
        simp only [Finset.mem_Ico]
        split_ifs at hx <;> omega
      · intro x _ y _ h; exact Fin.ext h
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        refine ⟨⟨m, by omega⟩, ?_, rfl⟩
        rw [hmem_L1]; unfold bottleneckLayer; dsimp only; split_ifs <;> omega
    rw [hbij, Nat.card_Ico]; omega
  have hL2_card : L2.card = n - 2 - (n - 2) / 2 := by
    have hbij : L2.card = (Finset.Ico ((n - 2) / 2 + 2) n).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        rw [hmem_L2] at hx
        unfold bottleneckLayer at hx
        simp only [Finset.mem_Ico]
        split_ifs at hx <;> exact ⟨by omega, x.isLt⟩
      · intro x _ y _ h; exact Fin.ext h
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        refine ⟨⟨m, hm.2⟩, ?_, rfl⟩
        rw [hmem_L2]; unfold bottleneckLayer; dsimp only; split_ifs <;> omega
    rw [hbij, Nat.card_Ico]; omega
  have e0 : {x : Fin n // x ∈ L0} ≃ {x : Fin n // x ∈ A} :=
    Fintype.equivOfCardEq (by simp [hL0_card, hA])
  have e1 : {x : Fin n // x ∈ L1} ≃ {x : Fin n // x ∈ M} :=
    Fintype.equivOfCardEq (by simp [hL1_card, hM])
  have e2 : {x : Fin n // x ∈ L2} ≃ {x : Fin n // x ∈ B} :=
    Fintype.equivOfCardEq (by simp [hL2_card, hB])
  have hL_cases : ∀ x : Fin n, x ∈ L0 ∨ x ∈ L1 ∨ x ∈ L2 := by
    intro x
    rw [hmem_L0, hmem_L1, hmem_L2]
    unfold bottleneckLayer
    split_ifs <;> simp
  have hP_cases : ∀ y : Fin n, y ∈ A ∨ y ∈ M ∨ y ∈ B := by
    intro y
    have hy : y ∈ (A ∪ M) ∪ B := by rw [hunion]; exact Finset.mem_univ y
    simp only [Finset.mem_union] at hy
    tauto
  let toF : Fin n → Fin n := fun x =>
    if h0 : x ∈ L0 then (e0 ⟨x, h0⟩).1
    else if h1 : x ∈ L1 then (e1 ⟨x, h1⟩).1
    else (e2 ⟨x, by rcases hL_cases x with h | h | h; exact absurd h h0; exact absurd h h1; exact h⟩).1
  let invF : Fin n → Fin n := fun y =>
    if h0 : y ∈ A then (e0.symm ⟨y, h0⟩).1
    else if h1 : y ∈ M then (e1.symm ⟨y, h1⟩).1
    else (e2.symm ⟨y, by rcases hP_cases y with h | h | h; exact absurd h h0; exact absurd h h1; exact h⟩).1
  have hleft : Function.LeftInverse invF toF := by
    intro x
    by_cases h0 : x ∈ L0
    · have hto : toF x = (e0 ⟨x, h0⟩).1 := by simp only [toF, h0, ↓reduceDIte]
      have hA_mem : (e0 ⟨x, h0⟩).1 ∈ A := (e0 ⟨x, h0⟩).2
      rw [hto]; dsimp only [invF]; simp only [hA_mem, ↓reduceDIte]
      exact congrArg Subtype.val (e0.symm_apply_apply ⟨x, h0⟩)
    · by_cases h1 : x ∈ L1
      · have hto : toF x = (e1 ⟨x, h1⟩).1 := by simp only [toF, h0, h1, ↓reduceDIte]
        have hM_mem : (e1 ⟨x, h1⟩).1 ∈ M := (e1 ⟨x, h1⟩).2
        have hnotA : (e1 ⟨x, h1⟩).1 ∉ A := fun h => Finset.disjoint_left.mp hAM h hM_mem
        rw [hto]; dsimp only [invF]; simp only [hnotA, hM_mem, ↓reduceDIte]
        exact congrArg Subtype.val (e1.symm_apply_apply ⟨x, h1⟩)
      · have h2 : x ∈ L2 := by
          rcases hL_cases x with h | h | h
          · exact absurd h h0
          · exact absurd h h1
          · exact h
        have hto : toF x = (e2 ⟨x, h2⟩).1 := by simp only [toF, h0, h1, ↓reduceDIte]
        have hB_mem : (e2 ⟨x, h2⟩).1 ∈ B := (e2 ⟨x, h2⟩).2
        have hnotA : (e2 ⟨x, h2⟩).1 ∉ A := fun h => Finset.disjoint_left.mp hAB h hB_mem
        have hnotM : (e2 ⟨x, h2⟩).1 ∉ M := fun h => Finset.disjoint_left.mp hMB h hB_mem
        rw [hto]; dsimp only [invF]; simp only [hnotA, hnotM, ↓reduceDIte]
        exact congrArg Subtype.val (e2.symm_apply_apply ⟨x, h2⟩)
  have hright : Function.RightInverse invF toF := by
    intro y
    by_cases h0 : y ∈ A
    · have hinv : invF y = (e0.symm ⟨y, h0⟩).1 := by simp only [invF, h0, ↓reduceDIte]
      have hL0_mem : (e0.symm ⟨y, h0⟩).1 ∈ L0 := (e0.symm ⟨y, h0⟩).2
      rw [hinv]; dsimp only [toF]; simp only [hL0_mem, ↓reduceDIte]
      exact congrArg Subtype.val (e0.apply_symm_apply ⟨y, h0⟩)
    · by_cases h1 : y ∈ M
      · have hinv : invF y = (e1.symm ⟨y, h1⟩).1 := by simp only [invF, h0, h1, ↓reduceDIte]
        have hL1_mem : (e1.symm ⟨y, h1⟩).1 ∈ L1 := (e1.symm ⟨y, h1⟩).2
        have hnotL0 : (e1.symm ⟨y, h1⟩).1 ∉ L0 := by
          rw [hmem_L0]; rw [hmem_L1] at hL1_mem; omega
        rw [hinv]; dsimp only [toF]; simp only [hnotL0, hL1_mem, ↓reduceDIte]
        exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, h1⟩)
      · have h2 : y ∈ B := by
          rcases hP_cases y with h | h | h
          · exact absurd h h0
          · exact absurd h h1
          · exact h
        have hinv : invF y = (e2.symm ⟨y, h2⟩).1 := by simp only [invF, h0, h1, ↓reduceDIte]
        have hL2_mem : (e2.symm ⟨y, h2⟩).1 ∈ L2 := (e2.symm ⟨y, h2⟩).2
        have hnotL0 : (e2.symm ⟨y, h2⟩).1 ∉ L0 := by
          rw [hmem_L0]; rw [hmem_L2] at hL2_mem; omega
        have hnotL1 : (e2.symm ⟨y, h2⟩).1 ∉ L1 := by
          rw [hmem_L1]; rw [hmem_L2] at hL2_mem; omega
        rw [hinv]; dsimp only [toF]; simp only [hnotL0, hnotL1, ↓reduceDIte]
        exact congrArg Subtype.val (e2.apply_symm_apply ⟨y, h2⟩)
  refine ⟨⟨toF, invF, hleft, hright⟩, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : x ∈ L0 := by simp [L0, hx]
    change toF x ∈ A
    simp only [toF, hx0, ↓reduceDIte]
    exact (e0 ⟨x, hx0⟩).2
  · intro x hx
    have hx1 : x ∈ L1 := by simp [L1, hx]
    have hx0 : x ∉ L0 := by simp [L0, hx]
    change toF x ∈ M
    simp only [toF, hx0, hx1, ↓reduceDIte]
    exact (e1 ⟨x, hx1⟩).2
  · intro x hx
    have hx0 : x ∉ L0 := by simp [L0, hx]
    have hx1 : x ∉ L1 := by simp [L1, hx]
    change toF x ∈ B
    simp only [toF, hx0, hx1, ↓reduceDIte]
    exact (e2 ⟨x, by simp [L2, hx]⟩).2

/-- **Uniqueness for `N₂ + N₄` (`n ≥ 8`, resolves Section 6 Open Problem 1):**
every causal set on `Fin n` (`n ≥ 8`) attaining `N₂(P) + N₄(P) = ⌊n² / 4⌋ + n - 3`
is order-isomorphic to the 3-layer bottleneck `bottleneckLt n` or its order dual. -/
theorem even_interior_unique_extremizer_ge8
    (n : ℕ) (hn : 8 ≤ n)
    (lt : Fin n → Fin n → Bool) (hP : IsCausalSet lt)
    (hEq : intervalCount lt 0 + intervalCount lt 2 = n * n / 4 + n - 3) :
    ∃ e : Equiv.Perm (Fin n),
      (∀ x y, lt (e x) (e y) = bottleneckLt n x y) ∨
      (∀ x y, lt (e x) (e y) = bottleneckLt n y x) := by
  have hE : ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
      causalAdj0 lt p.1 p.2 || causalAdj2 lt p.1 p.2).card = 2 * (n * n / 4 + n - 3) := by
    rw [causal_ordered_edges_02_eq lt hP, hEq]
  obtain ⟨hT⟩ := graph_eq_ge8 (causalAdj0 lt) (causalAdj2 lt)
    (fun x => by simp [causalAdj0, hP.1 x])
    (fun x => by simp [causalAdj2, hP.1 x])
    (fun x y => by simp [causalAdj0, Bool.or_comm])
    (fun x y => by simp [causalAdj2, Bool.or_comm])
    (causalAdj0_triangle_free hP)
    (causalAdj2_common_nbrs_le_two hP)
    (causalAdj02_k4_free hP)
    n hn Finset.univ (Finset.card_fin n) hE
  let A := hT.A
  let M := hT.M
  let B := hT.B
  have hA_pos : 0 < A.card := by change 0 < hT.A.card; rw [hT.hA]; omega
  have hM_pos : 0 < M.card := by change 0 < hT.M.card; rw [hT.hM]; omega
  have hB_pos : 0 < B.card := by change 0 < hT.B.card; rw [hT.hB]; omega
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hA_pos
  obtain ⟨m0, hm0⟩ := Finset.card_pos.mp hM_pos
  obtain ⟨b0, hb0⟩ := Finset.card_pos.mp hB_pos
  -- For any `a ∈ A, b ∈ B, m ∈ M`, `m` lies strictly between `a` and `b`.
  have hbetween : ∀ a ∈ A, ∀ b ∈ B, ∀ m ∈ M,
      (lt a b = true ∧ lt a m = true ∧ lt m b = true) ∨
      (lt b a = true ∧ lt b m = true ∧ lt m a = true) := by
    intro a ha b hb m hm
    have he2 := hT.he2_AB a ha b hb
    have hma : (causalAdj0 lt a m || causalAdj2 lt a m) = true := by
      have := hT.he0_MA m hm a ha
      have hsym : causalAdj0 lt a m = true := by simpa [causalAdj0, Bool.or_comm] using this
      simp [hsym]
    have hmb : (causalAdj0 lt b m || causalAdj2 lt b m) = true := by
      have := hT.he0_MB m hm b hb
      have hsym : causalAdj0 lt b m = true := by simpa [causalAdj0, Bool.or_comm] using this
      simp [hsym]
    simp only [causalAdj2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he2
    rcases he2 with ⟨hab, hcard⟩ | ⟨hba, hcard⟩
    · have ⟨ham, hmb'⟩ := causalAdj2_common_nbr_between hP hab hcard hma hmb
      exact Or.inl ⟨hab, ham, hmb'⟩
    · have ⟨hbm, hma'⟩ := causalAdj2_common_nbr_between hP hba hcard hmb hma
      exact Or.inr ⟨hba, hbm, hma'⟩
  -- Build permutation aligning bottleneck layers `(0, 1, 2)` with `(A, M, B)`.
  obtain ⟨e, he0, he1, he2⟩ := permOfPartition (by omega) A M B hT.hAM hT.hAB hT.hMB hT.hunion
    hT.hA hT.hM hT.hB
  refine ⟨e, ?_⟩
  -- Helper: given a strict orientation `(P_lo < M < P_hi)` where all `M`-edges are covers,
  -- no intra-part comparabilities exist.
  have hno_intra : ∀ (Lo Hi : Finset (Fin n)),
      Lo.Nonempty → Hi.Nonempty →
      (∀ x ∈ Lo, ∀ m ∈ M, lt x m = true ∧ causalAdj0 lt m x = true) →
      (∀ m ∈ M, ∀ y ∈ Hi, lt m y = true ∧ causalAdj0 lt m y = true) →
      (∀ x ∈ Lo, ∀ x' ∈ Lo, lt x x' = false) ∧
      (∀ m ∈ M, ∀ m' ∈ M, lt m m' = false) ∧
      (∀ y ∈ Hi, ∀ y' ∈ Hi, lt y y' = false) := by
    intro Lo Hi ⟨x0, hx0⟩ ⟨y0, hy0⟩ hLoM hMHi
    refine ⟨?_, ?_, ?_⟩
    · intro x hx x' hx'
      by_contra h
      have hxx' : lt x x' = true := by cases h' : lt x x' <;> simp_all
      have ⟨hx'm, _⟩ := hLoM x' hx' m0 hm0
      have ⟨hxm, hcov⟩ := hLoM x hx m0 hm0
      have hge1 := causal_openIntervalCard_ge_one hxx' hx'm
      have hmx_f := causal_lt_asym hP hxm
      simp only [causalAdj0, hmx_f, Bool.false_and, Bool.false_or, Bool.and_eq_true,
        decide_eq_true_eq] at hcov
      omega
    · intro m hm m' hm'
      by_contra h
      have hmm' : lt m m' = true := by cases h' : lt m m' <;> simp_all
      have ⟨hx0m, _⟩ := hLoM x0 hx0 m hm
      have ⟨hx0m', hcov⟩ := hLoM x0 hx0 m' hm'
      have hge1 := causal_openIntervalCard_ge_one hx0m hmm'
      have hm'x0_f := causal_lt_asym hP hx0m'
      simp only [causalAdj0, hm'x0_f, Bool.false_and, Bool.false_or, Bool.and_eq_true,
        decide_eq_true_eq] at hcov
      omega
    · intro y hy y' hy'
      by_contra h
      have hyy' : lt y y' = true := by cases h' : lt y y' <;> simp_all
      have ⟨hmy, _⟩ := hMHi m0 hm0 y hy
      have ⟨hmy', hcov⟩ := hMHi m0 hm0 y' hy'
      have hge1 := causal_openIntervalCard_ge_one hmy hyy'
      have hy'm_f := causal_lt_asym hP hmy'
      simp only [causalAdj0, hy'm_f, Bool.false_and, Bool.or_false, Bool.and_eq_true,
        decide_eq_true_eq] at hcov
      omega
  have hlayer_cases : ∀ x : Fin n,
      bottleneckLayer n x = 0 ∨ bottleneckLayer n x = 1 ∨ bottleneckLayer n x = 2 := by
    intro x; unfold bottleneckLayer; split_ifs <;> simp
  rcases hbetween a0 ha0 b0 hb0 m0 hm0 with ⟨ha0b0, ha0m0, hm0b0⟩ | ⟨hb0a0, hb0m0, hm0a0⟩
  · -- Orientation 1: `A < M < B` (`lt (e x) (e y) = bottleneckLt n x y`).
    left
    have hAM_lt : ∀ a ∈ A, ∀ m ∈ M, lt a m = true := by
      intro a ha m hm
      rcases hbetween a ha b0 hb0 m0 hm0 with ⟨hab0, _, _⟩ | ⟨_, hb0m0, _⟩
      · rcases hbetween a ha b0 hb0 m hm with ⟨_, ham, _⟩ | ⟨hb0a, _, _⟩
        · exact ham
        · rw [causal_lt_asym hP hab0] at hb0a; cases hb0a
      · rw [causal_lt_asym hP hm0b0] at hb0m0; cases hb0m0
    have hMB_lt : ∀ m ∈ M, ∀ b ∈ B, lt m b = true := by
      intro m hm b hb
      rcases hbetween a0 ha0 b hb m0 hm0 with ⟨ha0b, _, _⟩ | ⟨hba0, _, hm0a0⟩
      · rcases hbetween a0 ha0 b hb m hm with ⟨_, _, hmb⟩ | ⟨hba0, _, _⟩
        · exact hmb
        · rw [causal_lt_asym hP ha0b] at hba0; cases hba0
      · rw [causal_lt_asym hP ha0m0] at hm0a0; cases hm0a0
    have hAB_lt : ∀ a ∈ A, ∀ b ∈ B, lt a b = true :=
      fun a ha b hb => hP.2 a m0 b (hAM_lt a ha m0 hm0) (hMB_lt m0 hm0 b hb)
    have ⟨hAA, hMM, hBB⟩ := hno_intra A B ⟨a0, ha0⟩ ⟨b0, hb0⟩
      (fun a ha m hm => ⟨hAM_lt a ha m hm, hT.he0_MA m hm a ha⟩)
      (fun m hm b hb => ⟨hMB_lt m hm b hb, hT.he0_MB m hm b hb⟩)
    intro x y
    unfold bottleneckLt
    rcases hlayer_cases x with hx0 | hx1 | hx2 <;> rcases hlayer_cases y with hy0 | hy1 | hy2
    · simp only [hx0, hy0, lt_self_iff_false, decide_false]; exact hAA (e x) (he0 x hx0) (e y) (he0 y hy0)
    · simp only [hx0, hy1, Nat.zero_lt_one, decide_true]; exact hAM_lt (e x) (he0 x hx0) (e y) (he1 y hy1)
    · simp only [hx0, hy2, Nat.zero_lt_two, decide_true]; exact hAB_lt (e x) (he0 x hx0) (e y) (he2 y hy2)
    · simp only [hx1, hy0, Nat.not_lt_zero, decide_false]
      exact causal_lt_asym hP (hAM_lt (e y) (he0 y hy0) (e x) (he1 x hx1))
    · simp only [hx1, hy1, lt_self_iff_false, decide_false]; exact hMM (e x) (he1 x hx1) (e y) (he1 y hy1)
    · simp only [hx1, hy2, Nat.one_lt_two, decide_true]; exact hMB_lt (e x) (he1 x hx1) (e y) (he2 y hy2)
    · simp only [hx2, hy0, Nat.not_lt_zero, decide_false]
      exact causal_lt_asym hP (hAB_lt (e y) (he0 y hy0) (e x) (he2 x hx2))
    · simp only [hx2, hy1, show ¬ (2 < 1) by decide, decide_false]
      exact causal_lt_asym hP (hMB_lt (e y) (he1 y hy1) (e x) (he2 x hx2))
    · simp only [hx2, hy2, lt_self_iff_false, decide_false]; exact hBB (e x) (he2 x hx2) (e y) (he2 y hy2)
  · -- Orientation 2: `B < M < A` (`lt (e x) (e y) = bottleneckLt n y x`).
    right
    have hBM_lt : ∀ b ∈ B, ∀ m ∈ M, lt b m = true := by
      intro b hb m hm
      rcases hbetween a0 ha0 b hb m0 hm0 with ⟨_, ha0m0, _⟩ | ⟨hba0, _, _⟩
      · rw [causal_lt_asym hP hm0a0] at ha0m0; cases ha0m0
      · rcases hbetween a0 ha0 b hb m hm with ⟨ha0b, _, _⟩ | ⟨_, hbm, _⟩
        · rw [causal_lt_asym hP hba0] at ha0b; cases ha0b
        · exact hbm
    have hMA_lt : ∀ m ∈ M, ∀ a ∈ A, lt m a = true := by
      intro m hm a ha
      rcases hbetween a ha b0 hb0 m0 hm0 with ⟨_, _, hm0b0⟩ | ⟨hb0a, _, _⟩
      · rw [causal_lt_asym hP hb0m0] at hm0b0; cases hm0b0
      · rcases hbetween a ha b0 hb0 m hm with ⟨hab0, _, _⟩ | ⟨_, _, hma⟩
        · rw [causal_lt_asym hP hb0a] at hab0; cases hab0
        · exact hma
    have hBA_lt : ∀ b ∈ B, ∀ a ∈ A, lt b a = true :=
      fun b hb a ha => hP.2 b m0 a (hBM_lt b hb m0 hm0) (hMA_lt m0 hm0 a ha)
    have ⟨hBB, hMM, hAA⟩ := hno_intra B A ⟨b0, hb0⟩ ⟨a0, ha0⟩
      (fun b hb m hm => ⟨hBM_lt b hb m hm, hT.he0_MB m hm b hb⟩)
      (fun m hm a ha => ⟨hMA_lt m hm a ha, hT.he0_MA m hm a ha⟩)
    intro x y
    unfold bottleneckLt
    rcases hlayer_cases x with hx0 | hx1 | hx2 <;> rcases hlayer_cases y with hy0 | hy1 | hy2
    · simp only [hx0, hy0, lt_self_iff_false, decide_false]; exact hAA (e x) (he0 x hx0) (e y) (he0 y hy0)
    · simp only [hx0, hy1, Nat.not_lt_zero, decide_false]
      exact causal_lt_asym hP (hMA_lt (e y) (he1 y hy1) (e x) (he0 x hx0))
    · simp only [hx0, hy2, Nat.not_lt_zero, decide_false]
      exact causal_lt_asym hP (hBA_lt (e y) (he2 y hy2) (e x) (he0 x hx0))
    · simp only [hx1, hy0, Nat.zero_lt_one, decide_true]; exact hMA_lt (e x) (he1 x hx1) (e y) (he0 y hy0)
    · simp only [hx1, hy1, lt_self_iff_false, decide_false]; exact hMM (e x) (he1 x hx1) (e y) (he1 y hy1)
    · simp only [hx1, hy2, show ¬ (2 < 1) by decide, decide_false]
      exact causal_lt_asym hP (hBM_lt (e y) (he2 y hy2) (e x) (he1 x hx1))
    · simp only [hx2, hy0, Nat.zero_lt_two, decide_true]; exact hBA_lt (e x) (he2 x hx2) (e y) (he0 y hy0)
    · simp only [hx2, hy1, Nat.one_lt_two, decide_true]; exact hBM_lt (e x) (he2 x hx2) (e y) (he1 y hy1)
    · simp only [hx2, hy2, lt_self_iff_false, decide_false]; exact hBB (e x) (he2 x hx2) (e y) (he2 y hy2)

/-- **Uniqueness for both the 2D and 4D Benincasa–Dowker action minima (`n ≥ 8`):**
every causal set on `Fin n` (`n ≥ 8`) attaining the global minimum of `bdAction2` OR
the global minimum of `bdAction4` is order-isomorphic to `bottleneckLt n` or its order dual. -/
theorem bd2_and_bd4_minima_unique_ge8
    (n : ℕ) (hn : 8 ≤ n)
    (lt : Fin n → Fin n → Bool) (hP : IsCausalSet lt)
    (hMin : bdAction2 lt = -2 * (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) - 3 * (n : ℤ) + 8 ∨
            bdAction4 lt = -16 * (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) - (n : ℤ) + 4) :
    ∃ e : Equiv.Perm (Fin n),
      (∀ x y, lt (e x) (e y) = bottleneckLt n x y) ∨
      (∀ x y, lt (e x) (e y) = bottleneckLt n y x) := by
  have hEven := even_interior_causal_intervals_le n (by omega) lt hP
  have hN4 := n4_le_mantel_shift n (by omega) lt hP
  have halt : n * n / 4 + n - 3 = 2 * (n - 2) + (n - 2) * (n - 2) / 4 := by
    have h4 : (n - 2) * (n - 2) + 4 * (n - 1) = n * n := by
      zify [show 2 ≤ n by omega, show 1 ≤ n by omega]; ring
    omega
  have hEven' : intervalCount lt 0 + intervalCount lt 2 ≤ 2 * (n - 2) + (n - 2) * (n - 2) / 4 := by
    omega
  have h2n : 2 ≤ n := by omega
  have h1z : (intervalCount lt 0 : ℤ) + (intervalCount lt 2 : ℤ) ≤
      2 * ((n : ℤ) - 2) + (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) := by
    have := Int.ofNat_le.mpr hEven'
    push_cast [h2n] at this ⊢; linarith
  have h4z : (intervalCount lt 2 : ℤ) ≤ (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hN4
  have h3z : (0 : ℤ) ≤ (intervalCount lt 1 : ℤ) := Int.natCast_nonneg _
  have h5z : (0 : ℤ) ≤ (intervalCount lt 3 : ℤ) := Int.natCast_nonneg _
  have hT_eq_z : (intervalCount lt 0 : ℤ) + (intervalCount lt 2 : ℤ) =
      2 * ((n : ℤ) - 2) + (((n - 2) * (n - 2) / 4 : ℕ) : ℤ) := by
    rcases hMin with h2 | h4
    · unfold bdAction2 at h2; linarith
    · unfold bdAction4 at h4; linarith
  have hT_eq : intervalCount lt 0 + intervalCount lt 2 = n * n / 4 + n - 3 := by
    have : intervalCount lt 0 + intervalCount lt 2 = 2 * (n - 2) + (n - 2) * (n - 2) / 4 := by
      omega
    omega
  exact even_interior_unique_extremizer_ge8 n hn lt hP hT_eq

/-- **Exact self-duality characterization (`n ≥ 3`):**
the 3-layer bottleneck `bottleneckLt n` is isomorphic to its own order dual iff `Even n`
(yielding 1 unlabelled isomorphism class for even `n ≥ 8` and 2 dual classes for odd `n ≥ 9`). -/
theorem bottleneck_self_dual_iff_even (n : ℕ) (hn : 3 ≤ n) :
    (∃ e : Equiv.Perm (Fin n), ∀ x y, bottleneckLt n (e x) (e y) = bottleneckLt n y x) ↔
      Even n := by
  constructor
  · rintro ⟨e, he⟩
    let MinSet : Finset (Fin n) := Finset.univ.filter fun x => ∀ z, bottleneckLt n z x = false
    let MaxSet : Finset (Fin n) := Finset.univ.filter fun x => ∀ z, bottleneckLt n x z = false
    have hcard_eq : MinSet.card = MaxSet.card := by
      refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
      · intro x hx
        simp only [MinSet, MaxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        intro z
        have h := hx (e z)
        rw [← e.apply_symm_apply x] at h
        rw [he z (e.symm x)] at h
        exact h
      · intro x _ y _ h; exact e.symm.injective h
      · intro y hy
        simp only [MinSet, MaxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        refine ⟨e y, ?_, e.symm_apply_apply y⟩
        intro z
        have h := hy (e.symm z)
        rw [← e.apply_symm_apply z, he (e.symm z) y]
        exact h
    by_cases hn3 : n = 3
    · subst hn3
      have hmin : MinSet.card = 2 := by decide
      have hmax : MaxSet.card = 1 := by decide
      omega
    · have hn4 : 4 ≤ n := by omega
      have hmin_eq : MinSet = Finset.univ.filter fun x : Fin n => x.val < (n - 2) / 2 := by
        ext x
        simp only [MinSet, Finset.mem_filter, Finset.mem_univ, true_and, bottleneckLt,
          decide_eq_false_iff_not, not_lt]
        constructor
        · intro hx
          have h0 := hx ⟨0, by omega⟩
          have hl0 : bottleneckLayer n ⟨0, by omega⟩ = 0 := by
            unfold bottleneckLayer; simp [show 0 < (n - 2) / 2 by omega]
          rw [hl0] at h0
          unfold bottleneckLayer at h0
          split_ifs at h0 with h1 h2 <;> omega
        · intro hx z
          have hlx : bottleneckLayer n x = 0 := by unfold bottleneckLayer; simp [hx]
          omega
      have hmax_eq : MaxSet = Finset.univ.filter fun x : Fin n => (n - 2) / 2 + 2 ≤ x.val := by
        ext x
        simp only [MaxSet, Finset.mem_filter, Finset.mem_univ, true_and, bottleneckLt,
          decide_eq_false_iff_not, not_lt]
        constructor
        · intro hx
          have htop := hx ⟨n - 1, by omega⟩
          have hl2 : bottleneckLayer n ⟨n - 1, by omega⟩ = 2 := by
            unfold bottleneckLayer
            have h1 : ¬ n - 1 < (n - 2) / 2 := by omega
            have h2 : ¬ n - 1 < (n - 2) / 2 + 2 := by omega
            simp [h1, h2]
          rw [hl2] at htop
          unfold bottleneckLayer at htop
          split_ifs at htop with h1 h2 <;> omega
        · intro hx z
          have hlx : bottleneckLayer n x = 2 := by
            unfold bottleneckLayer
            have h1 : ¬ x.val < (n - 2) / 2 := by omega
            have h2 : ¬ x.val < (n - 2) / 2 + 2 := by omega
            simp [h1, h2]
          have hlz : bottleneckLayer n z ≤ 2 := by unfold bottleneckLayer; split_ifs <;> omega
          omega
      have hmin_card : MinSet.card = (n - 2) / 2 := by
        rw [hmin_eq]
        have hbij : (Finset.univ.filter fun x : Fin n => x.val < (n - 2) / 2).card =
            (Finset.range ((n - 2) / 2)).card := by
          refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
          · intro x hx; simpa using hx
          · intro x _ y _ h; exact Fin.ext h
          · intro m hm; simp only [Finset.mem_range] at hm; exact ⟨⟨m, by omega⟩, by simpa using hm, rfl⟩
        rw [hbij, Finset.card_range]
      have hmax_card : MaxSet.card = n - ((n - 2) / 2 + 2) := by
        rw [hmax_eq]
        have hbij : (Finset.univ.filter fun x : Fin n => (n - 2) / 2 + 2 ≤ x.val).card =
            (Finset.Ico ((n - 2) / 2 + 2) n).card := by
          refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact Finset.mem_Ico.mpr ⟨hx, x.isLt⟩
          · intro x _ y _ h; exact Fin.ext h
          · intro m hm
            simp only [Finset.mem_Ico] at hm
            exact ⟨⟨m, hm.2⟩, by simp [hm.1], rfl⟩
        rw [hbij, Nat.card_Ico]
      rw [hmin_card, hmax_card] at hcard_eq
      exact ⟨n / 2, by omega⟩
  · rintro ⟨m, rfl⟩
    let rev : Equiv.Perm (Fin (m + m)) :=
      { toFun := fun x => ⟨m + m - 1 - x.val, by omega⟩
        invFun := fun x => ⟨m + m - 1 - x.val, by omega⟩
        left_inv := fun x => Fin.ext (by dsimp only; omega)
        right_inv := fun x => Fin.ext (by dsimp only; omega) }
    refine ⟨rev, fun x y => ?_⟩
    have hlayer : ∀ z : Fin (m + m),
        bottleneckLayer (m + m) (rev z) = 2 - bottleneckLayer (m + m) z := by
      intro z
      have hrev_val : (rev z).val = m + m - 1 - z.val := rfl
      have hdiv : (m + m - 2) / 2 = m - 1 := by omega
      unfold bottleneckLayer
      rw [hrev_val, hdiv]
      split_ifs <;> omega
    unfold bottleneckLt
    rw [hlayer x, hlayer y]
    have hxle : bottleneckLayer (m + m) x ≤ 2 := by unfold bottleneckLayer; split_ifs <;> omega
    have hyle : bottleneckLayer (m + m) y ≤ 2 := by unfold bottleneckLayer; split_ifs <;> omega
    have hiff : 2 - bottleneckLayer (m + m) x < 2 - bottleneckLayer (m + m) y ↔
        bottleneckLayer (m + m) y < bottleneckLayer (m + m) x := by omega
    simp [hiff]

end EvenInteriorCausalIntervals
