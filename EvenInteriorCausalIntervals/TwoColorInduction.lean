/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EvenInteriorCausalIntervals.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace EvenInteriorCausalIntervals.Internal

/-- Inductive step identity for `f(k) = ⌊k² / 4⌋ + k - 3` (`k ≥ 4`). -/
lemma even_interior_bound_step (k : ℕ) (hk : 4 ≤ k) :
    (k * k / 4 + k - 3) + (k + 3) / 2 = (k + 1) * (k + 1) / 4 + (k + 1) - 3 := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hm : 2 ≤ m := by omega
    have h1 : (2 * m) * (2 * m) = 4 * (m * m) := by ring
    have h2 : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by ring
    rw [h1, h2]
    have d1 : 4 * (m * m) / 4 = m * m := by omega
    have d2 : (4 * (m * m + m) + 1) / 4 = m * m + m := by omega
    rw [d1, d2]
    omega
  · have hm : 2 ≤ m := by omega
    have h1 : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by ring
    have h2 : (2 * m + 1 + 1) * (2 * m + 1 + 1) = 4 * ((m + 1) * (m + 1)) := by ring
    rw [h1, h2]
    have d1 : (4 * (m * m + m) + 1) / 4 = m * m + m := by omega
    have d2 : 4 * ((m + 1) * (m + 1)) / 4 = (m + 1) * (m + 1) := by omega
    rw [d1, d2]
    have hm2 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
    omega

/-- Pure-graph hereditary 2-color `K₄`-free bound:
for any irreflexive symmetric edge relations `e0, e2` with `e0` triangle-free, every `e2`-edge
having at most `2` common `(e0 || e2)`-neighbors in any vertex subset `S`, and `e0 || e2`
being `K₄`-free, every `S` of cardinality `k ≥ 4` has at most `2 * (⌊k² / 4⌋ + k - 3)`
ordered `(e0 || e2)`-edges. -/
theorem two_color_k4_free_ordered_edges_le
    {α : Type*} [DecidableEq α]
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
    (k : ℕ) (hk : 4 ≤ k) (S : Finset α) (hS : S.card = k) :
    ((S ×ˢ S).filter fun p => e0 p.1 p.2 || e2 p.1 p.2).card ≤ 2 * (k * k / 4 + k - 3) := by
  let g : α → α → Bool := fun x y => e0 x y || e2 x y
  have hg_irrefl : ∀ x, g x x = false := fun x => by simp [g, he0_irrefl x, he2_irrefl x]
  have hg_symm : ∀ x y, g x y = g y x := fun x y => by simp [g, he0_symm x y, he2_symm x y]
  revert S
  induction hk with
  | refl =>
    intro S hS
    have hex_nonedge : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ g a b = false := by
      by_contra h
      have h_all : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → g a b = true := by
        intro a ha b hb hab
        cases hg : g a b
        · exact absurd ⟨a, ha, b, hb, hab, hg⟩ h
        · rfl
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      let S1 := S.erase a
      have hS1 : S1.card = 3 := by rw [Finset.card_erase_of_mem ha, hS]
      obtain ⟨b, hb1⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
      have hb : b ∈ S := Finset.mem_of_mem_erase hb1
      have hba : b ≠ a := Finset.ne_of_mem_erase hb1
      let S2 := S1.erase b
      have hS2 : S2.card = 2 := by rw [Finset.card_erase_of_mem hb1, hS1]
      obtain ⟨c, hc2⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
      have hc1 : c ∈ S1 := Finset.mem_of_mem_erase hc2
      have hc : c ∈ S := Finset.mem_of_mem_erase hc1
      have hcb : c ≠ b := Finset.ne_of_mem_erase hc2
      have hca : c ≠ a := Finset.ne_of_mem_erase hc1
      let S3 := S2.erase c
      have hS3 : S3.card = 1 := by rw [Finset.card_erase_of_mem hc2, hS2]
      obtain ⟨d, hd3⟩ := Finset.card_pos.mp (by omega : 0 < S3.card)
      have hd2 : d ∈ S2 := Finset.mem_of_mem_erase hd3
      have hd1 : d ∈ S1 := Finset.mem_of_mem_erase hd2
      have hd : d ∈ S := Finset.mem_of_mem_erase hd1
      have hdc : d ≠ c := Finset.ne_of_mem_erase hd3
      have hdb : d ≠ b := Finset.ne_of_mem_erase hd2
      have hda : d ≠ a := Finset.ne_of_mem_erase hd1
      have hfalse := hg_k4 a b c d hba.symm hca.symm hda.symm hcb.symm hdb.symm hdc.symm
        (h_all a ha b hb hba.symm) (h_all a ha c hc hca.symm) (h_all a ha d hd hda.symm)
        (h_all b hb c hc hcb.symm) (h_all b hb d hd hdb.symm)
      have htrue := h_all c hc d hd hdc.symm
      change (e0 c d || e2 c d) = true at htrue
      rw [hfalse] at htrue
      cases htrue
    obtain ⟨a, ha, b, hb, hab, hgab⟩ := hex_nonedge
    let E := (S ×ˢ S).filter fun p => g p.1 p.2
    let D := S.image fun x => (x, x)
    let P : Finset (α × α) := {(a, b), (b, a)}
    have hD_card : D.card = 4 := by
      rw [Finset.card_image_of_injective S (fun x y h => (Prod.mk.inj h).1), hS]
    have hP_card : P.card = 2 := by
      refine Finset.card_pair ?_
      intro h
      exact hab (Prod.mk.inj h).1
    have hDP : Disjoint D P := by
      rw [Finset.disjoint_left]
      intro p hpD hpP
      simp only [D, Finset.mem_image] at hpD
      obtain ⟨x, _, rfl⟩ := hpD
      simp only [P, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpP
      rcases hpP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab rfl
      · exact hab rfl
    have hE_disj : Disjoint E (D ∪ P) := by
      rw [Finset.disjoint_left]
      intro p hpE hpDP
      simp only [E, Finset.mem_filter] at hpE
      simp only [Finset.mem_union, D, P, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton] at hpDP
      rcases hpDP with ⟨x, _, rfl⟩ | rfl | rfl
      · rw [hg_irrefl x] at hpE; cases hpE.2
      · rw [hgab] at hpE; cases hpE.2
      · rw [hg_symm b a, hgab] at hpE; cases hpE.2
    have hsub : E ∪ (D ∪ P) ⊆ S ×ˢ S := by
      intro p hp
      simp only [Finset.mem_union, E, D, P, Finset.mem_filter, Finset.mem_image,
        Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp | ⟨x, hx, rfl⟩ | rfl | rfl
      · exact hp.1
      · exact Finset.mem_product.mpr ⟨hx, hx⟩
      · exact Finset.mem_product.mpr ⟨ha, hb⟩
      · exact Finset.mem_product.mpr ⟨hb, ha⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hE_disj, Finset.card_union_of_disjoint hDP,
      hD_card, hP_card, Finset.card_product, hS] at hle
    change E.card ≤ 2 * (4 * 4 / 4 + 4 - 3)
    omega
  | @step k hk ih =>
    intro S hS
    let E := (S ×ˢ S).filter fun p => g p.1 p.2
    by_cases hE_empty : E = ∅
    · change E.card ≤ _
      rw [hE_empty, Finset.card_empty]
      exact Nat.zero_le _
    · have hE_ne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE_empty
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
            rw [hfalse] at he0xz
            cases he0xz
          exact ⟨x, hxy.1.1, y, hxy.1.2, by rw [hcn0, Finset.card_empty]; omega⟩
      obtain ⟨x, hx, y, hy, hcn⟩ := hex_pair
      let Nx := S.filter fun z => g x z
      let Ny := S.filter fun z => g y z
      have hsum_deg : Nx.card + Ny.card ≤ k + 3 := by
        have hunion : (Nx ∪ Ny).card ≤ k + 1 := by
          have hSk : S.card = k + 1 := hS
          rw [← hSk]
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
        · refine ⟨x, hx, ?_⟩
          change Nx.card ≤ (k + 3) / 2
          omega
        · refine ⟨y, hy, ?_⟩
          change Ny.card ≤ (k + 3) / 2
          omega
      obtain ⟨v, hv, hdeg_v⟩ := hex_v
      let S' := S.erase v
      have hS' : S'.card = k := by
        rw [Finset.card_erase_of_mem hv, hS]
        omega
      have hIH := ih S' hS'
      let E' := (S' ×ˢ S').filter fun p => g p.1 p.2
      let L := (S.filter fun z => g v z).image fun z => (v, z)
      let R := (S.filter fun z => g v z).image fun z => (z, v)
      have hsub : E ⊆ (E' ∪ L) ∪ R := by
        intro ⟨a, b⟩ hp
        simp only [E, Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨ha, hb⟩, hgab⟩
        simp only [Finset.mem_union, E', L, R, Finset.mem_filter, Finset.mem_product,
          Finset.mem_image, S', Finset.mem_erase]
        by_cases hav : a = v
        · left; right
          subst hav
          exact ⟨b, ⟨hb, hgab⟩, rfl⟩
        · by_cases hbv : b = v
          · right
            subst hbv
            exact ⟨a, ⟨ha, by rw [hg_symm]; exact hgab⟩, rfl⟩
          · left; left
            exact ⟨⟨⟨hav, ha⟩, ⟨hbv, hb⟩⟩, hgab⟩
      have hcard_le : E.card ≤ E'.card + (S.filter fun z => g v z).card +
          (S.filter fun z => g v z).card := by
        calc E.card
            ≤ ((E' ∪ L) ∪ R).card := Finset.card_le_card hsub
          _ ≤ (E' ∪ L).card + R.card := Finset.card_union_le _ _
          _ ≤ E'.card + L.card + R.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ E'.card + (S.filter fun z => g v z).card + (S.filter fun z => g v z).card := by
              have hL : L.card ≤ (S.filter fun z => g v z).card := Finset.card_image_le
              have hR : R.card ≤ (S.filter fun z => g v z).card := Finset.card_image_le
              omega
      have hstep := even_interior_bound_step k hk
      change E.card ≤ 2 * ((k + 1) * (k + 1) / 4 + (k + 1) - 3)
      change E'.card ≤ 2 * (k * k / 4 + k - 3) at hIH
      omega

/-- Undirected Hasse covering link adjacency `E₀(P)`. -/
def causalAdj0 {n : ℕ} (lt : Fin n → Fin n → Bool) (x y : Fin n) : Bool :=
  (lt x y && decide (openIntervalCard lt x y = 0)) ||
  (lt y x && decide (openIntervalCard lt y x = 0))

/-- Undirected 2-element open Alexandrov interval adjacency `E₂(P)`. -/
def causalAdj2 {n : ℕ} (lt : Fin n → Fin n → Bool) (x y : Fin n) : Bool :=
  (lt x y && decide (openIntervalCard lt x y = 2)) ||
  (lt y x && decide (openIntervalCard lt y x = 2))

lemma causal_lt_asym {n : ℕ} {lt : Fin n → Fin n → Bool} (hP : IsCausalSet lt)
    {x y : Fin n} (hxy : lt x y = true) : lt y x = false := by
  by_contra h
  have hyx : lt y x = true := by cases h' : lt y x <;> simp_all
  have hxx := hP.2 x y x hxy hyx
  rw [hP.1 x] at hxx
  cases hxx

lemma causal_openIntervalCard_ge_one {n : ℕ} {lt : Fin n → Fin n → Bool}
    {a b c : Fin n} (hab : lt a b = true) (hbc : lt b c = true) :
    1 ≤ openIntervalCard lt a c := by
  unfold openIntervalCard
  exact Finset.card_pos.mpr ⟨b, by simp [hab, hbc]⟩

private lemma causal_openIntervalCard_ge_three_left {n : ℕ} {lt : Fin n → Fin n → Bool}
    (hP : IsCausalSet lt) {a b c : Fin n}
    (hab : lt a b = true) (hbc : lt b c = true) (hcard : openIntervalCard lt b c = 2) :
    3 ≤ openIntervalCard lt a c := by
  have hsub : insert b (Finset.univ.filter fun z => lt b z && lt z c) ⊆
      (Finset.univ.filter fun z => lt a z && lt z c) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true] at hz ⊢
    rcases hz with rfl | ⟨hbz, hzc⟩
    · exact ⟨hab, hbc⟩
    · exact ⟨hP.2 a b z hab hbz, hzc⟩
  have hb_not : b ∉ (Finset.univ.filter fun z => lt b z && lt z c) := by
    simp [hP.1 b]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hb_not] at hc
  unfold openIntervalCard at hcard ⊢
  omega

private lemma causal_openIntervalCard_ge_three_right {n : ℕ} {lt : Fin n → Fin n → Bool}
    (hP : IsCausalSet lt) {a b c : Fin n}
    (hab : lt a b = true) (hbc : lt b c = true) (hcard : openIntervalCard lt a b = 2) :
    3 ≤ openIntervalCard lt a c := by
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
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hb_not] at hc
  unfold openIntervalCard at hcard ⊢
  omega

/-- Property (P1): the Hasse covering graph `E₀(P)` is triangle-free. -/
theorem causalAdj0_triangle_free {n : ℕ} {lt : Fin n → Fin n → Bool}
    (hP : IsCausalSet lt) (x y z : Fin n)
    (hxy : causalAdj0 lt x y = true) (hyz : causalAdj0 lt y z = true) :
    causalAdj0 lt x z = false := by
  by_contra hne
  have hxz : causalAdj0 lt x z = true := by cases h : causalAdj0 lt x z <;> simp_all
  simp only [causalAdj0, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hxy hyz hxz
  rcases hxy with ⟨h1, c1⟩ | ⟨h1, c1⟩ <;>
  rcases hyz with ⟨h2, c2⟩ | ⟨h2, c2⟩ <;>
  rcases hxz with ⟨h3, c3⟩ | ⟨h3, c3⟩
  · have := causal_openIntervalCard_ge_one h1 h2; omega
  · have := hP.2 x y z h1 h2; rw [causal_lt_asym hP this] at h3; cases h3
  · have := causal_openIntervalCard_ge_one h3 h2; omega
  · have := causal_openIntervalCard_ge_one h3 h1; omega
  · have := causal_openIntervalCard_ge_one h1 h3; omega
  · have := causal_openIntervalCard_ge_one h2 h3; omega
  · have := hP.2 z y x h2 h1; rw [causal_lt_asym hP this] at h3; cases h3
  · have := causal_openIntervalCard_ge_one h2 h1; omega

/-- Every common `G₀₂(P)`-neighbor of a directed `E₂(P)`-pair `u < v` lies strictly between `u` and `v`. -/
theorem causalAdj2_common_nbr_between {n : ℕ} {lt : Fin n → Fin n → Bool}
    (hP : IsCausalSet lt) {u v z : Fin n}
    (huv : lt u v = true) (hcard : openIntervalCard lt u v = 2)
    (huz : (causalAdj0 lt u z || causalAdj2 lt u z) = true)
    (hvz : (causalAdj0 lt v z || causalAdj2 lt v z) = true) :
    lt u z = true ∧ lt z v = true := by
  have hcmp_u : lt u z = true ∨ lt z u = true := by
    simp only [causalAdj0, causalAdj2, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at huz
    rcases huz with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inr h
  have hcmp_v : lt v z = true ∨ lt z v = true := by
    simp only [causalAdj0, causalAdj2, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hvz
    rcases hvz with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inr h
  rcases hcmp_u with huz_lt | hzu_lt
  · rcases hcmp_v with hvz_lt | hzv_lt
    · have hge3 := causal_openIntervalCard_ge_three_right hP huv hvz_lt hcard
      have hzu_false := causal_lt_asym hP huz_lt
      simp only [causalAdj0, causalAdj2, hzu_false, Bool.false_and, Bool.or_false,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huz
      rcases huz with ⟨_, c⟩ | ⟨_, c⟩ <;> omega
    · exact ⟨huz_lt, hzv_lt⟩
  · have hzv_lt := hP.2 z u v hzu_lt huv
    have hge3 := causal_openIntervalCard_ge_three_left hP hzu_lt huv hcard
    have hvz_false := causal_lt_asym hP hzv_lt
    simp only [causalAdj0, causalAdj2, hvz_false, Bool.false_and, Bool.false_or,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hvz
    rcases hvz with ⟨_, c⟩ | ⟨_, c⟩ <;> omega

/-- Property (P2): every `E₂(P)`-edge has at most `2` common `G₀₂(P)`-neighbors in any `S`. -/
theorem causalAdj2_common_nbrs_le_two {n : ℕ} {lt : Fin n → Fin n → Bool}
    (hP : IsCausalSet lt) (S : Finset (Fin n)) (x y : Fin n)
    (hxy : causalAdj2 lt x y = true) :
    (S.filter fun z => (causalAdj0 lt x z || causalAdj2 lt x z) &&
      (causalAdj0 lt y z || causalAdj2 lt y z)).card ≤ 2 := by
  have hdir : ∀ u v : Fin n, lt u v = true → openIntervalCard lt u v = 2 →
      (S.filter fun z => (causalAdj0 lt u z || causalAdj2 lt u z) &&
        (causalAdj0 lt v z || causalAdj2 lt v z)).card ≤ 2 := by
    intro u v huv hcard
    have hsub : (S.filter fun z => (causalAdj0 lt u z || causalAdj2 lt u z) &&
        (causalAdj0 lt v z || causalAdj2 lt v z)) ⊆
        (Finset.univ.filter fun z => lt u z && lt z v) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hz ⊢
      rcases hz with ⟨_, huz, hvz⟩
      have hcmp_u : lt u z = true ∨ lt z u = true := by
        simp only [causalAdj0, causalAdj2, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at huz
        rcases huz with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inl h
        · exact Or.inr h
      have hcmp_v : lt v z = true ∨ lt z v = true := by
        simp only [causalAdj0, causalAdj2, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at hvz
        rcases hvz with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inl h
        · exact Or.inr h
      rcases hcmp_u with huz_lt | hzu_lt
      · rcases hcmp_v with hvz_lt | hzv_lt
        · have hge3 := causal_openIntervalCard_ge_three_right hP huv hvz_lt hcard
          have hzu_false := causal_lt_asym hP huz_lt
          simp only [causalAdj0, causalAdj2, hzu_false, Bool.false_and, Bool.or_false,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huz
          rcases huz with ⟨_, c⟩ | ⟨_, c⟩ <;> omega
        · exact ⟨huz_lt, hzv_lt⟩
      · have hzv_lt := hP.2 z u v hzu_lt huv
        have hge3 := causal_openIntervalCard_ge_three_left hP hzu_lt huv hcard
        have hvz_false := causal_lt_asym hP hzv_lt
        simp only [causalAdj0, causalAdj2, hvz_false, Bool.false_and, Bool.false_or,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hvz
        rcases hvz with ⟨_, c⟩ | ⟨_, c⟩ <;> omega
    calc (S.filter fun z => (causalAdj0 lt u z || causalAdj2 lt u z) &&
            (causalAdj0 lt v z || causalAdj2 lt v z)).card
        ≤ (Finset.univ.filter fun z => lt u z && lt z v).card := Finset.card_le_card hsub
      _ = openIntervalCard lt u v := rfl
      _ = 2 := hcard
  simp only [causalAdj2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hxy
  rcases hxy with ⟨h, c⟩ | ⟨h, c⟩
  · exact hdir x y h c
  · have hEq : (S.filter fun z => (causalAdj0 lt x z || causalAdj2 lt x z) &&
        (causalAdj0 lt y z || causalAdj2 lt y z)) =
        (S.filter fun z => (causalAdj0 lt y z || causalAdj2 lt y z) &&
        (causalAdj0 lt x z || causalAdj2 lt x z)) := by
      ext z
      simp only [Finset.mem_filter, Bool.and_comm]
    rw [hEq]
    exact hdir y x h c

/-- Property (P3): the combined graph `G₀₂(P) = (V, E₀ ∪ E₂)` is `K₄`-free. -/
theorem causalAdj02_k4_free {n : ℕ} {lt : Fin n → Fin n → Bool}
    (hP : IsCausalSet lt) (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (gab : (causalAdj0 lt a b || causalAdj2 lt a b) = true)
    (gac : (causalAdj0 lt a c || causalAdj2 lt a c) = true)
    (gad : (causalAdj0 lt a d || causalAdj2 lt a d) = true)
    (gbc : (causalAdj0 lt b c || causalAdj2 lt b c) = true)
    (gbd : (causalAdj0 lt b d || causalAdj2 lt b d) = true) :
    (causalAdj0 lt c d || causalAdj2 lt c d) = false := by
  have hchain4_contra : ∀ {p q r s : Fin n},
      lt p q = true → lt q r = true → lt r s = true →
      (causalAdj0 lt p s || causalAdj2 lt p s) = true →
      (causalAdj0 lt p r || causalAdj2 lt p r) = false := by
    intro p q r s hpq hqr hrs hps
    have hpr : lt p r = true := hP.2 p q r hpq hqr
    have hqs : lt q s = true := hP.2 q r s hqr hrs
    have hps_lt : lt p s = true := hP.2 p r s hpr hrs
    have hqr_ne : q ≠ r := by rintro rfl; rw [hP.1 q] at hqr; cases hqr
    have hsub_qr : ({q, r} : Finset (Fin n)) ⊆ Finset.univ.filter fun z => lt p z && lt z s := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, Bool.and_eq_true] at hz ⊢
      rcases hz with rfl | rfl
      · exact ⟨hpq, hqs⟩
      · exact ⟨hpr, hrs⟩
    have hge2 : 2 ≤ openIntervalCard lt p s := by
      have hc := Finset.card_le_card hsub_qr
      rw [Finset.card_pair hqr_ne] at hc
      exact hc
    have hcard_ps : openIntervalCard lt p s = 2 := by
      have hsp_false := causal_lt_asym hP hps_lt
      simp only [causalAdj0, causalAdj2, hsp_false, Bool.false_and, Bool.or_false,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hps
      rcases hps with ⟨_, c⟩ | ⟨_, c⟩ <;> omega
    have heq_ps : (Finset.univ.filter fun z => lt p z && lt z s) = {q, r} :=
      (Finset.eq_of_subset_of_card_le hsub_qr
        (by rw [Finset.card_pair hqr_ne]; exact hcard_ps.le)).symm
    have heq_pr : (Finset.univ.filter fun z => lt p z && lt z r) = {q} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hpz, hzr⟩
        have hzs : lt z s = true := hP.2 z r s hzr hrs
        have hmem : z ∈ ({q, r} : Finset (Fin n)) := by rw [← heq_ps]; simp [hpz, hzs]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · rfl
        · rw [hP.1 z] at hzr; cases hzr
      · rintro rfl; exact ⟨hpq, hqr⟩
    have hcard_pr : openIntervalCard lt p r = 1 := by
      unfold openIntervalCard; rw [heq_pr, Finset.card_singleton]
    have hrp_false := causal_lt_asym hP hpr
    simp [causalAdj0, causalAdj2, hrp_false, hcard_pr]
  by_contra hne
  have gcd : (causalAdj0 lt c d || causalAdj2 lt c d) = true := by
    cases h : (causalAdj0 lt c d || causalAdj2 lt c d) <;> simp_all
  let T : Finset (Fin n) := {a, b, c, d}
  have hg_all : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      (causalAdj0 lt u v || causalAdj2 lt u v) = true := by
    have hsym : ∀ u v, (causalAdj0 lt u v || causalAdj2 lt u v) =
        (causalAdj0 lt v u || causalAdj2 lt v u) := by
      intro u v; simp [causalAdj0, causalAdj2, Bool.or_comm]
    intro u hu v hv huv
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl huv
    all_goals try assumption
    all_goals rw [hsym]; assumption
  have hcomp : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → lt u v = true ∨ lt v u = true := by
    intro u hu v hv huv
    have hg := hg_all u hu v hv huv
    simp only [causalAdj0, causalAdj2, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hg
    rcases hg with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inr h
  have haT : a ∈ T := by simp [T]
  have hbT : b ∈ T := by simp [T]
  have hcT : c ∈ T := by simp [T]
  have hdT : d ∈ T := by simp [T]
  have hchain3 : ∃ u1 u2 u3 : Fin n, u1 ∈ T ∧ u2 ∈ T ∧ u3 ∈ T ∧
      u1 ≠ d ∧ u2 ≠ d ∧ u3 ≠ d ∧ lt u1 u2 = true ∧ lt u2 u3 = true := by
    have h2 : ∃ x y : Fin n, x ∈ T ∧ y ∈ T ∧ x ≠ c ∧ y ≠ c ∧ x ≠ d ∧ y ≠ d ∧ lt x y = true := by
      rcases hcomp a haT b hbT hab with h | h
      · exact ⟨a, b, haT, hbT, hac, hbc, had, hbd, h⟩
      · exact ⟨b, a, hbT, haT, hbc, hac, hbd, had, h⟩
    obtain ⟨x, y, hxT, hyT, hxc, hyc, hxd, hyd, hxy⟩ := h2
    rcases hcomp c hcT x hxT hxc.symm with hcx | hxc_lt
    · exact ⟨c, x, y, hcT, hxT, hyT, hcd, hxd, hyd, hcx, hxy⟩
    · rcases hcomp c hcT y hyT hyc.symm with hcy | hyc_lt
      · exact ⟨x, c, y, hxT, hcT, hyT, hxd, hcd, hyd, hxc_lt, hcy⟩
      · exact ⟨x, y, c, hxT, hyT, hcT, hxd, hyd, hcd, hxy, hyc_lt⟩
  obtain ⟨u1, u2, u3, hu1, hu2, hu3, h1d, h2d, h3d, h12, h23⟩ := hchain3
  have hchain4 : ∃ p q r s : Fin n, p ∈ T ∧ q ∈ T ∧ r ∈ T ∧ s ∈ T ∧
      lt p q = true ∧ lt q r = true ∧ lt r s = true := by
    rcases hcomp d hdT u1 hu1 h1d.symm with hd1 | h1d_lt
    · exact ⟨d, u1, u2, u3, hdT, hu1, hu2, hu3, hd1, h12, h23⟩
    · rcases hcomp d hdT u2 hu2 h2d.symm with hd2 | h2d_lt
      · exact ⟨u1, d, u2, u3, hu1, hdT, hu2, hu3, h1d_lt, hd2, h23⟩
      · rcases hcomp d hdT u3 hu3 h3d.symm with hd3 | h3d_lt
        · exact ⟨u1, u2, d, u3, hu1, hu2, hdT, hu3, h12, h2d_lt, hd3⟩
        · exact ⟨u1, u2, u3, d, hu1, hu2, hu3, hdT, h12, h23, h3d_lt⟩
  obtain ⟨p, q, r, s, hpT, _, hrT, hsT, hpq, hqr, hrs⟩ := hchain4
  have hpr_lt : lt p r = true := hP.2 p q r hpq hqr
  have hps_lt : lt p s = true := hP.2 p r s hpr_lt hrs
  have hpr_ne : p ≠ r := by rintro rfl; rw [hP.1 p] at hpr_lt; cases hpr_lt
  have hps_ne : p ≠ s := by rintro rfl; rw [hP.1 p] at hps_lt; cases hps_lt
  have hps_g := hg_all p hpT s hsT hps_ne
  have hpr_g := hg_all p hpT r hrT hpr_ne
  have hpr_false := hchain4_contra hpq hqr hrs hps_g
  rw [hpr_false] at hpr_g
  cases hpr_g

/-- Ordered edge count in `G₀₂(P)` equals `2 * (N₂(P) + N₄(P))`. -/
theorem causal_ordered_edges_02_eq {n : ℕ} (lt : Fin n → Fin n → Bool) (hP : IsCausalSet lt) :
    ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
      causalAdj0 lt p.1 p.2 || causalAdj2 lt p.1 p.2).card =
    2 * (intervalCount lt 0 + intervalCount lt 2) := by
  let A0 := Finset.univ.filter fun p : Fin n × Fin n =>
    lt p.1 p.2 && decide (openIntervalCard lt p.1 p.2 = 0)
  let B0 := Finset.univ.filter fun p : Fin n × Fin n =>
    lt p.2 p.1 && decide (openIntervalCard lt p.2 p.1 = 0)
  let A2 := Finset.univ.filter fun p : Fin n × Fin n =>
    lt p.1 p.2 && decide (openIntervalCard lt p.1 p.2 = 2)
  let B2 := Finset.univ.filter fun p : Fin n × Fin n =>
    lt p.2 p.1 && decide (openIntervalCard lt p.2 p.1 = 2)
  have hcardB0 : B0.card = A0.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨x, y⟩ h; simpa [A0, B0] using h
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · intro ⟨x, y⟩ h; exact ⟨(y, x), by simpa [A0, B0] using h, rfl⟩
  have hcardB2 : B2.card = A2.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨x, y⟩ h; simpa [A2, B2] using h
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · intro ⟨x, y⟩ h; exact ⟨(y, x), by simpa [A2, B2] using h, rfl⟩
  have hd_A0B0 : Disjoint A0 B0 := by
    rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
    simp only [A0, B0, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at h1 h2
    rw [causal_lt_asym hP h1.1] at h2; cases h2.1
  have hd_A2B2 : Disjoint A2 B2 := by
    rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
    simp only [A2, B2, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at h1 h2
    rw [causal_lt_asym hP h1.1] at h2; cases h2.1
  have hd_02 : Disjoint (A0 ∪ B0) (A2 ∪ B2) := by
    rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_union, A0, B0, A2, B2, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    rcases h1 with ⟨hlt1, hc1⟩ | ⟨hlt1, hc1⟩ <;> rcases h2 with ⟨hlt2, hc2⟩ | ⟨hlt2, hc2⟩
    · omega
    · rw [causal_lt_asym hP hlt1] at hlt2; cases hlt2
    · rw [causal_lt_asym hP hlt1] at hlt2; cases hlt2
    · omega
  have hunion :
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
        causalAdj0 lt p.1 p.2 || causalAdj2 lt p.1 p.2) =
      (A0 ∪ B0) ∪ (A2 ∪ B2) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
      Finset.mem_union, A0, B0, A2, B2, causalAdj0, causalAdj2, Bool.or_eq_true]
  rw [hunion, Finset.card_union_of_disjoint hd_02, Finset.card_union_of_disjoint hd_A0B0,
    Finset.card_union_of_disjoint hd_A2B2, hcardB0, hcardB2]
  change A0.card + A0.card + (A2.card + A2.card) = 2 * (A0.card + A2.card)
  omega

/-- Main `n ≥ 4` bound `N₂(P) + N₄(P) ≤ ⌊n² / 4⌋ + n - 3`. -/
theorem even_interior_causal_intervals_ge4
    (n : ℕ) (hn : 4 ≤ n)
    (lt : Fin n → Fin n → Bool) (hP : IsCausalSet lt) :
    intervalCount lt 0 + intervalCount lt 2 ≤ n * n / 4 + n - 3 := by
  have hbound := two_color_k4_free_ordered_edges_le
    (causalAdj0 lt) (causalAdj2 lt)
    (fun x => by simp [causalAdj0, hP.1 x])
    (fun x => by simp [causalAdj2, hP.1 x])
    (fun x y => by simp [causalAdj0, Bool.or_comm])
    (fun x y => by simp [causalAdj2, Bool.or_comm])
    (causalAdj0_triangle_free hP)
    (causalAdj2_common_nbrs_le_two hP)
    (causalAdj02_k4_free hP)
    n hn Finset.univ (Finset.card_fin n)
  rw [causal_ordered_edges_02_eq lt hP] at hbound
  omega


end EvenInteriorCausalIntervals.Internal
