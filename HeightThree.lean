module

public import StarCore

/-!
# Parent maps of height at most three

With the root fixed, every vertex reaches zero by three parent steps.
The child-parent differences characterize gracefulness of the identity
labeling, even when some candidate parents have depth two.
-/

@[expose] public section

namespace Menu

open StarCore SimpleGraph Finset

structure Three (m : ℕ) (f : ℕ → ℕ) : Prop where
  bound : ∀ x ≤ m, f x ≤ m
  zero : f 0 = 0
  thrice : ∀ x ≤ m, f (f (f x)) = 0

namespace Three

variable {m : ℕ} {f : ℕ → ℕ} (h : Three m f)
include h

lemma value (v : V m) : (parent m f v).val = f v.val :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le (h.bound _ (Nat.le_of_lt_succ v.isLt)))

lemma parent_zero : parent m f 0 = 0 := by
  apply Fin.ext
  rw [h.value, Fin.val_zero, h.zero]

lemma up (v : V m) : parent m f (parent m f (parent m f v)) = 0 := by
  apply Fin.ext
  rw [h.value, h.value, h.value, h.thrice _ (Nat.le_of_lt_succ v.isLt)]
  rfl

lemma edge_eq : (graph m f).edgeFinset = edges m f := by
  ext e
  rw [mem_edgeFinset, edgeSet_fromEdgeSet]
  refine ⟨fun he => he.1, fun he => ⟨he, ?_⟩⟩
  obtain ⟨v, hv, rfl⟩ := mem_image.mp he
  intro hd
  have heq : v = parent m f v := hd
  apply (mem_erase.mp hv).1
  simpa only [← heq] using h.up v

theorem isTree : (graph m f).IsTree := by
  have step (v : V m) : (graph m f).Reachable v (parent m f v) := by
    by_cases hv : v = 0
    · rw [hv, h.parent_zero]
    apply Adj.reachable
    rw [← mem_edgeSet, ← mem_edgeFinset, h.edge_eq]
    exact mem_image.mpr ⟨v, mem_erase.mpr ⟨hv, mem_univ _⟩, rfl⟩
  have conn : (graph m f).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun v => ?_⟩
    have path := ((step v).trans (step _)).trans (step _)
    rw [h.up] at path
    exact path.symm
  apply isTree_iff_connected_and_card.mpr
  refine ⟨conn, le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, h.edge_eq, Nat.card_eq_fintype_card]
  have hl : (edges m f).card ≤ (univ.erase (0 : V m)).card := card_image_le
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hl
  rw [Fintype.card_fin]
  omega

/-- An exact criterion in terms of the differences on the child-parent edges. -/
theorem graceful_iff :
    Graceful (graph m f) ↔
      ∀ d, 1 ≤ d → d ≤ m → ∃ x, 1 ≤ x ∧ x ≤ m ∧ ((x : ℤ) - f x).natAbs = d := by
  have hc := h.isTree.card_edgeFinset
  rw [Fintype.card_fin] at hc
  have he : (graph m f).edgeFinset.card = m := Nat.succ.inj hc
  have mem (d : ℕ) : d ∈ (graph m f).edgeFinset.image weight ↔
      ∃ x, 1 ≤ x ∧ x ≤ m ∧ ((x : ℤ) - f x).natAbs = d := by
    rw [h.edge_eq, edges, image_image]
    constructor
    · intro hd
      obtain ⟨v, hv, heq⟩ := mem_image.mp hd
      have hn : v.val ≠ 0 := fun e => (mem_erase.mp hv).1 (Fin.ext e)
      change ((v.val : ℤ) - (parent m f v).val).natAbs = d at heq
      rw [h.value] at heq
      exact ⟨v.val, by omega, Nat.le_of_lt_succ v.isLt, heq⟩
    · rintro ⟨x, hp, hx, hd⟩
      let v : V m := ⟨x, Nat.lt_succ_of_le hx⟩
      have hn : v ≠ 0 := fun e => (show x ≠ 0 by omega) (congrArg Fin.val e)
      refine mem_image.mpr ⟨v, mem_erase.mpr ⟨hn, mem_univ _⟩, ?_⟩
      change ((v.val : ℤ) - (parent m f v).val).natAbs = d
      rw [h.value]
      exact hd
  constructor
  · intro hg d hd hu
    apply (mem d).mp
    rw [hg.2.2.2, he]
    exact mem_Icc.mpr ⟨hd, hu⟩
  · intro cover
    refine ⟨h.isTree, Fin.val_injective, fun v => he.symm ▸ Nat.le_of_lt_succ v.isLt, ?_⟩
    rw [he]
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro d hd
      exact (mem d).mpr (cover d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2)
    · rw [Nat.card_Icc]
      exact card_image_le.trans (by omega)

end Three

#print axioms Three.isTree
#print axioms Three.graceful_iff

end Menu
