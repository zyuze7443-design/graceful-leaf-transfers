module

public import Menu
public import HeightThree

/-!
# Realizing an arbitrary finite parent menu on a tree of height at most three

A fixed part of the parent map covers all lengths except a set of gaps.
The remaining vertices attach independently to a parent from a finite menu.
Their labels may lie above or below those parents. The fixed vertices have
depth at most two, so a movable leaf can have depth three.
-/

@[expose] public section

namespace Menu

open Finset StarCore
open SimpleGraph hiding dist

open Folded (combine lengths dist)

namespace DeepFrame

variable {m : ℕ} {A X D : Finset ℕ} {c a : ℕ → ℕ}
variable (h : DeepFrame A m X D c) (ha : ∀ x ∈ X, a x ∈ A)

include h ha

private lemma targets (x : ℕ) (hx : x ≤ m) :
    combine X c a x ≤ m ∧ combine X c a x ∉ X := by
  unfold combine
  split
  · rename_i hm
    have hy := ha x hm
    exact ⟨h.root _ hy, fun hh => (h.rows _ hh).1.2 hy⟩
  · rename_i hm
    obtain ⟨hb, hn, _⟩ := h.fixed x hx hm
    exact ⟨hb, hn⟩

/-- Every parent lies in the fixed part, where two further steps reach zero. -/
lemma three : Three m (combine X c a) := by
  have fixed_eq (y : ℕ) (hy : y ∉ X) : combine X c a y = c y := by
    rw [combine, ite_eq_right hy]
  refine ⟨fun x hx => (h.targets ha x hx).1, ?_, ?_⟩
  · have hn : 0 ∉ X := fun h0 => (lt_irrefl 0) (h.rows 0 h0).1.1
    exact (fixed_eq 0 hn).trans h.zero
  · intro x hx
    obtain ⟨hb, hn⟩ := h.targets ha x hx
    obtain ⟨_, hn', he⟩ := h.fixed _ hb hn
    rw [fixed_eq _ hn, fixed_eq _ hn', he]

/-- Every allowed assignment of movable leaves gives a tree. -/
theorem isTree : (graph m (combine X c a)).IsTree :=
  (h.three ha).isTree

/-- Every movable label belongs to a leaf with the specified unique neighbor. -/
theorem leaf_adj_iff (v w : V m) (hv : v.val ∈ X) :
    (graph m (combine X c a)).Adj v w ↔ w.val = a v.val := by
  have hs := h.three ha
  have hv0 : v ≠ 0 := by
    have hp := (h.rows _ hv).1.1
    intro he
    rw [he, Fin.val_zero] at hp
    exact lt_irrefl _ hp
  have hval : (parent m (combine X c a) v).val = a v.val := by
    rw [hs.value, combine, ite_eq_left hv]
  rw [← mem_edgeSet, ← mem_edgeFinset, hs.edge_eq, edges, mem_image]
  constructor
  · rintro ⟨u, _, he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, h1⟩ | ⟨_, h1⟩
    · exact (congrArg Fin.val h1.symm).trans hval
    · have hn := (h.targets ha u.val (Nat.le_of_lt_succ u.isLt)).2
      rw [← hs.value, h1] at hn
      exact (hn hv).elim
  · intro hw
    have he : parent m (combine X c a) v = w := Fin.ext (hval.trans hw.symm)
    exact ⟨v, mem_erase.mpr ⟨hv0, mem_univ _⟩, by rw [he]⟩

/-- The identity labeling of the resulting tree is graceful precisely when
the chosen leaves supply a bijection onto the missing lengths. -/
theorem graceful_iff :
    Graceful (graph m (combine X c a)) ↔ LegalParent A X D a := by
  rw [(h.three ha).graceful_iff]
  constructor
  · intro cov
    have him : X.image (lengths a) = D := by
      symm
      apply eq_of_subset_of_card_le
      · intro d hd
        obtain ⟨hl, hu⟩ := h.gaps _ hd
        obtain ⟨x, hx, hx', he⟩ := cov d hl hu
        by_cases hm : x ∈ X
        · refine mem_image.mpr ⟨x, hm, ?_⟩
          rw [combine, ite_eq_left hm] at he
          unfold lengths dist
          omega
        · apply False.elim
          apply (h.cover d hl hu).mpr _ hd
          refine ⟨x, hx, hx', hm, ?_⟩
          rw [combine, ite_eq_right hm] at he
          unfold dist
          omega
      · exact card_image_le.trans h.card.le
    refine ⟨ha, ?_, card_image_iff.mp (by rw [him, h.card]), him⟩
    intro x hx
    exact ⟨a x, ha x hx, rfl⟩
  · intro hv d hl hu
    by_cases hd : d ∈ D
    · rw [← hv.2.onto] at hd
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
      obtain ⟨hr, hb⟩ := h.rows x hx
      refine ⟨x, hr.1, hb, ?_⟩
      rw [combine, ite_eq_left hx]
      unfold lengths dist
      omega
    · obtain ⟨x, hx, hx', hm, he⟩ := (h.cover d hl hu).mp hd
      refine ⟨x, hx, hx', ?_⟩
      rw [combine, ite_eq_right hm]
      unfold dist at he
      omega

end DeepFrame

#print axioms DeepFrame.isTree
#print axioms DeepFrame.leaf_adj_iff
#print axioms DeepFrame.graceful_iff

end Menu
