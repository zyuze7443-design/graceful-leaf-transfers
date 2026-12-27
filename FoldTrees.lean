module

public import FrameDef
public import StarCore

/-!
# Realizing absolute differences by leaves of a tree

A fixed part of the parent map covers all lengths except a set of gaps.
The remaining vertices attach independently to one of three prescribed
parents. Their labels may lie above or below those parents.
-/

@[expose] public section

namespace Folded

open Finset StarCore SimpleGraph

def combine (X : Finset ℕ) (c a : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x ∈ X then a x else c x

namespace Frame

variable {p q m : ℕ} {X D : Finset ℕ} {c a : ℕ → ℕ}
variable (h : Frame p q m X D c) (ha : ∀ x ∈ X, Allowed p q (a x))

include h ha

private lemma targets (x : ℕ) (hx : x ≤ m) :
    combine X c a x ≤ m ∧ combine X c a x ∉ X ∧ c (combine X c a x) = 0 := by
  unfold combine
  split
  · rename_i hm
    have hy := ha x hm
    obtain ⟨hb, hc⟩ := h.root _ hy
    refine ⟨hb, fun hh => ?_, hc⟩
    have hr := (h.rows _ hh).1
    unfold Row at hr
    unfold Allowed at hy
    omega
  · exact h.fixed x hx (by assumption)

lemma shallow : Shallow m (combine X c a) := by
  refine ⟨fun x hx => (h.targets ha x hx).1, fun x hx => ?_⟩
  obtain ⟨_, hn, hc⟩ := h.targets ha x hx
  rw [combine, ite_eq_right hn, hc]

theorem isTree : (graph m (combine X c a)).IsTree :=
  (h.shallow ha).isTree

/-- Every movable label belongs to a leaf with the specified unique neighbor. -/
theorem leaf_adj_iff (v w : V m) (hv : v.val ∈ X) :
    (graph m (combine X c a)).Adj v w ↔ w.val = a v.val := by
  have hs := h.shallow ha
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
    · have hn := (h.targets ha u.val (Nat.le_of_lt_succ u.isLt)).2.1
      rw [← hs.value, h1] at hn
      exact (hn hv).elim
  · intro hw
    have he : parent m (combine X c a) v = w := Fin.ext (hval.trans hw.symm)
    exact ⟨v, mem_erase.mpr ⟨hv0, mem_univ _⟩, by rw [he]⟩

/-- The identity labeling of the resulting tree is graceful precisely when
the chosen leaves supply a bijection onto the missing lengths. -/
theorem graceful_iff :
    Graceful (graph m (combine X c a)) ↔ Valid p q X D a := by
  rw [(h.shallow ha).graceful_iff]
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
    rcases ha x hx with hz | hp | hq
    · exact Or.inl (by simp [lengths, hz, dist])
    · exact Or.inr (Or.inl (by rw [lengths, hp]))
    · exact Or.inr (Or.inr (by rw [lengths, hq]))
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

end Frame

#print axioms Frame.isTree
#print axioms Frame.leaf_adj_iff
#print axioms Frame.graceful_iff

end Folded
