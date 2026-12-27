module

public import FoldCard
import Mathlib.Combinatorics.Hall.Finite

/-!
# The two alternating matchings of a cycle

Double counting gives Hall's condition for every subset of rows. After
choosing a perfect matching, each row and each column has exactly one
unused edge, giving a second perfect matching.
-/

@[expose] public section

namespace MatchingBound

open Finset

variable {R : ℕ → ℕ → Prop} {X D : Finset ℕ}

private theorem cycle_matching (hc : Cycle R X D) : ∃ f, Legal R X D f := by
  classical
  let N : X → Finset ℕ := fun x => D.bipartiteAbove R x.val
  have hall (S : Finset X) : S.card ≤ (S.biUnion N).card := by
    have h : (S.image Subtype.val).card * 2 ≤ (S.biUnion N).card * 2 := by
      apply Finset.card_mul_le_card_mul R
      · intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        obtain ⟨a,b,hab,he⟩ := hc.2.1.1 _ i.property
        have hn : (N i).card = 2 := by
          refine card_eq_two.mpr ⟨a,b,hab,?_⟩
          ext d
          simp only [N, mem_bipartiteAbove, mem_insert, mem_singleton]
          exact he d
        rw [← hn]
        apply card_le_card
        intro d hd
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,hd⟩,
          (mem_filter.mp hd).2⟩
      · intro d hd
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp hd
        obtain ⟨a,b,hab,he⟩ := hc.2.1.2 d (mem_filter.mp hi).1
        rw [← card_pair hab]
        apply card_le_card
        intro x hx
        obtain ⟨hx,hr⟩ := mem_filter.mp hx
        obtain ⟨j,_,rfl⟩ := mem_image.mp hx
        rw [mem_insert,mem_singleton]
        exact (he _).mp ⟨j.property,hr⟩
    rw [card_image_of_injective _ Subtype.val_injective] at h
    omega
  obtain ⟨φ,hφ,hN⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  let f := fun x => if hx : x ∈ X then φ ⟨x,hx⟩ else 0
  have hf (x : ℕ) (hx : x ∈ X) : f x ∈ D ∧ R x (f x) := by
    simpa only [f,dite_eq_left hx] using (mem_filter.mp (hN ⟨x,hx⟩))
  have hi : Set.InjOn f ↑X := by
    intro x hx y hy h
    change x ∈ X at hx
    change y ∈ X at hy
    simp only [f, dite_eq_left hx, dite_eq_left hy] at h
    exact congrArg Subtype.val (hφ h)
  refine ⟨f,fun x hx => (hf _ hx).2,hi,?_⟩
  apply eq_of_subset_of_card_le (image_subset_iff.mpr fun x hx => (hf _ hx).1)
  rw [card_image_iff.mpr hi, Folded.card_eq hc]

/-- A cycle admits two perfect matchings that disagree at every row. -/
theorem cycle_pair (hc : Cycle R X D) :
    ∃ f g, Legal R X D f ∧ Legal R X D g ∧ ∀ x ∈ X, f x ≠ g x := by
  obtain ⟨f,hf⟩ := cycle_matching hc
  have other (x : ℕ) : ∃ d, x ∈ X → d ∈ D ∧ R x d ∧ f x ≠ d := by
    by_cases hx : x ∈ X
    · obtain ⟨a,b,hab,he⟩ := hc.2.1.1 x hx
      by_cases h : f x = a
      · obtain ⟨hd,hr⟩ := (he b).mpr (.inr rfl)
        exact ⟨b,fun _ => ⟨hd,hr,h ▸ hab⟩⟩
      · obtain ⟨hd,hr⟩ := (he a).mpr (.inl rfl)
        exact ⟨a,fun _ => ⟨hd,hr,h⟩⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose g hg using other
  have hi : Set.InjOn g ↑X := by
    intro x hx y hy heq
    obtain ⟨hd,hr,hx'⟩ := hg x hx
    obtain ⟨_,hs,hy'⟩ := hg y hy
    obtain ⟨a,b,_,he⟩ := hc.2.1.2 _ hd
    obtain ⟨z,hz,hf'⟩ := mem_image.mp (hf.onto.symm ▸ hd : g x ∈ X.image f)
    have h₁ := (he x).mp ⟨hx,hr⟩
    have h₂ := (he y).mp ⟨hy,heq.symm ▸ hs⟩
    have h₃ := (he z).mp ⟨hz,hf' ▸ hf.adj z hz⟩
    have hzx : z ≠ x := fun e => hx' (e ▸ hf')
    have hzy : z ≠ y := fun e => hy' ((congrArg f e.symm).trans (hf'.trans heq))
    omega
  refine ⟨f,g,hf,⟨fun x hx => (hg _ hx).2.1,hi,?_⟩,fun x hx => (hg _ hx).2.2⟩
  apply eq_of_subset_of_card_le (image_subset_iff.mpr fun x hx => (hg _ hx).1)
  rw [card_image_iff.mpr hi, Folded.card_eq hc]

#print axioms cycle_pair

end MatchingBound
