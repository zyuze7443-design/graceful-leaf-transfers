module

public import Folded

/-!
# Lower bounds for folded difference matchings

Each certificate gives two matchings and an order of the rows. Along this
order, each row's first choice is the next row's second choice. A matching
must therefore choose the same alternative throughout. We check the edge
table and the row order directly, without enumerating matching paths.
-/

@[expose] public section

namespace Folded

open Finset MatchingBound

variable {p q k : ℕ} {X D : Finset ℕ}

/-- Leave labels in `Z` at zero, place labels in `P` at the middle parent,
and use the last parent for the other rows. Return the resulting length. -/
private def pick (p q : ℕ) (Z P : Finset ℕ) (x : ℕ) : ℕ :=
  if x ∈ Z then x else if x ∈ P then dist x p else dist x q

/-- At a shared column the two rows cannot both use it or both avoid it.
Thus agreement with the first matching propagates in both directions. -/
private lemma propagate {f g h : ℕ → ℕ}
    (hf : Legal (edge p q) X D f) (hg : Legal (edge p q) X D g)
    (hh : Legal (edge p q) X D h)
    (hd : ∀ x ∈ X, f x ≠ g x)
    (hc : ∀ x ∈ X, h x = f x ∨ h x = g x)
    {x y : ℕ} (hx : x ∈ X) (hy : y ∈ X) (he : f x = g y) :
    h x = f x ↔ h y = f y := by
  constructor
  · intro hxf
    refine (hc y hy).resolve_right fun hyg => ?_
    have hxy := hh.inj hx hy (hxf.trans (he.trans hyg.symm))
    exact hd x hx (hxy ▸ he)
  · intro hyf
    have hm : f x ∈ X.image h := by
      rw [hh.onto, ← hf.onto]
      exact mem_image_of_mem _ hx
    obtain ⟨z, hz, hez⟩ := mem_image.mp hm
    rcases hc z hz with hzf | hzg
    · have hzx := hf.inj hz hx (hzf.symm.trans hez)
      exact hzx ▸ hzf
    · have hzy := hg.inj hz hy (hzg.symm.trans (hez.trans he))
      exact (hd y hy (hyf.symm.trans (hzy ▸ hzg))).elim

/-- A spanning chain of shared columns suffices to certify that there are
only two matchings on the given rows. Any switch between them costs all rows. -/
private theorem witness (f g : ℕ → ℕ) (r : ℕ → ℕ)
    (hr : ∀ x ∈ X, Row p q x)
    (hs : k - 1 < X.card) (hc : X.card = D.card)
    (hfi : X.image f = D) (hgi : X.image g = D)
    (hd : ∀ x ∈ X, f x ≠ g x)
    (he : ∀ x ∈ X, ∀ d ∈ D, edge p q x d ↔ d = f x ∨ d = g x)
    (hcov : (range k).image r = X)
    (hchain : ∀ i ∈ range (k - 1), f (r i) = g (r (i + 1))) :
    Bad p q k X D := by
  have hf : Legal (edge p q) X D f := by
    refine ⟨fun x hx => (he x hx _ ?_).mpr (.inl rfl), card_image_iff.mp ?_, hfi⟩
    · rw [← hfi]
      exact mem_image_of_mem _ hx
    · rw [hfi, hc]
  have hg : Legal (edge p q) X D g := by
    refine ⟨fun x hx => (he x hx _ ?_).mpr (.inr rfl), card_image_iff.mp ?_, hgi⟩
    · rw [← hgi]
      exact mem_image_of_mem _ hx
    · rw [hgi, hc]
  have mem (i : ℕ) (hi : i < k) : r i ∈ X := by
    rw [← hcov]
    exact mem_image_of_mem _ (mem_range.mpr hi)
  have rigid (h : ℕ → ℕ) (hh : Legal (edge p q) X D h) :
      ∀ x ∈ X, h x = f x ↔ h (r 0) = f (r 0) := by
    have opts (x : ℕ) (hx : x ∈ X) : h x = f x ∨ h x = g x := by
      refine (he x hx _ ?_).mp (hh.adj x hx)
      rw [← hh.onto]
      exact mem_image_of_mem _ hx
    intro x hx
    rw [← hcov] at hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    clear hx
    replace hi := mem_range.mp hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi' : i < k := Nat.lt_of_succ_lt hi
      have eqv := propagate hf hg hh hd opts (mem i hi') (mem _ hi)
        (hchain i (mem_range.mpr (by omega)))
      exact eqv.symm.trans (ih hi')
  refine ⟨hr, f, g, hf, hg, ?_⟩
  have stay (h : ℕ → ℕ) (path : Relation.ReflTransGen (Step (edge p q) X D (k-1)) f h) :
      Set.EqOn h f ↑X := by
    induction path with
    | refl => exact fun _ _ => rfl
    | @tail a b _ step ih =>
      by_cases hb : b (r 0) = f (r 0)
      · exact fun x hx => (rigid b step.2.1 x hx).mpr hb
      have sub : X ⊆ diff X a b := by
        intro x hx
        refine mem_filter.mpr ⟨hx, fun h => hb ((rigid b step.2.1 x hx).mp ?_)⟩
        exact h.symm.trans (ih hx)
      exact (hs.not_ge ((card_le_card sub).trans step.2.2)).elim
  intro path
  obtain ⟨x, hx⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hs)
  exact hd x hx (stay g path hx).symm

/-- For parents 0, 2, 6, four changes per move do not suffice. -/
theorem bad5 : Bad 2 6 5 {1,3,9,11,13} {1,3,5,7,11} := by
  apply witness (pick 2 6 {1,3} {9,13}) (pick 2 6 {11} {3})
    (fun i => [1,3,9,13,11].getD i 0)
  all_goals first | decide | unfold Row; decide | unfold edge; decide

/-- For parents 0, 3, 9, eight changes per move do not suffice. -/
theorem bad9 : Bad 3 9 9 {17,1,2,16,19,13,4,14,20} {17,8,2,7,16,10,4,5,11} := by
  apply witness (pick 3 9 {16} {1,14,20}) (pick 3 9 {17,2,4} {19,13})
    (fun i => [17,1,2,16,19,13,4,14,20].getD i 0)
  all_goals first | decide | unfold Row; decide | unfold edge; decide

/-- For parents 0, 6, 9, seven changes per move do not suffice. -/
theorem bad8 : Bad 6 9 8 {1,2,10,11,13,14,19,20} {1,2,7,8,10,11,13,14} := by
  apply witness (pick 6 9 {1,2,10,11} {13,14,19,20}) (pick 6 9 {13,14} ∅)
    (fun i => [1,10,19,13,2,11,20,14].getD i 0)
  all_goals first | decide | unfold Row; decide | unfold edge; decide

#print axioms bad5
#print axioms bad9
#print axioms bad8

end Folded
