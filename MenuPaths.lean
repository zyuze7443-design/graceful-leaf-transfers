module

public import Menu

/-!
# Lifting paths of matched differences for a finite parent menu

Fix a finite set of possible parents, with no ordering assumption on the leaf
labels. A feasible difference may have two realizations at the same leaf.
Choosing the least parent realizing each difference lifts paths without
increasing the move budget. With positive budget, any remaining ambiguity at
either endpoint can be resolved one row at a time.
-/

@[expose] public section

namespace Menu

open Finset MatchingBound Relation
open Folded (dist lengths)

variable {A X D : Finset ℕ} {B : ℕ} {f g : ℕ → ℕ}

/-- A rowwise operation preserves agreement wherever its inputs agree. -/
private lemma contract (u : ℕ → ℕ → ℕ) (s : Finset ℕ) (i j : ℕ → ℕ) :
    (diff s (fun x => u x (i x)) (fun x => u x (j x))).card ≤ (diff s i j).card := by
  apply card_le_card
  intro x hx
  obtain ⟨hm, hne⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hm, fun he => hne (congrArg (u x) he)⟩

/-- The matching constraints only see the values on the specified rows. -/
private lemma legal_congr (hf : Legal (edge A) X D f) (he : Set.EqOn g f ↑X) :
    Legal (edge A) X D g := by
  refine ⟨?_, ?_, (image_congr he).trans hf.onto⟩
  · intro x hx
    rw [he hx]
    exact hf.adj x hx
  · intro x hx y hy hxy
    exact hf.inj hx hy ((he hx).symm.trans (hxy.trans (he hy)))

/-- Changing parents within one fiber needs at most one changed row per step. -/
theorem same_fiber (hb : 1 ≤ B) (hf : LegalParent A X D f) (hg : LegalParent A X D g)
    (he : Set.EqOn (lengths f) (lengths g) ↑X) :
    ReflTransGen (Move A X D B) f g := by
  let h (S : Finset ℕ) (x : ℕ) := if x ∈ S then g x else f x
  have good (S : Finset ℕ) : LegalParent A X D (h S) := by
    refine ⟨?_, legal_congr hf.2 ?_⟩
    · intro x hx
      unfold h
      split
      · exact hg.1 x hx
      · exact hf.1 x hx
    · intro x hx
      unfold lengths h
      split
      · exact (he hx).symm
      · rfl
  have path (S : Finset ℕ) : ReflTransGen (Move A X D B) f (h S) := by
    induction S using Finset.induction_on with
    | empty =>
      have hh : h ∅ = f := by funext x; simp [h]
      rw [hh]
    | @insert a T _ ih =>
      apply ih.tail
      refine ⟨good _, good _, le_trans ?_ hb⟩
      rw [← card_singleton a]
      apply card_le_card
      intro x hx
      by_contra hn
      have hne := mem_singleton.not.mp hn
      exact (mem_filter.mp hx).2 (by simp [h, hne])
  -- The functions may still differ off X, where changes cost nothing.
  apply (path X).tail
  refine ⟨good _, hg, ?_⟩
  have hz : diff X (h X) g = ∅ := by
    ext x
    simp only [diff, mem_filter, notMem_empty, iff_false]
    exact fun hm => hm.2 (by simp [h, hm.1])
  simp [hz]

/-- Select the least available parent for a feasible difference.
The fallback value is used only when there is no such parent. -/
def pick (A : Finset ℕ) (x d : ℕ) : ℕ :=
  let S := A.filter fun a => dist x a = d
  if h : S.Nonempty then S.min' h else 0

private lemma chosen {x d : ℕ} (h : edge A x d) :
    pick A x d ∈ A ∧ dist x (pick A x d) = d := by
  obtain ⟨a, ha, he⟩ := h
  have hn : (A.filter fun b => dist x b = d).Nonempty :=
    ⟨a, mem_filter.mpr ⟨ha, he⟩⟩
  simp only [pick, dite_eq_left hn]
  exact mem_filter.mp (min'_mem _ hn)

/-- Turn a difference assignment into a parent assignment, row by row. -/
def sectionOf (A : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ := pick A x (f x)

/-- The selected parents realize every assigned difference on the specified rows. -/
lemma section_eq (hf : Legal (edge A) X D f) :
    Set.EqOn (lengths (sectionOf A f)) f ↑X :=
  fun _ hx => (chosen (hf.adj _ hx)).2

/-- Every legal matching admits a legal parent assignment. -/
lemma section_good (hf : Legal (edge A) X D f) : LegalParent A X D (sectionOf A f) :=
  ⟨fun _ hx => (chosen (hf.adj _ hx)).1, legal_congr hf (section_eq hf)⟩

/-- Projecting a parent path to its differences works even for zero budget. -/
theorem project_path (h : ReflTransGen (Move A X D B) f g) :
    ReflTransGen (Step (edge A) X D B) (lengths f) (lengths g) := by
  have sub : Move A X D B ≤ Function.onFun (Step (edge A) X D B) lengths := by
    intro i j hm
    exact ⟨hm.1.2, hm.2.1.2, (contract dist X i j).trans hm.2.2⟩
  exact ReflTransGen.lift _ sub f g h

/-- At any positive budget, two parent assignments are connected precisely
when their difference matchings are connected at the same budget. -/
theorem parent_path_iff (hb : 1 ≤ B) (hf : LegalParent A X D f) (hg : LegalParent A X D g) :
    ReflTransGen (Move A X D B) f g ↔
      ReflTransGen (Step (edge A) X D B) (lengths f) (lengths g) := by
  refine ⟨project_path, fun h => ?_⟩
  have sub : Step (edge A) X D B ≤ Function.onFun (Move A X D B) (sectionOf A) := by
    intro i j hm
    exact ⟨section_good hm.1, section_good hm.2.1, (contract (pick A) X i j).trans hm.2.2⟩
  have start := same_fiber hb hf (section_good hf.2) (section_eq hf.2).symm
  have finish := same_fiber hb (section_good hg.2) hg (section_eq hg.2)
  exact start.trans ((ReflTransGen.lift _ sub _ _ h).trans finish)

#print axioms section_eq
#print axioms section_good
#print axioms same_fiber
#print axioms project_path
#print axioms parent_path_iff

end Menu
