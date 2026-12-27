module

public import Folded

/-!
# Lifting matched differences to actual parents

A row may have more than one admissible parent yielding the same difference.
The projection from parent choices to differences never increases the number
of changed rows. Conversely, fix one witness per feasible row and difference.
The resulting section also never increases this number. Within a fiber, any
two parent choices can be joined by one-row changes. Thus every positive
budget gives the same reachability test in the two descriptions.
-/

@[expose] public section

namespace Folded

open Finset MatchingBound Relation

variable {p q B : ℕ} {X D : Finset ℕ} {f g : ℕ → ℕ}

private lemma contract (u : ℕ → ℕ → ℕ) (s : Finset ℕ) (i j : ℕ → ℕ) :
    (diff s (fun x => u x (i x)) (fun x => u x (j x))).card ≤ (diff s i j).card := by
  apply card_le_card
  intro x hx
  obtain ⟨hm, hne⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hm, fun he => hne (congrArg (u x) he)⟩

private lemma replace {h : ℕ → ℕ} (hf : Valid p q X D f) (ha : ∀ x ∈ X, Allowed p q (h x))
    (he : Set.EqOn (lengths h) (lengths f) ↑X) : Valid p q X D h := by
  refine ⟨ha, ?_, ?_, (image_congr he).trans hf.2.onto⟩
  · intro x hx
    rw [he hx]
    exact hf.2.adj x hx
  · intro x hx y hy hxy
    exact hf.2.inj hx hy ((he hx).symm.trans (hxy.trans (he hy)))

/-- Ambiguous parents can be changed independently one leaf at a time. -/
theorem same_fiber (hb : 1 ≤ B) (hf : Valid p q X D f) (hg : Valid p q X D g)
    (he : Set.EqOn (lengths f) (lengths g) ↑X) :
    ReflTransGen (Move p q X D B) f g := by
  let h (T : Finset ℕ) (x : ℕ) := if x ∈ T then g x else f x
  have good (T : Finset ℕ) : Valid p q X D (h T) := by
    apply replace hf
    · intro x hx
      unfold h
      split
      · exact hg.1 _ hx
      · exact hf.1 _ hx
    · intro x hx
      unfold lengths h
      split
      · exact (he hx).symm
      · rfl
  have path (T : Finset ℕ) : ReflTransGen (Move p q X D B) f (h T) := by
    induction T using Finset.induction_on with
    | empty =>
      have hh : h ∅ = f := by funext x; simp [h]
      rw [hh]
    | @insert a S _ ih =>
      apply ih.tail
      refine ⟨good _, good _, le_trans ?_ hb⟩
      rw [← card_singleton a]
      apply card_le_card
      intro x hx
      by_contra hn
      have n := (mem_singleton.not.mp hn)
      exact (mem_filter.mp hx).2 (by simp [h, n])
  apply (path X).tail
  refine ⟨good _, hg, ?_⟩
  have hz : diff X (h X) g = ∅ := by
    ext x
    simp only [diff, mem_filter, notMem_empty, iff_false]
    exact fun hm => hm.2 (by simp [h, hm.1])
  simp [hz]

/-- Choose a canonical parent, resolving ties in the order 0, p, q. -/
def pick (p q x d : ℕ) : ℕ := if x = d then 0 else if dist x p = d then p else q

def sectionOf (p q : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ := pick p q x (f x)

private lemma chosen {x d : ℕ} (h : edge p q x d) :
    Allowed p q (pick p q x d) ∧ dist x (pick p q x d) = d := by
  unfold pick
  unfold edge at h
  split_ifs <;> simp [Allowed, dist] at * <;> omega

lemma section_eq (hf : Legal (edge p q) X D f) :
    Set.EqOn (lengths (sectionOf p q f)) f ↑X :=
  fun _ hx => (chosen (hf.adj _ hx)).2

lemma section_good (hf : Legal (edge p q) X D f) :
    Valid p q X D (sectionOf p q f) := by
  have he := section_eq hf
  refine ⟨fun _ hx => (chosen (hf.adj _ hx)).1, ?_, ?_, (image_congr he).trans hf.onto⟩
  · intro x hx
    rw [he hx]
    exact hf.adj x hx
  · intro x hx y hy hxy
    exact hf.inj hx hy ((he hx).symm.trans (hxy.trans (he hy)))

/-- Projection is path-preserving even at budget zero. -/
theorem project_path (h : ReflTransGen (Move p q X D B) f g) :
    ReflTransGen (Step (edge p q) X D B) (lengths f) (lengths g) := by
  have sub : Move p q X D B ≤ Function.onFun (Step (edge p q) X D B) lengths := by
    intro i j hm
    exact ⟨hm.1.2, hm.2.1.2, (contract dist X i j).trans hm.2.2⟩
  exact ReflTransGen.lift _ sub f g h

/-- Positive-budget reachability is exactly preserved by projection. -/
theorem parent_path_iff (hb : 1 ≤ B) (hf : Valid p q X D f) (hg : Valid p q X D g) :
    ReflTransGen (Move p q X D B) f g ↔
      ReflTransGen (Step (edge p q) X D B) (lengths f) (lengths g) := by
  refine ⟨project_path, fun h => ?_⟩
  have sub : Step (edge p q) X D B ≤ Function.onFun (Move p q X D B) (sectionOf p q) := by
    intro i j hm
    exact ⟨section_good hm.1, section_good hm.2.1, (contract (pick p q) X i j).trans hm.2.2⟩
  have h₁ := same_fiber hb hf (section_good hf.2) (section_eq hf.2).symm
  have h₂ := same_fiber hb (section_good hg.2) hg (section_eq hg.2)
  exact h₁.trans ((ReflTransGen.lift _ sub _ _ h).trans h₂)

lemma unchanged (hf : Legal (edge p q) X D f) (hg : Legal (edge p q) X D g)
    (he : Set.EqOn f g ↑X) : Step (edge p q) X D B f g := by
  have hz : diff X f g = ∅ := by
    ext x
    simp only [diff, mem_filter, notMem_empty, iff_false]
    exact fun hm => hm.2 (he hm.1)
  exact ⟨hf, hg, by simp [hz]⟩

/-- A uniform parent bound gives a uniform matching bound. The first and
last zero-row steps account for function values outside the finite set X. -/
theorem project_uniform (h : ParentUniform p q B) : Uniform p q B := by
  intro X D hr f g hf hg
  have hs := section_good hf
  have ht := section_good hg
  have path := project_path (h X D hr _ _ hs ht)
  exact (path.head (unchanged hf hs.2 (section_eq hf).symm)).tail
    (unchanged ht.2 hg (section_eq hg))

/-- A positive uniform move budget is the same for parents and for the
bipartite graph of feasible differences, including rows below an anchor. -/
theorem parent_iff (hB : 1 ≤ B) : ParentUniform p q B ↔ Uniform p q B := by
  refine ⟨project_uniform, fun h X D hr f g hf hg => ?_⟩
  exact (parent_path_iff hB hf hg).mpr (h X D hr _ _ hf.2 hg.2)

#print axioms same_fiber
#print axioms parent_path_iff
#print axioms project_uniform
#print axioms parent_iff

end Folded
