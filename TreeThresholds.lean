module

public import FoldExact
public import FoldTrees
public import FrameEight
public import FrameNine

/-!
# Sharp mixed-label obstructions on actual gracefully labeled trees

Each construction fixes a core and a set of leaves on labels 0 through m.
Both endpoints are graceful. Every intermediate assignment has to define
another graceful tree with the same core, leaf labels and three parents.
-/

@[expose] public section

namespace Folded

open MatchingBound Relation Finset

variable {p q m k B : ℕ} {X D : Finset ℕ} {c a b : ℕ → ℕ}

def TreeState (p q m : ℕ) (X : Finset ℕ) (c a : ℕ → ℕ) : Prop :=
  (∀ x ∈ X, Allowed p q (a x)) ∧
  StarCore.Graceful (StarCore.graph m (combine X c a))

def TreeMove (p q m : ℕ) (X : Finset ℕ) (c : ℕ → ℕ) (B : ℕ) (a b : ℕ → ℕ) : Prop :=
  TreeState p q m X c a ∧ TreeState p q m X c b ∧ (diff X a b).card ≤ B

theorem Frame.state (h : Frame p q m X D c) :
    TreeState p q m X c a ↔ Valid p q X D a :=
  ⟨fun hs => (h.graceful_iff hs.1).mp hs.2, fun ha => ⟨ha.1,(h.graceful_iff ha.1).mpr ha⟩⟩

theorem Frame.steps (h : Frame p q m X D c) :
    TreeMove p q m X c B = Move p q X D B := by
  funext a b
  apply propext
  unfold TreeMove Move
  rw [h.state,h.state]

theorem Frame.reachable (h : Frame p q m X D c) (hu : ParentUniform p q B)
    (ha : TreeState p q m X c a) (hb : TreeState p q m X c b) :
    ReflTransGen (TreeMove p q m X c B) a b := by
  rw [h.steps]
  exact hu _ _ (fun x hx => (h.rows x hx).1) _ _ (h.state.mp ha) (h.state.mp hb)

/-- Two graceful completions of a fixed k-leaf instance. Even allowing
arbitrarily many steps, the smallest possible maximum change is exactly k. -/
def HardTree (p q m k : ℕ) : Prop :=
  ∃ X D c a b, Frame p q m X D c ∧ Finset.card X = k ∧
    TreeState p q m X c a ∧ TreeState p q m X c b ∧
    ∀ B, ReflTransGen (TreeMove p q m X c B) a b ↔ k ≤ B

theorem Frame.hard (h : Frame p q m X D c) (hc : X.card = k)
    (hb : Bad p q k X D) : HardTree p q m k := by
  obtain ⟨_,f,g,hf,hg,hn⟩ := hb
  have ha := h.state.mpr (section_good hf)
  have hb := h.state.mpr (section_good hg)
  refine ⟨X,D,c,_,_,h,hc,ha,hb,fun B => ⟨fun path => ?_,fun hB => ?_⟩⟩
  · by_contra lt
    apply hn
    rw [h.steps] at path
    have proj := project_path path
    have sub : Step (edge p q) X D B ≤ Step (edge p q) X D (k-1) := by
      intro u v hu
      exact ⟨hu.1,hu.2.1,hu.2.2.trans (by omega)⟩
    have p1 : Step (edge p q) X D (k-1) f (lengths (sectionOf p q f)) :=
      unchanged hf (section_good hf).2 (section_eq hf).symm
    have p2 : Step (edge p q) X D (k-1) (lengths (sectionOf p q g)) g :=
      unchanged (section_good hg).2 hg (section_eq hg)
    exact ((ReflTransGen.single p1).trans (ReflTransGen.mono sub _ _ proj)).tail p2
  · apply ReflTransGen.single
    refine ⟨ha,hb,?_⟩
    exact (card_le_card (filter_subset _ X)).trans (hc.le.trans hB)

theorem tree5 : HardTree 2 6 20 5 :=
  frame5.hard (by decide) bad5

theorem tree8 {g : ℕ} (hg : 3 ≤ g) : HardTree (2*g) (3*g) (9*g) 8 := by
  apply (frame8 hg).hard
  · rw [card_image_of_injective _ (stretch_injective hg)]
    decide
  · have hw := stretch_bad (s:=2) (t:=3) hg bad8
    rwa [Nat.mul_comm g 2,Nat.mul_comm g 3] at hw

theorem tree9 {g : ℕ} (hg : 3 ≤ g) : HardTree g (3*g) (10*g) 9 := by
  apply (frame9 hg).hard
  · rw [card_image_of_injective _ (stretch_injective hg)]
    decide
  · have hw := stretch_bad (s:=1) (t:=3) hg bad9
    rwa [Nat.mul_one,Nat.mul_comm g 3] at hw

#print axioms Frame.reachable
#print axioms Frame.hard
#print axioms tree5
#print axioms tree8
#print axioms tree9

end Folded
