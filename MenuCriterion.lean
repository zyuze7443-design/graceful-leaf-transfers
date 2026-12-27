module

public import MenuCore
public import MenuTrees
public import MenuPaths
public import MenuMixed
public import MenuDeepTrees
public import CycleLower
public import FourLower

/-!
# A cycle criterion for every finite parent set

Fix a positive budget B. If an induced cycle uses more than B rows, two
alternating assignments on that cycle cannot be connected. Conversely a
uniform bound on induced cycles gives connectivity by splitting on chords.

Every finite obstruction is realized on a tree of height at most three.
For high leaf labels translation also gives realizations of height at most two.
-/

@[expose] public section

namespace Menu

open Finset MatchingBound Relation
open Folded (lengths dist combine)

variable {A X D : Finset ℕ} {P : ℕ → Prop} {B m : ℕ} {a b c : ℕ → ℕ}

lemma High.row {x : ℕ} (h : High A x) : Row A x :=
  ⟨h.1, fun hx => (lt_irrefl x) (h.2 x hx)⟩

private lemma change_relation {R S : ℕ → ℕ → Prop}
    (hc : Cycle R X D) (he : ∀ x ∈ X, ∀ d ∈ D, R x d ↔ S x d) : Cycle S X D := by
  simpa using (Normalized.map_cycle (S := S) hc (f := id) (g := id)
    (Function.injective_id.injOn) (Function.injective_id.injOn) he)

lemma high_edge {x d : ℕ} (h : High A x) : edge A x d ↔ offset A x d := by
  unfold edge offset
  apply exists_congr
  intro u
  apply and_congr_right
  intro hu
  have := h.2 u hu
  unfold dist
  omega

theorem high_bound_iff : Bound (edge A) (High A) B ↔ Limited A B := by
  constructor
  · intro h X D _ hc
    let n := A.sup id + 1
    have ha (u : ℕ) (hu : u ∈ A) : u < n :=
      Nat.lt_succ_of_le (le_sup (f:=id) hu)
    have hn : 0 < n := Nat.succ_pos _
    have high (x : ℕ) : High A (n+x) :=
      ⟨by omega, fun u hu => by have := ha u hu; omega⟩
    have inj : Function.Injective (n + ·) := fun _ _ e => Nat.add_left_cancel e
    have hm : Cycle (edge A) (shift n X) (shift n D) := by
      refine Normalized.map_cycle hc inj.injOn inj.injOn ?_
      intro x _ d _
      rw [high_edge (high x)]
      simp [offset, Nat.add_assoc]
    have hb := h _ _ (by simp only [shift,forall_mem_image]; exact fun x _ => high x) hm
    rwa [shift,card_image_of_injective _ inj] at hb
  · intro h X D hx hc
    exact h _ _ (fun _ _ => trivial)
      (change_relation hc (fun x h _ _ => high_edge (hx x h)))

private lemma same_on_rows {f g : ℕ → ℕ} (hf : Legal (edge A) X D f)
    (hg : Legal (edge A) X D g) (he : Set.EqOn f g ↑X) :
    Step (edge A) X D B f g := by
  have hz : diff X f g = ∅ := by
    ext x
    simp only [diff, mem_filter, notMem_empty, iff_false]
    exact fun hm => hm.2 (he hm.1)
  exact ⟨hf,hg,by simp [hz]⟩

/-- Without assuming a positive budget, an oversized cycle already prevents connectivity. -/
theorem bound_of_uniform (hu : Uniform A P B) : Bound (edge A) P B := by
  intro X D hx hc
  by_contra! lt
  obtain ⟨f,g,hf,hg,hno⟩ := cycle_bad hc lt
  have sf := section_good hf
  have sg := section_good hg
  have path := project_path (hu X D hx _ _ sf sg)
  exact hno ((path.head (same_on_rows hf sf.2 (section_eq hf).symm)).tail
    (same_on_rows sg.2 hg (section_eq hg)))

/-- The exact induced-cycle criterion, including ambiguous parent choices. -/
theorem uniform_iff (hb : 1 ≤ B) :
    Uniform A P B ↔ Bound (edge A) P B := by
  refine ⟨bound_of_uniform,fun h X D hx a b ha hb' => ?_⟩
  apply (parent_path_iff hb ha hb').mpr
  exact reachable (fun Y hy E _ => h Y E (fun x h => hx x (hy h))) ha.2 hb'.2

theorem high_iff (hb : 1 ≤ B) : Uniform A (High A) B ↔ Limited A B :=
  (uniform_iff hb).trans high_bound_iff

theorem ap_limited {g n : ℕ} (hg : 0 < g) : Limited (ap g n) 2 :=
  high_bound_iff.mp (fun X D hx => ap_bound hg X D (fun x h => (hx x h).row))

/-- Arithmetic progressions of at least three parents have optimum two,
even when leaves lie between candidate parents. -/
theorem ap_exact {g n : ℕ} (hg : 0 < g) (hn : 2 ≤ n) :
    Uniform (ap g n) (Row (ap g n)) B ↔ 2 ≤ B := by
  constructor
  · intro h
    exact ap_le hg hn (high_bound_iff.mp
      (fun X D hx => bound_of_uniform h X D (fun x h => (hx x h).row)))
  · intro hb
    exact (uniform_iff (by omega)).mpr (fun _ _ hx hc => (ap_bound hg _ _ hx hc).trans hb)

def State (A : Finset ℕ) (m : ℕ) (X : Finset ℕ) (c a : ℕ → ℕ) : Prop :=
  (∀ x ∈ X, a x ∈ A) ∧ StarCore.Graceful (StarCore.graph m (combine X c a))

def TreeMove (A : Finset ℕ) (m : ℕ) (X : Finset ℕ) (c : ℕ → ℕ)
    (B : ℕ) (a b : ℕ → ℕ) : Prop :=
  State A m X c a ∧ State A m X c b ∧ (diff X a b).card ≤ B

/-- Uniform reachability on the explicit class of cores of depth at most two. -/
def TreeUniform (A : Finset ℕ) (P : ℕ → Prop) (B : ℕ) : Prop :=
  ∀ m X D c, DeepFrame A m X D c → (∀ x ∈ X, P x) →
    ∀ a b, State A m X c a → State A m X c b →
      ReflTransGen (TreeMove A m X c B) a b

lemma DeepFrame.state (h : DeepFrame A m X D c) :
    State A m X c a ↔ LegalParent A X D a :=
  ⟨fun hs => (h.graceful_iff hs.1).mp hs.2,fun ha => ⟨ha.1,(h.graceful_iff ha.1).mpr ha⟩⟩

lemma DeepFrame.steps (h : DeepFrame A m X D c) :
    TreeMove A m X c B = Move A X D B := by
  funext f g
  apply propext
  unfold TreeMove Move
  rw [h.state,h.state]

private lemma positive (hx : ∀ x ∈ X, Row A x) (ha : LegalParent A X D a) :
    ∀ d ∈ D, 0 < d := by
  intro d hd
  rw [← ha.2.onto] at hd
  obtain ⟨x,h,rfl⟩ := mem_image.mp hd
  have hne : x ≠ a x := fun e => (hx x h).2 (e.symm ▸ ha.1 x h)
  unfold lengths dist
  omega

/-- Every legal finite instance occurs as a family of actual trees. -/
theorem tree_iff (hp : ∀ x, P x → Row A x) :
    TreeUniform A P B ↔ Uniform A P B := by
  constructor
  · intro h X D hx a b ha hb
    have hX (x : ℕ) (h : x ∈ X) := hp x (hx x h)
    have hcard : X.card = D.card := by rw [← ha.2.onto,card_image_iff.mpr ha.2.inj]
    obtain ⟨m,c,fr⟩ := realize_mixed hX (positive hX ha) hcard
    have path := h m X D c fr hx a b (fr.state.mpr ha) (fr.state.mpr hb)
    rwa [fr.steps] at path
  · intro h m X D c fr hx a b ha hb
    rw [fr.steps]
    exact h X D hx a b (fr.state.mp ha) (fr.state.mp hb)

theorem mixed_tree_iff (hb : 1 ≤ B) :
    TreeUniform A (Row A) B ↔ Bound (edge A) (Row A) B :=
  (tree_iff (fun _ h => h)).trans (uniform_iff hb)

theorem high_tree_iff (hb : 1 ≤ B) :
    TreeUniform A (High A) B ↔ Limited A B :=
  (tree_iff (fun _ h => h.row)).trans (high_iff hb)

#print axioms uniform_iff
#print axioms high_iff
#print axioms ap_exact
#print axioms tree_iff
#print axioms mixed_tree_iff
#print axioms high_tree_iff

end Menu
