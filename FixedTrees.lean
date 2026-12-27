module

public import StarCore
public import FixedAnchors
public import WideMatch

/-!
# Large moves on actual gracefully labeled trees

The leaf indices are 0,...,k-1. Indices outside this range carry no data.
All tree predicates use SimpleGraph, its unordered edges, and Fin.val.
-/

@[expose] public section

namespace FixedTrees

open StarCore

/-- Keep the core fixed and admit exactly the three candidate parents. -/
def Legal (p q b k : ℕ) (x f : ℕ → ℕ) : Prop :=
  (∀ i < k, WideTriple.Allowed p q (f i)) ∧ Graceful (tree (q+1) b k x f)

/-- Two distinct legal configurations, with no intermediate third choice
on the k movable labels. The anchor labels and the leaf count are parameters. -/
def Obstruction (p q k : ℕ) : Prop :=
  ∃ (b : ℕ) (x f g : ℕ → ℕ), Layout (q+1) b k x ∧
    (∀ i < k, f i ≠ g i) ∧
    ∀ h, Legal p q b k x h ↔ (∀ i < k, h i = f i) ∨ (∀ i < k, h i = g i)

section Wide

open WideTriple

variable {p q n : ℕ}

theorem wide_layout (hw : Wide p q) (hn : 2 ≤ n) :
    Layout (q+1) (q+1+top p q n) (size n) (absLeaf p q n) :=
  ⟨Nat.succ_pos q, fun _ hi => absLeaf_bounds hw hn hi, absLeaf_injOn hw hn, absTop_mem hw hn⟩

theorem wide_good (hw : Wide p q) (hn : 2 ≤ n) (f : ℕ → ℕ) :
    Legal p q (q+1+top p q n) (size n) (absLeaf p q n) f ↔ Good p q n f := by
  unfold Legal Good
  apply and_congr_right
  intro ha
  have hl : ∀ i < size n, f i < q+1 := by
    intro i hi
    have := ha i hi
    have := hw.hpq
    unfold Allowed at *
    omega
  rw [(wide_layout hw hn).graceful_iff hl, absGapSet_eq hw hn]
  rfl

theorem wide_obstruction (hw : Wide p q) (hn : 2 ≤ n) :
    Obstruction p q (2*n+3) :=
  ⟨q+1+top p q n, absLeaf p q n, first p q n, second p q n, wide_layout hw hn,
    fun _ hi => first_ne_second hw hn hi,
    fun f => (wide_good hw hn f).trans (good_iff hw hn f)⟩

/-- No uniform move bound for any fixed triple of normalized span at least four. -/
theorem unbounded (hp : 0 < p) (hpq : p < q) (hs : 4 ≤ q / Nat.gcd p q) (budget : ℕ) :
    ∃ k > budget, Obstruction p q k :=
  ⟨2*(budget+2)+3, by omega, wide_obstruction ((wide_iff_span hp hpq).mpr hs) (by omega)⟩

/-- One move. The predicate on each end requires a graceful tree at that end. -/
def Move (p q n budget : ℕ) (f g : ℕ → ℕ) : Prop :=
  Legal p q (q+1+top p q n) (size n) (absLeaf p q n) f ∧
  Legal p q (q+1+top p q n) (size n) (absLeaf p q n) g ∧
  ((Finset.range (size n)).filter (fun i => f i ≠ g i)).card ≤ budget

theorem path_iff (hw : Wide p q) (hn : 2 ≤ n) (budget : ℕ) :
    Relation.ReflTransGen (Move p q n budget) (first p q n) (second p q n) ↔
      2*n+3 ≤ budget := by
  have eq : Move p q n budget = Step p q n budget := by
    funext f g
    apply propext
    unfold Move Step
    rw [wide_good hw hn f, wide_good hw hn g]
  rw [eq]
  exact reachable_iff hw hn budget

end Wide

section Even

open FixedAnchors

theorem even_layout {t : ℕ} (ht : 2 ≤ t) :
    Layout 5 (5+4*t) (size t) (leaf t) :=
  ⟨by decide, fun _ hi => leaf_bounds ht hi, leaf_injOn ht, top_mem ht⟩

theorem even_good {t : ℕ} (ht : 2 ≤ t) (f : ℕ → ℕ) :
    Legal 1 4 (5+4*t) (size t) (leaf t) f ↔ Good t f := by
  unfold Legal Good
  change ((∀ i < size t, Allowed (f i)) ∧ _) ↔ _
  apply and_congr_right
  intro ha
  have hl : ∀ i < size t, f i < 5 := by
    intro i hi
    have := ha i hi
    unfold Allowed at this
    omega
  rw [(even_layout ht).graceful_iff hl, gapSet_eq ht]
  rfl

theorem even_obstruction {t : ℕ} (ht : 2 ≤ t) : Obstruction 1 4 (2*t+2) :=
  ⟨5+4*t, leaf t, first t, second t, even_layout ht, fun _ hi => first_ne_second ht hi,
    fun f => (even_good ht f).trans (good_iff ht f)⟩

end Even

/-- The same parent labels work at every size from six onwards. -/
theorem every_size {k : ℕ} (hk : 6 ≤ k) : Obstruction 1 4 k := by
  let t := (k-2)/2
  have ht : 2 ≤ t := by omega
  rcases (show k = 2*t+2 ∨ k = 2*t+3 by omega) with h | h
  · rw [h]
    exact even_obstruction ht
  · rw [h]
    exact wide_obstruction ⟨by decide, by decide, by decide, by decide⟩ ht

#print axioms wide_good
#print axioms unbounded
#print axioms path_iff
#print axioms every_size

end FixedTrees
