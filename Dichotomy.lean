module

public import Normalized
public import WideMatch

/-!
# The threshold for a uniform bound on moves

Fix the parent labels 0, p, q. Each movable label x exceeds q, so an edge
difference d determines its parent x - d uniquely. We quantify over all
finite sets of movable labels X and all finite sets of required differences D.
The budget bounds the number of changed assignments per move. There is no
bound on the number of moves.
-/

@[expose] public section

namespace Dichotomy

open Finset WideTriple MatchingBound
open Normalized (edge)

variable {p q n : ℕ}

/-- Every pair of legal assignments, in every finite instance with all movable
labels above the parents, admits a path with at most B changed leaves per move. -/
def Uniform (p q B : ℕ) : Prop :=
  ∀ (X D : Finset ℕ), (∀ x ∈ X, q < x) → ∀ f g,
    Legal (edge p q) X D f → Legal (edge p q) X D g →
    Relation.ReflTransGen (MatchingBound.Step (edge p q) X D B) f g

/-- Realize a parent assignment indexed by cycle position as a matching
indexed by leaf label. Values outside the leaf set are immaterial. -/
private lemma realize (hw : Wide p q) (hn : 2 ≤ n) {a : ℕ → ℕ} (ha : Good p q n a) :
    ∃ f, Legal (edge p q) (absLeafSet p q n) (absGapSet p q n) f ∧
      ∀ i < size n, absLeaf p q n i - f (absLeaf p q n i) = a i := by
  classical
  have aux (x : ℕ) : ∃ d : ℕ, ∀ i < size n, absLeaf p q n i = x → d = x - a i := by
    by_cases hx : x ∈ absLeafSet p q n
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      refine ⟨absLeaf p q n j - a j, fun i hi he => ?_⟩
      rw [absLeaf_injOn hw hn (mem_range.mpr hi) hj he]
    · exact ⟨0, fun i hi he => (hx (mem_image.mpr ⟨i,mem_range.mpr hi,he⟩)).elim⟩
  let f (x : ℕ) := Classical.choose (aux x)
  have hf (i : ℕ) (hi : i < size n) :
      f (absLeaf p q n i) = absLeaf p q n i - a i :=
    Classical.choose_spec (aux _) i hi rfl
  have im : (absLeafSet p q n).image f = absGapSet p q n := by
    rw [absLeafSet,image_image,← ha.2]
    exact image_congr (fun i hi => hf i (mem_range.mp hi))
  have hsize (i : ℕ) (hi : i < size n) : a i ≤ absLeaf p q n i := by
    have h := ha.1 i hi
    have hq := hw.hpq
    have hx := (absLeaf_bounds hw hn hi).1
    unfold Allowed at h
    omega
  refine ⟨f, ⟨?_,?_,im⟩, ?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    have hl := hsize i hi'
    have hu := ha.1 i hi'
    unfold Allowed at hu
    rw [hf i hi']
    unfold edge
    omega
  · apply card_image_iff.mp
    rw [im, absLeafSet, absGapSet, card_image_iff.mpr (absLeaf_injOn hw hn),
      card_image_iff.mpr (absGap_injOn hw hn)]
  · intro i hi
    rw [hf i hi]
    have := hsize i hi
    omega

private lemma recover {f : ℕ → ℕ}
    (hf : Legal (edge p q) (absLeafSet p q n) (absGapSet p q n) f) :
    Good p q n (fun i => absLeaf p q n i - f (absLeaf p q n i)) := by
  have adj (i : ℕ) (hi : i < size n) :
      edge p q (absLeaf p q n i) (f (absLeaf p q n i)) :=
    hf.adj _ (mem_image_of_mem _ (mem_range.mpr hi))
  constructor
  · intro i hi
    have := adj i hi
    unfold edge at this
    change Allowed p q (absLeaf p q n i - f (absLeaf p q n i))
    unfold Allowed
    omega
  · rw [← hf.onto, absLeafSet, image_image]
    apply image_congr
    intro i hi
    have := adj i (mem_range.mp hi)
    unfold edge at this
    dsimp
    omega

/-- Each of the wide cycles forces an entire cycle's worth of moves in one step. -/
theorem lower (hw : Wide p q) (hn : 2 ≤ n) {B : ℕ} (hu : Uniform p q B) :
    size n ≤ B := by
  obtain ⟨f,hf,hf'⟩ := realize hw hn (first_good hw hn)
  obtain ⟨g,hg,hg'⟩ := realize hw hn (second_good hw hn)
  have hx : ∀ x ∈ absLeafSet p q n, q < x := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact Nat.lt_trans (Nat.lt_succ_self q) (absLeaf_bounds hw hn (mem_range.mp hi)).1
  have path := hu _ _ hx f g hf hg
  by_contra hs
  have stay {k : ℕ → ℕ}
      (walk : Relation.ReflTransGen
        (MatchingBound.Step (edge p q) (absLeafSet p q n) (absGapSet p q n) B) f k) :
      ∀ i < size n, absLeaf p q n i - k (absLeaf p q n i) = first p q n i := by
    induction walk with
    | refl => exact hf'
    | @tail u v _ step ih =>
      apply ((good_iff hw hn _).mp (recover step.2.1)).resolve_right
      intro hsnd
      have hall : ∀ x ∈ absLeafSet p q n, u x ≠ v x := by
        intro x h e
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        have hi' := mem_range.mp hi
        have he := ih i hi'
        rw [e] at he
        exact first_ne_second hw hn hi' (he.symm.trans (hsnd i hi'))
      have he := step.2.2
      rw [diff, filter_true_of_mem hall, absLeafSet, card_image_iff.mpr (absLeaf_injOn hw hn),
        card_range] at he
      exact hs he
  have h0 : 0 < size n := by unfold size; omega
  exact first_ne_second hw hn h0 ((stay path 0 h0).symm.trans (hg' 0 h0))

/-- The uniform-budget dichotomy for three fixed one-sided offsets. -/
theorem uniform_iff (hp : 0 < p) (hpq : p < q) :
    (∃ B, Uniform p q B) ↔ q / p.gcd q ≤ 3 := by
  constructor
  · rintro ⟨B,hu⟩
    by_contra hs
    have hw := (wide_iff_span hp hpq).mpr (by omega)
    have h := lower hw (show 2 ≤ B + 2 by omega) hu
    unfold size at h
    omega
  · intro hs
    have h1 := Nat.div_gcd_pos_of_pos_left q hp
    have h2 : p / p.gcd q < q / p.gcd q := by
      rw [← Nat.mul_lt_mul_left (Nat.gcd_pos_of_pos_left q hp),
        Nat.mul_div_cancel' (Nat.gcd_dvd_left p q), Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)]
      exact hpq
    rcases (show q / p.gcd q = 2 ∨ q / p.gcd q = 3 by omega) with h | h
    · exact ⟨2, fun _ _ _ _ _ hf hg => Normalized.normalized_reachable_two hp hpq h hf hg⟩
    · exact ⟨4, fun _ _ _ _ _ hf hg => Normalized.normalized_reachable_three hp hpq h hf hg⟩

#print axioms lower
#print axioms uniform_iff

end Dichotomy
