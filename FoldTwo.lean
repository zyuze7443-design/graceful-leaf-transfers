module

public import Folded

/-!
# Equally spaced parents with movable labels on either side

Take a largest leaf label x in an induced cycle. If d and e are its
neighbors, each must have another neighbor smaller than x. At least one
of these smaller labels also sees the other length, closing a square.
The proof works without restricting all labels to be greater than 2g.
-/

@[expose] public section

namespace Folded

open Finset MatchingBound

private lemma dist_cases (x a d : ℕ) :
    dist x a = d ↔ x = d + a ∨ x + d = a := by
  unfold dist
  omega

/-- At a fixed row x the neighborhoods on strictly smaller rows are nested.
Every smaller row seeing the larger of two lengths also sees the smaller. -/
theorem nested_two {g x y d e : ℕ} (hy : y < x) (he : e ≤ d)
    (hxd : edge g (2*g) x d) (hxe : edge g (2*g) x e)
    (hyd : edge g (2*g) y d) : edge g (2*g) y e := by
  simp only [edge, dist_cases] at hxd hxe hyd ⊢
  omega

/-- A four-edge path with the largest row in the middle has a cross edge. -/
theorem cross_two {g x y z d e : ℕ} (hy : y < x) (hz : z < x)
    (hxd : edge g (2*g) x d) (hxe : edge g (2*g) x e)
    (hyd : edge g (2*g) y d) (hze : edge g (2*g) z e) :
    edge g (2*g) y e ∨ edge g (2*g) z d := by
  rcases le_total d e with h | h
  · exact Or.inr (nested_two hz h hxe hxd hze)
  · exact Or.inl (nested_two hy h hxd hxe hyd)

private lemma other {P : ℕ → Prop} (h : ExactlyTwo P) (x : ℕ) :
    ∃ y, P y ∧ y ≠ x := by
  obtain ⟨a,b,hab,he⟩ := h
  by_cases hax : a = x
  · exact ⟨b,(he b).mpr (.inr rfl),hax ▸ hab.symm⟩
  · exact ⟨a,(he a).mpr (.inl rfl),hax⟩

private lemma pair_degree {P : ℕ → Prop} {a b : ℕ}
    (hab : a ≠ b) (ha : P a) (hb : P b) :
    ExactlyTwo (fun y => y ∈ ({a,b} : Finset ℕ) ∧ P y) := by
  refine ⟨a,b,hab,fun y => ?_⟩
  simp only [mem_insert,mem_singleton]
  exact ⟨And.left,fun h => ⟨h,h.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)⟩⟩

/-- A square inside a minimal induced 2-regular subgraph exhausts it. -/
private lemma square {R : ℕ → ℕ → Prop} {X D : Finset ℕ} {x y d e : ℕ}
    (hc : Cycle R X D) (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
    (hd : d ∈ D) (he : e ∈ D) (hde : d ≠ e)
    (hxd : R x d) (hxe : R x e) (hyd : R y d) (hye : R y e) :
    X.card = 2 := by
  have reg : Regular R {x,y} {d,e} := by
    constructor
    · intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact pair_degree hde hxd hxe
      · exact pair_degree hde hyd hye
    · intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact pair_degree hxy hxd hyd
      · exact pair_degree hxy hxe hye
  have hh := hc.2.2 _ (by simp [insert_subset_iff,hx,hy]) _
    (by simp [insert_subset_iff,hd,he]) (by simp) reg
  rw [← hh.1]
  simp [hxy]

/-- Every chordless cycle for the folded incidence graph is a square.
No positivity or exclusion conditions on the row set are needed. -/
theorem square_two {g : ℕ} {X D : Finset ℕ} (hc : Cycle (edge g (2*g)) X D) :
    X.card = 2 := by
  obtain ⟨t,ht⟩ := hc.1
  obtain ⟨u,⟨hu,_⟩,_⟩ := other (hc.2.1.2 _ ht) 0
  obtain ⟨x,hx,hm⟩ := X.exists_max_image id ⟨u,hu⟩
  obtain ⟨d,e,hde,h⟩ := hc.2.1.1 x hx
  obtain ⟨hd,hxd⟩ := (h d).mpr (.inl rfl)
  obtain ⟨he,hxe⟩ := (h e).mpr (.inr rfl)
  obtain ⟨y,⟨hy,hyd⟩,hyx⟩ := other (hc.2.1.2 _ hd) x
  obtain ⟨z,⟨hz,hze⟩,hzx⟩ := other (hc.2.1.2 _ he) x
  have hyl : y < x := Nat.lt_of_le_of_ne (hm y hy) hyx
  have hzl : z < x := Nat.lt_of_le_of_ne (hm z hz) hzx
  rcases cross_two hyl hzl hxd hxe hyd hze with hye | hzd
  · exact square hc hx hy hyx.symm hd he hde hxd hxe hyd hye
  · exact square hc hx hz hzx.symm hd he hde hxd hxe hzd hze

theorem bound_two {g : ℕ} {X D : Finset ℕ} (_hg : 0 < g)
    (_hx : ∀ x ∈ X, Row g (2*g) x) (hc : Cycle (edge g (2*g)) X D) :
    X.card ≤ 2 := (square_two hc).le

theorem uniform_two (g : ℕ) : Uniform g (2*g) 2 :=
  fun _ _ _ _ _ hf hk => reachable (fun _ _ _ _ hc => (square_two hc).le) hf hk

#print axioms cross_two
#print axioms square_two
#print axioms bound_two
#print axioms uniform_two

end Folded
