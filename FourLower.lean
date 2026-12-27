module

public import MenuRing
public import Progression

/-!
# Explicit lower bounds for finite menus

Each pair of lists is written in cyclic order, starting at column zero.
Finite verification checks all incidences, including the absent chords.
The arithmetic progression uses a square on two consecutive multiples.
-/

@[expose] public section

namespace Menu

open Finset

private theorem list_bound {n B : ℕ} {A : Finset ℕ} (hn : 2 ≤ n)
    (X D : ℕ → ℕ)
    (hx : ∀ i j : Fin n, X i = X j → i = j)
    (hd : ∀ i j : Fin n, D i = D j → i = j)
    (he : ∀ i j : Fin n, (D j ≤ X i ∧ X i - D j ∈ A) ↔
      j.val = i.val ∨ j.val = (i.val+1)%n)
    (hb : Limited A B) : n ≤ B := by
  refine ring_bound hn (X := X) (D := D) ?_ ?_ ?_ hb
  · intro i hi j hj e
    exact congrArg Fin.val (hx ⟨i,mem_range.mp hi⟩ ⟨j,mem_range.mp hj⟩ e)
  · intro i hi j hj e
    exact congrArg Fin.val (hd ⟨i,mem_range.mp hi⟩ ⟨j,mem_range.mp hj⟩ e)
  · intro i hi j hj
    refine Iff.trans ?_ (he ⟨i,hi⟩ ⟨j,hj⟩)
    change offset A (X i) (D j) ↔ D j ≤ X i ∧ X i - D j ∈ A
    constructor
    · rintro ⟨a,ha,h⟩
      exact ⟨by omega, by rwa [show X i - D j = a by omega]⟩
    · rintro ⟨h,ha⟩
      exact ⟨_,ha,by omega⟩

private def entry (xs : List ℕ) (i : ℕ) := xs[i]?.getD 0

/-- The four rows form an induced 8-cycle. -/
theorem four_le {B : ℕ} (hb : Limited {0,1,2,4} B) : 4 ≤ B := by
  exact list_bound (by decide) (entry [1,5,6,4]) (entry [0,1,5,2])
    (by decide) (by decide) (by decide) hb

/-- The seven rows form an induced 14-cycle. -/
theorem seven_le {B : ℕ} (hb : Limited {0,1,3,5} B) : 7 ≤ B := by
  exact list_bound (by decide) (entry [1,6,10,11,9,7,3]) (entry [0,1,5,10,8,4,2])
    (by decide) (by decide) (by decide) hb

/-- Two rows above the largest parent and two consecutive columns give
a square as soon as the menu contains the first three multiples of g. -/
theorem ap_le {g n B : ℕ} (hg : 0 < g) (hn : 2 ≤ n) (hb : Limited (ap g n) B) :
    2 ≤ B := by
  refine ring_bound (X := fun i => (n+1+i)*g) (D := fun i => (n+i)*g)
    (by decide) ?_ ?_ ?_ hb
  · intro i _ j _ e
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hg e)
  · intro i _ j _ e
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hg e)
  · intro i hi j hj
    constructor
    · intro _
      omega
    · intro _
      refine ⟨(1+i-j)*g, mem_image.mpr ⟨1+i-j,mem_range.mpr (by omega),rfl⟩,?_⟩
      rw [← Nat.add_mul, show n + j + (1 + i - j) = n + 1 + i by omega]

#print axioms four_le
#print axioms seven_le
#print axioms ap_le

end Menu
