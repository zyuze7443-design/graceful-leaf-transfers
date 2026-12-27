module

public import MenuStretch
public import MixedLower

/-! # Mixed-label tree lower bounds at every spacing g ≥ 3 -/

@[expose] public section

namespace Menu

open Finset

variable {g B : ℕ}

private theorem reduce_three {A : Finset ℕ} (hg : 3 ≤ g)
    (h : TreeUniform (A.image (g * ·)) (Row (A.image (g * ·))) B) :
    MixedBound (A.image (3 * ·)) B :=
  stretch_bound hg (bound_of_uniform ((tree_iff (fun _ h => h)).mp h))

theorem mixed_ten (hg : 3 ≤ g)
    (h : TreeUniform {0,g,2*g,4*g} (Row {0,g,2*g,4*g}) B) : 10 ≤ B := by
  have hu := reduce_three (A:={0,1,2,4}) hg (B:=B) (by simpa [Nat.mul_comm] using h)
  rw [show ({0,1,2,4} : Finset ℕ).image (3 * ·) = {0,3,6,12} by decide] at hu
  exact mixed_0124_at_3 hu

theorem mixed_eight (hg : 3 ≤ g)
    (h : TreeUniform {0,2*g,3*g,4*g} (Row {0,2*g,3*g,4*g}) B) : 8 ≤ B := by
  have hu := reduce_three (A:={0,2,3,4}) hg (B:=B) (by simpa [Nat.mul_comm] using h)
  rw [show ({0,2,3,4} : Finset ℕ).image (3 * ·) = {0,6,9,12} by decide] at hu
  exact mixed_0234_at_3 hu

theorem mixed_sixteen (hg : 3 ≤ g)
    (h : TreeUniform {0,g,3*g,5*g} (Row {0,g,3*g,5*g}) B) : 16 ≤ B := by
  have hu := reduce_three (A:={0,1,3,5}) hg (B:=B) (by simpa [Nat.mul_comm] using h)
  rw [show ({0,1,3,5} : Finset ℕ).image (3 * ·) = {0,3,9,15} by decide] at hu
  exact mixed_0135_at_3 hu

theorem mixed_sixteen_reflected (hg : 3 ≤ g)
    (h : TreeUniform {0,2*g,4*g,5*g} (Row {0,2*g,4*g,5*g}) B) : 16 ≤ B := by
  have hu := reduce_three (A:={0,2,4,5}) hg (B:=B) (by simpa [Nat.mul_comm] using h)
  rw [show ({0,2,4,5} : Finset ℕ).image (3 * ·) = {0,6,12,15} by decide] at hu
  exact mixed_0245_at_3 hu

#print axioms mixed_ten
#print axioms mixed_eight
#print axioms mixed_sixteen
#print axioms mixed_sixteen_reflected

end Menu
