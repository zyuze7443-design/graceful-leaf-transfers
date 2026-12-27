module

public import MenuCriterion

/-!
# Absolute-difference obstructions for the four exceptional non-equidistant menus

Each list gives a finite induced cycle. In particular the sixteen-row examples
prevent a uniform bound of fifteen even on the height-three tree family.
These are lower bounds. The additional state search is independent of Lean.
-/

@[expose] public section

namespace Menu

open Finset

def MixedBound (A : Finset ℕ) (B : ℕ) := Bound (edge A) (Row A) B

private def entry (xs : List ℕ) (i : ℕ) := xs[i]?.getD 0

private theorem certificate {n B : ℕ} {A : Finset ℕ} (hn : 2 ≤ n)
    (X D : ℕ → ℕ)
    (hr : ∀ i : Fin n, 0 < X i ∧ X i ∉ A)
    (hx : ∀ i j : Fin n, X i = X j → i = j)
    (hd : ∀ i j : Fin n, D i = D j → i = j)
    (he : ∀ i j : Fin n, (∃ a ∈ A, Folded.dist (X i) a = D j) ↔
      j.val = i.val ∨ j.val = (i.val+1)%n)
    (hb : MixedBound A B) : n ≤ B := by
  have ix : Set.InjOn X ↑(range n) := fun i hi j hj h =>
    congrArg Fin.val (hx ⟨i,mem_range.mp hi⟩ ⟨j,mem_range.mp hj⟩ h)
  have id' : Set.InjOn D ↑(range n) := fun i hi j hj h =>
    congrArg Fin.val (hd ⟨i,mem_range.mp hi⟩ ⟨j,mem_range.mp hj⟩ h)
  have hc := ring_cycle (R:=edge A) hn ix id' (fun i hi j hj => he ⟨i,hi⟩ ⟨j,hj⟩)
  have hR (x : ℕ) (h : x ∈ (range n).image X) : Row A x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hr ⟨i,mem_range.mp hi⟩
  have h := hb _ _ hR hc
  rwa [card_image_iff.mpr ix,card_range] at h

theorem mixed_0124_at_1 {B : ℕ} (hb : MixedBound {0,1,2,4} B) : 4 ≤ B := by
  exact certificate (by decide)
    (entry [3, 6, 8, 7])
    (entry [3, 2, 4, 7])
    (by decide) (by decide) (by decide) (by decide +kernel) hb

theorem mixed_0234_at_1 {B : ℕ} (hb : MixedBound {0,2,3,4} B) : 4 ≤ B := by
  exact certificate (by decide)
    (entry [5, 6, 10, 7])
    (entry [5, 2, 6, 7])
    (by decide) (by decide) (by decide) (by decide +kernel) hb

theorem mixed_0135_at_1 {B : ℕ} (hb : MixedBound {0,1,3,5} B) : 7 ≤ B := by
  exact certificate (by decide)
    (entry [4, 6, 10, 12, 14, 13, 9])
    (entry [4, 1, 5, 7, 11, 13, 8])
    (by decide) (by decide) (by decide) (by decide +kernel) hb

theorem mixed_0245_at_1 {B : ℕ} (hb : MixedBound {0,2,4,5} B) : 8 ≤ B := by
  exact certificate (by decide)
    (entry [1, 3, 7, 11, 16, 14, 10, 8])
    (entry [4, 1, 2, 7, 11, 12, 10, 8])
    (by decide) (by decide) (by decide) (by decide +kernel) hb

theorem mixed_0124_at_2 {B : ℕ} (hb : MixedBound {0,2,4,8} B) : 5 ≤ B := by
  exact certificate (by decide)
    (entry [1, 3, 13, 17, 15])
    (entry [7, 1, 5, 9, 15])
    (by decide) (by decide) (by decide) (by decide +kernel) hb

theorem mixed_0234_at_2 {B : ℕ} (hb : MixedBound {0,4,6,8} B) : 4 ≤ B := by
  exact certificate (by decide)
    (entry [1, 9, 17, 11])
    (entry [7, 1, 9, 11])
    (by decide) (by decide) (by decide) (by decide +kernel) hb

theorem mixed_0135_at_2 {B : ℕ} (hb : MixedBound {0,2,6,10} B) : 8 ≤ B := by
  exact certificate (by decide)
    (entry [1, 3, 13, 21, 25, 29, 27, 19])
    (entry [9, 1, 3, 11, 15, 23, 27, 17])
    (by decide) (by decide) (by decide) (by decide +kernel) hb

theorem mixed_0245_at_2 {B : ℕ} (hb : MixedBound {0,4,8,10} B) : 8 ≤ B := by
  exact certificate (by decide)
    (entry [1, 3, 15, 23, 33, 29, 21, 17])
    (entry [9, 1, 5, 15, 23, 25, 21, 17])
    (by decide) (by decide) (by decide) (by decide +kernel) hb

theorem mixed_0124_at_3 {B : ℕ} (hb : MixedBound {0,3,6,12} B) : 10 ≤ B := by
  exact certificate (by decide)
    (entry [1, 5, 19, 25, 22, 2, 4, 20, 26, 23])
    (entry [11, 5, 7, 13, 22, 10, 4, 8, 14, 23])
    (by decide) (by decide) (by decide) (by decide +kernel) hb

theorem mixed_0234_at_3 {B : ℕ} (hb : MixedBound {0,6,9,12} B) : 8 ≤ B := by
  exact certificate (by decide)
    (entry [1, 13, 25, 16, 2, 14, 26, 17])
    (entry [11, 1, 13, 16, 10, 2, 14, 17])
    (by decide) (by decide) (by decide) (by decide +kernel) hb

theorem mixed_0135_at_3 {B : ℕ} (hb : MixedBound {0,3,9,15} B) : 16 ≤ B := by
  exact certificate (by decide)
    (entry [1, 7, 2, 28, 40, 43, 37, 31, 19, 5, 4, 26, 38, 41, 35, 29])
    (entry [14, 8, 7, 13, 25, 40, 34, 22, 16, 10, 5, 11, 23, 38, 32, 20])
    (by decide) (by decide) (by decide) (by decide +kernel) hb

theorem mixed_0245_at_3 {B : ℕ} (hb : MixedBound {0,6,12,15} B) : 16 ≤ B := by
  exact certificate (by decide)
    (entry [1, 5, 22, 34, 49, 43, 31, 25, 2, 4, 23, 35, 50, 44, 32, 26])
    (entry [14, 1, 7, 22, 34, 37, 31, 25, 13, 2, 8, 23, 35, 38, 32, 26])
    (by decide) (by decide) (by decide) (by decide +kernel) hb

#print axioms mixed_0124_at_1
#print axioms mixed_0234_at_1
#print axioms mixed_0135_at_1
#print axioms mixed_0245_at_1
#print axioms mixed_0124_at_2
#print axioms mixed_0234_at_2
#print axioms mixed_0135_at_2
#print axioms mixed_0245_at_2
#print axioms mixed_0124_at_3
#print axioms mixed_0234_at_3
#print axioms mixed_0135_at_3
#print axioms mixed_0245_at_3

end Menu
