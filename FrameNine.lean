module

public import FrameDef
public import FoldLower

/-!
# A fixed tree core for the nine-leaf obstruction

The core starts as a star at 0 on the non-movable vertices. Redirecting
five edges to multiples of g removes the unwanted differences and supplies
the five lengths missing from the star. The same rule works for every g ≥ 3.
-/

@[expose] public section

namespace Folded

open Finset

/-- Parent map on the fixed vertices of the nine-leaf example. -/
def core9 (g x : ℕ) : ℕ :=
  if x = 2*g - 1 then 2*g
  else if x = 2*g + 1 then 7*g
  else if x = 3*g - 1 then 9*g
  else if x = 3*g + 1 then 10*g
  else if x = 4*g - 1 then 8*g
  else 0

private lemma mem_rows9 {g : ℕ} (hg : 3 ≤ g) (x : ℕ) :
    x ∈ ({17,1,2,16,19,13,4,14,20} : Finset ℕ).image (stretch g) ↔
    x = 6*g-1 ∨ x = 1 ∨ x = g-1 ∨ x = 5*g+1 ∨ x = 6*g+1 ∨
    x = 4*g+1 ∨ x = g+1 ∨ x = 5*g-1 ∨ x = 7*g-1 := by
  simp only [image_insert, image_singleton, mem_insert, mem_singleton]
  simp [stretch, digit]
  omega

private lemma mem_gaps9 {g : ℕ} (hg : 3 ≤ g) (x : ℕ) :
    x ∈ ({17,8,2,7,16,10,4,5,11} : Finset ℕ).image (stretch g) ↔
    x = 6*g-1 ∨ x = 3*g-1 ∨ x = g-1 ∨ x = 2*g+1 ∨ x = 5*g+1 ∨
    x = 3*g+1 ∨ x = g+1 ∨ x = 2*g-1 ∨ x = 4*g-1 := by
  simp only [image_insert, image_singleton, mem_insert, mem_singleton]
  simp [stretch, digit]
  omega

set_option maxHeartbeats 2000000 in
/-- The fixed edges supply all differences except the nine prescribed ones. -/
theorem frame9 {g : ℕ} (hg : 3 ≤ g) :
    Frame g (3*g) (10*g)
      (({17,1,2,16,19,13,4,14,20} : Finset ℕ).image (stretch g))
      (({17,8,2,7,16,10,4,5,11} : Finset ℕ).image (stretch g)) (core9 g) := by
  constructor
  · intro x hx
    rw [mem_rows9 hg] at hx
    unfold Row
    omega
  · intro d hd
    rw [mem_gaps9 hg] at hd
    omega
  · rw [card_image_of_injective _ (stretch_injective hg),
        card_image_of_injective _ (stretch_injective hg)]
    decide
  · intro y hy
    unfold Allowed at hy
    unfold core9
    split_ifs <;> omega
  · intro x hx _
    have options : core9 g x = 0 ∨ core9 g x = 2*g ∨ core9 g x = 7*g ∨
        core9 g x = 9*g ∨ core9 g x = 10*g ∨ core9 g x = 8*g := by
      unfold core9
      split_ifs <;> omega
    generalize core9 g x = y at *
    simp only [mem_rows9 hg]
    unfold core9
    split_ifs <;> omega
  · intro d hd hu
    simp only [mem_rows9 hg, mem_gaps9 hg]
    constructor
    · intro h
      by_cases h1 : d = 1
      · refine ⟨2*g-1, ?_⟩
        unfold dist core9
        split_ifs <;> omega
      by_cases h2 : d = 5*g-1
      · refine ⟨2*g+1, ?_⟩
        unfold dist core9
        split_ifs <;> omega
      by_cases h3 : d = 6*g+1
      · refine ⟨3*g-1, ?_⟩
        unfold dist core9
        split_ifs <;> omega
      by_cases h4 : d = 7*g-1
      · refine ⟨3*g+1, ?_⟩
        unfold dist core9
        split_ifs <;> omega
      by_cases h5 : d = 4*g+1
      · refine ⟨4*g-1, ?_⟩
        unfold dist core9
        split_ifs <;> omega
      refine ⟨d, ?_⟩
      unfold dist core9
      split_ifs <;> omega
    · rintro ⟨x, hx, hx', hnx, he⟩
      unfold dist core9 at he
      split_ifs at he <;> omega

#print axioms frame9

end Folded
