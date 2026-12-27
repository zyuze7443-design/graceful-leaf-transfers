module

public import FrameDef
public import FoldLower

/-! # Two fixed-edge replacements realize the five- and eight-leaf obstructions -/

@[expose] public section

namespace Folded

open Finset

def core5 (x : ℕ) := if x = 5 then 14 else if x = 7 then 20 else 0

theorem frame5 : Frame 2 6 20 {1,3,9,11,13} {1,3,5,7,11} core5 := by
  constructor
  · unfold Row
    decide
  · decide
  · decide
  · intro y hy
    unfold Allowed at hy
    unfold core5
    split_ifs <;> omega
  · intro x hx hn
    by_cases h : x = 5 ∨ x = 7
    · rcases h with rfl|rfl <;> decide
    · rw [show core5 x = 0 by unfold core5; split_ifs <;> omega]
      decide
  · intro d hd hm
    simp only [mem_insert,mem_singleton]
    constructor
    · intro h
      by_cases h9 : d = 9
      · exact ⟨5, by decide, by decide, by decide, by rw [h9]; decide⟩
      by_cases h13 : d = 13
      · exact ⟨7, by decide, by decide, by decide, by rw [h13]; decide⟩
      refine ⟨d,hd,hm,by omega,?_⟩
      unfold dist core5
      split_ifs <;> omega
    · rintro ⟨x,hx,hM,hX,e⟩
      unfold dist core5 at e
      split_ifs at e <;> omega

def core8 (g x : ℕ) := if x = 2*g+1 ∨ x = 3*g-1 then 9*g else 0

theorem frame8 {g : ℕ} (hg : 3 ≤ g) :
    Frame (2*g) (3*g) (9*g)
      (({1,2,10,11,13,14,19,20} : Finset ℕ).image (stretch g))
      (({1,2,7,8,10,11,13,14} : Finset ℕ).image (stretch g)) (core8 g) := by
  constructor
  · simp only [forall_mem_image, forall_mem_insert, Row]
    simp [stretch,digit]
    omega
  · simp only [forall_mem_image, forall_mem_insert]
    simp [stretch,digit]
    omega
  · rw [card_image_of_injective _ (stretch_injective hg),
        card_image_of_injective _ (stretch_injective hg)]
    decide
  · intro y hy
    unfold Allowed at hy
    unfold core8
    split_ifs <;> omega
  · intro x hx hn
    by_cases h : x = 2*g+1 ∨ x = 3*g-1
    · rw [show core8 g x = 9*g by simp [core8,h]]
      simp [stretch,digit,core8]
      omega
    · rw [show core8 g x = 0 by simp [core8,h]]
      simp [stretch,digit,core8]
      omega
  · intro d hd hm
    simp only [image_insert,image_singleton,mem_insert,mem_singleton]
    simp [stretch,digit]
    constructor
    · intro h
      by_cases h1 : d = 7*g-1
      · refine ⟨2*g+1,by omega,by omega,?_⟩
        unfold core8 dist
        split_ifs <;> omega
      by_cases h2 : d = 6*g+1
      · refine ⟨3*g-1,by omega,by omega,?_⟩
        unfold core8 dist
        split_ifs <;> omega
      refine ⟨d,hd,hm,?_⟩
      unfold core8 dist
      split_ifs <;> omega
    · rintro ⟨x,hx,hM,hX,e⟩
      unfold dist core8 at e
      split_ifs at e <;> omega

#print axioms frame5
#print axioms frame8

end Folded
