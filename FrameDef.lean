module

public import Folded

/-! # A fixed core on the complement of the designated leaves

The labels run from zero to m. c is the parent map on the fixed vertices,
rooted at zero. All candidate parents lie at distance at most one from the
root. The fixed edges cover precisely the lengths outside D.
-/

@[expose] public section

namespace Folded

open Finset

structure Frame (p q m : ℕ) (X D : Finset ℕ) (c : ℕ → ℕ) : Prop where
  rows : ∀ x ∈ X, Row p q x ∧ x ≤ m
  gaps : ∀ d ∈ D, 1 ≤ d ∧ d ≤ m
  card : X.card = D.card
  root : ∀ y, Allowed p q y → y ≤ m ∧ c y = 0
  fixed : ∀ x ≤ m, x ∉ X → c x ≤ m ∧ c x ∉ X ∧ c (c x) = 0
  cover : ∀ d, 1 ≤ d → d ≤ m → (d ∉ D ↔ ∃ x, 1 ≤ x ∧ x ≤ m ∧ x ∉ X ∧ dist x (c x) = d)

end Folded
