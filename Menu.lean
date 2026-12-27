module

public import FoldTrees
public import ParentMoves

/-! # A finite set of candidate parent labels

The absolute-difference convention permits labels on both sides of a parent.
The directed relation is used for the special case of high leaf labels.
-/

@[expose] public section

namespace Menu

open Finset MatchingBound
open Folded (lengths dist combine)

def Row (A : Finset ℕ) (x : ℕ) : Prop := 0 < x ∧ x ∉ A

def High (A : Finset ℕ) (x : ℕ) : Prop := 0 < x ∧ ∀ a ∈ A, a < x

def edge (A : Finset ℕ) (x d : ℕ) : Prop := ∃ a ∈ A, dist x a = d

def offset (A : Finset ℕ) (x d : ℕ) : Prop := ∃ a ∈ A, x = d + a

def LegalParent (A X D : Finset ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ x ∈ X, a x ∈ A) ∧ Legal (edge A) X D (lengths a)

def Move (A X D : Finset ℕ) (B : ℕ) (a b : ℕ → ℕ) : Prop :=
  LegalParent A X D a ∧ LegalParent A X D b ∧ (diff X a b).card ≤ B

def Uniform (A : Finset ℕ) (P : ℕ → Prop) (B : ℕ) : Prop :=
  ∀ (X D : Finset ℕ), (∀ x ∈ X, P x) → ∀ a b,
    LegalParent A X D a → LegalParent A X D b →
    Relation.ReflTransGen (Move A X D B) a b

def Bound (R : ℕ → ℕ → Prop) (P : ℕ → Prop) (B : ℕ) : Prop :=
  ∀ (X D : Finset ℕ), (∀ x ∈ X, P x) → Cycle R X D → X.card ≤ B

structure Frame (A : Finset ℕ) (m : ℕ) (X D : Finset ℕ) (c : ℕ → ℕ) : Prop where
  rows : ∀ x ∈ X, Row A x ∧ x ≤ m
  gaps : ∀ d ∈ D, 1 ≤ d ∧ d ≤ m
  card : X.card = D.card
  root : ∀ y ∈ A, y ≤ m ∧ c y = 0
  fixed : ∀ x ≤ m, x ∉ X → c x ≤ m ∧ c x ∉ X ∧ c (c x) = 0
  cover : ∀ d, 1 ≤ d → d ≤ m → (d ∉ D ↔ ∃ x, 1 ≤ x ∧ x ≤ m ∧ x ∉ X ∧ dist x (c x) = d)

def shift (n : ℕ) (S : Finset ℕ) := S.image (n + ·)

structure DeepFrame (A : Finset ℕ) (m : ℕ) (X D : Finset ℕ) (c : ℕ → ℕ) : Prop where
  rows : ∀ x ∈ X, Row A x ∧ x ≤ m
  gaps : ∀ d ∈ D, 1 ≤ d ∧ d ≤ m
  card : X.card = D.card
  root : ∀ y ∈ A, y ≤ m
  fixed : ∀ x ≤ m, x ∉ X → c x ≤ m ∧ c x ∉ X ∧ c (c x) = 0
  cover : ∀ d, 1 ≤ d → d ≤ m → (d ∉ D ↔ ∃ x, 1 ≤ x ∧ x ≤ m ∧ x ∉ X ∧ dist x (c x) = d)
  zero : c 0 = 0

/-- Upper bound on the number of rows per induced cycle in the offset graph. -/
def Limited (A : Finset ℕ) (B : ℕ) := Bound (offset A) (fun _ => True) B

end Menu
