module

public import Exact

/-! # Leaf labels on either side of a parent -/

@[expose] public section

namespace Folded

open Finset MatchingBound

def Row (p q x : ℕ) : Prop := 0 < x ∧ x ≠ p ∧ x ≠ q

def dist (x a : ℕ) := x - a + (a - x)

def edge (p q x d : ℕ) : Prop :=
  x = d ∨ dist x p = d ∨ dist x q = d

def Allowed (p q a : ℕ) : Prop := a = 0 ∨ a = p ∨ a = q

def lengths (a : ℕ → ℕ) (x : ℕ) := dist x (a x)

def Valid (p q : ℕ) (X D : Finset ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ x ∈ X, Allowed p q (a x)) ∧ Legal (edge p q) X D (lengths a)

def Move (p q : ℕ) (X D : Finset ℕ) (B : ℕ) (a b : ℕ → ℕ) : Prop :=
  Valid p q X D a ∧ Valid p q X D b ∧ (diff X a b).card ≤ B

def Uniform (p q B : ℕ) : Prop :=
  ∀ (X D : Finset ℕ), (∀ x ∈ X, Row p q x) → ∀ f g,
    Legal (edge p q) X D f → Legal (edge p q) X D g →
    Relation.ReflTransGen (Step (edge p q) X D B) f g

def ParentUniform (p q B : ℕ) : Prop :=
  ∀ (X D : Finset ℕ), (∀ x ∈ X, Row p q x) → ∀ a b,
    Valid p q X D a → Valid p q X D b →
    Relation.ReflTransGen (Move p q X D B) a b

def Bad (p q k : ℕ) (X D : Finset ℕ) : Prop :=
  (∀ x ∈ X, Row p q x) ∧ ∃ f g, Legal (edge p q) X D f ∧ Legal (edge p q) X D g ∧
    ¬ Relation.ReflTransGen (Step (edge p q) X D (k-1)) f g

end Folded
