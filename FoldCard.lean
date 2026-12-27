module

public import Folded
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Double counting the incidences of an alternating cycle -/

@[expose] public section

namespace Folded

open Finset MatchingBound

theorem card_eq {R : ℕ → ℕ → Prop} {X D : Finset ℕ} (hc : Cycle R X D) :
    X.card = D.card := by
  classical
  have h : X.card * 2 = D.card * 2 := by
    apply Finset.card_mul_eq_card_mul R
    · intro x hx
      obtain ⟨a,b,hne,h⟩ := hc.2.1.1 x hx
      refine card_eq_two.mpr ⟨a,b,hne,?_⟩
      ext d
      rw [mem_bipartiteAbove, mem_insert, mem_singleton]
      exact h d
    · intro d hd
      obtain ⟨a,b,hne,h⟩ := hc.2.1.2 d hd
      refine card_eq_two.mpr ⟨a,b,hne,?_⟩
      ext x
      rw [mem_bipartiteBelow, mem_insert, mem_singleton]
      exact h x
  omega

#print axioms card_eq

end Folded
