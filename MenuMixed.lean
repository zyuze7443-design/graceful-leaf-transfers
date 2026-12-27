module

public import Menu
public import Mathlib.Data.Fintype.EquivFin

/-!
# Realizing arbitrary positive gaps without translating the leaf labels

Suppose all original labels and gaps lie in [0,N]. Start with the star
at zero on the fixed vertices of [0,3N]. Pair each y in D ∖ X with a
distinct z in X ∖ D. Set u = 2N+1−min(y,z). Replace edges (0,y) and
(0,u) by (y,u+y) and (u,u+z). The old lengths y,u become u,z.

All values u are distinct in (N,2N], and all new endpoints are in (2N,3N].
Thus every new endpoint stays attached to zero. Candidate parents may
themselves be redirected. The core has depth at most two, and adding
the movable leaves gives depth at most three.
-/

@[expose] public section

namespace Menu

open Finset
open Folded (dist)

/-- Realize the prescribed leaf labels and positive gaps exactly, with
largest label at most three times the original bound. -/
theorem realize_linear {A X D : Finset ℕ} {N : ℕ} (ha : ∀ a ∈ A, a ≤ N)
    (hx : ∀ x ∈ X, Row A x ∧ x ≤ N) (hd : ∀ d ∈ D, 0 < d ∧ d ≤ N)
    (hc : X.card = D.card) : ∃ c, DeepFrame A (3*N) X D c := by
  classical
  let Y := D \ X
  let e : ↥Y ≃ ↥(X \ D) := Finset.equivOfCardEq (card_sdiff_eq_card_sdiff_iff.mpr hc.symm)
  let u (y : ↥Y) := 2*N + 1 - min y.val (e y).val
  have y_bound (y : ↥Y) : 0 < y.val ∧ y.val ≤ N :=
    hd _ (mem_sdiff.mp y.property).1
  have z_bound (y : ↥Y) : 0 < (e y).val ∧ (e y).val ≤ N := by
    have h := hx _ (mem_sdiff.mp (e y).property).1
    exact ⟨h.1.1, h.2⟩
  have separate (y w : ↥Y) : y.val ≠ (e w).val := by
    intro h
    have hz := (mem_sdiff.mp (e w).property).1
    exact (mem_sdiff.mp y.property).2 (h.symm ▸ hz)
  have injective : Function.Injective u := by
    intro y w hu
    have hv : y.val = w.val ∨ (e y).val = (e w).val := by
      have sy := separate y w
      have sw := separate w y
      have by' := y_bound y
      have bw := y_bound w
      unfold u at hu
      omega
    exact hv.elim Subtype.ext (fun h => e.injective (Subtype.ext h))
  have bands (y : ↥Y) :
      N < u y ∧ u y ≤ 2*N ∧ 2*N < u y+y.val ∧ 2*N < u y+(e y).val := by
    have hy := y_bound y
    have hz := z_bound y
    unfold u
    omega

  -- A vertex is redirected exactly when it is a low or a middle member of a pair.
  let c (x : ℕ) :=
    if h : x ∈ Y then u ⟨x,h⟩ + x
    else if h : ∃ y, u y = x then x + (e h.choose).val else 0
  have unchanged (x : ℕ) (hy : x ∉ Y) (hu : ¬ ∃ y, u y = x) : c x = 0 := by
    unfold c
    split
    · contradiction
    · rfl
  have zero : c 0 = 0 := by
    apply unchanged
    · exact fun h => (Nat.lt_irrefl 0) (y_bound ⟨0,h⟩).1
    · rintro ⟨y,he⟩
      have := bands y
      omega
  have low (y : ↥Y) : c y.val = u y + y.val := by
    unfold c
    split
    · rfl
    · rename_i h
      exact False.elim (h y.property)
  have middle (y : ↥Y) : c (u y) = u y + (e y).val := by
    unfold c
    split
    · rename_i h
      exact False.elim ((not_le.mpr (bands y).1) (y_bound ⟨_,h⟩).2)
    split
    · rename_i h
      rw [injective h.choose_spec]
    · rename_i h
      exact False.elim (h ⟨y,rfl⟩)
  have high (x : ℕ) (hl : 2*N < x) (hu : x ≤ 3*N) :
      x ≤ 3*N ∧ x ∉ X ∧ c x = 0 := by
    refine ⟨hu, ?_, unchanged _ ?_ ?_⟩
    · intro h
      have := (hx x h).2
      omega
    · intro h
      have hh : x ≤ N := (y_bound ⟨x,h⟩).2
      omega
    · rintro ⟨y,rfl⟩
      exact (not_le.mpr hl) (bands y).2.1

  refine ⟨c, ?_, ?_, hc, ?_, ?_, ?_, zero⟩
  · intro x h
    have := (hx x h).2
    exact ⟨(hx x h).1, by omega⟩
  · intro d h
    have := hd d h
    omega
  · intro a h
    have := ha a h
    omega
  · intro x _ _
    by_cases hy : x ∈ Y
    · let y : ↥Y := ⟨x,hy⟩
      rw [show c x = u y + y.val from low y]
      exact high _ (bands y).2.2.1 (by have := bands y; have := y_bound y; omega)
    by_cases hu : ∃ y, u y = x
    · obtain ⟨y,rfl⟩ := hu
      rw [middle]
      exact high _ (bands y).2.2.2 (by have := bands y; have := z_bound y; omega)
    rw [unchanged x hy hu]
    exact ⟨Nat.zero_le _, fun h => (Nat.lt_irrefl 0) (hx 0 h).1.1, zero⟩
  · intro d hl hu
    constructor
    · intro hnd
      by_cases hxd : d ∈ X
      · -- The middle vertex realizes the length paired with a removed star edge.
        let w : ↥(X \ D) := ⟨d, mem_sdiff.mpr ⟨hxd,hnd⟩⟩
        let y := e.symm w
        have ht := bands y
        refine ⟨u y, by omega, by omega, ?_, ?_⟩
        · intro h
          have := (hx _ h).2
          omega
        · have he : (e y).val = d := congrArg Subtype.val (e.apply_symm_apply w)
          rw [middle, he]
          unfold dist
          omega
      by_cases hd' : ∃ y, u y = d
      · -- The low vertex restores the length of the other removed star edge.
        obtain ⟨y,rfl⟩ := hd'
        have ht := y_bound y
        refine ⟨y.val, by omega, by omega, (mem_sdiff.mp y.property).2, ?_⟩
        rw [low]
        unfold dist
        omega
      refine ⟨d, hl, hu, hxd, ?_⟩
      rw [unchanged _ (fun h => hnd (mem_sdiff.mp h).1) hd']
      simp [dist]
    · rintro ⟨x, _, _, hnx, he⟩
      by_cases hy : x ∈ Y
      · let y : ↥Y := ⟨x,hy⟩
        rw [show c x = u y + x from low y] at he
        have ht := bands y
        unfold dist at he
        intro h
        have := hd _ h
        omega
      by_cases hux : ∃ y, u y = x
      · obtain ⟨y,rfl⟩ := hux
        rw [middle] at he
        unfold dist at he
        rw [show d = (e y).val by omega]
        exact (mem_sdiff.mp (e y).property).2
      rw [unchanged _ hy hux] at he
      have hxd' : x = d := by simpa [dist] using he
      rw [← hxd']
      exact fun h => hy (mem_sdiff.mpr ⟨h, hnx⟩)

/-- No shift or assumption on the relative order of leaves and parents is needed. -/
theorem realize_mixed {A X D : Finset ℕ} (hx : ∀ x ∈ X, Row A x)
    (hd : ∀ d ∈ D, 0 < d) (hc : X.card = D.card) : ∃ m c, DeepFrame A m X D c := by
  obtain ⟨N,hN⟩ := exists_nat_subset_range (A ∪ X ∪ D)
  have bound (x : ℕ) (h : x ∈ A ∪ X ∪ D) : x ≤ N := (mem_range.mp (hN h)).le
  refine ⟨3*N, realize_linear ?_ ?_ ?_ hc⟩
  · exact fun a h => bound a (mem_union.mpr (.inl (mem_union.mpr (.inl h))))
  · exact fun x h => ⟨hx x h, bound x (mem_union.mpr (.inl (mem_union.mpr (.inr h))))⟩
  · exact fun d h => ⟨hd d h, bound d (mem_union.mpr (.inr h))⟩

#print axioms realize_linear
#print axioms realize_mixed

end Menu
