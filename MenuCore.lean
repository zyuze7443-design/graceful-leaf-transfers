module

public import Menu
public import Mathlib.Data.Fintype.EquivFin

/-!
# Realizing prescribed missing differences in a fixed star core

Translate the leaf labels and desired differences into [n,2n). Start with
a star on the remaining labels in [0,4n]. A bijection pairs each unwanted
difference y with a needed difference z. Replace edge (0,y) by (y,y+z).
The auxiliary vertex y+z lies in [2n,4n), so it remains attached to zero.
Different replacements may use the same auxiliary vertex.
-/

@[expose] public section

namespace Menu

open Finset
open Folded (dist)

private lemma in_band {n : ℕ} {S : Finset ℕ} (hs : ∀ x ∈ S, x < n) :
    ∀ x ∈ shift n S, n ≤ x ∧ x < 2*n := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  have := hs y hy
  omega

private lemma band_core {A X D : Finset ℕ} {n : ℕ}
    (hn : 0 < n) (ha : ∀ a ∈ A, a < n)
    (hx : ∀ x ∈ X, n ≤ x ∧ x < 2*n) (hd : ∀ d ∈ D, n ≤ d ∧ d < 2*n)
    (hc : X.card = D.card) : ∃ c, Frame A (4*n) X D c := by
  let e : ↥(D \ X) ≃ ↥(X \ D) :=
    Finset.equivOfCardEq (card_sdiff_eq_card_sdiff_iff.mpr hc.symm)
  let c (y : ℕ) := if hy : y ∈ D \ X then y + (e ⟨y, hy⟩).val else 0
  have unchanged (y : ℕ) (hy : y ∉ D) : c y = 0 := by
    have he : y ∉ D \ X := fun h => hy (mem_sdiff.mp h).1
    unfold c
    split
    · contradiction
    · rfl
  have redirect (y : ℕ) (hy : y ∈ D \ X) : c y = y + (e ⟨y, hy⟩).val := by
    unfold c
    split
    · rfl
    · contradiction
  refine ⟨c, ?_, ?_, hc, ?_, ?_, ?_⟩
  · intro x h
    have := hx x h
    refine ⟨⟨by omega, fun hh => ?_⟩, by omega⟩
    have := ha x hh
    omega
  · intro d h
    have := hd d h
    omega
  · intro y h
    have := ha y h
    refine ⟨by omega, unchanged y ?_⟩
    intro hy
    have := hd y hy
    omega
  · intro y _ hny
    by_cases hy : y ∈ D
    · have he := mem_sdiff.mpr ⟨hy, hny⟩
      have h₁ := hd y hy
      have h₂ := hx _ (mem_sdiff.mp (e ⟨y, he⟩).property).1
      have hc' := redirect y he
      have high : 2*n ≤ c y ∧ c y < 4*n := by omega
      refine ⟨high.2.le, ?_, unchanged _ ?_⟩
      · intro h
        have := hx _ h
        omega
      · intro h
        have := hd _ h
        omega
    · have h0 : 0 ∉ D := fun h => (not_le.mpr hn) (hd 0 h).1
      rw [unchanged _ hy]
      exact ⟨Nat.zero_le _, fun h => (not_le.mpr hn) (hx 0 h).1, unchanged 0 h0⟩
  · intro d hl hu
    constructor
    · intro hnd
      by_cases hh : d ∈ X
      · let z : ↥(X \ D) := ⟨d, mem_sdiff.mpr ⟨hh, hnd⟩⟩
        let y := e.symm z
        have hy := mem_sdiff.mp y.property
        have := hd y.val hy.1
        refine ⟨y.val, by omega, by omega, hy.2, ?_⟩
        have he : c y.val = y.val + d := by
          change c (e.symm z).val = (e.symm z).val + z.val
          rw [redirect _ (e.symm z).property]
          simp
        unfold dist
        omega
      · refine ⟨d, hl, hu, hh, ?_⟩
        rw [unchanged _ hnd]
        simp [dist]
    · rintro ⟨y, _, _, hny, he⟩
      by_cases hy : y ∈ D
      · have hm := mem_sdiff.mpr ⟨hy, hny⟩
        have hr := redirect y hm
        have heq : d = (e ⟨y, hm⟩).val := by
          unfold dist at he
          omega
        rw [heq]
        exact (mem_sdiff.mp (e ⟨y, hm⟩).property).2
      · rw [unchanged _ hy] at he
        simpa [← he, dist] using hy

/-- Equally large finite label and gap sets can be realized simultaneously,
with arbitrary fixed candidate parents below the common translation. -/
theorem realize {A X D : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (ha : ∀ a ∈ A, a < n) (hx : ∀ x ∈ X, x < n) (hd : ∀ d ∈ D, d < n)
    (hc : X.card = D.card) : ∃ c, Frame A (4*n) (shift n X) (shift n D) c := by
  apply band_core hn ha (in_band hx) (in_band hd)
  have card (S : Finset ℕ) : (shift n S).card = S.card :=
    card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  rw [card, card, hc]

#print axioms realize

end Menu
