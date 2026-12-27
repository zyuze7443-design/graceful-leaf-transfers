module

public import Folded

/-!
# Residues in folded cycles

Translation by a multiple of g preserves the residue. Reflection in such
a multiple negates it. The smaller of the two residues therefore remains
constant along every edge, hence on the entire minimal regular pair.
-/

@[expose] public section

namespace Folded

open Finset MatchingBound

private def foldedMod (g x : ℕ) := min (x % g) (g - x % g)

private lemma same_mod {g x a d : ℕ} (hg : 0 < g) (ha : g ∣ a)
    (he : dist x a = d) : foldedMod g x = foldedMod g d := by
  unfold dist at he
  unfold foldedMod
  rcases (show x = d + a ∨ x + d = a by omega) with h | h
  · rw [h, Nat.add_mod, Nat.mod_eq_zero_of_dvd ha, Nat.add_zero, Nat.mod_mod]
  · have hsum : (x % g + d % g) % g = 0 := by
      rw [← Nat.add_mod, h, Nat.mod_eq_zero_of_dvd ha]
    have hx := Nat.mod_lt x hg
    have hd := Nat.mod_lt d hg
    rcases lt_or_ge (x % g + d % g) g with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at hsum
      omega
    · rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)] at hsum
      omega

/-- The full cycle lies in a single pair of opposite residue classes. -/
theorem residue {g p q : ℕ} {X D : Finset ℕ} (hg : 0 < g) (hp : g ∣ p) (hq : g ∣ q)
    (hc : MatchingBound.Cycle (edge p q) X D) :
    ∃ r : ℕ, 2*r ≤ g ∧ (∀ d ∈ D, d % g = r ∨ d % g = g-r) ∧
      (∀ x ∈ X, x % g = r ∨ x % g = g-r) := by
  obtain ⟨d₀,hd₀⟩ := hc.1
  let r := foldedMod g d₀
  let U := X.filter fun x => foldedMod g x = r
  let V := D.filter fun d => foldedMod g d = r
  have hv : V.Nonempty := ⟨d₀,mem_filter.mpr ⟨hd₀,rfl⟩⟩
  have same (x d : ℕ) (he : edge p q x d) : foldedMod g x = foldedMod g d := by
    rcases he with rfl | he | he
    · rfl
    · exact same_mod hg hp he
    · exact same_mod hg hq he
  have reg : Regular (edge p q) U V := by
    constructor
    · intro x hx
      obtain ⟨hX,hxr⟩ := mem_filter.mp hx
      have e : (fun d => d ∈ V ∧ edge p q x d) = (fun d => d ∈ D ∧ edge p q x d) := by
        funext d
        apply propext
        exact ⟨fun h => ⟨(mem_filter.mp h.1).1,h.2⟩,
          fun h => ⟨mem_filter.mpr ⟨h.1,(same _ _ h.2).symm.trans hxr⟩,h.2⟩⟩
      rw [e]
      exact hc.2.1.1 x hX
    · intro d hd
      obtain ⟨hD,hdr⟩ := mem_filter.mp hd
      have e : (fun x => x ∈ U ∧ edge p q x d) = (fun x => x ∈ X ∧ edge p q x d) := by
        funext x
        apply propext
        exact ⟨fun h => ⟨(mem_filter.mp h.1).1,h.2⟩,
          fun h => ⟨mem_filter.mpr ⟨h.1,(same _ _ h.2).trans hdr⟩,h.2⟩⟩
      rw [e]
      exact hc.2.1.2 d hD
  obtain ⟨hU,hV⟩ := hc.2.2 U (filter_subset _ _) V (filter_subset _ _) hv reg
  have decode (z : ℕ) (hz : foldedMod g z = r) : z % g = r ∨ z % g = g-r := by
    have := Nat.mod_lt z hg
    unfold foldedMod at hz
    omega
  refine ⟨r, ?_, fun d hd => decode d (mem_filter.mp (show d ∈ V by rw [hV]; exact hd)).2,
    fun x hx => decode x (mem_filter.mp (show x ∈ U by rw [hU]; exact hx)).2⟩
  have := Nat.mod_lt d₀ hg
  unfold r foldedMod
  omega

/-- In a single residue class below 6g, distinct lengths have distinct quotients in [0,6). -/
theorem single_bound {g r : ℕ} {D : Finset ℕ} (hg : 0 < g)
    (hD : ∀ d ∈ D, d < 6*g) (hr : ∀ d ∈ D, d % g = r) : D.card ≤ 6 := by
  rw [← card_range 6]
  refine card_le_card_of_injOn (· / g) (fun d hd =>
    mem_range.mpr ((Nat.div_lt_iff_lt_mul hg).mpr (hD d hd))) ?_
  intro x hx y hy hxy
  change x / g = y / g at hxy
  rw [← Nat.mod_add_div x g, ← Nat.mod_add_div y g, hr x hx, hr y hy, hxy]

#print axioms residue
#print axioms single_bound

end Folded
