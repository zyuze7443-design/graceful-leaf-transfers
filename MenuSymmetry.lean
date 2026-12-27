module

public import Menu

/-!
# Symmetries of the offset cycle bound

Scaling all offsets by a positive integer keeps every cycle in one residue
class, so the quotient map recovers a cycle of the same size. Reflecting all
offsets about q/2 amounts to reflecting the two vertex classes with a relative
translation of q.
-/

@[expose] public section

namespace Menu

open Finset MatchingBound

variable {A : Finset ℕ} {q B g : ℕ}

private lemma offset_image (u : ℕ → ℕ) (x d y e : ℕ)
    (h : ∀ a ∈ A, x = d + a ↔ y = e + u a) :
    offset A x d ↔ offset (A.image u) y e := by
  constructor
  · rintro ⟨a, ha, he⟩
    exact ⟨u a, mem_image_of_mem _ ha, (h a ha).mp he⟩
  · rintro ⟨b, hb, he⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact ⟨a, ha, (h a ha).mpr he⟩

/-- Positive integral dilation preserves every uniform bound on cycle sizes. -/
theorem scale_iff (hg : 0 < g) : Limited (A.image (g * ·)) B ↔ Limited A B := by
  constructor
  · intro h X D _ hc
    have inj (W : Finset ℕ) : Set.InjOn (g * ·) ↑W :=
      fun _ _ _ _ hxy => (Nat.mul_right_inj hg.ne').mp hxy
    rw [← card_image_iff.mpr (inj X)]
    refine h _ _ (fun _ _ => trivial) (Normalized.map_cycle hc (inj X) (inj D) ?_)
    intro x _ d _
    apply offset_image
    intro a _
    rw [← Nat.mul_add, Nat.mul_right_inj hg.ne']
  · intro h X D _ hc
    have same (x d : ℕ) (he : offset (A.image (g * ·)) x d) : x % g = d % g := by
      obtain ⟨b, hb, rfl⟩ := he
      obtain ⟨a, _, rfl⟩ := mem_image.mp hb
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_right g a), Nat.add_zero, Nat.mod_mod]
    obtain ⟨r, hx, hd⟩ := Normalized.invariant hc (· % g) same
    have recov (x : ℕ) (hr : x % g = r) : r + g * (x / g) = x := by
      rw [← hr, Nat.mod_add_div]
    have inj (W : Finset ℕ) (hw : ∀ z ∈ W, z % g = r) : Set.InjOn (· / g) ↑W := by
      intro x hxx y hyy e
      change x / g = y / g at e
      exact (recov x (hw x hxx)).symm.trans (by rw [e, recov y (hw y hyy)])
    rw [← card_image_iff.mpr (inj X hx)]
    refine h _ _ (fun _ _ => trivial) (Normalized.map_cycle hc (inj X hx) (inj D hd) ?_)
    intro x hxx d hdd
    symm
    apply offset_image
    intro a _
    rw [← Nat.mul_right_inj (b := x/g) hg.ne', Nat.mul_add]
    have := recov x (hx _ hxx)
    have := recov d (hd _ hdd)
    omega

private lemma mirror_bound (hq : ∀ a ∈ A, a ≤ q) (h : Limited (A.image (q - ·)) B) :
    Limited A B := by
  intro X D _ hc
  obtain ⟨d₀, hd₀⟩ := hc.1
  obtain ⟨m, _, hm⟩ := (X ∪ D).exists_max_image id ⟨d₀, mem_union_right _ hd₀⟩
  have hx (x : ℕ) (hxx : x ∈ X) : x ≤ m := hm x (mem_union_left _ hxx)
  have hd (d : ℕ) (hdd : d ∈ D) : d ≤ m := hm d (mem_union_right _ hdd)
  have fx : Set.InjOn (fun x => m - x + q) ↑X := by
    intro x hxx y hyy he
    have := hx _ hxx
    have := hx _ hyy
    change m - x + q = m - y + q at he
    omega
  have fd : Set.InjOn (m - ·) ↑D := by
    intro x hxx y hyy he
    have := hd _ hxx
    have := hd _ hyy
    change m - x = m - y at he
    omega
  rw [← card_image_iff.mpr fx]
  refine h _ _ (fun _ _ => trivial) (Normalized.map_cycle hc fx fd ?_)
  intro x hxx d hdd
  apply offset_image
  intro a ha
  have := hx _ hxx
  have := hd _ hdd
  have := hq a ha
  omega

/-- Reversing the offsets inside the interval [0,q] preserves the bound. -/
theorem mirror_iff (hq : ∀ a ∈ A, a ≤ q) : Limited (A.image (q - ·)) B ↔ Limited A B := by
  refine ⟨mirror_bound hq, fun h => ?_⟩
  have hq' : ∀ a ∈ A.image (q - ·), a ≤ q := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := mem_image.mp ha
    exact Nat.sub_le _ _
  apply mirror_bound hq'
  have he : (A.image (q - ·)).image (q - ·) = A := by
    rw [image_image]
    calc
      _ = A.image id := image_congr (fun a ha => Nat.sub_sub_self (hq a ha))
      _ = A := image_id
  rwa [he]

#print axioms scale_iff
#print axioms mirror_iff

end Menu
