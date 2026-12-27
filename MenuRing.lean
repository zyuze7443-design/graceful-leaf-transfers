module

public import Menu

/-!
# Cyclic indexing of a bipartite incidence graph

Row i meets columns i and i + 1 modulo n. Every nonempty induced
2-regular subgraph contains both neighbors of each of its vertices.
Following the successor from any one column therefore visits all columns.
-/

@[expose] public section

namespace Menu

open Finset MatchingBound

private theorem two_complete {P Q : ℕ → Prop} (hp : ExactlyTwo P) (hq : ExactlyTwo Q)
    (h : ∀ z, P z → Q z) : ∀ z, Q z → P z := by
  obtain ⟨a,b,hab,ha⟩ := hp
  obtain ⟨c,d,_,hc⟩ := hq
  have ha' := (hc a).mp (h a ((ha a).mpr (.inl rfl)))
  have hb' := (hc b).mp (h b ((ha b).mpr (.inr rfl)))
  intro z hz
  rw [ha]
  rw [hc] at hz
  omega

variable {R : ℕ → ℕ → Prop} {n : ℕ} {X D : ℕ → ℕ}

/-- Two injective cyclic lists with precisely the diagonal and successor
incidences give a cycle in the induced, minimal 2-regular sense. -/
theorem ring_cycle (hn : 2 ≤ n) (hx : Set.InjOn X ↑(range n))
    (hd : Set.InjOn D ↑(range n))
    (he : ∀ i < n, ∀ j < n, R (X i) (D j) ↔ j = i ∨ j = (i+1)%n) :
    Cycle R ((range n).image X) ((range n).image D) := by
  let next := fun i : ℕ => if i + 1 < n then i + 1 else 0
  let prev := fun j : ℕ => if j = 0 then n - 1 else j - 1
  have hnxt (i : ℕ) (hi : i < n) : next i < n ∧ i ≠ next i := by
    unfold next
    split <;> omega
  have hprv (j : ℕ) (hj : j < n) : prev j < n ∧ j ≠ prev j := by
    unfold prev
    split <;> omega
  have hnmod (i : ℕ) (hi : i < n) : (i+1)%n = next i := by
    unfold next
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show i + 1 = n by omega, Nat.mod_self]
  have heR (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) :
      R (X i) (D j) ↔ j = i ∨ j = next i := by
    rw [he i hi j hj,hnmod i hi]
  have heC (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) :
      R (X i) (D j) ↔ i = j ∨ i = prev j := by
    rw [heR i hi j hj]
    unfold prev next
    split_ifs <;> omega
  have hX (i : ℕ) (hi : i < n) : X i ∈ (range n).image X :=
    mem_image_of_mem _ (mem_range.mpr hi)
  have hD (i : ℕ) (hi : i < n) : D i ∈ (range n).image D :=
    mem_image_of_mem _ (mem_range.mpr hi)
  have reg : Regular R ((range n).image X) ((range n).image D) := by
    constructor
    · intro x hx'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
      have hi' := mem_range.mp hi
      obtain ⟨hs,hne⟩ := hnxt _ hi'
      refine ⟨D i,D (next i),fun e => hne (hd hi (mem_range.mpr hs) e),?_⟩
      intro d
      constructor
      · rintro ⟨hm,hr⟩
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
        exact ((heR _ hi' _ (mem_range.mp hj)).mp hr).imp (congrArg D) (congrArg D)
      · rintro (rfl | rfl)
        · exact ⟨hD i hi',(heR _ hi' _ hi').mpr (.inl rfl)⟩
        · exact ⟨hD _ hs,(heR _ hi' _ hs).mpr (.inr rfl)⟩
    · intro d hd'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hd'
      have hj' := mem_range.mp hj
      obtain ⟨hp,hne⟩ := hprv _ hj'
      refine ⟨X j,X (prev j),fun e => hne (hx hj (mem_range.mpr hp) e),?_⟩
      intro x
      constructor
      · rintro ⟨hm,hr⟩
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
        exact ((heC _ (mem_range.mp hi) _ hj').mp hr).imp (congrArg X) (congrArg X)
      · rintro (rfl | rfl)
        · exact ⟨hX j hj',(heC _ hj' _ hj').mpr (.inl rfl)⟩
        · exact ⟨hX _ hp,(heC _ hp _ hj').mpr (.inr rfl)⟩
  refine ⟨⟨D 0,hD 0 (by omega)⟩,reg,?_⟩
  intro Y hY E hE hne hreg
  have diag (i : ℕ) (hi : i < n) (h : D i ∈ E) : X i ∈ Y :=
    (two_complete (hreg.2 _ h) (reg.2 _ (hD _ hi)) (fun _ h => ⟨hY h.1,h.2⟩)
      (X i) ⟨hX i hi,(heR _ hi _ hi).mpr (.inl rfl)⟩).1
  have advance (i : ℕ) (hi : i < n) (h : D i ∈ E) : D (next i) ∈ E := by
    have hs := (hnxt _ hi).1
    exact (two_complete (hreg.1 _ (diag i hi h)) (reg.1 _ (hX _ hi))
      (fun _ h => ⟨hE h.1,h.2⟩) (D (next i))
      ⟨hD _ hs,(heR _ hi _ hs).mpr (.inr rfl)⟩).1
  have reach (i : ℕ) (h : D i ∈ E) (j : ℕ) (hij : i ≤ j) (hj : j < n) : D j ∈ E := by
    induction j, hij using Nat.le_induction with
    | base => exact h
    | succ j _ ih =>
      simpa only [next, ite_eq_left hj] using advance j (by omega) (ih (by omega))
  obtain ⟨d,hd'⟩ := hne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (hE hd')
  have hi' := mem_range.mp hi
  have h0 : D 0 ∈ E := by
    have hlast := reach i hd' (n-1) (by omega) (by omega)
    simpa only [next, ite_eq_right (show ¬ (n - 1 + 1 < n) by omega)] using
      advance (n-1) (by omega) hlast
  constructor
  · apply subset_antisymm hY
    intro x hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact diag j (mem_range.mp hj) (reach 0 h0 j (Nat.zero_le _) (mem_range.mp hj))
  · apply subset_antisymm hE
    intro d hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact reach 0 h0 j (Nat.zero_le _) (mem_range.mp hj)

/-- A bound for all induced cycles is at least the number of indexed rows. -/
theorem ring_bound {R : ℕ → ℕ → Prop} {B n : ℕ} {X D : ℕ → ℕ}
    (hn : 2 ≤ n) (hx : Set.InjOn X ↑(range n)) (hd : Set.InjOn D ↑(range n))
    (he : ∀ i < n, ∀ j < n, R (X i) (D j) ↔ j = i ∨ j = (i+1)%n)
    (hb : Bound R (fun _ => True) B) : n ≤ B := by
  have h := hb _ _ (fun _ _ => trivial) (ring_cycle hn hx hd he)
  rwa [card_image_iff.mpr hx, card_range] at h

#print axioms ring_cycle
#print axioms ring_bound

end Menu
